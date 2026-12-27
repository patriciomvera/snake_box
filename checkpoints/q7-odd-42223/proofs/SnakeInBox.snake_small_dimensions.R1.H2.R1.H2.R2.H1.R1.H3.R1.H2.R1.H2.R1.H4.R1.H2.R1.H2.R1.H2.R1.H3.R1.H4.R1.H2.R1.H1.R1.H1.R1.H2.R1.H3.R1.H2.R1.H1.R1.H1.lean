import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s2445874 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 11543085063) (lf 155653) (lf 155653)) (lf 15235080355) (lf 140200551866551) (lf 1859683)) (node (node (lf 112710479126669) (lf 102265856147496) (lf 112710479126669) (lf 112710479126669)) (lf 26391030841380) (lf 114912455598217) (lf 4501501009324950700074)) (node (node (lf 86321931657363) (lf 647235) (lf 86321931657363) (lf 86321931657363)) (lf 1369121227842879504) (lf 1728595) (lf 2023603)) (node (lf 50031738707987) (lf 9076653868811560468630) (lf 123709622395033) (lf 3260687))) (node (node (node (lf 2483200005) (lf 14227767303) (lf 2483200005) (lf 2483200005)) (lf 29140078338053) (lf 811075) (lf 55531981545509)) (node (node (lf 1433735) (lf 13087637548) (lf 1433735) (lf 1433735)) (lf 32438613270563) (lf 1695949) (lf 59930162339885)) (node (node (lf 6641530511650192507012) (lf 116561655005256) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12282388643) (lf 51132995625029) (lf 16577781943)) (node (lf 51129505521691) (lf 4501284810151336165402) (lf 14967070931) (lf 3244349))) (node (node (node (lf 188423) (lf 100065759117336) (lf 188423) (lf 188423)) (lf 125905424130181) (lf 117111747322053) (lf 9003074083391570215076)) (node (node (lf 1543675923) (lf 13893009460) (lf 1543675923) (lf 1543675923)) (lf 59927477755949) (lf 7315628109) (lf 17114718439)) (node (node (lf 100615582834835) (lf 2080847) (lf 100615582834835) (lf 100615582834835)) (lf 103916265447589) (lf 119311307415701) (lf 8255283293)) (node (lf 990895282651873428) (lf 4094124077) (lf 123709890928845) (lf 3244363))) (node (node (node (lf 92918464454789) (lf 100066027552796) (lf 92918464454789) (lf 92918464454789)) (lf 88859811084653856798556166) (lf 127008023060679) (lf 128108608659657)) (node (node (lf 46730922074131) (lf 125356540198966) (lf 46730922074131) (lf 46730922074131)) (lf 4228259887) (lf 1712335) (lf 15839592656)) (node (node (lf 17593863946260) (lf 17047535718) (lf 17593863946260) (lf 17593863946260)) (lf 34638307680279) (lf 122610110881943) (lf 1148553160883421374)) (node (lf 14966841503) (lf 103915996946589) (lf 140202833862815) (lf 3178861)))) (node (node (node (node (lf 1335429) (lf 12214255623) (lf 1335429) (lf 1335429)) (lf 24741763391523) (lf 9371806279240076607646) (lf 7181492323)) (node (node (lf 918820095555379332) (lf 11274936360) (lf 918820095555379332) (lf 918820095555379332)) (lf 92919941079177) (lf 8560226109437932765320) (lf 15906726059)) (node (node (lf 117108525670547) (lf 14228676692) (lf 117108525670547) (lf 117108525670547)) (lf 3557187619) (lf 6107619411) (lf 1859795)) (node (lf 102815008792731) (lf 12416639145) (lf 1794139) (lf 3277077))) (node (node (node (lf 9463472261) (lf 1835015) (lf 9463472261) (lf 9463472261)) (lf 88255274378863047984037892) (lf 1859779) (lf 55531914428452)) (node (node (lf 927837191354318982) (lf 116559775957036) (lf 927837191354318982) (lf 927837191354318982)) (lf 129204361732267) (lf 1794255) (lf 15906726061)) (node (node (lf 7822230220957885309060) (lf 126457259802696) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 6863008549520194945170) (lf 50583239802948) (lf 1007723)) (node (lf 51129505521685) (lf 105015911211163) (lf 1810525) (lf 3309887))) (node (node (node (lf 1237127) (lf 109961363914776) (lf 1237127) (lf 1237127)) (lf 125906229436549) (lf 125907571875973) (lf 60480052543526)) (node (node (lf 5570224147) (lf 125356405981236) (lf 5570224147) (lf 5570224147)) (lf 3984766962290204639244) (lf 14027432077) (lf 140203773485231)) (node (node (lf 118209782161559) (lf 125358553464916) (lf 118209782161559) (lf 118209782161559)) (lf 134702591025301) (lf 8117540287063797563540) (lf 7315628093)) (node (lf 4228128799) (lf 4094074909) (lf 1008927827197329612) (lf 3178833))) (node (node (node (lf 110511187435657) (lf 109961632350236) (lf 110511187435657) (lf 110511187435657)) (lf 100617059377319) (lf 1646665) (lf 15638241481)) (node (node (lf 15944596496389) (lf 13087752250) (lf 15944596496389) (lf 15944596496389)) (lf 4228243495) (lf 1712209) (lf 811091)) (node (lf 119309428007061) (lf 34088551858198) (lf 9076798002144061571222) (lf 3227907)) (node (lf 1297054836638056464) (lf 34638576148511) (lf 8265145767599913156766) (lf 3285391)))) (node (node (node (node (lf 1335443) (lf 1597447) (lf 1335443) (lf 1335443)) (lf 55528357404707) (lf 12752224440) (lf 15772459235)) (node (node (lf 647199) (lf 15033761832) (lf 647199) (lf 647199)) (lf 128105521160329) (lf 647245) (lf 16846250155)) (node (node (lf 117108525703317) (lf 1835203) (lf 117108525703317) (lf 117108525703317)) (lf 3691405331) (lf 14430150867) (lf 16443547861)) (node (lf 120409073885339) (lf 12416622745) (lf 6376087635) (lf 3244315))) (node (node (node (lf 10000375941) (lf 15435874311) (lf 10000375941) (lf 10000375941)) (lf 125905424130211) (lf 55531042054213) (lf 130307497681061)) (node (node (lf 3288604689) (lf 126455380754476) (lf 3288604689) (lf 3288604689)) (lf 837765199746654370) (lf 1925339) (lf 15906480301)) (node (node (lf 30238650343447) (lf 14362001487) (lf 30238650343447) (lf 30238650343447)) (lf 32988906012692) (lf 121510599237843) (lf 8255135803)) (node (lf 86322065875085) (lf 9224227824150619963546) (lf 6241820749) (lf 3227973))) (node (node (node (lf 22541666164741) (lf 117657945423896) (lf 22541666164741) (lf 22541666164741)) (lf 30239321546787) (lf 7822338331541218279556) (lf 135805726941351)) (node (node (lf 10403111059) (lf 12214362166) (lf 10403111059) (lf 10403111059)) (lf 130303739076749) (lf 15906611405) (lf 16040960209)) (node (node (lf 7895918115861830975622) (lf 125358687682646) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 6936804533563976614036) (lf 9003002018649834291348) (lf 140204578693311)) (node (lf 4228112407) (lf 12685107373) (lf 1008927826794610844) (lf 3277149))) (node (node (node (lf 7379382255801213173892) (lf 117658213859356) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 127005875364007) (lf 40136872591368) (lf 1049465172316979368)) (node (node (lf 46730922074117) (lf 116560715481146) (lf 46730922074117) (lf 46730922074117)) (lf 12819226795) (lf 14027432137) (lf 2023669)) (node (lf 972878684850667668) (lf 105015777091751) (lf 123709622509781) (lf 3293443)) (node (lf 2886000675) (lf 12819325103) (lf 123710025212113) (lf 3187075)))) (node (node (node (node (lf 1089541) (lf 13422878792) (lf 1089541) (lf 1089541)) (lf 55528357437477) (lf 1597507) (lf 15772442787)) (node (node (lf 1302673) (lf 98967589650476) (lf 1302673) (lf 1302673)) (lf 1044936279962468488) (lf 876623) (lf 59930565189677)) (node (node (lf 99516339626117) (lf 15436636262) (lf 99516339626117) (lf 99516339626117)) (lf 12550840499) (lf 14430134419) (lf 17114783975)) (node (lf 981886983952629915) (lf 1531963) (lf 14967087323) (lf 3211559))) (node (node (node (lf 13221666949) (lf 85772107743256) (lf 13221666949) (lf 13221666949)) (lf 99517413531813) (lf 55531042021381) (lf 9003074085041039229124)) (node (node (lf 14026940557) (lf 12080144436) (lf 14026940557) (lf 14026940557)) (lf 1417261) (lf 6241787981) (lf 1648378493627121710)) (node (node (lf 47832447049751) (lf 15301640271) (lf 47832447049751) (lf 47832447049751)) (lf 103916265447603) (lf 121510330785941) (lf 16846250171)) (node (lf 121508719730837) (lf 33539064504365) (lf 12839352759550854397980) (lf 3260743))) (node (node (node (lf 40133852274697) (lf 17046896664) (lf 40133852274697) (lf 40133852274697)) (lf 56628540153895) (lf 56630687899719) (lf 9076843046387410583718)) (node (node (lf 7748434236364146507923) (lf 13893025846) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1062944631225090188) (lf 663631) (lf 15973843176)) (node (node (lf 1253401) (lf 15436873830) (lf 1253401) (lf 1253401)) (lf 9002857884217955877012) (lf 47834259308566) (lf 1148555360443678942)) (node (lf 12819095707) (lf 103916399599773) (lf 140202833862875) (lf 3318163))) (node (node (node (lf 24740957888517) (lf 17046929436) (lf 24740957888517) (lf 24740957888517)) (lf 8486322024707295297670) (lf 110514274869385) (lf 7315742763)) (node (node (lf 46732801187861) (lf 126456320278586) (lf 46732801187861) (lf 46732801187861)) (lf 16040583343) (lf 123709085524113) (lf 2007219)) (node (lf 1269787) (lf 9076653869361651925158) (lf 123709622509721) (lf 3211529)) (node (lf 12013838499) (lf 12819292319) (lf 123709958095064) (lf 10469212167))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 11543830572) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 15235113123) (lf 140200551866543) (lf 6913040483)) (node (node (lf 112711552868493) (lf 11274838056) (lf 112711552868493) (lf 112711552868493)) (lf 22542538801160) (lf 128107668906121) (lf 16040960235)) (node (node (lf 99516071190675) (lf 1597519) (lf 99516071190675) (lf 99516071190675)) (lf 1466419) (lf 5839167571) (lf 2056419)) (node (lf 10404224882845128286226) (lf 12416639157) (lf 977398781112287384) (lf 3293455))) (node (node (node (lf 4630683653) (lf 14228185172) (lf 4630683653) (lf 4630683653)) (lf 55528894341157) (lf 1614019) (lf 59930162274341)) (node (node (lf 1433759) (lf 109962706092076) (lf 1433759) (lf 1433759)) (lf 58827831877675) (lf 1679555) (lf 7315497005)) (node (node (lf 7822122132367603810436) (lf 117661166649416) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12282388627) (lf 51132995624981) (lf 16577650871)) (node (lf 51129237069845) (lf 4501275802401721630746) (lf 16846151899) (lf 3211583))) (node (node (node (lf 319495) (lf 102264782405656) (lf 319495) (lf 319495)) (lf 99517413499013) (lf 125907840344261) (lf 9003074085041038983332)) (node (node (lf 1812111379) (lf 116560312827956) (lf 1812111379) (lf 1812111379)) (lf 59926672416781) (lf 14027432133) (lf 16040911023)) (node (node (lf 118207768879251) (lf 2080975) (lf 118207768879251) (lf 118207768879251)) (lf 103916265447573) (lf 134704738771093) (lf 893021)) (node (lf 990895282651873420) (lf 4094124061) (lf 123709890928797) (lf 3260747))) (node (node (node (lf 92919001325701) (lf 102265050841116) (lf 92919001325701) (lf 92919001325701)) (lf 96218610196643) (lf 7896134315035445444742) (lf 128108608659625)) (node (node (lf 29139004465171) (lf 126456051843126) (lf 29139004465171) (lf 29139004465171)) (lf 7449485359) (lf 1695943) (lf 1007715)) (node (lf 13745371906056) (lf 30239992635415) (lf 122609976533143) (lf 3162371)) (node (lf 999903581552459926) (lf 851282596235411612) (lf 140202699612375) (lf 3244397)))) (node (node (node (node (lf 1597573) (lf 12214919222) (lf 1597573) (lf 1597573)) (lf 29139809902627) (lf 12819341497) (lf 6913024035)) (node (node (lf 918828891648401540) (lf 13892911144) (lf 918828891648401540) (lf 918828891648401540)) (lf 128105521160359) (lf 8560262138234951729288) (lf 16040943843)) (node (node (lf 117110136283283) (lf 14362001475) (lf 117110136283283) (lf 117110136283283)) (lf 3557187603) (lf 5839151123) (lf 1859763)) (node (lf 120407194837147) (lf 12416639129) (lf 6376104027) (lf 3211543))) (node (node (node (lf 10000343173) (lf 1835143) (lf 10000343173) (lf 10000343173)) (lf 88255274414894044026257412) (lf 1613893) (lf 486444291670442020)) (node (node (lf 1187857) (lf 117659287601196) (lf 1187857) (lf 1187857)) (lf 102815948431523) (lf 1925327) (lf 130307900350637)) (node (node (lf 1237015) (lf 17047289928) (lf 1237015) (lf 1237015)) (lf 1482805) (lf 50583239802900) (lf 1007707)) (node (lf 3394471143134332141588) (lf 7010609527555859234970) (lf 6241869909) (lf 3350935))) (node (node (node (lf 1368199) (lf 10201194520) (lf 1368199) (lf 1368199)) (lf 8412490009117514285188) (lf 125908377247941) (lf 56631426072614)) (node (node (lf 3025491222364862709779) (lf 126455917625396) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 95119232770189) (lf 14832738501) (lf 140203773452463)) (node (node (lf 118209782145171) (lf 126458065109076) (lf 118209782145171) (lf 118209782145171)) (lf 103915996881045) (lf 9003002018649834406036) (lf 67077457805372)) (node (lf 6375612447) (lf 4094009373) (lf 1008927827197329564) (lf 3211601))) (node (node (node (lf 110512261177481) (lf 10469629980) (lf 110512261177481) (lf 110512261177481)) (lf 127005338443943) (lf 40136939708425) (lf 15638241449)) (node (node (lf 29139004497941) (lf 109963645616186) (lf 29139004497941) (lf 29139004497941)) (lf 7449468967) (lf 44535388905489) (lf 811059)) (node (lf 119309428007049) (lf 30239925518358) (lf 9076770979996205891734) (lf 3252619)) (node (lf 1335331) (lf 1432179320012783646) (lf 9371954918371161129118) (lf 3309935)))) (node (node (node (node (lf 1597587) (lf 1105987) (lf 1597587) (lf 1597587)) (lf 55528894275619) (lf 1556668) (lf 15369789603)) (node (node (lf 647215) (lf 125355600674856) (lf 647215) (lf 647215)) (lf 828755251310133384) (lf 745549) (lf 9224444023324234498218)) (node (node (lf 99516071190661) (lf 15301640259) (lf 99516071190661) (lf 99516071190661)) (lf 3959840803) (lf 14698586323) (lf 16443547829)) (node (lf 120409073868947) (lf 101716973658265) (lf 6376087579) (lf 3277083))) (node (node (node (lf 11074117765) (lf 15436144742) (lf 11074117765) (lf 11074117765)) (lf 99517413499043) (lf 46734143692805) (lf 130307766132901)) (node (node (lf 5436088337) (lf 17047060524) (lf 5436088337) (lf 5436088337)) (lf 1053937981860438178) (lf 1053962173398220994) (lf 130307497500845)) (node (node (lf 47830836387863) (lf 14362992726) (lf 47830836387863) (lf 47830836387863)) (lf 29140413874196) (lf 119311307530437) (lf 17114816747)) (node (lf 121506572230797) (lf 9224218816401005428890) (lf 51132995575837) (lf 3342661))) (node (node (node (lf 40133852209157) (lf 15033630744) (lf 40133852209157) (lf 40133852209157)) (lf 56627600613411) (lf 8412634141899923931268) (lf 9076870068535266394310)) (node (node (lf 12013723795) (lf 13087719478) (lf 12013723795) (lf 12013723795)) (lf 130304812884109) (lf 14832738445) (lf 16040927441)) (node (node (lf 7896026202252887867526) (lf 126458199326806) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 9002857885867424759972) (lf 1761367) (lf 140204310388927)) (node (lf 6375596055) (lf 12685107357) (lf 1826911) (lf 3211615))) (node (node (node (lf 7379454313395251101828) (lf 15033663516) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 6715398561535624495238) (lf 43985364631560) (lf 1925227)) (node (node (lf 46732801155093) (lf 117660227125306) (lf 46732801155093) (lf 46732801155093)) (lf 16040452267) (lf 15101206733) (lf 2056437)) (node (lf 7969822186296669536392) (lf 105015642742935) (lf 119311441764553) (lf 3326211)) (node (lf 3615787041520735256611) (lf 12819325087) (lf 123710025179345) (lf 3219847)))) (node (node (node (node (lf 1409359877) (lf 647175) (lf 1409359877) (lf 1409359877)) (lf 29139809902597) (lf 565315) (lf 8634112179769926238370)) (node (node (lf 1433745) (lf 100067101294636) (lf 1433745) (lf 1433745)) (lf 1044936279962452104) (lf 876611) (lf 7315742765)) (node (node (lf 117108525670533) (lf 2080835) (lf 117108525670533) (lf 117108525670533)) (lf 12148170915) (lf 14698569875) (lf 17114783959)) (node (lf 981886983952621714) (lf 2287666513556575436826) (lf 14832853203) (lf 3309867))) (node (node (node (lf 13221798021) (lf 92369177608216) (lf 13221798021) (lf 13221798021)) (lf 125905692598437) (lf 97926090784102505085681668) (lf 9003074085041039229092)) (node (node (lf 14026940553) (lf 13087703092) (lf 14026940553) (lf 14026940553)) (lf 59926403964965) (lf 7315529805) (lf 16040943847)) (node (node (lf 84022336846697872777953286) (lf 15302516836) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 101716973740197) (lf 117112149942421) (lf 16846119099)) (node (lf 121508719730829) (lf 33539064504349) (lf 123709890978005) (lf 3342663))) (node (node (node (lf 40134926016521) (lf 92369446043676) (lf 40134926016521) (lf 40134926016521)) (lf 56628540137507) (lf 98530627489893313900199942) (lf 9076870068535266164902)) (node (node (lf 1220629) (lf 116560447045686) (lf 1220629) (lf 1220629)) (lf 1062952877763674252) (lf 647239) (lf 130857723298000)) (node (node (lf 18143619768341) (lf 2080992) (lf 18143619768341) (lf 18143619768341)) (lf 9002857885867424645268) (lf 51682885550102) (lf 1148555360443678910)) (node (lf 14966579355) (lf 12685058221) (lf 123710025195679) (lf 3342687))) (node (node (node (lf 86321394720901) (lf 94569274638376) (lf 86321394720901) (lf 86321394720901)) (lf 1384489) (lf 119311039013063) (lf 7449960547)) (node (node (lf 46732801122309) (lf 17047175226) (lf 46732801122309) (lf 46732801122309)) (lf 1071961176664260774) (lf 14027399313) (lf 2056439)) (node (lf 32437673631771) (lf 9076653869361651925142) (lf 123709622493385) (lf 3162383)) (node (lf 15235063971) (lf 17114325175) (lf 123709958095056) (lf 10470088732))))) (node (node (node (node (node (lf 1106053) (lf 12080021511) (lf 1106053) (lf 1106053)) (lf 8338730055520019054755) (lf 140200551833775) (lf 7181475939)) (node (node (lf 95118293049477) (lf 13087604776) (lf 95118293049477) (lf 95118293049477)) (lf 26391030841352) (lf 8560262142083443769540) (lf 15906726115)) (node (node (lf 117108257235091) (lf 1695939) (lf 117108257235091) (lf 117108257235091)) (lf 3691421747) (lf 6107603027) (lf 2056403)) (node (lf 10404368998033204142098) (lf 101717107974313) (lf 1008925627905540248) (lf 3326223))) (node (node (node (lf 4630814725) (lf 14362001415) (lf 4630814725) (lf 4630814725)) (lf 55528357404677) (lf 1630403) (lf 59380406698052)) (node (node (lf 1695903) (lf 11543371820) (lf 1695903) (lf 1695903)) (lf 10994736874783114616866) (lf 1794253) (lf 13429720636300764741676)) (node (node (lf 7822230220957885309074) (lf 15034024008) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 12550824099) (lf 46734814781461) (lf 1144050110474928310)) (node (lf 18143888187405) (lf 4501284809600976371738) (lf 14967070875) (lf 3244351))) (node (node (node (lf 581639) (lf 10201096216) (lf 581639) (lf 581639)) (lf 125906229502117) (lf 125908377215173) (lf 1892455)) (node (node (lf 5570207763) (lf 117659824472116) (lf 5570207763) (lf 5570207763)) (lf 59927477723173) (lf 14832771277) (lf 17114718383)) (node (node (lf 100615985504407) (lf 117661971955796) (lf 100615985504407) (lf 100615985504407)) (lf 134702859493557) (lf 121510330671253) (lf 892989)) (node (lf 990895282651824268) (lf 33538661785629) (lf 123709890863261) (lf 3293515))) (node (node (node (lf 110512261111941) (lf 10469531676) (lf 110512261111941) (lf 110512261111941)) (lf 100616656707747) (lf 8486430125394151096454) (lf 15638257865)) (node (node (lf 46731190509587) (lf 17047142454) (lf 46731190509587) (lf 46731190509587)) (lf 3154468903) (lf 1827023) (lf 1007699)) (node (lf 17593863946248) (lf 34638307581975) (lf 9076798002144061571270) (lf 3187075)) (node (lf 18144022470681) (lf 1564735) (lf 140202699612319) (lf 3211631)))) (node (node (node (node (lf 1204359) (lf 12482723847) (lf 1204359) (lf 1204359)) (lf 55528088969251) (lf 12752224440) (lf 106993846205060452603936802)) (node (node (lf 918828892453707908) (lf 116559507521576) (lf 918828892453707908) (lf 918828892453707908)) (lf 101716168319113) (lf 8560262142083443769480) (lf 16846282987)) (node (node (lf 86321931657349) (lf 14362894422) (lf 86321931657349) (lf 86321931657349)) (lf 3959873587) (lf 6107586579) (lf 1728691)) (node (lf 102814874558611) (lf 101717107875993) (lf 6241869907) (lf 3277079))) (node (node (node (lf 11074084997) (lf 15301640199) (lf 11074084997) (lf 11074084997)) (lf 95119098552483) (lf 46734412161093) (lf 59380406452260)) (node (node (lf 3288473609) (lf 15033794604) (lf 3288473609) (lf 3288473609)) (lf 129204227498147) (lf 1794243) (lf 15906676941)) (node (node (lf 30238247673875) (lf 14227767375) (lf 30238247673875) (lf 30238247673875)) (lf 33538661720085) (lf 46734747664404) (lf 1007675)) (node (lf 3394471143134332141580) (lf 9224227824150620029098) (lf 51133398294557) (lf 3178821))) (node (node (node (lf 1630343) (lf 13892780056) (lf 1630343) (lf 1630343)) (lf 8412526037914533249156) (lf 117111747289221) (lf 60480052314150)) (node (node (lf 10134659219) (lf 17047126068) (lf 10134659219) (lf 10134659219)) (lf 130304812884139) (lf 15906480325) (lf 9372022478413690945710)) (node (node (lf 118209782210711) (lf 17047388244) (lf 118209782210711) (lf 118209782210711)) (lf 134702859460773) (lf 9002984002601856041108) (lf 140204578824415)) (node (lf 2080595991) (lf 11658617006051033448476) (lf 1008927827197264028) (lf 3227987))) (node (node (node (lf 110512261243017) (lf 13892812828) (lf 110512261243017) (lf 110512261243017)) (lf 127005875314855) (lf 44535120437257) (lf 128108474212521)) (node (node (lf 46731190542357) (lf 12482895930) (lf 46731190542357) (lf 46731190542357)) (lf 7449600047) (lf 1513254010252525584) (lf 679987)) (node (lf 828746454143238280) (lf 34088551759894) (lf 9076798002144061472918) (lf 3260675)) (node (lf 2617548835) (lf 1432179319744348190) (lf 9371950412022486253726) (lf 3342703)))) (node (node (node (node (lf 1597603) (lf 1597575) (lf 1597603) (lf 1597603)) (lf 29140078370853) (lf 1556664) (lf 15772475619)) (node (node (lf 9961593105864873607174) (lf 126455112319016) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1044936279962468516) (lf 876621) (lf 1941613)) (node (node (lf 117108257235077) (lf 15302418532) (lf 117108257235077) (lf 117108257235077)) (lf 3959840787) (lf 14295916691) (lf 16443416757)) (node (lf 837756402579759250) (lf 12416524441) (lf 6107586587) (lf 3178785))) (node (node (node (lf 13221601413) (lf 2080775) (lf 13221601413) (lf 13221601413)) (lf 125905692565667) (lf 55530236715013) (lf 128108474179749)) (node (node (lf 5436219409) (lf 100067638165556) (lf 5436219409) (lf 5436219409)) (lf 1053944579064430763) (lf 1679437) (lf 1067481769849749676)) (node (node (lf 47832447000599) (lf 1835087) (lf 47832447000599) (lf 47832447000599)) (lf 270245118056103956) (lf 119311307530389) (lf 17114816731)) (node (lf 103914386137229) (lf 9224227823600260169882) (lf 6241820701) (lf 3211591))) (node (node (node (lf 40134925950981) (lf 125354526933016) (lf 40134925950981) (lf 40134925950981)) (lf 30239724216359) (lf 8412670172895966150788) (lf 9076870068535266394278)) (node (node (lf 14161207443) (lf 109963377180726) (lf 14161207443) (lf 14161207443)) (lf 846771849111306380) (lf 15906480269) (lf 15906709713)) (node (node (lf 7896026205551489900678) (lf 17047404630) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 9002857885867424759956) (lf 51682885648454) (lf 140204310257855)) (node (lf 6375858207) (lf 103916399665325) (lf 1576312102422429726) (lf 3244383))) (node (node (node (lf 7379454317793297612932) (lf 125354795368476) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 8486285992611741450374) (lf 43985364615176) (lf 7449976939)) (node (node (lf 29139004465157) (lf 15033909306) (lf 29139004465157) (lf 29139004465157)) (lf 12819226791) (lf 14027432081) (lf 2007267)) (node (lf 972878684850667656) (lf 135802505322647) (lf 119311441764505) (lf 3350935)) (node (lf 11208532131) (lf 17114325179) (lf 123709890961617) (lf 10200743943)))) (node (node (node (node (lf 2483101701) (lf 1105999) (lf 2483101701) (lf 2483101701)) (lf 55528894308389) (lf 581699) (lf 1876069)) (node (node (lf 1695889) (lf 102266124582956) (lf 1695889) (lf 1695889)) (lf 1400875) (lf 876635) (lf 7315693645)) (node (node (lf 117110136348821) (lf 2080963) (lf 117110136348821) (lf 117110136348821)) (lf 12148170899) (lf 8043744303020015894674) (lf 17114783927)) (node (lf 1286173) (lf 4501284810151336230954) (lf 16846135515) (lf 3211569))) (node (node (node (lf 1105927) (lf 94568200896536) (lf 1105927) (lf 1105927)) (lf 99517145063557) (lf 97926681079912863791333380) (lf 8707908163813707907236)) (node (node (lf 114358941221000) (lf 109963242962996) (lf 114358941221000) (lf 114358941221000)) (lf 33538393350181) (lf 6241755205) (lf 17114718443)) (node (node (lf 84023517438318590189256710) (lf 15435874383) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 103915996995749) (lf 121510599237829) (lf 1007725)) (node (lf 846763051944411276) (lf 4094124085) (lf 123709890977949) (lf 3162443))) (node (node (node (lf 40134926082057) (lf 94568469331996) (lf 40134926082057) (lf 40134926082057)) (lf 56628540203047) (lf 98531217785703672605851654) (lf 9076870067985174806694)) (node (node (lf 15944596496403) (lf 117659958689846) (lf 15944596496403) (lf 15944596496403)) (lf 1062952877763625100) (lf 778319) (lf 15973843152)) (node (node (lf 13745439023113) (lf 126459138850916) (lf 13745439023113) (lf 13745439023113)) (lf 1499191) (lf 423386199232135190) (lf 1148555360443547838)) (node (lf 12819095703) (lf 12685058205) (lf 140202833862871) (lf 3309923))) (node (node (node (lf 95117487743109) (lf 98967321215016) (lf 95117487743109) (lf 95117487743109)) (lf 22542605918217) (lf 128107668906183) (lf 7449960491)) (node (node (lf 83417800140907063963435012) (lf 13422362691) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 26941189365801) (lf 15101206673) (lf 2023651)) (node (lf 32437539397651) (lf 9076626847213796245654) (lf 123709622493337) (lf 3211535)) (node (lf 11476983971) (lf 17114325167) (lf 123709958062288) (lf 11274616839))))) (node (node (node (node (node (lf 1204357) (lf 12080701492) (lf 1204357) (lf 1204357)) (lf 1351717) (lf 140200551833759) (lf 6778806307)) (node (node (lf 112711552966797) (lf 109962437656616) (lf 112711552966797) (lf 112711552966797)) (lf 26391030824968) (lf 7969930299079227113608) (lf 16846266603)) (node (node (lf 99516339626131) (lf 14227767363) (lf 99516339626131) (lf 99516339626131)) (lf 3959857203) (lf 5704933395) (lf 2056371)) (node (lf 87421711769747) (lf 101717107974297) (lf 1008925627771322520) (lf 3178773))) (node (node (node (lf 2508919334607006007301) (lf 14362402902) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 55528894275589) (lf 1728707) (lf 59380406698020)) (node (node (lf 1695919) (lf 13892943916) (lf 1695919) (lf 1695919)) (lf 102816082665643) (lf 1925325) (lf 15906726117)) (node (node (lf 7822230218758660702340) (lf 125357748158536) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 12550824083) (lf 51132995510293) (lf 2056315)) (node (lf 33537319477269) (lf 105016045559979) (lf 9224371956933029675162) (lf 3277119))) (node (node (node (lf 1122439) (lf 13087473688) (lf 1122439) (lf 1122439)) (lf 125905692565637) (lf 117111478853765) (lf 60480052543558)) (node (node (lf 1812127763) (lf 15033860148) (lf 1812127763) (lf 1812127763)) (lf 59926403915789) (lf 15906513101) (lf 140203773485287)) (node (node (lf 118208171548823) (lf 15034122324) (lf 118208171548823) (lf 118208171548823)) (lf 101716973625493) (lf 9003002018649834406084) (lf 761917)) (node (lf 2214846487) (lf 4094074925) (lf 121510330736797) (lf 3342667))) (node (node (node (lf 92919001391241) (lf 13087506460) (lf 92919001391241) (lf 92919001391241)) (lf 127004935774371) (lf 8486466157489704943750) (lf 15638257833)) (node (node (lf 46732801122323) (lf 12482797626) (lf 46732801122323) (lf 46732801122323)) (lf 7449468971) (lf 1958095) (lf 1007667)) (node (lf 17593863929864) (lf 34088551858214) (lf 8191327264458147414166) (lf 3195139)) (node (lf 18143888220177) (lf 34638576148527) (lf 140202699579551) (lf 3244399)))) (node (node (node (node (lf 1335431) (lf 12483354682) (lf 1335431) (lf 1335431)) (lf 29140078338083) (lf 12752224440) (lf 15504023779)) (node (node (lf 647185) (lf 117659019165736) (lf 647185) (lf 647185)) (lf 128105521160357) (lf 8560262142083443753096) (lf 16040943787)) (node (node (lf 99516339658901) (lf 1835075) (lf 99516339658901) (lf 99516339658901)) (lf 3691405347) (lf 102157552558725185994768402) (lf 9224480056518695862450)) (node (lf 120407060603027) (lf 12416622761) (lf 6241869851) (lf 3162395))) (node (node (node (lf 13221568645) (lf 15301927012) (lf 13221568645) (lf 13221568645)) (lf 99517145063587) (lf 55530505183301) (lf 128108474425541)) (node (node (lf 5435957257) (lf 125355869110316) (lf 5435957257) (lf 5435957257)) (lf 129205167038635) (lf 1925315) (lf 15906676909)) (node (node (lf 47830433718291) (lf 14228774996) (lf 47830433718291) (lf 47830433718291)) (lf 32988906012708) (lf 50583239688212) (lf 8255266875)) (node (lf 3394471141484863324172) (lf 9224227824150620029082) (lf 6241869853) (lf 3195205))) (node (node (node (lf 1122313) (lf 116558433779736) (lf 1122313) (lf 1122313)) (lf 1368103) (lf 125908377182341) (lf 128108608413863)) (node (node (lf 10403094675) (lf 102266795671606) (lf 10403094675) (lf 10403094675)) (lf 103915460010125) (lf 13758931085) (lf 16040960233)) (node (node (lf 6715326495144419672198) (lf 15034138710) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 134702859460757) (lf 9003002017000365523092) (lf 140204578824383)) (node (lf 4228112411) (lf 12685107381) (lf 995415378645057692) (lf 3342675))) (node (node (node (lf 6198790635083801870468) (lf 116558702215196) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 127005875298467) (lf 43985364631620) (lf 15638012073)) (node (node (lf 29138736029701) (lf 13893058618) (lf 29138736029701) (lf 29138736029701)) (lf 11745452199) (lf 123709085556937) (lf 67076786634802)) (node (lf 972861642219094152) (lf 105015777091763) (lf 9076798001593970114710) (lf 3285391)) (node (lf 6644080675) (lf 12819325111) (lf 123710025212121) (lf 3252619)))) (node (node (node (node (lf 873787397950718084) (lf 13422362631) (lf 873787397950718084) (lf 873787397950718084)) (lf 24741763391493) (lf 1540280) (lf 15504007331)) (node (node (lf 1187975) (lf 17047027752) (lf 1187975) (lf 1187975)) (lf 1044928033423917192) (lf 745551) (lf 7315742821)) (node (node (lf 117110136316053) (lf 15435874371) (lf 117110136316053) (lf 117110136316053)) (lf 12282405043) (lf 14698602707) (lf 134705476960436)) (node (lf 981871590655615122) (lf 833265998702641304) (lf 4501428942933745877018) (lf 3178789))) (node (node (node (lf 11074183301) (lf 2080903) (lf 11074183301) (lf 11074183301)) (lf 125906229436579) (lf 55531042086981) (lf 130307497435301)) (node (node (lf 9731940489) (lf 102266661453876) (lf 9731940489) (lf 9731940489)) (lf 1053944579064422562) (lf 5436448837) (lf 1957999)) (node (node (lf 47832446984211) (lf 1835215) (lf 47832446984211) (lf 47832446984211)) (lf 32988905898004) (lf 121510330785989) (lf 17114816699)) (node (lf 121506572181645) (lf 1548349) (lf 6241755165) (lf 3227975))) (node (node (node (lf 22541666230281) (lf 126454038577176) (lf 22541666230281) (lf 22541666230281)) (lf 56628003282983) (lf 1630279) (lf 8781695141208057757862)) (node (node (lf 12013756563) (lf 12214460470) (lf 12013756563) (lf 12013756563)) (lf 1062952877763674276) (lf 8707854109071898083468) (lf 130857723298000)) (node (node (lf 7896026205551422750854) (lf 15302656100) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 9002839869819446395028) (lf 51682885648406) (lf 140203773386943)) (node (lf 10671579287) (lf 103916399665309) (lf 123710025195735) (lf 3277151))) (node (node (node (lf 24740957921293) (lf 126454307012636) (lf 24740957921293) (lf 24740957921293)) (lf 8486322021408760414342) (lf 114912455614661) (lf 7315742819)) (node (node (lf 46731190509573) (lf 125356808634426) (lf 46731190509573) (lf 46731190509573)) (lf 16040452263) (lf 15101206729) (lf 2007251)) (node (lf 972878684850651272) (lf 7010591510958326464662) (lf 123709622509769) (lf 3178761)) (node (lf 11476967587) (lf 12819292335) (lf 1013431976714764496) (lf 10201653272)))) (node (node (node (node (lf 4630585349) (lf 1695879) (lf 4630585349) (lf 4630585349)) (lf 55528088969221) (lf 680003) (lf 59930162520101)) (node (node (lf 1302663) (lf 11543273516) (lf 1302663) (lf 1302663)) (lf 32438747504683) (lf 12175328519692063703106) (lf 7315693613)) (node (node (lf 117110136283269) (lf 13422420040) (lf 117110136283269) (lf 117110136283269)) (lf 12550856883) (lf 1744981) (lf 16577781975)) (node (lf 18143888236565) (lf 4501284810151336230938) (lf 14832853147) (lf 3309873))) (node (node (node (lf 73735) (lf 98966247473176) (lf 73735) (lf 73735)) (lf 125906229469349) (lf 97926681115943859833552900) (lf 9003056068993060733092)) (node (node (lf 1204243) (lf 12080242740) (lf 1204243) (lf 1204243)) (lf 59926672416805) (lf 7315497029) (lf 16040943791)) (node (node (lf 84023517546408279781031942) (lf 15436734566) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 103915996995733) (lf 134705007239381) (lf 1007677)) (node (lf 990878240020267148) (lf 33539064438813) (lf 121510733455517) (lf 3195211))) (node (node (node (lf 79790579942186610048679940) (lf 98966515908636) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 88858040197222780681601030) (lf 98531217821735768159698950) (lf 15638257893)) (node (node (lf 29138736029715) (lf 15033876534) (lf 29138736029715) (lf 29138736029715)) (lf 3288719399) (lf 909391) (lf 15973810384)) (node (node (lf 18143619751945) (lf 17047519332) (lf 18143619751945) (lf 18143619751945)) (lf 34638307680295) (lf 122610110881991) (lf 1148555359906676926)) (node (lf 14966579351) (lf 12684992669) (lf 123710025162911) (lf 3342691))) (node (node (node (lf 95118293082253) (lf 100066832859176) (lf 95118293082253) (lf 95118293082253)) (lf 26940786663433) (lf 119310502125705) (lf 7181459499)) (node (node (lf 83418980732527781374738436) (lf 13423370312) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 26941055115281) (lf 8265082710607389065360) (lf 2023635)) (node (lf 50031738724379) (lf 9076653869361651826838) (lf 119311307448473) (lf 3244303)) (node (lf 12013854883) (lf 17114325151) (lf 123709823844560) (lf 11275395112))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xda24b1c4450a8d 0xd9a4b2c5570dda 0x96432489678dd6 0x12be257801692d3) (w 0x23dc47884310a51 0x9b414c496b91d6 0xf7c209496d8cce 0x1ccc39a84b292df)) (q (w 0x25ce1ff80a892e3 0x25d600187750ee5 0x9e24bbc4fd0dbd 0x25e614c829b03ea) (w 0x1f024bdc4b10b9d 0xc24f87690fde 0x25fe182833092fb 0x1da24c0c5170add))) (q (q (w 0x1dae00187698ed6 0x2543b387f30ef9 0x4412549838006 0x2ec3704985800e) (w 0x103a4c3c66b0536 0x13f42fd4989871e 0x263611f89869317 0xb7416d81f7056d)) (q (w 0x26461838330931f 0x1d724c9c21d065d 0x91431d499587f6 0x19c4bc49978d5e) (w 0x25e61ca83ff0152 0x9e24ccc6950e95 0x88c197499b83fa 0x104a4cfc3c7133b)))) (q (q (q (w 0x1fc43f049a187a2 0x268e00186a50ec6 0x1e124d2c215065d 0x1eec3bac0950eea) (w 0x269e03f82dc8f0b 0x249a4d4c3b7082d 0x1bac1b549ab8cd6 0x4741ac49ad8c92)) (q (w 0x140c2da852a935f 0x26ce1c884149363 0x152a4dac3fb12f1 0x17ea4dbc1050a2a) (w 0x14442b249b98da2 0x17142de84b29377 0xb7405c86e0937b 0x96432449bf8d5e))) (q (q (w 0xc7408583549383 0x2716288856a9387 0x14ce38485330c7d 0xde41be81dd02a1) (w 0x1df43f987be938f 0x65a4e4c095093e 0x184c31f49cb83b6 0x26ae4d58886939b)) (q (w 0x5a4e7c6691191 0x3624e8c8e9101e 0x41400b40d98a2a 0x275627b85fe93a7) (w 0x275e411892f0151 0x18a24ecc7090a8d 0x242400b49db8c06 0x277611c88ae9213))))) (q (q (q (q (w 0xa4a4efc3950525 0x278e11c89e1871e 0xc744f2c10306a9 0x27a608580d893cf) (w 0x27ae35784f70dc1 0x15324f6c5030a59 0x1c44384861313a6 0x27be289854a93a7)) (q (w 0xd4a4f8c31b06a5 0x9a414c49f3845e 0xdfe380837e93eb 0x2224fbc3f30151) (w 0x27e616a82d709aa 0x122a4fdc30506cd 0x27f600b8423084a 0x27fe1fd871d0eb5))) (q (q (w 0xa5a500c3050665 0x111431f4a0384c6 0x14542a64a058e22 0x1ee63f487b8940f) (w 0xa6a504c6c50151 0x8cc1ac4a0b8472 0x283e3078638941b 0x28461938325002d)) (q (w 0xb5a509c23b0535 0xfbc1bd4a158556 0xa640fa829a942f 0x25ce1fe89729433) (w 0x286e27b85810bfd 0x27da50ec7090a95 0xaac1d949f787e2 0x28863828568943f)))) (q (q (q (w 0x288e2ee871b0eb9 0x127a512c71d06f5 0x184c31d47bf8f7e 0x28a62228638944f) (w 0x21fa515c5a90a9d 0x1b1436f4a2d860a 0xcc4376852c945f 0x2bc2374a3181e6)) (q (w 0x140c2ab40af88e2 0x76c2d285ea9467 0x19d433d8624946b 0x28e63f98766946f) (w 0x4dc12e825b1305 0x189a51dc36906ce 0x1ef424f4a3d8c06 0x13ec05447658eca))) (q (q (w 0x290627b85fc947f 0x1532521c7030eb5 0x184431c4a45822a 0x17643ac4a478d4e) (w 0x1aec30a86529493 0x293636086de9497 0xed40a980110565 0x1c741c783e303c6)) (q (w 0x1054209859f0e02 0x17641ff85fb0eba 0x293e2ee875882a7 0x194c3ac85dd08c5) (w 0x2946360871912e2 0x1c44120844f0c7d 0x1114330863e94a7 0x144c2a74a558c1e)))))) (q (q (q (q (q (w 0x2966225854694af 0x3fc3b187f10f0d 0x1fa43d340ff8006 0xc641a947878f02) (w 0xe5420a47a7879e 0x134434484b294b7 0x297e1e3832e94bb 0x298618f83ef075d)) (q (w 0x1052531c0f3066d 0x299e1f78a658716 0xa02534c2590505 0x10c1b54a6b84b2) (w 0x1be41ad4a6d8082 0x9641b3435186a2 0x1184330865886b7 0x2692537c60f0e3e))) (q (q (w 0xee61dc8a71860e 0x189a539c57912b5 0xb7253ac74b0dc6 0x1dbc3e14a77810e) (w 0xa1a3b7c7d1093e 0x112c32047c3842e 0x29e6111895e8fa3 0x14ba53dc05d02cd)) (q (w 0x1ba42964a7d8862 0x134c16e4a7f8c52 0x2a0e30186249503 0xdf23e0c7c1093d) (w 0x197c31d4a858296 0x2a261228358950f 0x2a2e11f838f06a5 0xde2546c5030a55)))) (q (q (q (w 0x76c0cd4a8f84da 0x17fc261854683b7 0x1c14379857d1523 0x1c143798a909527) (w 0x2a5621584709523 0x105254bc11d06a9 0x45c1aa4a9987ca 0x2a7630186469537)) (q (w 0x192a54fc6b70db9 0x4d41b44aa188b2 0x271e13289c69547 0xccc552c6ed0a55) (w 0x2a0e2188a82954f 0x2802554c3bd1321 0x4b44c14a01843a 0xc1452f4aab8262))) (q (q (w 0x2a2e3898a8a955b 0x25f2557c6e50a55 0x1d2a558c6090c16 0x1bdc2a84ab38dce) (w 0xf741a845498a92 0xd5c386854c8aa3 0x19ac4af4ab58e2a 0x15343868358956f)) (q (w 0x11fc2b74ab98e2a 0x1bfc2a34abb8ad2 0x2afe182836a957b 0x2b0618c83d506b1) (w 0xd423e3c7c7093d 0x14442c24ac3871e 0x1b72562c54f0a92 0x134c0444ac78d1e))))) (q (q (q (q (w 0x1c1c1b7875a9593 0x1c6430b870e86df 0x1c6436086529597 0x2b3e0968162959b) (w 0x1ec2568c3e506cd 0x1d8c00147b18fde 0x1fc0e247638fe2 0x2b56035829895a7)) (q (w 0xaca56bc18d0381 0x18443664ad98d1e 0x1abc16e4adb8c1e 0x1cdc474897095bb) (w 0x2b8640780a895bf 0xcc2571c3890829 0x2b9e2d48ae5954a 0x183c5664ae9878e))) (q (q (w 0x2bb62bb85fc95d7 0x2b8a577c0f315d1 0xfec20a4af187de 0x172a57ac39515e7) (w 0xda22e5c5d1094a 0x6e40b685d18256 0xffc0548067082e 0xc1452d83e507fa)) (q (w 0x20ac1ca8af511be 0x2bde28f85cb126e 0x2be61fa83b911e9 0x105257dc6690c71) (w 0x2be657b889115f2 0x237a57ec3d30825 0x85457c838b155a 0x2bbc4298af71122)))) (q (q (q (w 0x50c120801695ef 0x19c0b6829b1432 0x9ac365865495f3 0x2bfe281855884d7) (w 0x18f632186f50c79 0x1b7a321c3f50829 0x118a580c4e709c2 0x2b340bb80bd08f6)) (q (w 0x25e457c80670c1e 0xffc1fd83fd0152 0x19ac5808395082a 0x124023816c92f3) (w 0x6e40dd897915f3 0x25ea4bcc395082e 0x6e457c497b894e 0xff41ff83e30152))) (q (q (w 0xe5420a841707ea 0x2c0e07c8a8c95f3 0x21442de8b059072 0x1d7435e871b0966) (w 0x1fdc4b889730ebe 0x13cc2f88af9108e 0x16a419584e109fa 0x12cc2de8152960f)) (q (w 0x160c33786e109a2 0x54e2fe875d0e36 0x1cdc4b885c507c5 0x2a420981531613) (w 0x1d7a0a9c6c50d7a 0x54c3afc7610df6 0xa2c52e82fa82a7 0x2a43628a2f0dba))))))) (q (q (q (q (q (q (w 0x54c2cc85e1082a 0xcbc111885482a7 0x1af425947618cd6 0x1b8436f8a5d89a2) (w 0x213442385990ec2 0x266c11882969617 0x160c1da806b0566 0x167c380871b07c6)) (q (w 0x12cc35a875d0b7a 0x1d8437084d112e2 0x1d7c2fe86c10d7a 0xcac0a9809b0826) (w 0x21343fb88470572 0x1b820a9c841060a 0x210c39687611332 0xc14585815307ea))) (q (q (w 0xf1c2d4851f1082 0x2f20a9c2b9160e 0x25e435a476180ce 0x139c25589050dba) (w 0x17140dd876115f2 0x105420b83f507c6 0xcac5838153072a 0x54e57b8aef0572)) (q (w 0x2a2482c9730eb9 0x2b8a202c405080e 0x54e0a9840787f6 0x1af425985c51609) (w 0x21442098b090eb6 0x16a419585dd0b32 0x25e642688470572 0x25e43ae8b090825)))) (q (q (q (w 0xcac423884d07f6 0x1c7457b8aef0572 0x2be61fd8a6492f3 0x25cc3af497992f2) (w 0x108c2128484960b 0x22144de885a960f 0x6442e284b29617 0xfd439b83d3075e)) (q (w 0x233c18188d310c2 0x8541dc89a5155a 0x28b2586c3c71616 0x3e419b8331042a) (w 0x139c35e83c7161a 0x2c363828758945b 0x2c12587c3051349 0x1b5c582c4fd0be2))) (q (q (w 0x1ffc58588930d4e 0xf1c4d2899f1116 0x1b5c2f8875e9623 0x1d2c467869507ea) (w 0x2c443738305060e 0x2bf2588c3c70b52 0xee44678b1387ea 0x1b7258ac87f10c2)) (q (w 0x1cb41ce4b178be2 0xf941fa88811633 0x1a4c14e8b170ebe 0x2c2c39986a70c22) (w 0x2c6e1e389a51116 0x19c458d83051629 0x28b457480f91622 0x29342798a50945b))))) (q (q (q (q (w 0x2b34025842509c6 0x1c6432f860f0caa 0x2c145264a518d82 0x13432d4ae98d82) (w 0x1ad436b4b058096 0x2ba425084e10956 0x2c463608719160a 0x2c5611182151125)) (q (w 0x1a7c58dcab3065d 0x294458a8aad11c2 0x28b61e385a9145a 0x2ba430784e31599) (w 0x1b043328b051622 0xf941ad4ae98e32 0x222c49f875f160b 0x2c4627384e511b2))) (q (q (w 0x297258ecb050829 0x17f436f86e10b32 0x20ec44286690b02 0x13dc10a8b151116) (w 0x2c7e1e9886094bb 0x2374546841301f2 0x16041fa85fd0bba 0xc141838841119e)) (q (w 0x28b427b8a5d14be 0x25e40a98aef0b52 0x25c4482415395ee 0x17742fe84c509f2) (w 0xfdc05449058e36 0x1314242497187f2 0x16642b249798996 0x1a0c2594a2d8b36)))) (q (q (q (w 0x297636f86e109a2 0x5b257bc26906f1 0x5240b84b218282 0x3e41e988789647) (w 0xe2c1f78aa70822 0xc1418388e511f6 0x2c961e38215065e 0x2a40dd84fd0ec1)) (q (w 0xfbc1fb83f907c6 0x17d42e8817087ef 0x250c2de81b914ba 0x10541f28417123a) (w 0xcc04641b991ca 0x13f43b0829b09a6 0x6e41f189f700ce 0xe5420b841507ee))) (q (q (w 0xcba0dcc943106e 0xc140dc866b14f2 0x105c20a83f711ca 0x21645928897072a) (w 0xcac4ad8943106e 0x6e61e382b90b52 0x29721fbc66b0c79 0x1adc36f45d18b7a)) (q (w 0x2bbc0a981b894f3 0x6e61278ad082a7 0x18a2577c1430ad1 0xeca592c6e90a4a) (w 0x6ce04281b31422 0x1aa4593c6bd0db9 0x2cae15686929653 0x20ac4ad897312dd)))))) (q (q (q (q (q (w 0x2c044f584fb0b96 0x2cb635786690dc2 0x1d72597c12b06d5 0x17742bb8a219442) (w 0x25cc2094b318e36 0x2cb628f8b2c9667 0x105a4c9c3051325 0x15dc4824b35872a)) (q (w 0x264c3a28a3c920b 0x223c4a98b37843a 0x25fa59cc66f0cca 0x2cf61e48b3b81f2) (w 0x13dc59c85d110e1 0x2ce635486dc8ba3 0x264c301873f0ddd 0x19942e28b0b10ee))) (q (q (w 0xc1452e84b30cde 0x160441c473f89ee 0x1cfc2cc85bd0bfa 0x17442818a8d01e6) (w 0x16a459e84f7120a 0xb54035824c8ba3 0x25cc15b807f017a 0xf7c4b783f507fa)) (q (w 0x1744005801510ce 0x13dc5948b2d0656 0x16041cb45d1967a 0x19bc1ef84170bfa) (w 0x13dc2728b0110da 0x20544de87fa8e7f 0xcac59e873f0ba2 0xcc22e8c4f71652)))) (q (q (q (w 0x2d061e48b3f81f2 0x245449d89bd10ea 0x2ca459683050ba2 0x6742e745d189ee) (w 0x1284254873f1687 0x2c16582896e8e7f 0x2c1443c83c9065d 0x199444b8961043a)) (q (w 0x13dc1828a5d0cde 0x2cf443c4b05923a 0x257c58285bd167b 0x147c195873f0ba2) (w 0x1ac59945d1965a 0x115c21588910912 0x28f43238625043a 0x1adc36089590c06))) (q (q (w 0x20ac37086df0d2a 0x256239fc3df126e 0x19bc3328891166e 0x2cb44ab895b0e7e) (w 0x2cca39fc51f0b96 0x256c1ef873f09f6 0x17442e5882b126e 0x87451e45d18a3e)) (q (w 0x1a5443d88af0e7f 0x297436e866f0cd2 0x26f435e88a71142 0x13dc45388a10b7a) (w 0x2cb65a0885c960b 0x22b457488b1160a 0x54c18285d11166 0x2ba63328a4c8ba3))))) (q (q (q (q (w 0x26f446e8b0310c1 0x237c27b8b29120a 0x2394469880b11b2 0x54c2d485d11136) (w 0x23a44de88628ba3 0x2cde1fa8412960b 0xf942094b4587a2 0x11562118454968f)) (q (w 0x1b7252ecb0714b9 0x12a42e44b078d62 0x167c1d745c98942 0x2145084b498b3a) (w 0x28462cf8b49037a 0x22ba5a4c30506b5 0x1c1c1d54b4b843a 0x290c56643ab8762))) (q (q (w 0x1fa43c043b18d82 0xfac3c380948f03 0x128425485ce8f0f 0x159c37f856c969b) (w 0x23a448288f28acf 0x1b1c3ad456d901e 0x26c04c840891d3 0x241635b86d88813)) (q (w 0x2d3e357823b0c79 0x2543bd87f10f29 0x2d4e36086d896a3 0x264c1038add12ad) (w 0x23d403f83bd065e 0xe541fa89731122 0xf7c2e484170826 0x1726182882b0b96)))) (q (q (q (w 0x172e2e583df166d 0x3cc2e58aa911e9 0x237c4ad85c910a6 0x17260a988ad0a3e) (w 0x1ce416d83d90365 0x105a0d9c9bd055e 0xa741ce45cb872e 0xf9437e869315bb)) (q (w 0x2ca42f8875f0eb2 0x6ca5aac6bd0d52 0x20dc48e89bd0d52 0x6ce1ef896f07ea) (w 0x250c5abc3f50ebd 0x6cc5acc4e709ca 0x24541de89928367 0x1abc4de8b051616))) (q (q (w 0xb5a5adc19d0d52 0xef4197820715ba 0x2d7618288fb0e5a 0x13f403f8b29131d) (w 0x2d6c5ae897307fa 0x6cc4b783e507be 0x2d76079897e96b7 0x26f45828847077a)) (q (w 0x263a5afc19d0d52 0x24744b983fd00fe 0xcc25b0c3df137a 0x216447d80f3077a) (w 0x13f45944b63860a 0x2d7c5b08b6312e6 0x6cc5ad839512de 0x2d525adc3df082e)))))))) (q (q (q (q (q (q (q (w 0x26f439683bd0e66 0x2d6c40a880f106e 0x25ca5aac3050366 0x26f4594896f09fa) (w 0x2d54469880b11ca 0x2d6e4cc86dc96ab 0x1384477872d077a 0x16a40d98b5509ce)) (q (w 0xf4459b8b3c8367 0xf241de886296ab 0x1b94396896a96bf 0x1a543578b638e96) (w 0x218a5b2c5a90a3e 0xa7419880f91632 0xf94197820705ae 0x2c2a58ccb5f0826))) (q (q (w 0x20e41ad816d00ce 0x36c07c80f310ee 0x1b041b483310256 0x25cc20584fd0dba) (w 0x2c12585c30507ca 0x11ca5b3c305167e 0x16c22c8285016a 0xfa41b58095027a)) (q (w 0x9643be878b07ce 0x1d9c43b87f306b6 0x82c43a800314a2 0x20e41ca885b1326) (w 0x39c079886510d6 0xcbc19880fb01f2 0x2c2c20a830514da 0x2d9c1828b651632)))) (q (q (q (w 0x147c4bd8b4d16be 0x1df459f87fa8efb 0x1df65af8305167a 0xc143be8b3f10d1) (w 0x1c3a3becb5516be 0x2c2e10081ff83fe 0x3e45a28991119d 0x1df447288610792)) (q (w 0x6ce2e485d10366 0x6cc3becb131165 0x1a9c5b1499182a6 0x13f436e4b198d2a) (w 0x2c5c3af8973167b 0xef445986bd1632 0x16a428f8991113a 0x22844de85d11006))) (q (q (w 0x17240a981b3114e 0x6cc44d8305165a 0x1abc31e41b382a6 0x131426886dc8b93) (w 0x18f61fd895a8ba3 0x26460d983df0826 0xeb258cc6bd0eb5 0x5da596c739055e)) (q (w 0xe2420b4b3f80da 0x1b7434782da969b 0x1aa45aac07f09fa 0x23bc4078b0512e2) (w 0x2d8e1f783df033a 0xf7c5b08b5512e1 0x250c1fd883707de 0xfec2d4874b0d2a))))) (q (q (q (q (w 0x25bc5b183bd0e5a 0x2b864778ae096ab 0x26425b0c1490acd 0x2aa24c8c1b316aa) (w 0x23ec43c8b5581f2 0xe2c20a83fb07de 0x23ec0798aa896c7 0x2d961f783fb10b2)) (q (w 0x12c41b871d0701 0x134c16d4b678092 0x2d544214b6989a2 0x16643ae4b559072) (w 0x3cc5724b6b8b3a 0x26842d48b5f16aa 0x1d725aacb6316ca 0x5341bd4b638e0e))) (q (q (w 0x26445aa4b658e46 0xfec45949918366 0x2c2458c89bc96ab 0xcac45988ad0e3a) (w 0x19024dec8a71142 0x26f42094b098996 0xf2457349bd96aa 0x26f64de885d01f2)) (q (w 0x134c573c0310119 0x2c66033876102ee 0x54c0d989911379 0x6ce1d482d482a7) (w 0x61400187690f21 0x1e4615682048ed3 0x1f7a4c8c7390759 0xc30687730f56)))) (q (q (q (w 0x1fc43f086a48ee7 0xdea3d5c49f0f7a 0x1bac31347bd8296 0x26f630982048fc3) (w 0xb5a5b6c6b70c91 0x10c42384b6f855a 0x2dce06d81c096e3 0xa5bac0610525)) (q (w 0x1bc432047678ece 0x4d41b54b778dfa 0xc51c878a96f3 0x1e063c080949473) (w 0x2dee28181350aad 0x2df638f84610ca5 0x19225bfc5dd0bf1 0x139451a4b818c06))) (q (q (w 0x2b661798ad8946b 0x119203ac04700e9 0x12c13b4465884a 0x1b3627386cc84ef) (w 0x119a231c42508c5 0x13942f44467884a 0x17b627285ec8bd3 0x114a30dc4290c35)) (q (w 0x109c28e44538846 0x17ae27285ea8a3b 0x9ca13cc04b04f1 0x12c13a42738096) (w 0x266e177899a84eb 0x53a0aac04902a9 0x1240ab414f8092 0x546024815082af)))))) (q (q (q (q (q (w 0x1c227fc4e109fd 0x11c0374071808e 0x1ce023807280df 0x270a228c42308a1) (w 0x1c4452a49c38e2a 0x2b6e2738ada94ab 0x4f24cbc713132d 0x10409f413d8082)) (q (w 0x13b626c84ec827f 0x117222dc04508b5 0x11422f445d808a 0xfe01f805e88bf) (w 0x10fa02fc41b0875 0x13742ea443b8836 0x10f620d843c887f 0x18322eac4df0d71))) (q (q (w 0x107c287460d8842 0x98602182608a1f 0x97a09dc0410275 0x19a44f5425f8086) (w 0x27ae1c489f48d73 0xdba4fac66b1425 0x23bc582436f8e02 0x9ae38c826a9427)) (q (w 0x2a4256ac66f15a9 0x17045494a918b82 0x274e21489d29527 0x2aaa558c4211561) (w 0x2c0452e4aab8082 0x28462568a1094bb 0xa3b6c76d0005 0x1dfc04a40038ee2)))) (q (q (q (w 0x1dee3bd80948ee3 0x127a04ac7830129 0x1f3c287449f8f8a 0x143e3e6850e8eff) (w 0x18323c1c7df0c19 0x1fc43c7460d8fba 0x1dee3f8877a8f1f 0x1d9a3d7c7f30f5d)) (q (w 0x1fcc3df47678fe6 0x1ede3f787b68f7f 0x1db2287c7ef0a1d 0x1f64001476d8fd2) (w 0x2563ec80948007 0x5a24fc7d9093d 0x108c00b44298852 0x128e25180168847))) (q (q (w 0x5a213c427002d 0x109400b44198832 0x12b62568016884b 0x5a3e2c811002d) (w 0x23fc00b47cd9206 0x1f6645080168f9f 0x5a3eec885002d 0x245400b47df923a)) (q (w 0x1fbe43380168fd3 0x5a3f8c919002d 0x22ec00b47f3921a 0x219e46980169023) (w 0x5a423c847002d 0x4c25940179222 0x2e00584b28027 0x12ca00ac0150965))))) (q (q (q (q (w 0x107422d44b3902a 0x117620e845c88b7 0x116a22fc41d08bd 0x136c22e445b89b6) (w 0x117e26d845e88bb 0x118a232c4e308c9 0x138c233446389c6 0x2056025899a88cf)) (q (w 0x109220cc8130831 0xf43e24425809a 0x1f1640e87cc807b 0x1f3a259c81f0965) (w 0x200c3ec47cd9032 0x1f663ff87dc8f9f 0x1fa23eec8370fbd 0x1fec3f747df905e))) (q (q (w 0x1fbe41987f08fd3 0x24223f8c8270fe5 0x201c40847f39046 0x204640588668ff7) (w 0x5a409c7f7108d 0x23bc2b640179056 0x20761ec8a108adb 0x93240fc3fd1369)) (q (w 0x1aa435780150016 0x222411c2db05aa 0x108c2a74847806a 0x1be4386832510cf) (w 0x228600987f2910b 0x196a0c9c1930959 0xda232bc6570dfa 0x87443a48bb860a)))) (q (q (q (w 0x1c342a748d390b6 0x1c142a648ff8df2 0x1c4432049038de6 0x243603080bc9213) (w 0x153a488c7370759 0x1daa48ac4d1099a 0x135a48cc3090616 0x247622084ef0b82)) (q (w 0x2f24b1c71112c5 0x12b24cdc06909f6 0x1c3a4dac327064a 0x1192508c7110c22) (w 0x2c162b385690e3e 0x4a5c1c73b0b4d 0x52596c327165a 0x10325c2c2ab1322))) (q (q (w 0x2e1e1f783d10716 0x1b8250ec6f51439 0x13f42ff4b8989fa 0x1bcc382854a9717) (w 0xf6403f82d4971b 0x75c0688156971f 0x1c6436386529723 0xc3412a83669727)) (q (w 0x2e5e10c8286972b 0x18fc31d84cd08a1 0x136c3c2845e9733 0x94410482828f0b) (w 0x95417e82849737 0x10cc2974b9d9556 0x2e861288aaa973f 0x2e825cac3e71729))))))) (q (q (q (q (q (q (w 0x85c0134ba184aa 0x3dc03c843300aa 0x228600a88a08867 0x2e8e00a80130fd1) (w 0x2e9600a801313a1 0x2e9e00980150f9d 0x7140e181070335 0xc3cd82a49753)) (q (w 0xd5233ec67d0007 0xd4a5d5c31d020e 0x2dca5d6c31b0466 0x3cc1984b7382f2) (w 0x2ec65bd88f2975f 0x54009800b0ff5 0x2ed6283852a9767 0xb225d3c00b174d))) (q (q (w 0x32a03bc2ff00ee 0x7ca164c507025a 0x2aaa5dbc2a10c16 0x2ee60b3816100ae) (w 0x1c3a5d2c00b1749 0x10c453f4bbb83f6 0x964301864a977b 0x2f0605c82d8977f)) (q (w 0x2f0e3b887b708b9 0x15925e2c0d50e1d 0x20420a6c14d0bd6 0x236400a800b0026) (w 0x2f1e09581628bd7 0xd5c1be8bc981b6 0xa1c1428207049e 0x8643134bcb862e)))) (q (q (q (w 0x2ece4608bb2979b 0x2d2a0a6c14d0ad5 0x2c5d14b4b842a 0x228600588a09747) (w 0x2f3e22186610c71 0x1f62221c44315f5 0x2f4600580150026 0x2f425e9c24306a1)) (q (w 0x10843774bd19116 0x2d440f44bd5883e 0x141c51c813e96a3 0x162c2954a398a06) (w 0x5fc2d685970a0a 0x12fc2974bd78a0a 0x109c214870e97b3 0xc5c1c1835497b7))) (q (q (w 0x2f7e305864a97bb 0x2f865ea830d11a1 0x255a5f1c05d0505 0xa125f2c8ad048a) (w 0xd4a00ec281003a 0x189a5f3c3170706 0xf943ad4be9841a 0x2fb61838bae97d7)) (q (w 0x59a5f7c4f70bf5 0xa1a5f8c05703ce 0x10ac3204bf385fe 0x228649788a097eb) (w 0xc5c1c183fb06f1 0x2fe61f4836897ef 0x2fee14381ed0509 0x2ff6028821f050d))))) (q (q (q (q (w 0x1764054807f1751 0x184c3204bff8bc2 0x300e2ee85fa9803 0x30161fd83830821) (w 0x301e1b38ba106d1 0x302610482510501 0x1dac3e1c0510f85 0xe0c20b4c0b9812)) (q (w 0x303e02c8166981b 0x2722608c5170e1d 0x304e49c8913105a 0x20225f4c60717d1) (w 0x7341d24a6d94da 0x106c29443a583a2 0xc744084c15883e 0x41c08c8016982f))) (q (q (w 0xf6c42e4c1990e6 0xfec5124c1b87ba 0x16e63b785b8944b 0x1dbe414890f1391) (w 0x307641a891b1391 0x59a60fc5050a51 0x1e7c1804c218162 0x308e186835a8f3f)) (q (w 0x309621c821f14fd 0x1c8430b826f0ca9 0x181c3b54c278cca 0x1ccc3ac4c298f82) (w 0x1ba43254c2b8d7a 0xc340988bf8985b 0x30be4c5897297f3 0x262a618c6050c49)))) (q (q (q (w 0x104c1fe897317fe 0x30ce0e3816297ff 0x30d617582e30501 0x30de18986070ddd) (w 0x30e608c81070fe5 0x30142ee8bb1119d 0x18145e64bb18ba6 0x2ec46178412980b)) (q (w 0x265a5d8c8ef101e 0x11844a749978c1e 0x15dc2ff4c2f924a 0x256c495895509ee) (w 0x1dbe49a876e9877 0x71261ec4770dad 0x1bdc31c4c3f899e 0x146c18e870e8def))) (q (q (w 0x1ab43538ba48a37 0xfa41f387709883 0x5ec0f281aa9887 0x311e12487ce988b) (w 0xd4418e831b048a 0xf7c44c4c4986aa 0xf7c4394c4b90be 0xf6c20b4c4d915a)) (q (w 0x18943748528989f 0x1d7a629c43118a3 0x9142e44c558abe 0x316617b827298af) (w 0x2aaa62dc69f1799 0xdac142821705fe 0x17412c8a691736 0x2bac3608c5498bb)))))) (q (q (q (q (q (w 0x1adc5f5836698ab 0x1d6a5f5c2590c92 0x1c242a646c98d92 0x17744dd4c5f8dea) (w 0x111462f863e98c3 0x13d45834c638e22 0x319609a836c960f 0x319e18783110ecd)) (q (w 0x31a6099812f1305 0x31ae19083230845 0x25f21d2c2a10749 0x3012636c5090a16) (w 0xeec1984c058d32 0x3a40b34c6f81d6 0x132c5c64c7180a2 0x17642fc49039206))) (q (q (w 0x34c0ab4c738b76 0x170427985fe81a7 0x152c01c845298eb 0x285a63cc54718ef) (w 0x6341d74a17863e 0x1ed422d4c7b864e 0xbdc3ad4c7d8ece 0x1e3409e4c7f85ea)) (q (w 0xdac1b3876d03a2 0xeb41e981969903 0x1cb446743b5876a 0x321622784229907) (w 0x152a643c23f1585 0x183c32c4c898e1a 0xc7418d8c849917 0x12ba642c357156a)))) (q (q (q (w 0x1c3a646c235048e 0x147c4b54c8f8a22 0x9645bc496b8a06 0x49400381289923) (w 0x4a64ba87b2824b 0x1142649c4590c8d 0x111c5224c958076 0x326630a870e992f)) (q (w 0x155464dc6e90c8d 0x327e0278472993b 0x16a4650c5110a8d 0x329628185549947) (w 0x18e2653c42b0c71 0x290c32e4c95992a 0xe02521c7190d82 0x32a6190872104de))) (q (q (w 0x1892655c3db17cd 0x36c2a54cad8856 0x32c6215854e995f 0x2b7a659c7e1065d) (w 0x30d42ea4cb58b82 0x32e637f854c996f 0x1d9a65dc6b11749 0x58c65ec0e101e2)) (q (w 0x4d422c8afe997f 0x1a5c106897c9983 0x331637685589987 0x196c30b82f504e5) (w 0xbd636083b1159a 0x4d455186ed0ab9 0x53c0ee875c8abb 0x15942b387050a32))))) (q (q (q (q (w 0x1bb41b5465b8bba 0x331e09a84590ab2 0x260a664c27d02c5 0x2a8a4c1c25504a2) (w 0x332e09a81650392 0x18923e9c7d3087d 0x1a7c44e446d88da 0x23dc54188f8999b)) (q (w 0x333e33586671507 0x262c668c5a90e95 0xf944b9835b0dce 0x330447985dd082a) (w 0x203c47c8af3119e 0x23ec667888111de 0x3b45de4cd391ea 0xf7444e88630432))) (q (q (w 0x294447b8417189e 0x333c440846919a6 0x233a528c8f511f6 0x22dc5d7830515e6) (w 0x2272528c8fb14a2 0x298c431821512de 0xe5c1fd8ae50b6a 0x56447d866b1102)) (q (w 0x28c25dec8b701e6 0x2ef447b8a318862 0x306c5ff4bbd916e 0x16d410c8863113a) (w 0x10c4629862d0b52 0x23ec47a88ef101e 0x14a4372874a97ff 0x218c1ee8bb0999f)))) (q (q (q (w 0x23ec47a85a90b6a 0x1c9c3718bea9763 0x1c6c5d8874b0dce 0x197c47c8cc111e6) (w 0x233c4408bff11ee 0x294447d8383071e 0x218a528ca51177a 0xd6c07c83e512de)) (q (w 0x85447c889d0662 0xc1447b832f0cbe 0x233c45b88811326 0x2ec61c58391072a) (w 0x5b44c180671101 0x4e406080db01f6 0x28cc4fd83310256 0x262c60185d311e6))) (q (q (w 0x239c4768153060a 0x13f405583e5101a 0x203c477841512e6 0x23d447d8af3119e) (w 0x23e41ad8880977b 0x1b9c47b865f0cd6 0x16d4667874b0862 0x2ef445b83dd10c6)) (q (w 0x105457983e5119e 0x210c5d888fb082e 0x3b44214a5194a2 0x15b45098581151a) (w 0x1af45f785fd0b52 0x2fae27b875f177b 0x28f412b821f18d1 0x210c519864917d2))))))))) (q (q (q (q (q (q (q (q (w 0x2a420a80ab1762 0x239c47686b70d8a 0x180c40788ef101a 0x23bc5948cba9763) (w 0x2ffc62d889c97ff 0x23cc5d88c038dba 0x174c2f085d90bba 0x180c337888117d6)) (q (w 0x23dc27b8ae911f2 0x23ec52888eb0cd2 0x1d5c6014bb191ea 0x300e47d88f50bb2) (w 0x15b42c08c651085 0x964601898b0bfa 0xf941fd8973119e 0x23e447b86031762))) (q (q (w 0x13dc57486691102 0x203c52888eb0cde 0x15b647d88f511de 0x1b7a528c0ed1519) (w 0x23ec47a84f7177a 0x288c2c14bb18ada 0x2a941b44bbd9366 0x160c076856f0256)) (q (w 0x1932601c51f1086 0x23cc12c8c6988b2 0x300c40f85791102 0xf941fd8753119e) (w 0x2b7c5d2859b177a 0x54c2688a13116e 0x1af42fd85fd0b52 0x1b8447c84650d6e)))) (q (q (q (w 0x23bc4078a4d0dbe 0x23ac28f88fb11ea 0x9641ca88809807 0x1164660864d1086) (w 0x1c7447988f9119e 0x1d7451186b70d82 0x25cc56f84150ebe 0x23ac60184fd09e6)) (q (w 0x23d4477880f1762 0x2a0a5d8c56d11f6 0x1b643ad86a70e32 0x2a456f8ba50d8a) (w 0x203c27e84f312e6 0x1552541c8eb11de 0x293447c8c0388b2 0x17842e988eb1506))) (q (q (w 0x177447985030bb2 0x180c62d88809507 0x122447b806b1977 0x2a444e84cd0d5a) (w 0x1af43628bff174a 0x1b7c37088f908ce 0x177454184f715d2 0x203c5d885e10bb2)) (q (w 0x15b447d88f511de 0x191c371874a8adb 0x26ec52084649507 0x290638d85dd0ae2) (w 0x23dc44e866f1975 0x2c5c3538bff14ba 0x16ec5d285fd0d7a 0x15ec47788fb0b82))))) (q (q (q (q (w 0x23d427b856d11e2 0x32ee10c8a3c9763 0x15ec27b8bb10bfd 0x2ec647a856d11e2) (w 0x9f423984e90dbd 0x180c51e86710c96 0x9ec32288eb0c3a 0x17642dd85fa99a7)) (q (w 0x31064778c4099ab 0x2af266bccd50dba 0x1d7c3ad85f10be6 0x11bc4b98adf0856) (w 0x335c27484fd09e6 0x116466988f70e22 0x191452088f311d6 0x203c47788f511f6))) (q (q (w 0xfec5b1838099a7 0x233c2e9812b0e3a 0x93c12c85550ab2 0x1adc323864d0dd2) (w 0x23cc475845919a6 0x23d447d86451482 0x329c2374b63901e 0x19ac2fd84e90da2)) (q (w 0x155447b85d30e22 0x180437486030b52 0x116435b86471506 0x191452088f311d6) (w 0x220440788f511f6 0x15b44788bb116c6 0x210c3738aa29507 0x17f42d4857d0e96)))) (q (q (q (w 0x25cc46784fd1316 0x203c3af83e507f6 0x23c447d88f511de 0x45c4214ca78ada) (w 0x97c2a783650aba 0x1d9c45b87990e2a 0x10ac21a81ed0446 0x2ffc3128a3d113a)) (q (w 0x239c66b86dd11ee 0x142c280855b101a 0x1ba4323864b05d6 0x290447984590aaa) (w 0x151a2aec80f0c8a 0x2b7c215875b0de2 0x13cc2f9846f12e6 0x16a42ae84e909fa))) (q (q (w 0x155428086e50e96 0x2a0c65385d30bb2 0x2ec4475845916c6 0x23c43228a4111e6) (w 0x23bc47a88fb0ada 0x93c141455d901e 0x2274521805d0432 0x2ffc47584631102)) (q (w 0x1b74574866711ee 0x13cc4218a4d19ae 0x17642ee8adf1526 0x23bc407875f0eb6) (w 0xd9a520c7190d82 0x4e437584351306 0x2594313862d026e 0x23b42e985dd11e6)))))) (q (q (q (q (q (w 0x1d62521c80d11ce 0x864521898b196a 0x2ffc4758881113a 0x1b74574866711ee) (w 0x13f45268cd519ae 0xfec4b988cf0156 0x1b0438c8a4107ca 0x15b4478855d11f2)) (q (w 0x23ec47a88ef101e 0x17042dd8ba48abb 0x313c666456d91de 0x2204335838f11ee) (w 0x23c40a988b712d2 0x1d5c47c898b0ada 0x1b7435b86bd0d82 0x25cc46784fd1712))) (q (q (w 0x23bc40783e507f6 0x3ac1984a418d2a 0x22dc541c3051487 0x296c20a8843071e) (w 0x22dc54188429527 0x22725b1c38f072a 0xbec5d2869f0552 0x19ac14585d911ee)) (q (w 0x1b7436c875f09e6 0x2ec634a88ef0d8a 0x1d7c27e85e10151 0x31b43774bff8dba) (w 0x187c11382130d2e 0x12d4335832f11ee 0x2a45d288f31712 0x23b42f085d90bba)))) (q (q (q (w 0xc1439e880d11ce 0xe24467838f116e 0x10545d88bff0d7a 0x23d42ae86951482) (w 0x187e47d880f11de 0x233c4c58a931425 0x284a39ec4150712 0x233c36985fb16c6)) (q (w 0x62c2d346d38712 0x218c50986ff1527 0x2b7c5d28b630eba 0x2a436986e109e6) (w 0x2ffc35e861f0e7a 0x10541c488cf1762 0x290434a88ef101e 0x187e47a88fb0aba))) (q (q (w 0x233c369c2590c99 0x1d74479871d08b2 0x13cc4758adf1446 0x23e435b88ef09ee) (w 0x2b7a39ec75f0d82 0xd141a087031612 0x2fac45b8671177a 0x17f42b688f102a6)) (q (w 0x1b0439e86e10bf6 0x1054440875f0d7a 0x32721a2c8ef0826 0x1b0447c856d88b2) (w 0x30b42aa473d8d6e 0x23e4467845904b2 0x2b7c3ad87190e3a 0x23bc39e86dd09e6))))) (q (q (q (q (w 0x210c0758a8c8e7b 0x24744cd88b711e2 0x25bc04183db10c6 0x1a7c5d280a9113a) (w 0x1b7447b86bd0d8a 0x1cf447584f70cd2 0x203c47786950826 0x2e2450486d88e7b)) (q (w 0x17642ee88f30e7a 0x203c1a285d30bc2 0x2204520869511de 0x23ec2ae87430c3e) (w 0x7843ad434591ea 0x157636087190eb2 0x2baa30fc7111451 0x1bc43ad473d8cbe))) (q (q (w 0x2ba42ae8a3e901f 0x29bc62c8b7c923b 0x25cc3ad4a098c1e 0x1952509c71915be) (w 0xa52514c6bb0c2a 0x18545be4a3f871e 0x1aa415b4a418d76 0x265a537c2dd05aa)) (q (w 0x87431649978cbe 0xcbc375862895bf 0x2c26071833095d7 0xb8e17182df0c91) (w 0x1b2e36583fd0eb5 0x17a5b1c3c90689 0x27fa5d8c7630f5a 0x1c643654bbd8d7a)))) (q (q (q (w 0x131c27d8a128d97 0x284e5a98ae90d82 0x52439185751389 0x18163028c2897d7) (w 0x267618283c51339 0x2ffe29686e90c49 0x87418580df0665 0x1c541f089ae9853)) (q (w 0x329e664836a993b 0x2ae265ac3db06b1 0x1aa45b74cc9888e 0x27562bd89d496df) (w 0x2c259832917b5 0xc1419743298026 0x334e10a887e999b 0x53a194c0150651))) (q (q (w 0x1c6c2b785650af2 0x109c21287f10bba 0x33562598013002a 0x1094024871b1301) (w 0xe7a4c0c4ad0fe2 0xe444f24cd7877e 0x8dc4f849e5863a 0x2c342b749f18e26)) (q (w 0x138c27284e70e36 0x1cd438d8c10961b 0x23ec1e188789823 0x336e1838a5e99b3) (w 0x2e8a1bbc37f06ed 0x11fc231437f90da 0x8c4212865888ff 0x2a12436c60f0482))))))) (q (q (q (q (q (q (w 0x3ac4274a858646 0xc842124ba381f2 0x337e017845499bb 0x33860b8802b02e9) (w 0x1972671c07302e9 0x1d72672c6150d76 0x542673c5d90e6a 0x1cbc1cf41d783ae)) (q (w 0x1e043c989c9030a 0x33ae035829a99d3 0x1052676c06d0535 0x13943ac4cef92e6) (w 0xf841a84cf189ce 0xff4362875a87c3 0x33d61f7840e99e7 0x152c2a3810b0845))) (q (q (w 0x33e61e9840c99ef 0x27ca67dc3dd17b9 0x8f43ee49f38636 0x13343704cfd845e) (w 0x3406120829a99ff 0x75a67cc3ef19f1 0xf0444c40d181a2 0x112424441d7877a)) (q (w 0x30b42ac406580ca 0x46c384854e985b 0xc844e34d0394a6 0xa5401682988643) (w 0x124025837c938f 0x152c265845286fb 0x16fc0054d058a9a 0x113c68186110b8e)))) (q (q (q (w 0x8f42134d0394a6 0x1c341ab4d07845e 0x17a2684c5151a0e 0x342e3ad875903c2) (w 0x1d62686c45910a1 0x2b3436084630abe 0x34462da874a9a1f 0x344e301825b0c95)) (q (w 0x345639b84010eb5 0x345e217843512f9 0x1a0268cc6031541 0x4419046818546) (w 0x185c13386548643 0x186030829a9a37 0x2d964b88b650151 0x347604d807113d5))) (q (q (w 0xa52231c04d08c5 0x27ac1348d1d005a 0x322e3318c8a93d7 0x11f62b7847d0ad1) (w 0x34761f7831f06f1 0x347e13687211915 0x348637e86f10c75 0xaca64dcc9b0ab1)) (q (w 0x348e1f883b303ee 0x1f603e802d0179 0x250c00a80130fb9 0x10d411386289a4b) (w 0x16ec2e080149a4f 0x19c0ab81749a53 0x9646634d2b8132 0x34be05d806e9a5b))))) (q (q (q (q (w 0xd5a698c2af0765 0x3492699c113047a 0x1f72692c9430016 0x7140e08085031a) (w 0x1342324d3587b2 0x119e026846688cb 0x11fa423c4cf108d 0x23bc5d2447f809a)) (q (w 0x229e4538ba6974b 0x30e25c9c6151725 0x306c6254ba7823a 0x29063328a409873) (w 0x1e12542c7231509 0xf7c4d34785808a 0x110e3568442934f 0x31225e7c60f179d))) (q (q (w 0x183c5434c498e26 0x293e38d8a4e950f 0x2212032c66d00c9 0xc441644885864e) (w 0x2ede1898bb68593 0xe92625c30718dd 0x198450443a58626 0xec638c83b09413)) (q (w 0x340a4f5c38913d5 0x3c1904c6f8e22 0x21b6331886c8643 0x5325c2c3251709) (w 0x250460e414d8e46 0x28e60208a38983b 0x31b2642c7111909 0x197c62a4c6d883e)))) (q (q (q (w 0xbd638c82f498ab 0x33e25d8c41b1761 0x1c5467b4cf98712 0x1cc63988bd699ef) (w 0x284a4c1c0431305 0x106c68b4a138cca 0x33be6788cee97af 0x195a681c7191a1d)) (q (w 0xb22687c4e309ce 0x107c51c42c981c2 0xe54033816c883f 0x1c4462f86389473) (w 0x1bde38486f69a2f 0x1a4a5c1c1911705 0x34de15786a90d76 0x17e269cc6c50db1))) (q (q (w 0x9ca69dc5dd0af2 0x1c0c30b89ff0d96 0x34f638c86570ca6 0x34fe10d820b0ed5) (w 0x4fe3c0878d027d 0x2642577c51915dd 0x6441d749918d12 0x1a9c31d4d418e76)) (q (w 0x16f42e285ea9a87 0x351e34f874a9a8b 0x5923f5c0950fd5 0xc6c60b4d4980ae) (w 0x226c1e0874a982f 0x320c59e86950d52 0x2c4c35e8973119e 0x35142d4880b11b2)))))) (q (q (q (q (q (w 0x351647288df0826 0x237a6a5c6bd0ebd 0x25cc4724d4d8bf6 0x202c6a8c4131a9f) (w 0x10c45ff4d5391b2 0x293632f8a4c9aab 0x233a593c6a7164d 0x239406d8b131552)) (q (w 0x1a142f54d57916a 0x2ea436e870f0102 0x1d442ec87570a3a 0x262c27e85dd0eaa) (w 0x2394589841311be 0x4740838c170692 0x2646a28d570232 0x35326abc4171aa6))) (q (q (w 0x71405c81c10b4a 0x35366a98d451aae 0xe7a66dc22319b5 0xe3c43f82190fc2) (w 0x238434a8cdb116a 0x17ac35e8b270dba 0xf9464183c11a9a 0x105c5898413119e)) (q (w 0x20405c817911ca 0x354c6ab81c50382 0x237a66dcd451136 0x1fc5d485a51316) (w 0x202c46c81d91aa2 0x353a5d4ccdb1a8a 0x104c5d481c300fe 0x336c6a2880b11b2)))) (q (q (q (w 0x71403f8d509753 0x353e06d8aa89a9b 0x35344678ba9116a 0x351466d880b11b2) (w 0x2ea458988e49753 0x2b1433486f69753 0x15ba66dc7110a9e 0x131c36c4d4588ca)) (q (w 0xfd44884d4d8dbe 0x2ed60708bb49223 0x14aa612c0f11849 0x1f841994d5181e6) (w 0x70c03f8b329aa7 0x26d450f4b3387be 0x287e1ec81910e76 0x24626abc07302dd))) (q (q (w 0x8cc64e4d5981ea 0xb6c3588822993b 0x3c03f89f69047 0x35761828aa29ab7) (w 0x8d4359c6b30fa1 0x21c6ad8b848fa3 0x3c0048a1f07b2 0x1dde3b18776970b)) (q (w 0x305660a80e70ecd 0x23526adc5dd08c5 0x1aa400a4d5f8862 0xb6c0078009143e) (w 0x287e1ec82ab170a 0xaac5c286b105b5 0x105a50fca1f07b2 0x1d7c4a14b8587a6))))) (q (q (q (q (w 0x139c1ce8d6187ca 0xef4183872d09ca 0x35961c78c4e9ac7 0x2c341f28c651265) (w 0x96427284e70ebe 0x53c4a1888b11b2 0x105c1c88383109a 0x358c4608d65014a)) (q (w 0x197438c8942814b 0x80c16680a5127e 0xadc15a801103fa 0x29c25584e711de) (w 0xdaa052c29d09c6 0x2d5a053c311025a 0x292166c4e509ce 0x19ac58040a596b2))) (q (q (w 0x2c363338d0e9267 0x2d5e335823f147d 0x12ac25089330d69 0x2c061458b009267) (w 0xdaa499c9331115 0x2c046274b598182 0x23646b089fa9603 0x343e273824f09ca)) (q (w 0x139c4a183fb0ebd 0x23046878d6189ca 0x2c06499888b1602 0x23bc1de8d651181) (w 0x222c4998943059a 0x54c2e1892e9a1f 0x24dc27084e50bf6 0xe54625884c925f)))) (q (q (q (w 0xdfc4fc80290526 0x250c16688ef125e 0x12a404e84ab0942 0x222c6b288c105aa) (w 0x1cb466885fa8053 0x139449b83d111de 0x81c51e409d89c2 0x343c04e80290943)) (q (w 0x1a545808b0d127e 0x1abc49d888b014a 0xc3447740299266 0x250c46c82cd1622) (w 0x93c32e409d84f6 0x33c418683670e06 0x1d7c38c88ef07ca 0x139c04e8943059a))) (q (q (w 0x358446c84e309ca 0x1c6c32d40298052 0x296218862c813b 0x2f72166c2b90d69) (w 0x1c5467d44a98e2a 0x139c36e44ab823a 0x2b0a014c02909c2 0x81c56144e18472)) (q (w 0x9641b644e381b6 0x139e10a833689cb 0x196e18b838706ad 0x2a5a426c7050add) (w 0x7f4139488b8e2a 0x236608785509183 0x924477c515084d 0xc341b3492f846e)))))))) (q (q (q (q (q (q (q (w 0x24de6ac83369267 0x2a6a49dc21d1aa5 0x348c1d7493f8722 0x26be38a89ae9287) (w 0x2a2254bc98306d5 0x211c16e4a898e26 0x37c0778974908f 0x2c064ba87ba9537)) (q (w 0x258a586c3c512fd 0x1ce469b4b118ae6 0x168c3874cd18c2a 0x21b6436829499e3) (w 0x343e2a380390a95 0x2cca436c66310d9 0xdc0e24b338052 0x348e04382d516d2))) (q (q (w 0x6f40e2859f0335 0x34de1e388b28b3f 0x354e39b83251595 0x207a054c0290151) (w 0xa44fb481f8052 0x25ce014897293ef 0x25c2202c0290809 0xa400a49718052)) (q (w 0x2cb60148b2c802b 0x2a009c0290025 0xa448e400b8052 0x31be0148c6e923b) (w 0x284a5b2c02916c9 0xa41944a138052 0x33560148cd48653 0x208a694c0291a51)))) (q (q (q (w 0xa450f48238052 0x287e2888b108053 0x21ea588c327002d 0x195a6accb151696) (w 0x35861d886c106e2 0x19526b1c73517a1 0x13a43704d678d82 0x35ae0fa82729ad3)) (q (w 0xdda6b6c1d102c9 0x15926b7c0490096 0x1b140544d7188ca 0x10143ae875b0bce) (w 0x35ce0758876880b 0x1f326bac31f0e1d 0x1cdc6ba47cd802a 0x1b0433286d69aeb))) (q (q (w 0x35e63608a4e9aef 0x118436086651a79 0x27145e4854c9af7 0x35fe075885c9afb) (w 0x4c00a800b0fdd 0x360e36089fe9b03 0x361600980150845 0x113c2258d878966)) (q (w 0x362e27486dc9b13 0x36364ac8d7b129d 0x4c0058015002d 0x4c00a87f09b1f) (w 0xf4c0cd4d918016 0x15ba6c9c1c5037e 0x15c45bf4bc7978e 0x4c21289ba9b2b))))) (q (q (q (q (w 0x17042b88d290016 0x33761918cdc9b2f 0x1cd46cccd890c7d 0x9b466e8c8a9b37) (w 0x100418f83809b3b 0x368625e846e9b3f 0x183c5298d9d0e1d 0x1ccc5084d9d8cc6)) (q (w 0x345635b8d149b47 0x9b432c89c719b9 0xef447849c78e16 0x1b1c30a865c99bb) (w 0x199c36086568d8f 0x365e2dd8d969b4b 0x2dfe2b885c316fd 0x2a26d3c9730ebd))) (q (q (w 0x1a40bb4da980d2 0x36b62e9875e9b57 0x36226d7c3e50d6e 0x1cd46c44db19422) (w 0x36d63998d889b67 0x362266ac00b19a9 0x20745c14db78b7e 0x4c00a87de903b)) (q (w 0x19c0544b838016 0x36e60b88177028e 0x1d626ddc0131025 0x285a6dec7350bc6) (w 0xbc6824a178292 0x11d26e0c54d1b7f 0x91c4844dc389d2 0x132c0e24dc5889e)))) (q (q (q (w 0x2a2265c451010e 0x1ccc4744dc78bce 0x372627d8ae891d3 0x11ca522c44f1489) (w 0x1c445224dcb80b6 0x1ccc39a8014948b 0x373e27985f69b9b 0x36ea6e8c42b015d)) (q (w 0x18fa6ddc00b002a 0x2ea44304dd38072 0x371e6e3875c9bab 0x375e23880af007d) (w 0x3766085811f17b5 0x1c541ab823d1a09 0x24de49b832e9bb7 0x24da5e1c4db1785))) (q (q (w 0x4343fd49379a7e 0xeb417782749bbb 0x7640de4ddf8702 0x7f41d64de18b3e) (w 0x11c6d44de38702 0x379622c88689b53 0x4ea6efcde31bbd 0x8dc00b413b8f1a)) (q (w 0x109c4334de38492 0x434080801690cf 0x8bc11e80169bcf 0x142c06085589bd3) (w 0x377e18f8dde9bd7 0x12125d8c4bf1761 0x316a6f6c4450cd2 0xc2c5844def8c06)))))) (q (q (q (q (q (w 0x16c23a4937926e 0x2c2627d848c80b7 0x2c226f8c00b08a1 0x19b42454b098cde) (w 0x15326f9c06d088a 0x1241178d070846 0x1c540b983571a66 0x23bc6824173822e)) (q (w 0x1c541ab822f047e 0x1b40318047022e 0x341e111833691df 0x34ce682803b0a99) (w 0x1f626fac2491021 0x228a6fbc249046e 0x18a26fcc8af0862 0x4dc4c14dfb8872))) (q (q (w 0x31626fec36706d2 0x316632c865303ea 0x1172260c4c10c59 0xd42294b019602) (w 0x37d611b8df49bff 0x3806020804306d9 0x1fba701c2591a31 0x37ea702c2370492)) (q (w 0x2640454dfb843e 0x28561198a149c0f 0x4a5c0c2591701 0x34c6193818d1a62) (w 0x2f4a2b3c1470acd 0x141c09e4e098226 0x133c0454e0b8a06 0x8bc11e88109c1b)))) (q (q (q (w 0x384611d8d209c1f 0x376a63bcc771941 0x14546edc357047e 0x5ce08b88ef02e6) (w 0x1dfa477c7151a11 0x40c1ab477f92ea 0x1c2c1ab4d09863a 0x2bfc3da845c9c27)) (q (w 0x45608a89d29c2b 0x385e08181130fb9 0x2ae4497c92f0a99 0x24bc52a4e19888a) (w 0x9241a8492f888a 0x27c43ee8e1b8226 0xf8608783e09c3b 0x1bba260c4bd0981))) (q (q (w 0x1440b34e1f8a0e 0x388e02782969c43 0x204a712c2e90c91 0x1b32713c22f047a) (w 0xc641d64e2985e6 0x38b618e87ce9c57 0x134c2e882f3131d 0x1741434b6996d2)) (q (w 0x38be35786e0850f 0x4fa710c0f11c41 0xd4228413f8082 0x289e11b8a2688a3) (w 0x1f62718c6a91b1d 0x38ce43d82430466 0x8e4117823d0f9d 0x1c84547423d9c66))))) (q (q (q (q (w 0x37de11f8df6951f 0x191a719c5031805 0xf8271ac41d0842 0x1bf434943e18472) (w 0x37760808ddc9c6f 0x2a271cc06702ed 0xa52675c66f19d6 0x38ee3378ceb04d2)) (q (w 0x1e41128053004d 0x34c439c8012804f 0x34c62de85c500f3 0x38f629586e90c91) (w 0x31ea71fc05d0509 0x34c40e04e418e76 0x10843124d31831a 0x90c5604e438836))) (q (q (w 0x4c00587cc9c8b 0x6143c787948f9b 0x1e3e34a86d6830b 0xf8230dc6850c35) (w 0x319c1b443e18726 0x391e18583308f2b 0x19c1494e4981ce 0x305e18b8c169c97)) (q (w 0x37fa177c2ef1181 0xc6c64e48c1899e 0x23661c888d8993b 0x1b1a270c3db09c1) (w 0x1c6447446c78e32 0x367e38e8d9e91d3 0x289a6dec71b1b79 0x43c6ee4a278e26)))) (q (q (q (w 0x1f4630987d09bbb 0x35d25d4c3dd1751 0xe2c50b4d758e3a 0x14ce3888532942f) (w 0x285203cc3d900f1 0x1ac5844a1587aa 0x325e2bf8c969613 0x271a022c0451785)) (q (w 0xf6469849c78e02 0x34c60148d349787 0x3672202c71d0809 0x10843024d358e42) (w 0x5ce1c981728c0b 0x376a497c711125d 0x10d40134d9d8e2a 0x28ee7008a3a804f))) (q (q (w 0x285a3e8c7110fa1 0x1c4469a4a178e46 0x5ce38a81729a6b 0x9a60ac0fb1829) (w 0x2dcc1cf402781d2 0x165e282859696e7 0x2e626edcda9090d 0x37fe1ac8dd39ba6)) (q (w 0x39360e680c7027d 0xea40938037171d 0x1a743124b8f831a 0x44c12483569c9f) (w 0x171c2df80789ca3 0x395669f832e9ca7 0x108a09dc76d0275 0x19bc50c4e578076))))))) (q (q (q (q (q (q (w 0x281408a8c629cb3 0x350a08ac4450cda 0x14242aa4d438c22 0x23040e2458b8b16) (w 0x397637f8c789cb7 0x397e18c83d71115 0x151c68781090845 0x398e6878cf69cc3)) (q (w 0x5a662ccc51545 0x712732c1090236 0x39842a54e678236 0x331609a8cc49cc3) (w 0x5a734c73b1b11 0x18e2735c11f0216 0x1f242764e6d8d5a 0xf5c4d7477b8ef6))) (q (q (w 0x284639c8a109cdf 0x39c6351869b0f8d 0x39ba739c5c70a9d 0x25d47384e6f8632) (w 0x218469688769ceb 0xc345514e7790e2 0x39ee01a81c49cf3 0xf561eb83d510b9)) (q (w 0xf5442f83d91131 0x1c2430b8e6287ab 0xb40158c629cfb 0x122c24280bb00de) (w 0x11046c3406f888a 0x3762687cd0f0a8e 0x318c37e87030c26 0x1c44336823f0c7e)))) (q (q (q (w 0x96c555466d888a 0x361e1b3836904ba 0x204a505c06d1415 0x307a6ecc00d000a) (w 0x19bc5054c1f8b56 0x83c52f4a0b8726 0x1fba48cc76b1232 0x325431d4e7f8052)) (q (w 0x11462678450992b 0x18143148cc30c49 0x1ac05e4cc3983e 0x3a0e30286289d03) (w 0x288a742c7751ce1 0x174c5bd4e878e6e 0x1cac2d585969d13 0x3a2e3898b988b2f))) (q (q (w 0x1fc2746c24906b1 0x3a3e06d8119151a 0x24c24e5c5a51395 0x3a4626d8ca5994a) (w 0x1bec3828b311a89 0x17142fd4b318bba 0x3a4e2ee8d4589e6 0x3a423a6c74d0db9)) (q (w 0x94c5db4e9189ba 0x14142954bb78412 0x1c3c2d0851c9d2b 0x32ca100c0110402) (w 0x160c2fc451d8446 0x184c5fa4e9797de 0x1ab433486d697eb 0xa6c05d86de9d33))))) (q (q (q (q (w 0x2bb274dc23f0cd6 0x2eca576c4f70bba 0x10b43bd4e9d8e66 0x1d7274fc47108e6) (w 0x1ac2444ea18bca 0xc1418388ce9d47 0x357e6af88e09d4b 0x11f62b7847d08c9)) (q (w 0x3a9e09585010add 0x1892754c0ed1361 0x1c4c4654eab8872 0x161c6b84ead92ba) (w 0x35c62d085ec8b0f 0x15a22d1c5a30bd9 0x12ca28bc5170bc6 0x2a4a757c5c50b7a))) (q (q (w 0x41c3ee45e58bca 0x164421f41198232 0x31822c8c5590ab6 0xa845eb4a938ae2) (w 0xacc1d94c618546 0x1d5c4c542b38806 0x3ac62f18d888807 0x3ace2e385bf1b1d)) (q (w 0x366e38887031b35 0x369275ac2310529 0x36247364da584da 0x4ac2e9855a9cdb) (w 0x32c606d8cb09d6f 0x152a3dec3230f79 0x8f26dbc54d1b6e 0x1ab43704eb99386)))) (q (q (q (w 0x30ac6cb8d949d77 0x1bba6cac5dd0e36 0x1fac2ea40c5818a 0x7246b647eb89be) (w 0xc5c1c183788393 0x3af6335829a9adb 0x15f40bb4ebf847e 0x144c0cd4ec1822e)) (q (w 0x37bc3e74ec38a2a 0x1f7e3f787df0fb2 0x109264cc7331931 0x3b1652a82370492) (w 0x66a5ddcdcd1775 0x3b1e39a87330026 0x1c3a764c237084d 0x36ce2a78da31b66))) (q (q (w 0x71476180331c0d 0x9247644e078382 0x3b2e38c8c589d93 0x1c64766c6c10cb9) (w 0x3b463338acc9d9f 0x1cdc63d818d0565 0xc40ab8a388567 0x4ac2ad4031800e)) (q (w 0x1c743ad87070702 0x38be3358e2e8703 0x3b4e38a810b1581 0x28cc2aa81371601) (w 0x12c435a4b018a06 0x1c646b34ed5894a 0xac276bc6671acf 0xb6a158c3a705e2)))))) (q (q (q (q (q (w 0x1ec6f043a7855e 0x1ee00383f512e6 0x2cb2524c7351491 0x27dc43388851a82) (w 0xa4043807f010a 0xf7408e81c4910b 0x350610a8aac965b 0x5da76ccd2d1289)) (q (w 0x1ce47344edb805e 0x283618d8a0c9cd3 0x331464d8daf0ab5 0x10ac52b4edd826a) (w 0x2e7e0788b9e94af 0x2a5e1868bf9152d 0x117402b8cbf0f69 0x96412a81d5008a))) (q (q (w 0x2dec1b58aa304a2 0x32fe09a85030ab2 0xa6a76fc5dd1855 0x157c2314ee1840e) (w 0x3b8e39686ee8abf 0xdaa772c5b10a51 0x1a241024ee784b2 0x18646874ee98c32)) (q (w 0xf0c42f4d0f8e12 0x1ccc3644eeb96be 0x111c2208d848d93 0x3bb6752832e9b0b) (w 0x367255ec6f11579 0x2cf2777c31d0216 0x4f2201c9730806 0x4f61b5836703a2)))) (q (q (q (w 0x14246368bd71c9d 0x3b6c2a645098a16 0x131427f4c6d9a0a 0x33866708ce29db7) (w 0x113c1248e131211 0x50c2b54ce38e2a 0x271c54745198a32 0x904030456b8cce)) (q (w 0xd42678454938f 0x76e2d281da88ab 0x133e104821712f9 0x391a547c71d1a29) (w 0x1c6464c4d1581be 0x1e1412c813e9c27 0xb0416282869c8f 0xb1622c8edc8583))) (q (q (w 0x2e7276ec81f0829 0x1ab40054b9d9736 0x1ce46c04ef18d4e 0x1ccc6c047398e76) (w 0xf640e14ef38e6a 0x399e0428e669deb 0x399c3f781091785 0x21dc47c85c30052)) (q (w 0xf1c1e483bd1162 0x16ec6c44bc3876e 0x368c733c54b0a9a 0x2c860818b209b47) (w 0x119423b84790179 0x1c8c1bd89c512e2 0x3bde1ee8c0c88f3 0x3be61c18af312c1))))) (q (q (q (q (w 0xd4277dc9150d69 0xa840f94efd823e 0x1d6a0f9c60704a2 0x1c2c6e942a18e36) (w 0x18926e9c35106a6 0x68c30283a318c2 0x1cb43a585b70b5e 0x318607480dd0d3e)) (q (w 0x254c77fca991545 0x238c1e788f9061a 0x252a780c4171df2 0x258438d8a931aaa) (w 0x318434f84651252 0x3c044b08aed1252 0x21dc1db893d1062 0xc341ed88b107ba))) (q (q (w 0x238c20b83cf11f2 0x15c404e4c619df2 0x2c5c158875e813b 0x1bec35386bd0d26) (w 0x33dc6d18e670dfa 0x381411b82490a2a 0xf6c4198c85067a 0x2c9c6c042b1882e)) (q (w 0x2c9e2e085bb0bea 0x1ab435385d91b01 0x20cc4b984031316 0x2c9e5938da3882a) (w 0x151469486a70c81 0x42c3f786131b46 0x2c9c158834b023e 0x25cc20a42b1882e)))) (q (q (q (w 0x301a593c5fd09fa 0x245c4c688950866 0x2ac77c88e3127a 0x254c57689291332) (w 0x10541f289731cf2 0xf6c45883b71066 0x16d477c88e3061a 0xcac75682b11296)) (q (w 0x1cb44ac8c6112ba 0xf7443b83cf11f2 0x2572630c961082e 0x2b9c0bb4d299a8e) (w 0x1d5c6d4899b0ba2 0x178420a83fd12e6 0x2b9e2c08a1b164e 0x174433882b10b9d))) (q (q (w 0x13f45c58b190dbe 0x176420a89730eae 0x215c4ac8ae7164e 0x105c1ee83db18c2) (w 0x5ec66b42b19066 0x225454680f71bfa 0xc3449e89170cd6 0x25cc4cc8b8895cf)) (q (w 0x2b9c6944b899066 0xf944b980ab1712 0x16d43968833082a 0x2584158857d1296) (w 0x21dc1db8ef911c6 0x23e41ed88b107ba 0x318442b8417079e 0x16d46a342b192b2)))))))))) (q (q (q (q (q (w 0x1c54756894b15cf 0x21dc1db832b0562 0x1cb41ed88b107ba 0xac620b83cf11f2) (w 0x15e44b085dd164d 0x215c4ac82b112a6 0x3a1a158c83318c2 0x79c6a44b2787ea)) (q (w 0x1774598875c9713 0x391c74f4b318e36 0x4b459889730156 0x2e541b483670256) (w 0x27402e894b17f2 0x258457684651252 0x215c49e88331062 0xac41c788950722))) (q (q (w 0x238c47c830d0aa6 0x3b40b14c619df2 0x174749894b10ee 0x24a40958ef3013a) (w 0x2bb45988a2308ca 0x215c63083e512c2 0x3be41c788950722 0x2c9c4b0409d8562)) (q (w 0x39e447c409d813a 0x24a61f2896107ea 0x288e27b857b1bd9 0x254c49483dd0825) (w 0xac41c88857013a 0x1642630cef911c6 0x1163c080450fae 0x22545c48c6110ed)))) (q (q (q (w 0x215c04e8953026a 0x238c158838f0722 0x3a454b45919df2 0x5940b18b5101ba) (w 0xfa42c8804500ba 0x245c4188e7907ce 0x4d41c78895127a 0xe4442b809d12a6)) (q (w 0x11677c88e30562 0x2744a989290825 0x238c158839110ae 0x11447c83cf1df2) (w 0x2760be82c8808b 0x2ee455580dd152d 0x2e5410c8be900ee 0x1b3203bc3bf18e2))) (q (q (w 0x1d7a158c6dd07e2 0xefe48883f50d1e 0x27a2022c04512b1 0x19a430f43e7863a) (w 0x164634f80a487e3 0xe8a347c1910381 0x15d42a547d7860e 0x1ce463d48318a22)) (q (w 0x21404389f70fde 0x99475a473980fe 0x245e0318d008fdf 0x8ec261898709fd) (w 0xf8c3578b4f1c5e 0x371a494c66b082e 0x269249ec71b12e6 0xef419749e99566))))) (q (q (q (q (w 0x39fa5f4c307152f 0x104a630c101021a 0x6c409380370366 0x37ca092c125019e) (w 0x9419a41278afe 0x1ce20d8c43b0046 0x3bca0d9c0291066 0x3bd239cc9591522)) (q (w 0x23e2092c1c5024a 0xf241de8877170a 0x238a548c0451196 0x1144658af316ba) (w 0x252c548896110ae 0x190e32189609523 0x238c4a983e51545 0x25845798d95082a))) (q (q (w 0xc1c548885712b2 0x114465864311f2 0xf242da8ae48c87 0x147c0d981249523) (w 0x21dc55488f902a6 0x11446580f31522 0xe2444a412590ae 0x298c63dc8e3042a)) (q (w 0x11446583c716ba 0x22c266bc8570c86 0x23e41e98cd7024a 0x3cc5488aa910ee) (w 0x49642b80451196 0x2a44bf85e51ae5 0x262c38e86c511c6 0x1cd42ec8ce70ebe)))) (q (q (q (w 0x215c4ac88330a26 0x4944a580451196 0x17ec2798d808bcb 0x1d266bc9591a96) (w 0x135c05e844d0522 0x25fc63d8336889b 0x20c43b88b101d6 0x1b14054844d0102)) (q (w 0x20cc27986e10dba 0x190c02288cb10ae 0x2564092894b13aa 0x17cc657897e889b) (w 0x1b7447186f10dfe 0x360435e89ff0eb6 0x335c2f0844d1de6 0x252c02288cb0bca))) (w 0x256420983b7024a 0x89b 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,2150098839976533167854894152990724),(5,128657491853445),(9,128657491853459),(10,128657491853475),(11,123156175143044),(14,26391030841349),(19,3726571090403085459461),(20,102815948365981),(24,529893349174646373061598748805),(30,89070240825351),(31,9740061028098951421956),(34,15436521574),(45,360328106927792145),(47,11953868503918762827780),(48,8560118005452407709829),(50,8449545644995675234437),(55,574473397201542202150809305240),(56,900803498022609028),(57,900812294115631236),(58,900812294652502148),(59,147018765595483575782774388087245936762905),(60,8043699253277296402579),(61,77076068503431818477879429),(62,936843841323016325),(74,14942214005766452543494),(78,3136212235147154759699),(82,486444290798067748),(83,30239120105491),(84,95668115996806),(87,40136872591377),(98,549493033964576787),(104,117658147291287),(105,963870387829194903),(108,7859114700806403817619),(127,1703885825068828578298268649308164),(138,567041827846181647724343140486),(140,1144013822027341973),(146,126454038577237),(147,8449568162993812086937),(148,11990680904179520684036),(157,1338772741642229448518014897012740),(158,84023517550922875531362322),(159,212949262803023434589264822288),(166,628941247846624910751009652919),(167,819742003801809042),(168,963857191877664914),(169,14831755317),(170,963870386419859607),(171,963870386419851410),(185,65289853472984818926297241),(194,10662623415065137864722),(201,8080516166485946712196),(216,802215371701812099756063105074),(217,69520171445881140948344934),(220,105014568083506),(228,34636696854536),(235,98967589724219),(237,122608030015634),(249,250081721620853184141132595235),(255,75566940623001156505100451),(256,5071211541164949221318197744296099),(286,815242252061605928),(303,10846928735012546469922),(304,10847144907794660253730),(309,9408884439714182324393),(313,819750800968704162),(314,1035923583082487970),(315,1035927981128999074),(316,1035927981531652258),(323,328789163828871193),(336,1148555359906619582),(344,76775497462700514104303803),(345,5172593861695974921981642996424851),(352,4021719004379605180441),(354,9408303396187145691161),(356,382836206641291283),(358,1067481769849749549),(369,56631425900591),(375,100067035119783),(378,9408884439712303333544),(400,74356833941526190025367704),(404,5071211541165355067697820354396340),(418,12482740282),(424,846777897163456660),(429,463904850171019305),(439,1148548759279820979),(443,855785096552431766),(446,1107986675685277831),(447,1053962173263609884),(448,631421358132398008641660837958),(466,4501271291104506142743),(467,8707921652069984215180),(469,855787295844155546),(472,1148545463832068286),(474,619035913110464153747476168850),(476,32439150157865),(479,9408897945562712072370),(490,851283137400242204),(496,815246651652546713),(499,959366236768223379),(504,1062975421309165769),(507,1062975419295539364),(513,9408902450813754400902),(514,9408965495708496035974),(515,17114259625),(516,1144019321196298385),(524,89070240825411),(527,25692736069540179337207812),(529,887298196832829572),(530,109412279795844),(531,950348591616016516),(532,1022406185653944452),(537,3136275280045185146885),(541,11953940565911115702276),(542,11953940561512800755716),(543,192420910940190),(545,1099004218328064201),(550,77077728899584274122080358),(552,116561655931021),(553,1026932878649892996),(554,125358554259597),(557,179226167279687),(558,179227241021511),(559,179227241136199),(561,14362935495),(562,15436677319),(563,15436792007),(566,3984951637365133746185),(572,313095671084395065903103596869830757679238),(574,74357535124988017411506326),(575,119311374540937),(591,14942340130748496445506),(592,90716957892709),(593,923326993851793540),(596,959370087005331604),(597,117110270763165),(598,986377388634980484),(599,1058434982672908420),(601,128657491853447),(608,55531578957860),(613,524947030216845904905766076548),(615,17614096554156082120578501895277133830),(624,99517413531796),(625,846776247089668117),(626,463904850170945558),(627,270245117720600596),(630,184723389906960),(639,1008921229187940496),(644,17614319710182649033710251427049291780),(647,14647120165776485146642),(651,9408947483511224983702),(652,9076770979995400216723),(653,75566940623001157109194899),(654,486444289120182317),(665,8560320693827207323812),(676,990910679573102740),(680,828761848245624980),(686,140204511649951),(687,122610110759111),(691,8191327264457341788313),(693,1040435979876753577),(694,495452590168531017),(707,4990042282624419420395920449667224),(709,51133398310982),(712,454910296507916324),(715,51683154108442),(719,56826376422338053885018252),(721,1144052309028421790),(732,262471399174598936929398964252),(740,1044961020786090148),(741,846776797584752792),(744,15973720269),(746,201218077835310),(756,1008928926708973726),(757,1053962173263822902),(758,1144036915530088606),(770,250093812170447533423001124868),(774,14905446649199623692322),(781,1067479570826682530),(783,8707908163813708046537),(798,15033950391),(811,1071984270166769830),(813,9002835366218879410324),(822,567041827846181654322352562310),(830,2251510887994791519974630409420804),(832,36876296268389996135145517),(839,8117553784117240504468),(857,73752924623208766164541604),(860,125909182521517),(867,1148547113099509926),(868,1148553160681832623),(869,140204511649967),(870,1144045712696983726),(873,495452588557656105),(891,1062977070777917636),(920,409874299294556180),(924,9408970007556675772518),(926,140203236565190),(927,486445391383273513),(934,1148555909528281296),(943,140203706269886),(944,936841641494454412),(945,14351864145614343290884),(946,14352044320389790793794),(947,14499438098204019703812),(948,1825580282690812405835944039596036),(949,14647012050793696116740),(950,14794586003383372529668),(951,67703757013528611200942096),(952,14610172612439680614406),(953,2150187987981889525463080228667396),(954,15089787958356128956422),(955,9777071615334374490116),(957,24483625881570601938845702),(958,102815881207852),(959,1825629815405912092242252031639556),(960,14794640053176776130566),(961,15053020601789300105250),(962,3763523139640452431888),(963,23576378033472625478598662),(967,130857454665837),(968,71032730632416633300484259),(970,118779397026608461018873860),(975,1819481190579929104),(979,1098981125765111972),(981,269902968788186869195566759980),(983,3219781),(984,3252549),(987,3252551),(988,3285319),(990,9076766462650938220691),(991,14499618272979467206722),(992,14610298737421724516418),(993,216197523877076997),(994,89070240825423),(995,15053020595190753755202),(998,1053962173263970376),(999,774708206148550700),(1000,1031441426414936227),(1001,215510655123486),(1003,4501275802401922957338),(1004,756693807639068712),(1006,139648849559684),(1007,69521647117850294858432644),(1008,59380406312996),(1012,729668911339962396),(1013,4095654591214802567174),(1015,8560320675683251855523),(1016,963859390498111574),(1017,954852191243370580),(1021,810737003167514676),(1031,1148555360376570046),(1032,819744202422255670),(1033,729666712316706840),(1034,126456052408487),(1038,4503237213223493965460985514983558),(1039,77077581325615740117786758),(1041,65893393955512056905269388),(1048,9003002018100078125204),(1059,71333892221200011579588752),(1062,9261373532570748764310),(1075,604181237950387018668943917188),(1078,74357461333487229137633426),(1090,40545916528972020640014761036574990470),(1093,7859159753297432559773),(1104,1053962173800874068),(1107,1053962173263740972),(1117,34088551882774),(1120,125357748953229),(1129,8412471988114417819676),(1132,99516809453721),(1140,140203505017022),(1143,64383085249239957564981382),(1151,990909029164671124),(1153,1130522268021661844),(1154,15839592559),(1156,8707894651364685938852),(1158,936841640957542533),(1160,1148521271623303338),(1162,9003078578194030895252),(1163,8560320675682312200325),(1164,119988322805685195720671236),(1166,9408965504505797263494),(1172,567044245218137985319244734620),(1175,571997517122971441599870042246),(1177,34088820334630),(1179,119988322837214792702468102),(1181,486444288650321940),(1182,9408965495707892056198),(1183,9002970478057132277913),(1185,619040748739955635969471062170),(1201,8449599696438547857609),(1202,423386197889835030),(1203,54429986775078),(1204,495452588020785193),(1205,68916151253383460843855930),(1206,1040432681274646664),(1207,12752101533),(1208,105015642554502),(1209,140200551514246),(1210,15089733908562725355524),(1211,130857454805137),(1212,8560284664479895593158),(1213,129207449059484),(1214,2150158270771006118228631549427716),(1215,32989040254996),(1216,77077212341178725563400278),(1217,1582191373794258791636246970105860),(1218,1026915284316102803),(1219,8707894628271988703377),(1220,104466222588073),(1221,123709958094993),(1222,8707894628272794050705),(1223,71335257280268613583216780),(1224,8744815141316982169778),(1225,454896551404675113),(1226,1148555360443547831),(1227,127008962420909),(1228,130300315926588),(1229,110511187435660),(1230,454893802491322397),(1231,55528894382125),(1232,12752216237),(1233,18112881625598445728196437345271070724),(1234,270245118056177705),(1235,1062944630822379665),(1236,1507389),(1237,1049448671051579432),(1238,495452587550883862),(1239,7859159751647963676829),(1240,47834460299284),(1241,12752167065),(1242,986391134744920196),(1243,9003002018649833939091),(1244,1076490618170753244),(1245,9076798002144061595846),(1246,8449410519962276364451),(1247,8560320677881603981457),(1248,495452590436704297),(1249,959370087072440467),(1250,9076770979996407218326),(1251,8560320675682312134789),(1252,2150158270771006118235229424582662),(1253,122606016749714),(1254,9003056068991047205027),(1255,1049449226176331828),(1256,837758600931737658),(1257,567045152502920110435027959940),(1259,954858789118541908),(1260,9003033546046450606276),(1261,56631627382820),(1262,8412530542063915925548),(1263,761199607497826440),(1264,815244452428021896),(1265,815246651652620424),(1266,1098981675319369875),(1267,9002857885867424555155),(1268,3984911084075887206441),(1269,8560190070743765426328),(1270,47834460618772),(1271,9003002020299303198868),(1272,1031427681110368419),(1273,9002857885867424686243),(1274,1031425481348817032),(1275,105015910989958),(1276,56825896861039181792673924),(1277,34088551882790),(1278,574469467638996418572978274436),(1279,140204511707319),(1280,454893802491289620),(1281,8560077473055761522824),(1282,8560320698775009566884),(1283,9002984002600916123795),(1284,69823915659915026832359586),(1285,905323042515001497),(1286,9002857884217620324500),(1287,9003074085041173471428),(1288,74357608907455764484284594),(1289,1148544912062464058),(1290,1062952328544755875),(1291,118210050842777),(1292,1044936279962443912),(1293,123709823721625),(1294,1022438076189417620),(1295,1031445275377049801),(1296,77078097798434753948926102),(1297,1031448024021803206),(1298,1148519072331612310),(1299,1062977070777671843),(1300,1108014716520554662),(1301,9002970490152766570589),(1302,9076793500193768792262),(1303,140203303501999),(1304,3726625148993857298457),(1305,51682885672982),(1306,139653010940059),(1307,61030076817476),(1308,761192459732680849),(1309,17115575208504905251150354186911219716),(1310,59380540940324),(1311,1044934630695026852),(1312,129208120172745),(1313,270245118056046617),(1314,8449581680390569140357),(1315,1099007517265797316),(1316,1148553160883445979),(1317,1108014716520554694),(1318,140203236565200),(1319,1148555359906701527),(1320,414379000178384921),(1321,8560320698775009304709),(1322,1040457422299799716),(1323,9003002020299101339717),(1324,73752924596188818204934349),(1325,12752068761),(1326,8560284665580145475785),(1327,29140413947940),(1328,1126003273486491802),(1329,382838957232390169),(1330,12752183449),(1331,12550856857),(1332,463901000940683272),(1333,463901001410486308),(1334,12214222855),(1335,56826376494404445089841292),(1336,270248416792387625),(1337,139652541112473),(1338,486444291267723300),(1339,8707786544080223502493),(1340,15570960495),(1341,328785314934104084),(1342,454914145604149268),(1343,454910296172298260),(1344,8707858611021116973220),(1345,270246217769000985),(1346,968375087236694163),(1347,1099008066954502308),(1348,8449455562006669402260),(1349,1031427680909017257),(1350,50583374045204),(1351,140200283398255),(1352,46732801187860),(1353,9408947486809692741830),(1354,108306794856456),(1355,32439150198820),(1356,1507391),(1357,123615100264523036400721926),(1358,60480052568134),(1359,15839395951),(1360,463924643527991334),(1361,391847256133091353),(1362,50583239548948),(1363,414377898519330836),(1364,3959857172),(1365,1582191373794443236556237485244420),(1366,30240126902308),(1367,67626139820052),(1368,255045572327589054522597621764),(1369,59379802406963),(1370,65289853454972069885542548),(1371,139653614477412),(1372,65289853454974268908798100),(1373,74357129229057803381031049),(1374,1112510068736827588),(1375,30240126844950),(1376,9002853380617992962196),(1377,846776247090708628),(1378,604182447134690762501706154132),(1379,129758144364715),(1380,995381289220677764),(1381,77078245471474781429055651),(1382,1148545463832297670),(1383,247711724743057416),(1384,105007051849766),(1385,8117414164280441471121),(1386,905324691513983121),(1387,8117414171977022865555),(1388,131403183644834),(1389,1144045712361414830),(1390,6309335946452093329458),(1391,486444289657053225),(1392,837765198806908986),(1393,12752183465),(1394,414377898989232148),(1395,4501460464280766095389),(1396,140203236393161),(1397,454900949786730532),(1398,140202833797321),(1399,9076798002144061104275),(1400,12550856873),(1401,17114267831),(1402,140200014848153),(1403,74355948497810652570968233),(1404,17114259609),(1405,9003074083391570256068),(1406,12752216221),(1407,47834460635158),(1408,16949563708187679802494784191038799876),(1409,414379000178581533),(1410,67103352950441143751065734),(1411,130855642439825),(1412,972888033719558289),(1413,9224480056517621768355),(1414,247727119583649812),(1415,270246217769132073),(1416,1008909132882002052),(1417,17114292381),(1418,1026913077574344741),(1419,1071986468787577053),(1420,4482947375374922244462996266098833),(1421,486439341317857316),(1422,828718959976398889),(1423,851283146124476444),(1424,6789226077372994969736),(1425,7969961814929762885780),(1426,454910297178931221),(1427,140202833797307),(1428,140203504828589),(1429,75566645439072129009426595),(1430,990909028157857932),(1431,83016819294246),(1432,9408875429215654625430),(1433,9408830364628185989254),(1434,12617851033),(1435,17114300603),(1436,130857655992493),(1437,382838957366747165),(1438,130857723240593),(1439,7969898764534040174740),(1440,46732801359901),(1441,995415378645057565),(1442,17114292397),(1443,1540159),(1444,463904850171043881),(1445,1026915276597567525),(1446,12617965737),(1447,1044961020786090153),(1448,23575750731575332442341382),(1449,140203572134119),(1450,105015642783788),(1451,125906229469350),(1452,247725469846380563),(1453,1071971068711501884),(1454,382838957366747161),(1455,102265050865717),(1456,8191327264457341984921),(1457,102258474131485),(1458,64986552030362043277246598),(1459,104465887019143),(1460,71335257428897847586537645),(1461,1148553159742546110),(1462,131398552535078),(1463,1058449278136254627),(1464,454910296508121096),(1465,4462595625712978500936103797080085),(1466,6789163018732612755589),(1467,1112518865702125732),(1468,391843407506751513),(1469,423386199433338905),(1470,8781695141208057897161),(1471,1148541614467752093),(1472,495452590638030889),(1473,1053967671761666148),(1474,12550865053),(1475,102816619536537),(1476,184663529318694929),(1477,123709823844497),(1478,1130524467246309524),(1479,35228416291578550838897342014913945745),(1480,117659959255191),(1481,1148547113166889158),(1482,32439284391977),(1483,454889953663721480),(1484,604184865318429938479321612420),(1485,247722721268752392),(1486,12961311734123777020668210853762367492),(1487,414377899861417989),(1488,1582191373794258791633498526580740),(1489,954846687443263509),(1490,1053962173263855674),(1491,815240603533221972),(1492,100067706118198),(1493,9002857885867424587923),(1494,9002857885867424719011),(1495,382838957232504857),(1496,269896318663066720822047588356),(1497,1053962173263806516),(1498,50583239335955),(1499,463903200232415267),(1500,12961311734124079252163651856108781572),(1501,631423777976407215946939539619),(1502,140204511682743),(1503,463926291654434857),(1504,8707804550232194449553),(1505,8486515700927386066997),(1506,75566940623001154357485715),(1507,609133602644441523639749345288),(1508,83023127322632),(1509,4990076932854822215647017906151432),(1510,486444291670253609),(1511,9003074084491283243209),(1512,1053962173263708200),(1513,6936804533563640938629),(1514,8187830322),(1515,2150185509078721673959301611405318),(1516,490942942623146004),(1517,619044377583409274917980520580),(1518,1098981675453816980),(1519,56629546762275),(1520,100063745957947),(1521,328785315336847385),(1522,1008905833407086636),(1523,1098981675453816996),(1524,3959857188),(1525,968391031162069145),(1526,382838957635182617),(1527,123709958095049),(1528,184663529318678545),(1529,202684525636100104),(1530,9003074083387409195077),(1531,1148553157192097958),(1532,32439284260889),(1533,26391030816776),(1534,454889953395154949),(1535,486444290798026772),(1536,9003074083389556687011),(1537,463922444504809545),(1538,58830650449961),(1539,1582191375910395534341555578077188),(1540,247724370804678691),(1541,8052280037359399938320097612021766),(1542,12617965749),(1543,328780366661976081),(1544,9408938480160462266546),(1545,564532698138107373520033136656),(1546,118780356360881986638880774),(1547,99517815881782),(1548,1008905833206161436),(1549,103915995889692),(1550,76770700660638330011238416),(1551,6107603012),(1552,220690126978818056),(1553,463904850439495721),(1554,454910294360268805),(1555,1071983718397567139),(1556,454892702174224403),(1557,140204243247326),(1558,463918595072901142),(1559,1040454672580264008),(1560,59380809375812),(1561,148635831811342344),(1562,61026049794084),(1563,549494685379813411),(1564,103907338846236),(1565,139652741382216),(1566,8781713156154645340357),(1567,8117490738670326751380),(1568,1067479020399444026),(1569,119686534117683002794442758),(1570,27807507726154738555887636),(1571,69217681669002059599462444),(1572,8449455563656137965612),(1573,32439150026777),(1574,123157986246684),(1575,12349513901),(1576,486444291267928132),(1577,486444291267928137),(1578,9408879935014439674046),(1579,1044961020786155693),(1580,609136625549358428175966994597),(1581,55531914240041),(1582,17115392654439071734985798684571410457),(1583,1022435876964696212),(1584,69520134489333802384662630),(1585,70126147119328882098208916),(1586,391847256132993049),(1587,14499438109751106387972),(1588,495452589698654246),(1589,887309743919513732),(1590,4949472509238775234879744277422228),(1591,8560320691625230835845),(1592,184665178854596613),(1593,1148541614736212181),(1594,123709555384525),(1595,4949472510447811757483962417119432),(1596,604183656060523895077528502472),(1598,212947450041573385342862540804),(1599,1148555360443162791),(1600,14290539729910203940206604704790134788),(1601,102266796204086),(1602,567041827846105093127747567750),(1603,1031427680908943508),(1604,9003002018649834152084),(1605,9076838541686392299686),(1606,8671001134076987064454),(1607,75566940623001156841021618),(1608,3800421122591674408985),(1609,495452590436966473),(1610,604186074354943536047022768328),(1611,9002970490153102155909),(1612,77078097897524392185446578),(1613,495452589698629654),(1614,959366238043398301),(1615,75321915809862),(1616,9003002018649968648388),(1617,9002984003701568995421),(1618,963822003008692294),(1619,16624574878776449472577556),(1620,1040435979809480854),(1621,1098978926540464292),(1622,108309143920738),(1624,9003002017000364482581),(1625,486444289120182308),(1626,9002826357370961297556),(1627,1648378493626818596),(1628,9113790569483148492948),(1629,486445391383207977),(1630,118780098020886115820675078),(1631,1764780107087473812536668566265862),(1632,3800421139085892444185),(1633,16783227644742491515543054632083308548),(1634,391851654649405465),(1635,3800421132487614578713),(1636,534854479687616651637969551493),(1637,3209981194294838632456),(1638,32989040255012),(1639,486439342995701820),(1640,129208119943341),(1641,6715371477258046119973),(1642,631420150498008126055739801686),(1644,139650460254269),(1645,584376917811004681323682136212),(1646,954865381221572661),(1647,1026937276964839561),(1648,65289373785574159936569488),(1649,71335072925416768129892485),(1650,1108014716453175462),(1651,1148553160010981566),(1652,67353121116208157014316905189192459568040937787621382),(1653,60755311621173496046141574),(1654,8560194574892745916569),(1655,9408965512750993375366),(1656,74357940935343790536409266),(1657,140204511772847),(1658,103366643876023),(1659,544758907139085341769740632196),(1660,102816619503773),(1661,1098978926540333204),(1662,1144013822497169554),(1663,127557309145285),(1665,631424986459599560496505225350),(1666,604183655912936430039030988932),(1667,454896551270391828),(1668,9002839869818506780819),(1669,77078245480485829914345686),(1670,7895891067320796766232),(1671,604183353829078000268958310563),(1672,549498533871845405),(1673,463926291654434851),(1674,32988905807891),(1675,71335183677956398759051412),(1676,463926292795432998),(1677,9076870068535265927331),(1678,1107988325019869350),(1679,1040457421293019305),(1680,1112518865903722660),(1681,7564011842070027411589),(1682,139653681987788),(1683,454917443333562373),(1685,534854781291855228593566269585),(1686,3800421132487614603289),(1687,941344691298836612),(1688,9371936884178422046868),(1689,604183655912936430039031128212),(1690,75566387153117803982545065),(1691,139649519951925),(1692,140203572134063),(1693,1148541614803312793),(1694,9408911461862038093992),(1695,119988322805682997972582406),(1696,30240126902313),(1697,1099007517265797284),(1698,123709957972125),(1699,549494686050910253),(1701,140203504943294),(1702,15973810381),(1703,9999704117),(1704,414377900465627161),(1705,9408938482908637126819),(1706,486444290798067732),(1707,534850549461060152197859377284),(1708,1026915284315185189),(1709,1148541615004516551),(1710,391847256133115929),(1711,8412616117598292582454),(1712,9408884439712303358135),(1713,9408970009754893353000),(1714,12148121769),(1715,1148545463832297638),(1716,15839592529),(1717,819750800968704165),(1718,1107989974220185766),(1719,104465954168967),(1720,1144036915261628574),(1722,9408938480159858057399),(1723,1148547662855405769),(1724,1148555359436939479),(1725,1148544913002537128),(1726,40878710313184538692722915494317989896),(1727,6346382552037966684181),(1728,1053968771273293926),(1729,140204511649975),(1730,8634058128326315778182),(1731,2089281327771814240621441486815236),(1732,1053968221517553861),(1733,15973843025),(1734,9408848394420596031574),(1735,128657894621388),(1736,1053962173935091798),(1737,66498963570875804693971084),(1738,140202833797333),(1739,74357571995958167096451285),(1740,604185469892033728732838142116),(1741,77078282319927483605622948),(1742,4381527900321481439729077982666900),(1743,1148520721598955670),(1744,418878750978547782),(1746,1148544911861538985),(1747,1148548761762529414),(1749,7969898764532966391953),(1750,140203706007647),(1751,140195182403647),(1752,619044377030187124733630783666),(1753,42374132442590650273090883088098410644),(1754,9408970007007054176453),(1755,604185469781294710348062105748),(1756,534855083523274103453840998534),(1757,1053962173263577112),(1758,140203706245335),(1759,4949472509238775234879745149796489),(1760,604183655912936430039030988937),(1761,114903864606728),(1762,8707894651364685750405),(1764,140203236335761),(1765,360328107062009873),(1766,140204578537635),(1767,1013431976714764493),(1768,108306794856465),(1769,4949482416688061493138747525865636),(1770,103366307266588),(1771,79791797634489647120973828),(1772,89070643503128),(1773,534852968530387177594783252633),(1774,729669461565677620),(1775,5071211536932491250450796930990230),(1776,57733144700126110170628236),(1777,1031447472118210706),(1778,7379400247656378327068),(1779,1008895387510186133),(1780,1008905833676054674),(1781,47833453600787),(1782,8449581680390435315910),(1783,56631627194409),(1784,8634058127776761315525),(1786,8449428540408032542774),(1787,1031423831544315944),(1788,8412616112100734443564),(1789,454917444138770437),(1791,40546159957512831434937174097583816868),(1792,4161200135),(1793,3800484190580187258921),(1795,36558090559803123042699352832130392212),(1796,6936804533563640979589),(1797,10256772556582583205911),(1798,887303694256808068),(1799,6715430087282637553718),(1800,9113754549483296104617),(1801,9408938485109069856946),(1802,14462706768784740909078),(1803,1144013822027309205),(1804,4949474985118853765101300158201990),(1805,8449455563656138006661),(1806,76775239001092608731848850),(1807,549493036313624595),(1808,382828510462550021),(1809,1044928033423917065),(1810,495452590436769839),(1811,6678482553739794333720),(1812,1144045712696983723),(1813,9224227824150620053674),(1814,6678527593585029709868),(1815,125908041441449),(1816,1067476271620522157),(1817,463922444504834121),(1818,7382818883),(1819,9224484556820459643050),(1820,7969822195092963885201),(1821,60755311661705892692476038),(1822,4058747617560959959060),(1823,328789163828887577),(1824,8080529691580627656851),(1825,7248584771),(1826,9002853380617992831109),(1828,46733271146515),(1829,6789163018732612821137),(1830,25994783057009696403808272),(1831,55531914502212),(1832,73752924434039987816833157),(1833,8154420250116200046739),(1834,982944340682463586767226421254),(1835,887299847174111366),(1836,905324691513958536),(1837,68916889186254535148150932),(1838,611616132294680556470953148616),(1839,959369537316626589),(1840,604181238061297200778131513478),(1841,604181238061297200779406622854),(1842,1008923425392271509),(1844,1130529414847176891),(1845,1008923426667380885),(1846,604185469892033728732838142157),(1847,959369537115160733),(1848,15053034105989635784749),(1849,73752334255336414770339988),(1850,2211005499581592100043406937473028),(1851,569517102317941753621516615705),(1852,391847256401567769),(1853,8117454704923425013893),(1854,604184563013161039129321316486),(1856,936859234754240652),(1857,2048746222752747775117194059366404),(1858,2211005499581592104553054684184582),(1860,1004350551364132889),(1861,574473397570472579474476269700),(1862,73752924452054386326274181),(1863,529893046684932546573787430997),(1864,14361993295),(1866,50583642480660),(1867,8302034753247216566424),(1868,1071982619355881673),(1869,8781681604567632257169),(1870,9408970000958800429108),(1872,9408965512753342562463),(1873,70125372288515545213771921),(1874,102266795630643),(1875,9076798001593163866135),(1876,47834460299289),(1877,486444291670581253),(1879,1053966022695166087),(1880,77077655108106030602166469),(1881,1053965472939810973),(1883,122605680648262),(1884,64382236699012566656319528),(1885,127558718456013),(1886,1031425481080340616),(1887,1031425481885687944),(1888,8301994201057145856136),(1889,959382731590189211),(1890,69823915650907828718575762),(1891,9408969993261010895003),(1892,8449559144797226287238),(1893,631419546256495273124151230629),(1894,9408947490108965699750),(1895,1148544913740710054),(1896,1148544913740710057),(1897,7859155248048000762003),(1898,130307430506668),(1899,1148544913740472486),(1900,529902413682989954691817087001),(1901,1008927826593251472),(1902,77077581325611891827089542),(1903,1148553160682119383),(1904,1044936279962222629),(1905,53881573171250),(1906,46734747738180),(1907,463901001544704022),(1908,8744815134718435819683),(1909,837768497206894651),(1910,837769590276005924),(1911,534854480019712089810678390931),(1912,130307497607301),(1913,1148555909125472358),(1914,8117409660680814149772),(1915,12282405021),(1917,604186376660180905252567220372),(1918,7859159753297432445061),(1919,828710163883376665)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2445874,get4 s2445874 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2445874 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22c22f2c9b90ebd 0x1ac428ec95d0a3a 0x1a5402288cb0d5a 0x1a9c354851c8c87) (w 0x17643218d810a3b 0xedc22686950bca 0x256402288cb0826 0x2c5c34a851c889b)) (q (w 0x2f0c6c086bd1a96 0x11446585c10b76 0x11344ac81251296 0x36545518952889b) (w 0xfd41fd8ea511c6 0x232c42b844d07ca 0x2564092894b008a 0xbe617c86cc824b))) (q (q (w 0xeba092c12512c1 0x113600883251396 0xeb41d583271395 0x1d6c3ae844d15b2) (w 0x1a7c4f443278e6e 0x31840d981c4889b 0x22c443b88f9024a 0x54c1e383c9077a)) (q (w 0x6ce1db80451196 0x17e228ec9a51129 0x6cc19b45e58bc2 0x19ac0d9c895042a) (w 0x232a321c0451196 0x25820d9c0450366 0x4941ca88331dba 0x238a0d9c6430366)))) (q (q (q (w 0x1af410a89ff199a 0x31d43358d81112a 0x2f0c4b0873918e6 0x25642be80451196) (w 0x1af436c4643824a 0x31cc63a8d810d4e 0x4944ac857d12c2 0x6cc4a586438c86)) (q (w 0x27fc55688e28367 0x31cc63a8d810d7a 0x232c11189610e72 0x4944ac857d008a) (w 0x1a7c659485792ba 0x88c471c3c7112b 0x232c0d9895d92ba 0x190c42b41b3808a))) (q (q (w 0x1144ae88ca8c87 0xc1c1e3851c90af 0x21dc4b08b1311f2 0x6cc321894b01f2) (w 0x3b720d9c0451196 0x25840d983950cd6 0x6ce42b81251066 0x1aa41548e3719e5)) (q (w 0x3604054851d8d7a 0x31cc63a85e51716 0x494419857d0e72 0x25840d988b112b2) (w 0x3604779851c8c87 0x2e2c27985d90152 0x20cc2ff85f90bca 0x25840d988b112b2))))) (q (q (q (q (w 0x179607c89b08a3b 0x114465896f10ee 0x34ec4a981b31162 0x252c4ac8961024a) (w 0x5ac20a46438c86 0x1ac40418403017a 0x262c59485d91b02 0x2564092883309fa)) (q (w 0x14740d988b112c2 0x4944b98642824b 0x369a092c9611066 0x1af43548b17167a) (w 0x252c2dd85c11b02 0x20cc4b0812502a6 0x22c44ac80451196 0x96463240458366))) (q (q (w 0x33e06781da824b 0x20da0b5c015056d 0x6ce551882716fe 0x2845708d9f106d) (w 0x124025809f012e 0xfec41b44039016 0xdf228ec38b06ee 0x202c0028c170706)) (q (w 0x3c5d78dd886fb 0x12c024851c8c87 0x20bc35987ce8a3b 0xcbc103821d042a) (w 0x1be43ff86bd0966 0x339c1c4836f0e16 0x1f741fd8d6f16ce 0x147432189d71056)))) (q (q (q (w 0xdf44038307077a 0x25c0078005001a 0x100c40580a1013e 0xdbc38e883686df) (w 0x1e841e6436f9016 0xf3602e8a6886fb 0x12ca201c71b0add 0x7140e080870322)) (q (w 0x12c02389de8a3b 0xa0405682828c87 0x1ace1c8816c815b 0x3c02488071bba) (w 0x100c4134739808e 0x13402485010a06 0x11c27b84888807 0x1dac1be4489809a))) (q (q (w 0x9646d7864c86fb 0x11422c8e3306b6 0x1e861b7804d0e7a 0xe3c6ec8c910ffd) (w 0x202e1b7800f0722 0x5ba419c3911d81 0x3ac4eb87f70afa 0x25c023804901f2)) (q (w 0x215e06d80a1013e 0x1ffa43bc5ab1d29 0x1472458c8191a5a 0x2c4c41b451d87b2) (w 0x232e33586e0906f 0x23e61b78b0f0ffe 0x20bc4a5c2231999 0xf7426a880711f2)))))) (q (q (q (q (q (w 0x13cc0cd81c1037e 0xf041b7809f094a 0x3c002800d13a2 0x1c643608a4891f3) (w 0x190c58787fe92a7 0x333410382c50fee 0x20644038953008a 0x167c4c08bef07ba)) (q (w 0x23e4259808b0bb2 0x27c04b83c10fba 0x20dc4e8880306de 0x190e0078005001a) (w 0x202c1cf83bd100d 0x254c1f28417008a 0x1cb43ee89810826 0x7040bc81db0336))) (q (q (w 0x14744e8830d07be 0x3c002800d0c86 0x66a28ec36f013e 0xf7c20981c107ea) (w 0x364a321c09f001a 0x343ee86430116 0x27c04b800f000a 0x147628e84b1094e)) (q (w 0xdbc1ee897f100d 0x190e1db851d01b6 0x140068b370fb9 0x104a41bc643001e) (w 0x1d5c36e48f98c86 0x35140e184d511f2 0x27c259819b09e6 0x343ee88370c86)))) (q (q (q (w 0x201a41bc00f000a 0x209c186880b1552 0xfd420b8a4f13a2 0x1b1c20986bd008a) (w 0x1400687dd0e66 0xdbc026804b001e 0x20dc321851d01b6 0x37640d98e96906f)) (q (w 0x105c4e88169061a 0xdbc20983e507ea 0x154c2fc86430a3a 0x3c3ee85d91302) (w 0x6ce0068837000a 0x2ca44f184f71161 0x1b1c022836f008e 0x293c413804d0096))) (q (q (w 0x352a28ec7330d7a 0x3a3c2e9859f07ea 0x16a41b7809f16f6 0x1af4527882707ba) (w 0x376428e808b0e66 0x1fcc0a988070e72 0x3c00687dd0b86 0x171404b80051d5e)) (q (w 0x1a9c36b41b38366 0x340d980168a3b 0x1ffa0d9c00f000a 0x28f465d820713c2) (w 0x252c403804b008e 0x3c0d987e90796 0x167e1b78005001a 0x1b1c3538045105e))))) (q (q (q (q (w 0x1a543ee804d0096 0x190e002800d001e 0x1ce63338a3d0089 0x1ffc6fb882f0532) (w 0x1a54006804b008e 0x1bac3d04299840e 0x1fdc4198aa10fe6 0x20644c087a19a5a)) (q (w 0x12cc24482590bb2 0x1ab431b8633008a 0xa6413d824b0e7a 0x1f741b7804d008e) (w 0x20ac0078005001a 0x26c2125c8030c86 0x144c1ab87f301b6 0x1e9c0ca85a70e1a))) (q (q (w 0x176476a89810e26 0x1f740d987e9013e 0x20ac0078005001a 0x1ab43ef41958496) (w 0x3432281950966 0x200c321800f000a 0x1804313419584f6 0x1b04417865d0432)) (q (w 0x134025873d0e32 0x3c002800d0fba 0xa640ca80448533 0x1ffa0cac8030d2a) (w 0x11c12581950526 0x288c4eb41958096 0x26046968ea91032 0x1f7c35684b30bb2)))) (q (q (q (w 0x1ffc6ec8299008a 0x1340ca838f0722 0xdbc050809f012e 0x343ee81b30fd2) (w 0x1a54415800f000a 0x25fa04bc8030c86 0xf2c415809f90ae 0x3c0d987e91006)) (q (w 0x201c1b78005001a 0xf2404f4097812e 0x3c0d987e906de 0x27e4158005001a) (w 0x15ec050cea90fe5 0x286c27b8dd90bee 0x1ffc12c8d191032 0x11404f880713c6))) (q (q (w 0x20bc2ec89531302 0x1aa435886af0966 0x1fa41b7804b008e 0x1400687dd0366) (w 0x3b320cac82b001e 0x343ee804d0096 0x1bec381800f000a 0x92c2cf80448497)) (q (w 0x1ccc25986ad105e 0x65440180970e6a 0x1400687dd0d2a 0x1a7c2cf4097801e) (w 0x81c6664195905e 0x2d5c3358297100e 0x92e1b7804b008e 0x2744244c3e51845))))))) (q (q (q (q (q (q (w 0xdbc0248b271662 0x3c002800d0fba 0x1e822cfc0451056 0x1400687dd008e) (w 0xdbc12c882b001e 0x288c0508dd88b4f 0x209c2d388191436 0x1ffc58788070b3e)) (q (w 0xdbc02681950496 0x6cc3f483cb1056 0x114002800d001e 0x199c14c87fe8143) (w 0x1b0441786570d3e 0x13402580a10e7a 0x3c002800d0fba 0x202c1f2840e8143))) (q (q (w 0x209c02283db06b6 0x201c4f187ff0b3e 0x1405087cf013e 0x11c025800d001e) (w 0x13dc36e419586de 0x192455086b71032 0x167c41381950dd6 0x25c415804504b2)) (q (w 0x27c40389e30ffe 0x1405087cf06de 0x11c025800d001e 0x1b7427984b2813f) (w 0x27c36386c112a6 0x1f74026804b012e 0x20ac0078005001a 0x3b435987f68097)))) (q (q (q (w 0x1fa4023804901b6 0x14006800f0366 0x11e0258153100e 0x16643f98981151a) (w 0x3c00287dd0b76 0x3402585a91056 0x1aa432188028093 0x1cb41e18adc809b)) (q (w 0x1bf44e88693061a 0x352c61583e507ea 0x1af402686dd0be2 0x6cc3f4836f0e66) (w 0x3c002800d0fba 0x14aa026c04b1056 0x2a3441385dd0806 0x12cc2e087f3008e))) (q (q (w 0x12c2d48049009a 0x1400687dd1056 0x1cdc1504005801e 0x1914392400d87ea) (w 0x11e32f8044801f 0x1192024c96d0089 0x191413b404b8c8a 0x25e32286cc809b)) (q (w 0x11204fc64508cd 0x185402240a18c1e 0x6ce3288044832b 0x112125c6c10089) (w 0x196402242778ca6 0xa8632a80448533 0x1121b7c6570089 0x191413c44038cba))))) (q (q (q (q (w 0x9d6322827484f3 0x112232c6451029 0x198402244678cca 0x167e39080448967) (w 0x1122d3c6450ce1 0x199c022460f8cc6 0x18ce322881e8c2b 0x112321c71f0089)) (q (w 0x9b402246518e32 0x185e30b804484db 0x112329c6bb0089 0x118402246558d86) (w 0x9be137804488c3 0x112133c2670089 0x9c4022464f8c9e 0x195e52a804484e3))) (q (q (w 0x11232ccacd0089 0x2ba4022465d9596 0x9ae13580448cbf 0x112330cb930089) (w 0x2d4c0224663984e 0x199e5e780448ccb 0x112338cc2f0089 0x315402246bb8e7a)) (q (w 0x15762ae80448d83 0x112361ca870089 0x290402246cd9452 0x1c6650480448df7) (w 0x11238fcca90089 0xbd402243b18762 0x1c865be804485eb 0x112392c91d0089)))) (q (q (q (w 0x340c022473d932e 0x1f7e50980448f43 0x112365c6cb0089 0x322c02247f799ca) (w 0x200e52680448fff 0x112403ccd10089 0x21b4022480b9a7a 0x20666a98044902b)) (q (w 0x11240fcd610089 0x35e402248279b06 0x20be6bd80449057 0x112419cd350089) (w 0x35dc02246c78d8e 0x215e5078044906f 0x112436c8e90089 0x316402248b19b92))) (q (q (w 0x23e63228dde91d3 0x11248ec92f0089 0x191430d492f9a3e 0x256668d80448c37) (w 0x1124aeca4b0089 0x191473b49619cfa 0x26066d2804492db 0x11f22c3c6450b0d)) (q (w 0x359c022447d8c8a 0x265e64c80449317 0x1124dcced70089 0x15ac02249cb9d8a) (w 0x274676780448ad7 0x1124eace130089 0x3b4402249d79d96 0x11e6322847893bf)))))) (q (q (q (q (q (w 0x38a2158c6450561 0x191417c49e18c8a 0x1164a9804485f3 0xcd2322caaf0e95) (w 0x16d407c83c91566 0x1b141fe875e866b 0x278e1e4897e92a7 0x36b41c049e981d6)) (q (w 0x19bc27d8ea28703 0x283e2b985649413 0xb74153807d0151 0x134404281891a46) (w 0x1f600283d9098a 0x309443b8bb512f9 0x1745ce816287b3 0xf142734a1397e2))) (q (q (w 0x286e22d8bde89cf 0x2a2514c2190149 0x1431940a9800a 0x274e00289d28c67) (w 0x25ca4fbc00513ed 0x144b84973800a 0x29060028b0492e3 0x109a251c0050945)) (q (w 0x142574427800a 0x27f600289fc895f 0x10a2256c0050959 0x142114429800a) (w 0x26d600289b48847 0x2f6a0c9c0050325 0x146424a49800a 0x29360028c8c9497)))) (q (q (q (w 0x1c92527c00518d5 0x146774725800a 0x2a1e0028b6494ab 0x33da3d0c0050f41) (w 0x143ef4aaf800a 0x2ace0028b328fbf 0x36e2202c0050809 0x1440e4acb800a)) (q (w 0x219e0028866903b 0x3862477c00511dd 0x1448e4acd800a 0x2b760028e3a923b) (w 0x33aa570c0051cc5 0x1408a4ae9800a 0x25860028960822b 0x19b2582c0051cc1))) (q (q (w 0x1403d466d800a 0x2c5e0028e5680f7 0x2212593c0051b09 0x147644885800a) (w 0x11e600284789663 0x24fa002c0051279 0x190c387493d8e2a 0xaf4142493f8a22)) (q (w 0x4bc0b142bd8506 0xc961928b109667 0x105a588c14506ed 0xf146834b378716) (w 0x2cf64b88414878b 0x2d4e2b5806712e1 0x104a5b2c9f7075d 0x191a5b3c14f03ba))))) (q (q (q (q (w 0x16646c74b7d953e 0x2e2e0148e6496ff 0x64e1928193075d 0xc9618383bb065d) (w 0x59c0b181e71555 0x2e4e03381748777 0x2a25cec6530db1 0x3bf25e1c9731d42)) (q (w 0x2f3e4e180171bd2 0x18525edc31d1bd1 0x1860308b7504f2 0x2f7e2a784450b09) (w 0x39425f7c24b0eb1 0x3a32613c387062e 0x42c48e4c2f8226 0xc7400b49cb9396))) (q (q (w 0x15041ab4c558636 0xf045e988ac98b3 0x2eb47354bd3876e 0xc345ca8c5c98c3) (w 0x5160a28ce098bb 0x30646f38e65171d 0xa41e981c51dea 0x2e3e43989f700fe)) (q (w 0x31ae3328d4d0d69 0x31ce328824b0eb5 0x111463185330a9d 0x1cdc63945338e22) (w 0x19c4fb841498c7 0x336a63ac3950536 0x363c6c486ad0b8e 0x32162df868e98f7)))) (q (q (q (w 0x322e02380a11315 0x22b41e38b0f1121 0x32466798724991b 0xc14645899f12ad) (w 0x256a64cc24f12b6 0xf1c4a54ca98e36 0x33466a68d8e995f 0x1b146de86c90d8a)) (q (w 0x335e55688ac8d93 0x366c2f38abb0b0d 0x1405487050e66 0x1c6c4b986c90e36) (w 0x361c4a780ab12b6 0xa5c1ca88531aba 0x24d4487866b052a 0x32bc4ab824f0256))) (q (q (w 0xc141b489fb1932 0x323466b82070442 0x184c2144587915a 0x1b266a088ac8bcf) (w 0x2aee4568caf12ad 0x31cc436873519a1 0x256c3358c8d8496 0xf9436488911576)) (q (w 0x4142a64c998b0e 0x90404f89fd0a22 0x1b408a81270462 0x24a208ac4450e22) (w 0x108c118839518ea 0x151c41889b70222 0x2914388866b0656 0x296c42942418a22)))))))) (q (q (q (q (q (q (q (w 0x27f61e38b5d1253 0x1c6c2a68a2d1b11 0x350c198895b01b6 0x12c6668241040e) (w 0xc142888575022a 0x175208ac7110cd6 0x1804323824185da 0x10ac0d8863f092a)) (q (w 0x1f9c3bc87ad1bae 0x37ac48c87670ec6 0x81c110820f0662 0x49c4928459199a) (w 0x56408a894f013e 0xc141e3890f1052 0x251c388866b0c3a 0x4561f2889113fa))) (q (q (w 0x21cc093c5bf18f5 0x36c0758d430a66 0x24945568331040e 0x1c4418283c7058a) (w 0x251c335895b10a6 0x4541f2889113fa 0x161c3648abb1932 0x178c63d41b1915a)) (q (w 0x350c6cd88730eba 0xcc410380db01d6 0x1c4418283c7155a 0x6c44a7871b10a6) (w 0x27f44a3811512b6 0x224455d866b1932 0x22b42c383e50d92 0x237c203895a822b)))) (q (q (q (w 0x25c42b541b1822a 0x15ae136838915aa 0x3ac2c3cb1310e5 0xf1c1dc833711ea) (w 0x6c4448895b042a 0x237a0d8c853115a 0x4560d8811515f2 0x256a0d8c2bb0745)) (q (w 0x209c4ad4115822a 0xe1c579895a8d93 0x23d23d6c115118e 0x22b41e083cb0b0e) (w 0xf7420b458792b6 0x324255dc39113fb 0x19442218d8f0e6a 0x36f42314ad58142))) (q (q (w 0x2b543568d8f18eb 0x92c32c86650d4e 0xc3447a46598142 0x2b561f283f506b6) (w 0x11c32c4c919366 0x22443898c910cb3 0x231c3d688df12b6 0x37bc4ab4c91822a)) (q (w 0x326645688911922 0xa0a668c46708c5 0xdac09586b3009e 0x224464889570432) (w 0x1cdc47a830d115a 0x4544638c9918e6 0x1ace3d688df12b6 0x157c5148d33128d))))) (q (q (q (q (w 0x262c2018467124a 0x1c141ab86b3049e 0x1d7c38187070de6 0x1a7c1c8889118e6) (w 0x19444568c9112ae 0x231c4ad8c990496 0x1c2477d46b3822a 0x2ec4e886c70dba)) (q (w 0x5b438a857508fe 0x93c095894702e2 0x24941b383691452 0x25cc47a88b1061a) (w 0x92c35983e507ea 0x237c448895b1932 0x45446383910f5a 0x22b464889570d3e))) (q (q (w 0x23d410387a688ff 0x1d2c371872d0c56 0x15342a5842b0b52 0x23d2359c71511de) (w 0x1b1e3a5872d079e 0x105a648c393082e 0x180c4ef4c99879e 0x118c21586250c02)) (q (w 0x23bc2ba857f0a9e 0x21cc2da89470e2a 0x16a41c9841707ba 0x1a1445887a099af) (w 0x35344b986b50d0e 0x18541258c8d0cca 0x32361868ee28f43 0x152a66dc9730829)))) (q (q (q (w 0x251c38a88ef19ae 0x105c1ee88730b6a 0x32442d4895b0726 0x454463858708fe) (w 0x31540318ebc9923 0xe4c389823f06ae 0x11fe08a88c708fe 0x11fc4ab869f1921)) (q (w 0x29f4492447f915a 0x43c43985b501b6 0x231c23f8117128e 0x1b472c4c91822a) (w 0x86453a4cd78726 0x5c2c38cd71122 0x21cc2da81130206 0x11fc08b8947021e))) (q (q (w 0x22b434f8115118e 0x8043ac4c919922 0x1ab45cc87211b9a 0x1b0c0238c8b0496) (w 0x315408b895b0ca2 0x255c3098de30e26 0x44c08180171922 0x80608a88c708fe)) (q (w 0x289c2158695199d 0x16d42c386690c7e 0x45c4a3810f10e6 0x255c3098de30e26) (w 0x44c08180171922 0x1c8608a88c708fe 0x14ac36380c91ce9 0x10cc186836b1d2a)))))) (q (q (q (q (q (w 0xe443d389f111ea 0x2e64335889104b2 0x243c4148721124a 0x1eb446f88ad126a) (w 0x21cc2da80db0b0e 0x7ac08b8947021e 0x255c3098de30e26 0x44c08180171922)) (q (w 0x80408a88c708fe 0x1c5473583568193 0xe3c1ee888a8207 0x4d4373836a821f) (w 0x15cc2d4894f0e96 0x24942228acd0a9e 0x378c1a083cd0a2a 0x1c540648853040e))) (q (q (w 0x44e08a88c704b2 0x317449286690a65 0xf3c36388f50b52 0x22b449a890f06b2) (w 0x231c38a80c910a6 0x11145154201822a 0x14544e189250d8e 0x81c6f18113079a)) (q (w 0x231c38a80c910a6 0x1b3c31f4113822a 0x31543ad844f0c82 0x80438587010e0e) (w 0x224432c8ad50226 0x237c08a88c70e2a 0x1c2c5298c548227 0x8fc335838f0206)))) (q (q (q (w 0x2aba100c115118e 0x16a428a814b17be 0x40c3638de30492 0xc5c1c18bdd144a) (w 0x39ac38a80c90226 0x11fe1008115118e 0x153a299c38315e5 0x1e842d48603195a)) (q (w 0x23bc5e786b30d8e 0x255c7358715071e 0x454463895b08fe 0x17c00c80168b0f) (w 0x153c3d884690a2a 0x16bc21587c1158a 0x18b460285a90b6e 0x161c448821914ea))) (q (q (w 0x24d4487847f12ae 0xf2c38a851f0192 0x231c4ad8e6b115a 0x102c1ac4019822a) (w 0x26540a7458786ae 0x343c04c85e30a2e 0x3734679870f000a 0x144400885450882)) (q (w 0x12c12540058e36 0xd5a220c5650ebe 0x178e18d822f071e 0x1c1428885131a15) (w 0x130c26686dc8d67 0x19441378bf68e43 0x30142d7876e8f43 0x29d40f381e5172a))))) (q (q (q (q (w 0x12d43d088df00ee 0x197440c8dcd11ea 0x32ec328824b0d66 0x24d448788910432) (w 0xf2c38a80c910a6 0x231c00c831b115a 0x26e203bc957022a 0x361a3d0c61704ce)) (q (w 0x105446f83e5061a 0x1c401380ab15e6 0xa4c51f866f124a 0x214c4568935121e) (w 0x454463838f0192 0x8942d7877e8f5b 0x28f43a5812d026a 0x237c18686ef06d6))) (q (q (w 0x180c3d6824f04ca 0x1e9c47a872d0f42 0x20a403b822f071e 0x147c0648853121e) (w 0xf2c08a88c70e2a 0x640f58009115a 0x185451f407792ae 0x256a3bfc22f04ce)) (q (w 0x1aec4ad407780ee 0x10ac02e847108ae 0x1dfc31f89251122 0x32442980470cae) (w 0x45446382370e2a 0x19a450247a18c26 0x36c10b8a128f5b 0x243c46f811314d2)))) (q (q (q (w 0xf2c3d0895b126a 0x214c492805d115a 0x6411b86130f5a 0x231c03b88910192) (w 0x2f241ab4113822a 0x1740898383144a 0x1c54429889112b6 0x184c3d689250636)) (q (w 0x231c03b8019046e 0x253a089c0c9022a 0x237c663895b1822 0x18fc3f7824f1b12) (w 0x19ac5ab838f1a86 0x1e843d689250226 0xc6c03b82370c26 0x1c5406488530032))) (q (q (w 0x80200cc115118e 0x454463866b144e 0x22b434f89570d2a 0xa0c15f8e3e80ef) (w 0x214c456892500ba 0x26b2089c2590192 0x15cc4a78135120a 0x1bdc5138e6b0a9a)) (q (w 0x96408984450cd2 0x1a5438a80c910a6 0x2244456869f12ae 0x454463801900ee) (w 0xfec13a83788403 0x1bf4381895b19e6 0xc5c03b869507e2 0x8dc10088df0706))))))) (q (q (q (q (q (q (w 0x22b400c869f12ae 0x153215fc115118e 0x253c2c28459152a 0x174141824f150a) (w 0x39ac28a82bf124a 0x1c5410382371bc6 0x214c456869f12ae 0x6403b88910192)) (q (w 0x231c10088df0706 0x11e44a742bf822a 0x58c238812b08b2 0x112c492808d00ba) (w 0x36c2a087ad0856 0xd5c00486131802 0xc5c1c182bf0206 0x67438a820111be))) (q (q (w 0x22b434f89570d2a 0x214c00c80771122 0x80608a88c70192 0x17415fcd6908e9) (w 0xfc442b89250856 0x224410080a1008e 0x1a5434f895700ee 0x32442988ad0032)) (q (w 0x6608a88c70e2a 0x194c32185851b6d 0x13a422b86db11d2 0x10ac31b847508e2) (w 0x2b1203bc0470142 0x17403b8a47024e 0x1c540648853124a 0x14540238891023a)))) (q (q (q (w 0x1de08a88c71bc6 0x111452381270a9d 0x3246f1851500ee 0x454463811d0e2a) (w 0x113c62a4077808e 0x11c03b89af0c7e 0x45446387150142 0x44c23f895a80ef)) (q (w 0xc6c47a87ad0782 0x22b44d78e6f0e16 0x22442558dd500ee 0x21cc1ee811d190e) (w 0x44e08a88c70032 0xfc4093c3cd1249 0x16fc63d86a70c22 0x214c08e87150a9e))) (q (q (w 0x80608a88c70192 0x14541008445024d 0x1dc08982071bc6 0x375408e8c871122) (w 0x6443984ab07ba 0x3244298115118e 0x22b434f84a080ef 0x2242089c07712ae)) (q (w 0x44c56181279976 0x6443983dd023a 0x255c34f8115118e 0x31ca089c8ad00ee) (w 0x1c1c62a895b00f6 0x21cc1ee811d135e 0x44c08a88c70032 0x153c2d48a7480f7))))) (q (q (q (q (w 0xcec47a8b1717a6 0x1c3418c831b18aa 0x2eea100c2070e2a 0x153c01d84230e42) (w 0x92c35989971d66 0x80408987150ca2 0x22b434f807b130a 0x21cc08e807712ae)) (q (w 0x256c08a88c70032 0xe3c2f18bce8077 0x21cc08e83dd0076 0x45446387150032) (w 0x15445d58de88033 0xd5201dc38f07ba 0x1de1c78ac317b6 0x8fc4ab869f0d8d))) (q (q (w 0x251c2da88ad0796 0x1ee08a88c70032 0x256c679806114a9 0x1c043838c55062e) (w 0x21cc03b807b06ae 0x231c1c785e30076 0x351c4ab403b822a 0xd5a030c8ad008e)) (q (w 0x191203bc3170706 0x2e545f888771d0a 0x243c41488df17f2 0xedc44888ad126a) (w 0x214c07683cf11ea 0xf7443985b50192 0x644a38115118e 0x77c2b185e880f7)))) (q (q (q (w 0x1ea089c75f0e6a 0x231c01d895b0a66 0x32fc6c6407b822a 0x8643f08a29124a) (w 0x20a432c89570d3e 0x644a388ad121e 0x237c06488531122 0x1f845148cbe8403)) (q (w 0x11e6100895a8677 0x231c03d8bdd0076 0x2c4c193447f822a 0xa1402b8770864f) (w 0x2b5420944a19816 0x11fc2f4c95b0ac7 0x2f7446f803b1122 0xee08a88c700f6))) (q (q (w 0x1b1a03dc75f12b5 0xedc23fc8730b6a 0x28f410383510aa2 0x251c65d8891071e) (w 0x1c4c4ab869f0032 0x45446388ad0076 0xedc1ee847e8cb3 0x256c1e087de88ff)) (q (w 0x10dc30285ab14ea 0x189c05f89250872 0x81c6f480a50c5a 0x24d4414847f1586) (w 0x255c34f8019128e 0x231c456803b0e26 0x256a21cc659022a 0xcec492894f105e)))))) (q (q (q (q (q (w 0x10e444882191452 0x251c48788290cb2 0x1a7c06488530032 0x231c01d871312ae) (w 0x1b2232cc8ad022a 0x196446f803b0de6 0x196421c81268cb3 0xec38989570d3e)) (q (w 0xee08a88c7115a 0xf2c093c5b50c89 0x2f9c2f488de8873 0x11fc21c8c19046e) (w 0x255c389803b01b6 0x22b400c89471bde 0x30022f4c115118e 0x27b460c842b046e))) (q (q (w 0x251c06488531d52 0x1c4c01d80db0032 0x378a32cc115118e 0xe0c5f383fb0f7a) (w 0x256c2b1871b11be 0x1a5432c894f0e26 0x22b46f789570bd2 0x196608a88c71122)) (q (w 0x1ba412b8c350c91 0x14ac622876f099e 0x21cc2da8bf1176a 0xedc1e783dd11ea) (w 0x17a434d86a30cb2 0x243c414889110ee 0x644a388ad126a 0xec06d80c910a6)))) (q (q (q (w 0x256a2f4c115118e 0x3484381898714aa 0x1a7c4ab866b0c76 0xd2c1c788ad0d2a) (w 0x454463803b069e 0x19661278a3e869f 0x644a3834f08fd 0xd3e2f48115118e)) (q (w 0xd3c2f4838f082d 0x10e21a7c115118e 0x2a2c60c89570d3e 0x644a388ad0efe) (w 0xc641a7803b01b6 0x11fe08a88c7079e 0x256a2f4c59f1a39 0xa62363c34f0ca2))) (q (q (w 0xcec492867108ce 0x255c34f82191452 0x243c41486f50e26 0x214c00c8947115a) (w 0x231c448834f0192 0x237c3638479022a 0x32623f834f0bd2 0xc64177891112b5)) (q (w 0x454463847f079e 0xc9c4ad40c98192 0xf3c06483ef0b3e 0x3261a78115118e) (w 0x28941fd81131015 0x1844ad824b104e 0x9bc1368c190b6a 0x231c00c8947062e))))) (q (q (q (q (w 0x1cb41a7803b022a 0x22b406488f50782 0x1a7c514892480c3 0x1c4c36589570e4a) (w 0x22b444882010de6 0x231c1a78019128e 0x1a5421c40c9822a 0x1dfc30a8c190cca)) (q (w 0x22b4030895b0192 0x4544638019128e 0x661a7803b01b6 0x32430a86cd18d5) (w 0x256c12586511916 0xde2030c019069e 0x18418b859f0c7a 0xd3c08a88c70032))) (q (q (w 0xd3c1c784788033 0x231c1c1803b0692 0xd5a00cc019022a 0xfc201dc317070a) (w 0x3acc56240618142 0x44e3378cec8193 0x1c08680851bc1 0x1fc4b9895a822b)) (q (w 0x8e4206820185aa 0xa6600c83df071e 0xe3c46383bd0739 0xc34396829d082e) (w 0x641ef8b4d11be 0xf7c10042d587ca 0x2fa2100c2d50032 0xb5414c88c7040e)))) (q (q (q (w 0xbcc36c42018402 0x8ec357866b05ae 0x93c14e82fa8533 0xb561868367073a) (w 0x641ef82010825 0xbce589895a8403 0x256a100c20111ea 0xd2600c833b968a)) (q (w 0x24a21a7c7351785 0x13fa206c8c71896 0xf6c4c444798992 0x644b9840d08ff) (w 0xd2447a820110e6 0x93c4fd440d92b6 0x19c46f83e50526 0x214c1ca840714b6))) (q (q (w 0x23d410088731896 0x806206895b0692 0x641008d65118d 0xa6c36a80bc8403) (w 0x103620b806705a6 0x81c11c8be9118d 0xd2447a80190402 0x1265a980488403)) (q (w 0x16d41e480f915c9 0x2db22f4c9470993 0x1a5c1ec86d904a6 0x14bc32284bf0d2a) (w 0x353471843d98c06 0xf6412586651b7a 0x20a44ab8a8d129e 0x8044488935121e))))))))) (q (q (q (q (q (q (q (q (w 0x211a1ecc95b0032 0x9143578c57137e 0xf6600c83db07b2 0x32ac2b1c56311bd) (w 0x224438982450e7a 0x256c00c83db0402 0x224460685628c7b 0x256c00c83db0402)) (q (w 0x2e605c84788ac7 0x158c233824b0dba 0x158c417447992b6 0x80453f8431124a) (w 0x3b4546894f12b6 0x18f631e89570b6a 0x1d2c34a847905b9 0x92c00688f50e5a))) (q (q (w 0x253c31e82070ac6 0xf6c4ad83d9151a 0x16d40ce801901da 0x11e61c8841687b3) (w 0x18f600c856387b6 0x17a446383d910a6 0x1adc71e43d9928e 0x237c4a78259001a)) (q (w 0x103c0768383151a 0x1cdc1fa885318e6 0xf0c47a895b08f2 0x17a446383d9076e) (w 0x251c10088910b6a 0x21cc56a896e87b3 0x804448801907b2 0x641fd896e8bd3)))) (q (q (q (w 0x19c42f488de8ce3 0x17a64ad83d910e6 0xbce1ec82f310e5 0x1cf44ab8c25180d) (w 0x237c1cb80ab061a 0x104c1f283fb12e6 0x24d4487895b082e 0x214c62682011122)) (q (w 0x17a400c82b907b2 0xbce4a382f311ea 0x1d62338cabb10e5 0x2c1c0808ec703b6) (w 0xffc4b98ab315a6 0x19441258b130826 0x19c4463895b02a6 0x251c00c82b9189a))) (q (q (w 0x17a417983d910e6 0xf661e8841685e7 0x1c441e888850389 0xbcc00c80291cca) (w 0x1aac52682d68bd3 0x17a47598e53055e 0x39122f4c2f30032 0x105a338c715023e)) (q (w 0x1b1e00c82b9189a 0x1b1c364c3c91325 0x804448832b072e 0x90c62a46c791be) (w 0x1c5400c835106aa 0x174c03d46f785e6 0xf9437686b70aae 0x4d4272836b135a))))) (q (q (q (q (w 0x8044488259129e 0x81c314407b90a6 0x10ac2238c55196a 0x180c00c87150a9a) (w 0x237c03d85730a22 0x231a390c2f312ae 0x1b1e4ab87210d8e 0x23d2390c6f11971)) (q (w 0x224410e8b4517d2 0x1dbe4ad80190402 0x1b1c3b7863d118d 0xfbc4d0463d92ae) (w 0x8745f446c78032 0x1b1c47a82011122 0xc5c1ed83548d8f 0x231a3b7c7150706))) (q (q (w 0x6431e876f0d8e 0x23d231ec95705e6 0xf241de88731716 0x1b1e19b82f30032) (w 0x224446387a1843a 0x18f406d89570402 0xe0c1ed8c608f7b 0x1fbe17980190e2a)) (q (w 0x28023dec63d0f7a 0x202e100889101b6 0x32846c786b11501 0x256c38d80050a2e) (w 0x8cc5b78b670ae6 0x39ac085807b18aa 0x1c541ed8117023e 0x1ef446f880b118e)))) (q (q (q (w 0x18f44ab82f30032 0x8043d08890800b 0xeea03dc0db12ae 0x96410f8e3f05c6) (w 0x1743f788df079a 0x39ac439885303d6 0x1ec463811d022e 0xbcc49a890f01b6)) (q (w 0x255c30182011122 0x102203dc005124a 0xf6c20984ff15aa 0x81c6a686df1582) (w 0x237c5c08a690d6e 0x1c5403d89570032 0x804448805d05e6 0x214c3b78005124a))) (q (q (w 0x8042d3807b0032 0x642b182f3000a 0x29a42358bbe80f7 0x191c547895a843f) (w 0x237c5f488f508d6 0x8743018629043e 0x14492807b118e 0x13fe100889112ae)) (q (w 0x1af420284f51b1d 0x25f42c4895b0e6e 0x253c5f588531852 0x1b8435b864708b2) (w 0x13fc14182530db2 0x1a7434b821f11be 0x349c31488f50d2a 0x231c10e8be90e7e)))))) (q (q (q (q (q (w 0x243c41485a700f6 0x80444882f3126a 0x12c49289570c06 0x15fc4e94005800a) (w 0x64c6c7407b888a 0x1b8427d84f113ee 0x91c5f488f507a2 0x1c0c30988c7040e)) (q (w 0xfc462b85c9148e 0x643578669088a 0x326a0c9c2f30e22 0x1b743bd86b70266) (w 0xa1c14182df016a 0x4ce274805d08b2 0x59c43981e709d9 0x1ebc06d8e650f96))) (q (q (w 0x2424600843b18be 0x10ac0998207004a 0x1742398471096e 0x24d441488530b0a) (w 0x64357861d0a3e 0x249422c82f30e22 0x154c10088910326 0x18045be4133800a)) (q (w 0x11c4274842b1212 0x6435782f308e6 0x140c9892508b2 0x10ac6c5846e843f) (w 0x193430086b71212 0x6435782f31542 0x140c9892508b2 0x224413e821e85bf)))) (q (q (q (w 0x10fa10fc2df0402 0x1dec3ba84930fb6 0x326c3748c0303a6 0x13a454f84590c8e) (w 0x6435789351052 0x95c0028193124a 0x256a202c2011122 0x300c2e984ff8eb2)) (q (w 0x145e0028193124a 0xcbc46383870205 0xb741db85170dda 0x191c35b86dd0172) (w 0x2ddc30087030e16 0x6435789091802 0x249422c82f30e22 0x237c09980050326))) (q (q (w 0x80444882df04b2 0x2bc2024103843e 0xb7c081842b08de 0x140c9892508b2) (w 0x5046cf895a8207 0x2244127825911be 0xf2407f421f8402 0x182c02a832f0666)) (q (w 0x87c55082830dd6 0x5c5f480bf11ea 0x2f941238235118e 0x4cc0ac8103040e) (w 0x243c4148193124a 0x80444880190572 0x1430e82f30a3e 0x36451a8a408207))))) (q (q (q (q (w 0x50c08287010e36 0x4ce2ba85110a32 0x36f46e68b2b1b11 0x1f4411a87111802) (w 0x26ec35e8eb08287 0x1c44600871b0286 0x256c30982350d5e 0x15d45228133002e)) (q (w 0x253c28880050032 0x4ce02582f30206 0x193423986b71b15 0x17400c80050d5e) (w 0x2244234813310a6 0x180432541438402 0xbcc0a1892507e2 0x50e00280190d5e))) (q (q (w 0x1bc68b802b00f5 0x19a422283f10916 0x1c445bb8d7c80f7 0x32a44e241938a22) (w 0x36d40a6421f85e6 0x293c2a58a2d0e1e 0x58c46f80db0e46 0x1bac10f812b06d6)) (q (w 0x1b8435b862f0c92 0x113c23a84e90dba 0xa0c10381930856 0x2494099885300ba) (w 0x1c4400c86af00f6 0x115c179894f0a22 0x224400281030286 0xbdc4de407b8402)))) (q (q (q (w 0x1b7434689e1012e 0x13a46d9870f002e 0x237c23a8a4f0296 0xdac215844f0a7a) (w 0x1abc30086eb1212 0x81c28887110032 0x4ac0b180db0506 0x15d4429805d000a)) (q (w 0x15cc49282011122 0x40c4a782f300f6 0x242438184fe8267 0x1b7427484750856) (w 0x158409986490d6e 0xa0c10380190d5e 0x15d4429805d000a 0xbcc03d8573124a))) (q (q (w 0x8044488103129e 0x18442e88b7e8267 0x11d42158909158a 0x6435786dd09d2) (w 0x214c02e82f30e22 0x53649282011122 0x293c0c9cdb312b5 0x237c484844f0a7a)) (q (w 0x1adc32489ad0c02 0x1abc0b180db029a 0xa0c10387110032 0x24942ba885300ba) (w 0x4cc2b7807b0ae6 0x2244002814308ae 0x40c4a785110402 0x12e43a5421f85e6))))))) (q (q (q (q (q (q (w 0x8ac276832d0976 0x843b187970f92 0x315465a42478182 0x17a443942df8032) (w 0x2aa41db83c911ea 0x91c16f88c70662 0x113c2a08475016a 0x1b8c30589090856)) (q (w 0x243c41486010dd6 0x64357861d0572 0xa0c1038e3f0e22 0x15d4429805d000a) (w 0xbcc03d8573124a 0x8044488103129e 0x21cc49b88c6848f 0x71c7328e6b0ee2))) (q (q (w 0x59c60083b70162 0x2e406d854105ba 0xb8c35b86dd029a 0x15bc10f82470c92) (w 0x24d448788290266 0x144438880190d5e 0x81c71f814308ae 0x214c02e80050506)) (q (w 0x1ec2b989250aea 0x2244081894f05e6 0x40c4a78ca90402 0x58c0e3877080f7) (w 0x3ac49b8bf102ce 0x18bc0c941338792 0x1c4400c86af0dc2 0x293c4a787230a22)))) (q (q (q (w 0x13a446f82f3089e 0x10ac23a853d0a82 0x253c1798573124a 0x2b143088eb28287) (w 0x2aa410380db1212 0x1c4400c86af17d2 0x2844064414d85e6 0x23d4014831f1cca)) (q (w 0x4cc4398143029a 0x20a42b9857510a6 0x224400c8935121e 0xbcc28887110402) (w 0x3264a788df0e46 0x4ac0a4816310a5 0x2aa447a895b1b3e 0xbcc288854d01b6))) (q (q (w 0x184c3c88db68287 0x5c43980db046a 0x4ac0a5813302c6 0x12c5f589c510a6) (w 0x20a42278445149e 0x1c4400c8935121e 0x1c8c12782f30a22 0x964064894f11be)) (q (w 0x804448807b04ae 0x3240a180050206 0x93c179894f0e22 0x1ec12c88df04ae) (w 0x80444880050206 0x231c1228caa802f 0xbcc3888019002e 0x1403d825911be))))) (q (q (q (q (w 0x214a00bc2011122 0x15cc2ba892500ba 0x32617982011122 0x315c06d86c7118d) (w 0xbcc33484451a2e 0x214a099c0190d5e 0x2494025805d17d6 0x5c13e80c90266)) (q (w 0x14081894f05e6 0x224403d825911be 0x19944ad40058402 0x6400286af008e) (w 0x1ee2788836802f 0x1b7405c83db05b9 0x1c3c6e686b100f6 0x1c5412586510d66))) (q (q (w 0x1430b811f18aa 0x231c00c8e6b0466 0x1ee4ad82f31a9e 0x1ee03d834911e9) (w 0x647598edb1671 0x24fc2c240b985e6 0x3b0c06b8d330d22 0x6540cd89a705b6)) (q (w 0x2e40ec86a9100e 0x7140de8eb30b7e 0x1ec00b800505e6 0x32600c896f07be) (w 0x1fc46080b91589 0x1ec00b82f30192 0x396c56240c98032 0xbcc06486531d66)))) (q (q (q (w 0xf7c03d8017000a 0x92c4ad40c98032 0xef447a40d7800a 0x8044488b8f1326) (w 0x40e00c801712ae 0xb6c08a81f70499 0x1aa440389a700fe 0x35c0818eb30172)) (q (w 0xe441c588c711be 0xf7c4b784170192 0x141798201033a 0xcba05cc019002e) (w 0x35e10e80c9860e 0x80400b89571122 0x253a081c8730786 0x174455185cd1b7a))) (q (q (w 0xc34002895b0496 0xe4446f8853168e 0x231c1ed8c0d0dee 0x40e00c807b0206) (w 0x64081833b11e9 0x2ac4b941038172 0xf94551895b0f0a 0x2e545fc84710826)) (q (w 0xf6c3b788df061a 0xbcc47a8c4b118e 0x21cc00c807b000a 0x804448885300ba) (w 0x2494562842b0676 0x1ec08180b90032 0x1b2446f410385e6 0x22441c8838b118e)))))) (q (q (q (q (q (w 0x45600b89570402 0x105c1ed80d7118d 0x4541ec88f50786 0x6405c88730206) (w 0x80400b89571122 0x2fa43ef895a8173 0x5c4ab821d000a 0x153206bc2011122)) (q (w 0x35c05c410388ee 0x45640f82f481af 0x45432f847b0205 0x256c12586510d66) (w 0x35c46383db0dee 0x80400c80b908ce 0x6603d800505e6 0xfd447a8ea5152d))) (q (q (w 0x144ad8c73104e 0x1c54463821d0de6 0x5c4ab82f30032 0x191a002c2011122) (w 0x250200bc4db09be 0x13dc246809f15da 0x66335858100da 0x1ee1de8b1311d9)) (q (w 0x1ee03d83c910d5 0x1d9c13e8779007d 0x2ebc72484730042 0x24b4197864d0662) (w 0x300c498871b1526 0x136c26c804b123e 0x23c40d84dd09be 0x182c37486eb1202)))) (q (q (q (w 0xfe00b894100f6 0x212c00c89a51111 0x229403d86eb175e 0x24e44a0803f0d72) (w 0x27a00cc0170c06 0x644968a2315da 0x5c3018939007e 0x5a00cc0051282)) (q (w 0x11ba01fc5550dd2 0x1ee26d84d90862 0x11ca05cc1290875 0x365c6e740d780ba) (w 0x51c0228edf19aa 0x144432185dd1482 0x52452040459262 0x14444a085dd008a))) (q (q (w 0x5ba022c0191262 0x2e2081c33301b6 0x4ac081821d0416 0x15542ad86ed0a16) (w 0x147c002857d008a 0x124440d84dd09b6 0x1c1441540459202 0x52455f88d68207)) (q (w 0x9f40818a410256 0x40e2ee85790032 0x2fa447687371055 0x1400c89410206) (w 0x154022892d1d22 0x212c239846f009e 0x11a426d84d901ae 0x118c6de8012808b))))) (q (q (q (q (w 0x356c3af40558d5a 0x25dc4b9824b0762 0x6430a89410496 0x14022888908d2) (w 0x4c00587c4808b 0x15ec0024103802a 0x4ce2be8004822b 0x120a1c5ef0009)) (q (w 0x13bc00241478b86 0x5362e280048297 0x120c9c5c10009 0x177400241c789e6) (w 0x87e2ec80048403 0x1211ac5db0009 0x177c00242478bc2 0xb6e2f88004849b))) (q (q (w 0x1216fc4f70009 0x13f400242f389f2 0xc7e2fa800485eb 0x12199c5f30009) (w 0x15dc002433b8b02 0x10162bc80048693 0x1223bc5710009 0x16f4002447b8b76)) (q (w 0x13b62eb80048977 0x12277c5ff0009 0x17e400244f38bee 0x13e62fd800489ef) (w 0x2d3a002c5fd0009 0xe6477544fd8cd6 0x13c62788e9889ff 0xc9a28bc3951c71)))) (q (q (q (w 0xe54024432787ea 0x14662528e6c8093 0x19920f9c21103e5 0xcec277453d808e) (w 0x15c616f86e08ac3 0xfe26e84db007d 0x15de38d82011855 0x1f14081831b13a9)) (q (w 0x47c085819308f6 0x34ba2bcc54d0a8e 0x121411f8249022e 0x111432b891d0916) (w 0x122e25981151396 0x2222259c42b0af1 0x250402e88d71302 0xfc2ad8473026a))) (q (q (w 0x24c4425891f08c6 0x136423b8133022a 0x25022bcc4dd09b6 0x155423785010966) (w 0x1c5426e84db09b2 0x25ca259c045117e 0x15f63af857b85ea 0x16060e3819309e5)) (q (w 0x29722c2c51118ed 0x180c00b45bb88f6 0x16f623d84f6802f 0x194438d803f1261) (w 0x25042de81031856 0x1f122bcc5790b02 0x136406b45c1846e 0xfc35d45c389b6)))))))) (q (q (q (q (q (q (w 0x2504100893108c6 0x151a2e2c57908d2 0x110a2e6c5990b42 0x1734081819313b2) (w 0x4542228669148e 0x171448f45cd8e22 0x13ba2e2c5790b9a 0x119c2ddc2df0b76)) (q (w 0x24e426f84db153a 0x5c25945cd8b8a 0x171449c85cd123e 0x260446b40179262) (w 0x22242ad81351282 0x212c48f803f0b86 0x5c09981150abe 0x15e426e84db1262))) (q (q (w 0xfe1008940802f 0x121200bc579002e 0x13b423086fb164e 0x2562259c2df022a) (w 0x144c2138b270ca6 0x15e622386ff0a2a 0x34222e2c42b08dd 0xb7c32f45cd847e)) (q (w 0xa522ecc9410baf 0x176e307823f04da 0x92c35d8c751de1 0x8fc5cc863b1282) (w 0x1c4c00b80a10c1e 0x176448f8045117e 0x170612485c08bbb 0x17042efc0470c7d)))) (q (q (q (w 0x1014100842b15de 0x212c3288e9108de 0x136c26c85c31282 0x1c4c00b892d0142) (w 0x17744448045117e 0x1212022c5d9123e 0x1d7a2e0c4610692 0x1b722eec3ff048e)) (q (w 0x136c23745e18496 0x247c00b892d0862 0x136402289390bb2 0x123467f8cde808b) (w 0x13661798004891b 0x1cd4081814b0009 0xd244a0875d0e66 0x1b4a081c9410e36))) (q (q (w 0x176602284df09b6 0x136408189731281 0x93c32641038692 0x22fc26f84db16ae) (w 0x11403d8c130032 0x125c0488017125a 0x126404780930922 0x235c2028b608033)) (q (w 0x22242e185d91096 0x40c48f804b0032 0x136c652803f008a 0x5e00b892d09ba) (w 0x3a6a00cc23f13b9 0x14ec6e6870f0ea6 0x289c31f8b99099a 0x9e418d85e30c26))))) (q (q (q (q (w 0xfec1c789c7052a 0x8fc389897307fa 0x14bc34a8bf4807f 0x33c2022c5b50872) (w 0xf0c093407b8b42 0x24603f89f6811f 0x24e37583631541 0x40e37583630c95)) (q (w 0x20e2093c19d0241 0x4ea14ac86f175e 0x118a09dc041039a 0xd8e497826d150a) (w 0x9d2248c1c709dd 0x5c51d427583ea 0x126600b8aaa892f 0x2ee226dc0171561))) (q (q (w 0x5c3b844dd802e 0x14ee00b87c089bf 0x2522d0c0171741 0x5c3c04095802e) (w 0x176600b87748b87 0x1efa2f4c0170f8d 0x5c3b245ef802e 0x127e00b849e8be3)) (q (w 0x1eaa2dcc0170b71 0x5c4e445f3802e 0x17de00b8c068beb 0x310a2fcc01716a1) (w 0x5c3c345fb802e 0x17fe00b89828bfb 0x2f5a307c01719d1 0x5c3024629802e)))) (q (q (q (w 0x4fe00b813e8c0b 0x361a317c0171c99 0x5c741463d802e 0x197e00b897c8caf) (w 0x330a348c0171ce1 0x5c26746b3802e 0x142600b8508899f 0xeea35cc0171425)) (q (w 0x5c25043bb802e 0x64c23d85ea802f 0x92c35380548943 0x156050853d13ae) (w 0x3492363c65117dd 0x64c30f847b0d4e 0x1476329851c8c3f 0x1b4e18b859f0e1d))) (q (q (w 0x12ca37bc3dd1755 0x190c2308a0f08ce 0xb7c00244b38a22 0x64c23d8d248e7f) (w 0x111450f8a470ecb 0x144c23d89628edf 0x1c446a18d988ee3 0x233438984428eeb)) (q (w 0x13bc2cc81531a4a 0x17023bdc2df000a 0x119c1a48461091a 0x313c459446185be) (w 0x187c3bd894c891b 0x13bc23380a10a3a 0x166452e461f85be 0x36fc55a477b800a)))))) (q (q (q (w 0x1c541c88d3302ee 0x14743b24781822e 0x1b623c2c04709de 0x5c235fc0a90d7e) (w 0x5123c3c1170722 0xcec30f41458132 0x7de0fb8b168c3f 0x127c32f860d0189)) (q (w 0x1a9c35688a0818b 0x1c6c100875c893f 0x15c633785708c1b 0x10322bec6d10af9) (w 0xa4a206c973072a 0x116468c824f193e 0x1b742328bc08f23 0x3b8420682930c2a))) (w 0x3bb44b98067040e 0xf6c46183b706ba 0x206c41707b2 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,2150098839976533167854894152990724),(2,14899937488),(5,128657491853445),(6,140203706212539),(7,1144050109400924263),(9,128657491853459),(10,128657491853475),(11,89843684283268340711779820202187607392262),(12,815244452360388652),(14,26391030841349),(19,3726571090403085459461),(20,102815948365981),(24,529893349174646373061598748805),(29,9002835366219215044756),(30,89070240825351),(31,631419546182591199390643593319),(34,604183956225704701319283187732),(35,15638241382),(36,100616656592998),(37,13423403111),(38,819747502366670951),(42,5172588922327787064868608576479334),(45,360328106927792145),(47,11953868503918762827780),(48,1062975420436652134),(50,8449545644995675234437),(55,574473397201542202150809305240),(56,900803498022609028),(57,900812294115631236),(58,900812294652502148),(59,1098978926540390548),(60,8043699253277296402579),(61,9076897086833958805682),(62,66800715541046731430125701),(71,486435492959854612),(72,860290344776081549),(73,3800421132487614685207),(74,1823983139865886726),(75,1144045712696524903),(78,3136212235147154759699),(79,14362927207),(80,15369789542),(82,486444290798067748),(83,30239120105491),(84,11678236816),(86,22542538801169),(87,40136872591377),(92,2028448957263903506897302731145220),(98,1360489753783627899612408929167579705587580932),(100,32989308690468),(103,122608030015637),(104,117658147291287),(105,963870387829194903),(107,360328107062009881),(108,7859114700806403817619),(127,1703885825068828578298268649308164),(129,463909248217538583),(135,959366238378991773),(137,905324691513966745),(138,14564368585),(140,1144013822027341973),(146,3800421126440300650521),(147,6641512495602214141981),(148,11990680904179520684036),(153,14564368537),(157,163424406938735201178414628868),(158,84023517550922875531362322),(159,25993897577256564964868112),(161,14967087321),(162,65289373785582407280484505),(163,14832803997),(165,14027432137),(166,14832738461),(167,819742003801809042),(168,963857191877664914),(169,14831755317),(170,963870386419859607),(171,963870386419851410),(181,8634058123377506631851),(185,65289853472984818926297241),(194,10662623415065137864722),(201,14832804045),(202,15772442726),(216,302090315028092314434369003546),(217,135805726416998),(220,105014568083506),(227,1712333),(228,34636696854536),(235,98967589724219),(237,122608030015634),(249,30527553908795554704728099),(251,108313372303506),(255,75566940623001156505100451),(256,17114587351),(271,17114587355),(282,14967070879),(286,815242252061605928),(288,201218077835327),(291,17114587295),(293,17114718310),(294,14967038111),(303,10846928735012546469922),(304,10847144907794660253730),(307,92919941062758),(309,9408884436961980653670),(310,100616656707686),(311,100616522457190),(312,100617059360870),(313,819750800968704162),(314,783718705347731559),(315,9076870068534930620518),(316,819750800901554279),(323,328789163828871193),(330,64078824508306475905859612),(332,1031427680506323113),(336,9076870068534930358374),(344,76775497462688418335514727),(345,5172593861695974921981642996424851),(350,274744319032999944),(351,1062977060307763208),(352,4021719004379605180441),(354,9408303396187145691161),(356,382836206641291283),(358,1067481769849749549),(362,589316889133182604779551416375),(365,14967087313),(367,1712329),(369,56631425900591),(375,100067035119783),(377,14027399313),(378,1712273),(380,1144045712696664167),(399,14832836817),(400,74356833941526190025367704),(402,32439150084125),(403,1148553157527691436),(404,5071211541165355067697820354396340),(409,14967054545),(410,486435492557258781),(413,14564270233),(418,12482740282),(420,14564384969),(423,1148553159607959696),(424,846777897163456660),(429,463904850171019305),(433,69218382699329952165290086),(439,1071984267951915110),(443,855785096552431766),(446,10967368335828140919577987365352816644),(447,1053962173263609884),(448,77077802506396241289207878),(466,4501271291104506142743),(467,8707921652069984215180),(469,855787295844155546),(472,1148545461617410150),(474,619035913110464153747476168850),(476,32439150157865),(477,1338775221149233074594139678507012),(479,9408897945562712072370),(482,454892702442692628),(486,3800358072196287201305),(490,851283137400242204),(492,12550865069),(496,815246651652546713),(499,959366236768223379),(504,1062975421309165769),(507,1062975419295539364),(513,9076870065234516426854),(514,14564384921),(515,17114259625),(516,1144019321196298385),(518,42373970104074172200438619372213927991),(524,89070240825411),(527,25692736069540179337207812),(529,108312768168068),(530,109412279795844),(531,116009349562500),(532,124805442584708),(537,3136275280045185146885),(540,486435492020330516),(541,11953940565911115702276),(542,11953940561512800755716),(543,192420910940190),(544,631423777164777504350945214654),(545,1099004218328064201),(550,3726656667043953483817),(552,116561655931021),(553,1026932878649892996),(554,125358554259597),(557,179226167279687),(558,179227241021511),(559,179227241136199),(560,1026938926769184870),(561,14362935495),(562,100067035111527),(563,15638012006),(566,3984951637365133746185),(571,14564384981),(572,12617949337),(573,14832853205),(574,74357535088955371765809255),(575,104465752760489),(580,860244157636468777),(581,1031441426146566246),(582,139650326241324),(584,14765719757),(587,2089303610692521377466390006595588),(588,163424709612943488351884935172),(591,1067479020399657044),(592,1053963823135244342),(593,112710814679172),(596,959370087005331604),(597,117110270763165),(598,120407396073604),(599,129203489095812),(601,118211795820646),(605,14832853149),(608,55531578957860),(612,5704687645),(613,524947030216845904905766076548),(615,2150158270166174178968100162125830),(620,122060287844497),(621,31133492715769044853112836),(622,1338775221149491351533018375421956),(623,1783450743219552262),(624,99517413531796),(625,846776247089668117),(626,463904850170945558),(627,238715522013962260),(630,14967070935),(631,14765719760),(632,130857253314761),(633,122060556402896),(635,14899970264),(636,14899970256),(638,125907236135081),(639,98966515982395),(644,2150185511496905399620082029608964),(647,14647120165776485146642),(651,972870438513442961),(652,73753109117679898526916813),(653,75566940623001157109194899),(654,1058473471150522470),(665,17114259637),(669,1783483732595408962),(670,140203572109414),(676,990910679573102740),(680,828761848245624980),(686,140204511060070),(687,122610110759111),(688,120960239345817),(689,12148121753),(691,8191327264457341788313),(693,110513200898150),(694,495452590168531017),(696,15839338665),(699,17114685655),(700,70125556800993927917543526),(701,17114472639),(702,140203639161041),(704,122060287942861),(706,604183656060523896177241456840),(707,9002871395016837988500),(709,51133398310982),(712,454910296507916324),(715,51683154108442),(719,16577388646),(720,163424709428498565612926271492),(721,1144052309028421790),(723,1049464070926041191),(732,32039965719555534158839836),(733,127557846081737),(734,122060489294037),(736,8560257638483816382566),(737,1805968741356404742),(738,108307264643142),(740,1044961020786090148),(741,846776797584752792),(742,73752924434039987212853395),(744,15973720269),(746,201218077835310),(747,17114407014),(748,1841997538375368710),(749,8449437548707872841830),(750,17114710175),(751,9003042556542897651814),(752,140203571937382),(753,1098977826223448212),(754,47834460495901),(755,125909316288644),(756,1837526928123854914),(757,1053962173263822902),(758,1144036915530088606),(759,1769972933713297474),(760,1751958535203815490),(761,32947139744651717296799788),(762,262470491963644309505084358662),(763,163426825565241273669977767940),(764,1697249090063535570950),(765,14610105065593773359110),(766,2324550987356571828230),(767,163424709428498568361369796612),(770,30529029805961730265759748),(774,140204511518910),(775,8221794228148720679760861250675234560308156694534),(778,15637749862),(779,15235047526),(781,1067478471247413351),(783,1144040212923621478),(788,262473817026188621641226010630),(791,3173083200348500451344),(793,9408884417720124383335),(798,255035597656455968619560566788),(801,16577650790),(802,486439342995636244),(807,128106460668006),(808,17114783846),(809,16040943718),(810,16040452198),(811,250091091570799508456984330244),(812,1044934630695010343),(813,9002835366218879410324),(814,77078245471463234409357414),(815,262470491963644302907209203716),(816,1148547113166618726),(817,1071967224515027046),(818,140203572133990),(819,9003074083390160969830),(822,69218973125754596474896553),(824,959369537115234437),(830,2251510887994791519974630409420804),(832,36876296268389996135145517),(839,8117553784117240504468),(840,1837528577391214637),(857,2048733842747596854597500652273668),(860,1480779325776148022475750358810628),(861,140203102093414),(863,1062978720246251664),(864,9408870921217980743782),(865,1099008066819752038),(867,140204511576166),(868,454893802491289629),(869,140204511191142),(870,1108014716520022118),(873,75566866754951270469378150),(891,1098979476296147091),(893,129207046316134),(908,69218936178212807294337126),(911,855784545454309478),(912,1112507869512106132),(914,1148555357423255654),(920,409874299294556180),(924,1049431629158457380),(926,125906229502054),(927,14899937481),(934,1148555909528281296),(943,140203706269886),(944,936841641494454412),(945,14351864145614343290884),(946,139653682012373),(947,14499438098204019703812),(948,1825580282690812405835944039596036),(949,14647012050793696116740),(950,14794586003383372529668),(951,76775792601597944916517065),(952,1031444725688344777),(953,2150187987981889525463080228667396),(954,8560320698775345209508),(955,9777071615334374490116),(957,1044956624082043081),(958,102815881207852),(959,99517145047142),(960,68916741670855888258637977),(961,15053020601789300105250),(962,9371977432520671756390),(963,972894629648343190),(967,130857454665837),(968,455613017623894641715037470793),(970,118779397026608461018873860),(975,1819481190579929104),(979,1098981125765111972),(982,1031448573777617060),(984,3252549),(987,3252551),(988,3285319),(993,216197523877076997),(998,1053962173263970376),(999,774708206148550700),(1001,215510655123486),(1003,4501275802401922957338),(1004,756693807639068712),(1006,139648849559684),(1008,59380406312996),(1012,729668911339962396),(1013,4095654591214802567174),(1016,963859390498111574),(1017,954852191243370580),(1019,1108014714238320742),(1021,810737003167514676),(1023,9076829517442761146470),(1025,140203102175334),(1027,129205167038566),(1031,1148555360376570046),(1032,819744202422255670),(1033,729666712316706840),(1034,74357387343840704529055846),(1038,549711573879821040705686708372),(1041,65893393955512056905269388),(1048,9003002018100078125204),(1049,75566313294082264026914918),(1062,9261373532570748764310),(1067,9003074085041038983270),(1075,73752592523240602864861316),(1078,140203504681062),(1083,6107602964),(1098,454896551270391844),(1104,1053962173800874068),(1107,1053962173263740972),(1112,140201222611046),(1117,34088551882774),(1120,125357748953229),(1125,129757741711529),(1129,8412471988114417819676),(1132,99516809453721),(1137,55528894341156),(1143,7859263336088862007444),(1148,5071211524843159262822410688315495),(1151,990909029164671124),(1153,1130522268021661844),(1156,8707894651364685938852),(1158,936841640957542533),(1162,9003078578194030895252),(1163,8560320675682312200325),(1164,119988322805685195720671236),(1177,34088820334630),(1179,119988322837214792702468102),(1181,486444288650321940),(1182,959370086871089305),(1183,75566866754954021261688934),(1185,619040748739955635969471062170),(1189,454896551404675117),(1193,17114579119),(1198,1108014716520284262),(1200,73752850809212523366490214),(1202,423386197889835030),(1203,54429986775078),(1204,495452588020785193),(1205,68916151253383460843855930),(1206,529893348694783285178199670809),(1207,12752101533),(1208,12819292304),(1209,17114325136),(1210,15089733908562725355524),(1212,8560284664479895593158),(1213,129207449059484),(1215,32989040254996),(1220,104466222588073),(1221,1148545463496261734),(1222,8707894628272794050705),(1223,71335257280268613583216780),(1224,8744815141316982169778),(1225,454896551404675113),(1227,77078097897524390775898214),(1228,130300315926588),(1229,110511187435660),(1230,454893802491322397),(1231,55528894382125),(1232,12752216237),(1233,18112881625598445728196437345271070724),(1234,270245118056177705),(1235,1062944630822379665),(1236,1507389),(1237,1049448671051579432),(1238,495452587550883862),(1239,7859159751647963676829),(1240,47834460299284),(1241,12752167065),(1242,120409074065540),(1243,9003002018649833939091),(1245,9076798002144061595846),(1246,8449410519962276364451),(1248,495452590436704297),(1249,959370087072440467),(1250,9076770979996407218326),(1254,9003056068991047205027),(1255,1049449226176331828),(1256,1148542163082330214),(1261,56631627382820),(1263,1148542163082354790),(1265,30240126771220),(1266,1098981675319369875),(1267,9002857885867424555155),(1268,30240126771225),(1269,8560190070743765426328),(1270,47834460618772),(1271,9003002020299303198868),(1272,1031427681110368419),(1273,9002857885867424686243),(1274,1031425481348817032),(1275,12819325072),(1276,56825896861039181792673924),(1277,34088551882790),(1278,12349513885),(1279,140204511707319),(1280,454893802491289620),(1281,8560077473055761522824),(1283,9002984002600916123795),(1284,905332389907341457),(1285,905323042515001497),(1286,9002857884217620324500),(1290,1062952328544755875),(1291,118210050842777),(1292,1044936279962443912),(1293,12027741054104078958627),(1294,1022438076189417620),(1296,77078097798434753948926102),(1298,1148519072331612310),(1300,3984951630217771065385),(1302,9076793500193768792262),(1303,140203303501999),(1304,3726625148993857298457),(1305,51682885672982),(1307,61030076817476),(1308,761192459732680849),(1310,59380540940324),(1312,8191327264458147430550),(1313,270245118056046617),(1314,8449581680390569140357),(1315,1099007517265797316),(1316,75566940622974765004636292),(1317,69218973125745250625945748),(1319,108314177724548),(1320,414379000178384921),(1323,9003002020299101339717),(1324,73752924596188818204934349),(1325,12752068761),(1326,8560284665580145475785),(1327,29140413947940),(1328,1126003273486491802),(1329,382838957232390169),(1330,12752183449),(1331,12550856857),(1332,463901000940683272),(1333,463901001410486308),(1334,12214222855),(1335,56826376494404445089841292),(1336,270248416792387625),(1337,139652541112473),(1338,486444291267723300),(1339,8707786544080223502493),(1340,15570960495),(1341,328785314934104084),(1342,454914145604149268),(1345,270246217769000985),(1347,7932928714643804110992),(1348,8449455562006669402260),(1350,50583374045204),(1352,46732801187860),(1356,1507391),(1357,123615100264523036400721926),(1358,60480052568134),(1359,15839395951),(1360,463924643527991334),(1361,391847256133091353),(1362,50583239548948),(1363,414377898519330836),(1364,3959857172),(1366,30240126902308),(1370,65289853454972069885542548),(1371,139653614477412),(1372,65289853454974268908798100),(1373,12147990681),(1374,1112510068736827588),(1375,30240126844950),(1376,9002853380617992962196),(1377,846776247090708628),(1379,129758144364715),(1380,995381289220677764),(1381,65289927187899670831767700),(1383,247711724743057416),(1384,105007051849766),(1387,8117414171977022865555),(1388,131403183644834),(1389,1144045712361414830),(1390,7416419880579332604062),(1391,486444289657053225),(1392,73752592536779443454517410),(1393,12752183465),(1394,414377898989232148),(1395,4501460464280766095389),(1396,7416419875631530279070),(1397,454900949786730532),(1400,12550856873),(1401,17114267831),(1402,140200014848153),(1403,74355948497810652570968233),(1404,17114259609),(1405,9003074083391570256068),(1406,12752216221),(1407,47834460635158),(1408,16949563708187679802494784191038799876),(1409,414379000178581533),(1410,73752592536779443454361757),(1411,130855642439825),(1412,972888033719558289),(1413,9224480056517621768355),(1414,247727119583649812),(1415,270246217769132073),(1416,7010591510957521100953),(1417,17114292381),(1418,1026913077574344741),(1419,108312969625746),(1420,4482947375374922244462996266098833),(1421,486439341317857316),(1422,828718959976398889),(1423,851283146124476444),(1424,6789226077372994969736),(1425,7969961814929762885780),(1426,454910297178931221),(1427,1053962173867958469),(1428,140203504828589),(1430,990909028157857932),(1431,83016819294246),(1432,1031440325292630162),(1433,391826912818913288),(1434,12617851033),(1435,12617965721),(1437,382838957366747165),(1438,12349530256),(1439,7969898764534040174740),(1440,46732801359901),(1441,995415378645057565),(1442,17114292397),(1443,1540159),(1444,463904850171043881),(1445,1026915276597567525),(1446,12617965737),(1450,105015642783788),(1451,125906229469350),(1452,247725469846380563),(1453,1071971068711501884),(1454,382838957366747161),(1455,102265050865717),(1457,102258474131485),(1458,9224218816401005297808),(1460,71335257428897847586537645),(1461,1148553159742546110),(1463,1058449278136254627),(1464,454910296508121096),(1465,4462595625712978500936103797080085),(1466,6789163018732612755589),(1467,1112518865702125732),(1468,391843407506751513),(1469,423386199433338905),(1472,495452590638030889),(1473,1053967671761666148),(1474,12550865053),(1475,102816619536537),(1476,184663529318694929),(1478,1130524467246309524),(1480,117659959255191),(1481,7969822195092963901585),(1482,32439284391977),(1483,454889953663721480),(1484,604184865318429938479321612420),(1485,247722721268752392),(1486,129758144561254),(1487,414377899861417989),(1489,954846687443263509),(1490,1053962173263855674),(1491,815240603533221972),(1492,100067706118198),(1493,9002857885867424587923),(1494,9002857885867424719011),(1495,382838957232504857),(1496,269896318663066720822047588356),(1497,1053962173263806516),(1498,50583239335955),(1499,463903200232415267),(1502,140204511682743),(1503,463926291654434857),(1506,75566940623001154357485715),(1507,609133602644441523639749345288),(1509,4990076932854822215647017906151432),(1510,486444291670253609),(1512,1053962173263708200),(1514,8187830322),(1516,490942942623146004),(1520,100063745957947),(1521,328785315336847385),(1523,1098981675453816996),(1524,3959857188),(1526,382838957635182617),(1528,184663529318678545),(1529,202684525636100104),(1532,32439284260889),(1533,26391030816776),(1534,454889953395154949),(1535,486444290798026772),(1536,9003074083389556687011),(1537,463922444504809545),(1538,58830650449961),(1540,247724370804678691),(1541,8052280037359399938320097612021766),(1542,12617965749),(1543,328780366661976081),(1546,118780356360881986638880774),(1547,99517815881782),(1549,103915995889692),(1550,76770700660638330011238416),(1551,6107603012),(1552,220690126978818056),(1553,463904850439495721),(1554,454910294360268805),(1555,9003042532902390931589),(1557,140204243247326),(1558,463918595072901142),(1559,73752924452054386326315141),(1560,59380809375812),(1561,148635831811342344),(1562,61026049794084),(1563,549494685379813411),(1564,103907338846236),(1565,139652741382216),(1566,8781713156154645340357),(1567,8117490738670326751380),(1568,1067479020399444026),(1571,69217681669002059599462444),(1572,8449455563656137965612),(1573,32439150026777),(1575,12349513901),(1576,486444291267928132),(1577,486444291267928137),(1580,604180331256179953477579325604),(1581,55531914240041),(1585,140200484757606),(1586,391847256132993049),(1587,14499438109751106387972),(1588,495452589698654246),(1590,4949472509238775234879744277422228),(1591,8560320691625230835845),(1592,184665178854596613),(1593,140204511314022),(1596,604183656060523895077528502472),(1598,212947450041573385342862540804),(1599,1148555360443162791),(1600,14290539729910203940206604704790134788),(1601,102266796204086),(1602,8080633274372057178260),(1603,1031427680908943508),(1604,9003002018649834152084),(1605,140203101831270),(1606,53881573171255),(1607,75566940623001156841021618),(1609,495452590436966473),(1610,604186074354943536047022768328),(1611,9002970490153102155909),(1612,12550865077),(1613,495452589698629654),(1614,959366238043398301),(1616,9003002018649968648388),(1617,9002984003701568995421),(1619,16624574878776449472577556),(1621,1098978926540464292),(1623,55529028624429),(1624,9003002017000364482581),(1625,486444289120182308),(1626,9002826357370961297556),(1627,1648378493626818596),(1629,486445391383207977),(1630,118780098020886115820675078),(1631,1764780107087473812536668566265862),(1632,3800421139085892444185),(1634,391851654649405465),(1635,3800421132487614578713),(1636,534854479687616651637969551493),(1637,3209981194294838632456),(1638,32989040255012),(1639,486439342995701820),(1640,128107467563110),(1641,6715371477258046119973),(1644,139650460254269),(1645,17114267792),(1646,954865381221572661),(1648,65289373785574159936569488),(1649,71335072925416768129892485),(1657,140204511772847),(1658,103366643876023),(1660,102816619503773),(1661,1098978926540333204),(1662,1144013822497169554),(1663,127557309145285),(1666,604183655912936430039030988932),(1668,9002839869818506780819),(1670,7895891067320796766232),(1672,549498533871845405),(1673,463926291654434851),(1674,32988905807891),(1676,463926292795432998),(1680,1112518865903722660),(1681,7564011842070027411589),(1682,139653681987788),(1685,534854781291855228593566269585),(1686,3800421132487614603289),(1688,9371936884178422046868),(1689,604183655912936430039031128212),(1691,139649519951925),(1692,140203572134063),(1695,119988322805682997972582406),(1696,30240126902313),(1697,1099007517265797284),(1699,549494686050910253),(1701,140203504943294),(1702,15973810381),(1703,9999704117),(1704,414377900465627161),(1706,486444290798067732),(1707,534850549461060152197859377284),(1708,1026915284315185189),(1710,391847256133115929),(1711,8412616117598292582454),(1713,9408970009754893353000),(1714,12148121769),(1717,819750800968704165),(1718,1107989974220185766),(1720,1144036915261628574),(1722,9408938480159858057399),(1727,6346382552037966684181),(1732,1053968221517553861),(1736,1053962173935091798),(1741,77078282319927483605622948),(1742,4381527900321481439729077982666900),(1744,418878750978547782),(1749,7969898764532966391953),(1752,619044377030187124733630783666),(1753,42374132442590650273090883088098410644),(1757,1053962173263577112),(1758,140203706245335),(1760,604183655912936430039030988937),(1761,114903864606728),(1762,8707894651364685750405),(1765,360328107062009873),(1766,140204578537635),(1768,108306794856465),(1769,4949482416688061493138747525865636),(1770,103366307266588),(1771,79791797634489647120973828),(1773,534852968530387177594783252633),(1778,7379400247656378327068),(1781,47833453600787),(1782,8449581680390435315910),(1783,56631627194409),(1784,8634058127776761315525),(1786,8449428540408032542774),(1787,1031423831544315944),(1788,8412616112100734443564),(1789,454917444138770437),(1791,40546159957512831434937174097583816868),(1792,4161200135),(1793,3800484190580187258921),(1795,36558090559803123042699352832130392212),(1796,6936804533563640979589),(1797,10256772556582583205911),(1798,887303694256808068),(1799,6715430087282637553718),(1800,9113754549483296104617),(1802,14462706768784740909078),(1803,1144013822027309205),(1805,8449455563656138006661),(1806,76775239001092608731848850),(1807,549493036313624595),(1808,382828510462550021),(1809,1044928033423917065),(1810,495452590436769839),(1811,6678482553739794333720),(1813,9224227824150620053674),(1814,6678527593585029709868),(1815,125908041441449),(1817,463922444504834121),(1818,7382818883),(1823,328789163828887577),(1824,8080529691580627656851),(1825,7248584771),(1828,46733271146515),(1829,6789163018732612821137),(1831,55531914502212),(1834,982944340682463586767226421254),(1838,611616132294680556470953148616),(1839,959369537316626589),(1844,1130529414847176891),(1847,959369537115160733),(1849,73752334255336414770339988),(1852,391847256401567769),(1853,8117454704923425013893),(1856,936859234754240652),(1860,1004350551364132889),(1861,574473397570472579474476269700),(1869,8781681604567632257169),(1870,9408970000958800429108),(1874,102266795630643),(1875,9076798001593163866135),(1876,47834460299289),(1877,486444291670581253),(1883,122605680648262),(1884,64382236699012566656319528),(1885,127558718456013),(1886,1031425481080340616),(1887,1031425481885687944),(1889,959382731590189211),(1897,7859155248048000762003),(1898,130307430506668),(1900,529902413682989954691817087001),(1906,46734747738180),(1907,463901001544704022),(1908,8744815134718435819683),(1910,837769590276005924),(1911,534854480019712089810678390931),(1912,130307497607301),(1914,8117409660680814149772),(1915,12282405021),(1918,7859159753297432445061),(1919,828710163883376665)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2445874 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b723d0c35d1dd9 0x252435787ab85ea 0x103444687a1043a 0xf6c46183b712e6) (w 0x125a206c3d9082e 0x326c09c8aa901ea 0x1014490894508b2 0x92c3ab80050676)) (q (w 0xf9418689070d6e 0x25cc05582f5081a 0x105c1ed84151186 0x313c62588c2881b) (w 0x213a206c40d109e 0x11fc1ca88c31896 0xbec12380a888ff 0x223412c824b0ebe))) (q (q (w 0x1e86127897308fe 0x2a8c4618563109d 0x1bbc0d1850f1552 0xa9433c867f0e96) (w 0x2ac04a84df0f36 0xa7417281f10f42 0xe740e6817d02fe 0x20841b48367073e)) (q (w 0xae41e1872d061a 0xf6c49b88c28347 0x17ec23f8413111a 0x2ac410890707ca) (w 0x372a0f8c3c30346 0x11c274892108b2 0x1b1469c86dd0cd2 0x5e43eb42a58d5e)))) (q (q (q (w 0x4ac30481e30006 0x92c12c836b0c92 0xc1c123875f0d6e 0xa944a24003972a) (w 0xc05489530402 0x252446d81a30bf6 0x87410580e315f2 0x2aa449b884f0436)) (q (w 0x230c1838c4b065e 0xedc1ed872d111a 0x105420988f108fe 0xae44108907168a) (w 0x1aa4450400392e6 0xc43741a38d62 0x13e2001c97312de 0x1cb43a541e38976))) (q (q (w 0x2d1447883c3054b 0x13e42d48695129a 0x21ba172c1e310de 0x11fe66e83c91626) (w 0x1032287c2f51679 0x25bc437800303e2 0x1052001cb4511e2 0xc4a641f1872e)) (q (w 0x22a2001cb4907ca 0x2532001c0031a82 0x27c43f9440d8402 0xf3c1c889e7185e) (w 0xbfc24c45638632 0x38fc5cd821705fa 0x19e612c805d079a 0xd6c33fc3e51365))))) (q (q (q (q (w 0x158c478879b861a 0xc345a3835a8ac7 0x27dc17a82b08f43 0x23c41578b450826) (w 0xf6c35782d70f42 0xf3433c82071152 0x24844838563109e 0x2532158c0031186)) (q (w 0xc3435b88f1001a 0x964158836b135a 0x1c4c00188c2801b 0xbd40024003801a) (w 0x68c6de894c801b 0x316c35b88a90db2 0x180c13d85a71702 0x2532001c0031292))) (q (q (w 0x2d144a642b192e6 0x1e8609a89ac8ac7 0x68c10f857d05c9 0xf6c60642e5929a) (w 0x28f430086d28f5f 0x71c36e47bd8c4e 0x1f0610084f88f7f 0x25cc1ad82f50bc1)) (q (w 0x236c18685e187ca 0x22344a6841307f6 0x158c47883db1aca 0x8042b242e585ca) (w 0xf3c1fa89888ac7 0x1f1e68c89488f8b 0x26cc1038e4b0561 0xb94454869f147a)))) (q (q (q (w 0xb1442783931292 0x380c44687c7049e 0x1f1e4a6894911b6 0xfec6b6824f1541) (w 0x180c3e3894d0e3a 0x2bcc4a647c79292 0x123e5c3830f93 0x18f23e8c4f7098a)) (q (w 0x2a641b447db8156 0x1bbc280856f0256 0x804478830d0e5a 0x81c4a687a70e36) (w 0xb94454869f147a 0x22341c7804b0c06 0x11a43e389450006 0x1f7e3e588db1292))) (q (q (w 0x18344b983e50fb5 0xf3c478894d061a 0x22341c78907082e 0x11a43e389450006) (w 0x1a7c51e82250de6 0x1f2c46d884f0fbe 0x1f7e17288a91292 0x103400282f50561)) (q (w 0xe3c3ef8405082a 0x1f2c46d8003111a 0x103623487c7128a 0x22a23e3c66f14b9) (w 0x28ba3efc2e51bde 0x81c32c47ef8cde 0x19663018649147a 0x1b8436f86950d6e)))))) (q (q (q (q (q (w 0x2484446866f1292 0x103449082df081a 0x10343ef8948881b 0xb7c1008004881b) (w 0x1f261c887c88fbf 0xf044378b8511e1 0xf3c193480b8796 0x13e426886b49033)) (q (w 0x10d42ff481b9856 0xe7c3168139018e 0x8044a2836906ce 0xbd449086dd1036) (w 0xf9415880ab1162 0x23c4396830d1366 0x2534328824b1032 0x223410c87c911b6))) (q (q (w 0x252434f840d120e 0xb9445483911016 0x1f261008462886b 0x30ac330826b0e4a) (w 0x353435a86850d0e 0x2534328824b0cca 0x103417284350c2a 0xbd44b9886c84d7)) (q (w 0x92c6a686df0d6a 0x93c3008402886b 0x86402e828318b6 0x119c446892108c6) (w 0x198612586510c2a 0x13e221ac4350cc9 0xac427a880b8ba2 0x36f4615875f1142)))) (q (q (q (w 0x22a421a86610402 0x92c328884f1292 0x9ae135840d05ca 0x2532158c3f30825) (w 0x30f442b426b84d6 0xb9612586bb008e 0x228439a86cb0e49 0x1c4c22182e50d4e)) (q (w 0x1992172c26b0142 0xb942318dbd093e 0x11c4a686bb0496 0x87c36342e584d6) (w 0x1b6417b8ada87e7 0x2e9c1ac440d8c76 0xf3c67a449f87ba 0x2ba2330c38309eb))) (q (q (w 0x10541fe803f07fe 0x223201fc23f0cd6 0x23c4186803f163a 0xb944a68417079e) (w 0x9ae3e588db04d6 0xe49080031db1 0xc3420983cf11e1 0x4d4272836b07ca)) (q (w 0xd243ef46cb84b2 0x253436589450e4b 0x22341c8884f0006 0x1f2c46d826b071e) (w 0x130c36b400385ca 0x27c45d3426b8c72 0xb9638983dd19f6 0x1c4c4f38e1b0fe5))))) (q (q (q (q (w 0xe0c172463993e2 0x230c4c988da85cb 0x230c4a6847f0006 0x4043ee447f8006) (w 0xf5c56b410d821a 0x1c4c1c985cc87af 0x9401183368b9b 0x1b2e1c98916804b)) (q (w 0x1f7430981131731 0x173411f87130d96 0x1f2e1c9866b0a3e 0x45c3efc1331495) (w 0x8fc3e5894d0fe7 0x4cc63647cb8726 0x342418d87dd192e 0x45c38a835711de))) (q (q (w 0x34ca40dc7cb0726 0x5da40fc4690266 0x206c40f892b0afe 0x45c1c988ef0f96) (w 0x207c495806d0e2a 0x45c1c988ef0f96 0xd5a40dc81b0e2a 0x84432f481f8636)) (q (w 0x1cb45738878904f 0xf741ed88fb1166 0x14ba414c3b7079e 0x21e406d882b8b6a) (w 0x206c4a683e109c2 0x3554271862c905f 0x20a441788b30d3e 0x25343e5895f0862)))) (q (q (q (w 0x16cc2f444e39036 0x39429489750b5a 0x30c437486070042 0x16d44a645ad8c5a) (w 0x1a6441345b39036 0x282c45945e98d42 0x141c59280f70bd2 0x16cc294852f0a0a)) (q (w 0x206c4a6891b106a 0x22ca282c7cb12be 0x1f2c4af83e10d3e 0xf84282887887c3) (w 0x18942d68bfe87c3 0x206c4a6891b106a 0x24ac1f087cb12be 0x81c46c450589c6))) (q (q (w 0x21e43e5895f0c5a 0x138c49583e10a0a 0x138c19d892a87c3 0x19bc16f848e8a0b) (w 0x1b41f0842b0a0a 0x1faa1f0c4e31256 0x2bc0e982eb146e 0x38cc57f8d190c8e)) (q (w 0x2be22c86030862 0x27cc67e81190aa1 0x138e1ee838f0dee 0x12366aa869f0919) (w 0x138410385911165 0xf7424680db06a2 0x3b4415448d871e 0x141424688788a0b))))))) (q (q (q (q (q (q (w 0x30ea246c3e110b2 0x164629789ed0b52 0x18ac3748ee50c09 0x138410388b30d3e) (w 0x36c07880e106a2 0x20d41ee8c1f0b22 0x13861f08859071e 0x1234270850510f1)) (q (w 0x27f2246c3e110b2 0xb7c36f44e1871e 0x164632c86b70a0b 0x19bc2c886950ae1) (w 0x164624684311256 0x21e4754846112a9 0xf8442c851f09c2 0x10c449585910c3a))) (q (q (w 0x1a54047448d891a 0x23ec3358b57081a 0x3b411f838f0f4e 0x257c38984e310f2) (w 0x123624683e110b2 0x1f72270c14710f1 0x270c4f98cfd1dfa 0x10ac65144e38e2a)) (q (w 0x1a7c30186250e96 0x1c404b8e9a8b23 0x3afc33682631a86 0xe3c38a8b570cd6) (w 0x3bfc4aa42638efe 0x98c4af85910b5b 0xf6c45983b70e2a 0xf3c47d872d061a)))) (q (q (q (w 0xe3c271833f0696 0x1dfc47283e110b2 0x2534085811f0fba 0x11b40b14263891a) (w 0x24ac4aa8791026a 0x1a7c301811508ee 0x257c33589cc867f 0x1dfc1318541067e)) (q (w 0x36c1ed88b30e2a 0x1f741c784e30696 0xf8442c810b023e 0x98e246894d11ca) (w 0x16a42a584770b59 0x1cb418683b70e96 0x23ec38a826311de 0x25341c784e3079e))) (q (q (w 0x23941f08859091a 0xcfe11f8d4284c7 0x8fc5ab866b0819 0x1a5434f895f081b) (w 0xf6c459871504c6 0x12344a6838f09c6 0x2454688894c84c7 0xd2c1a686ff0d6a)) (q (w 0x9a456e837916ae 0xbe404b840f0146 0x15c436f86950d06 0xe14337856b05be) (w 0x1032051c263062e 0x1a5434f895f0e26 0xad43448ac684d3 0x814038809b05ea))))) (q (q (q (q (w 0xc8413286fd0526 0xec08f810b0fba 0x98c18b838507c2 0x1ce4370403b8e2a) (w 0x349434387bc8643 0x143c1908ed5122a 0x33f41a5895f0a2a 0x138c01d8207047e)) (q (w 0x154c688894d0e2a 0x1cb40518263070a 0xee47d88b304d2 0x13bc0c98ee90d69) (w 0x33f408f87dd04ca 0x144423b8eef1b3a 0xe144af8ae7129a 0x9a613188b3062e))) (q (q (w 0x176c4f580970dbd 0x9a4389866b067e 0x28c131838507c2 0x1b544f58a8684d3) (w 0xe141f0826905ea 0x28e0518263062e 0x1c8c4b88af7150d 0x253438a8c8e84d3)) (q (w 0xbe4573868b0d1a 0x257c37086dd0c2a 0x9a44c682f5082a 0xec4aa87230146) (w 0xc5c1c287af1166 0x23ec66c872d04c6 0xe1427a403b90f2 0x2d3201dc03b04c6)))) (q (q (q (w 0xee131803b07ba 0x2b842a7811508a5 0x1c5400380110216 0x11646f580fe8147) (w 0x19dc33a8c9284c7 0xc860a9894c84d3 0x171c190433f8b7e 0x464466833f1a4a)) (q (w 0xa41e881bd1dea 0x1f746918d248643 0xc841d4818d0322 0xa44fb807f07a2) (w 0xd3635483a6867f 0xde608a876509dd 0x15821c2c0eb1521 0x2eb43ee43a785be))) (q (q (w 0x34921d4c9e71c12 0x21415787dd1c82 0xa453b82dd05ae 0x63403e87dc87c3) (w 0x1f60c88d250052 0xf441d582cb0641 0xf82165c33f00fa 0xf4416589a713ee)) (q (w 0x1f40db83208597 0x207404881bc8643 0x34942cd85990642 0xf4403e82cb09a2) (w 0x2a2048cd3100fb 0xa9c26382cb817a 0xdc691802b05ba 0x70c0c681890fba)))))) (q (q (q (q (q (w 0x2d920c4c029010e 0x3bd403f8085136a 0x624692873b0322 0x1f61e8807d0122) (w 0x1e43ee80850699 0xa403e84a70962 0x1aac16b402987a2 0xa0a03cc2af07a2)) (q (w 0x3a40af81e50bfe 0x1d9a03ec1af035a 0x1e541b3812d04a2 0x7942ff409198ce) (w 0xeec2d080dd02ca 0x9242a8418984a2 0x27c45d581190fba 0x12643db8a1a8233))) (q (q (w 0x6be09a813109be 0x21e2153cb5d11c9 0xf2469b88fb0052 0x88c44a4321877a) (w 0x22d45d48860867f 0x42c08f84a2869b 0x217c587885c8757 0xeee1db83cf07a2)) (q (w 0xd8637683610aad 0xf861c8838f1075 0x103628581370aad 0x2cfa229c2df0dad) (w 0x17e40b2446d8676 0xa1c02e82fd05fe 0xa5c0078614891b 0xecc10181fd00f6)))) (q (q (q (w 0x2dc25689b51286 0x70c084811b00fe 0x168c25881910382 0x27dc17a84f90bda) (w 0x3e0a384130562 0x6441cb811d0381 0x13e427785ed0266 0xac420989f705ea)) (q (w 0x1a3a0c8cb85028e 0x13e427785ed0a86 0x3c15889f705ea 0x3e0a381910826) (w 0xcc01a88ff093d 0x64608e851f0012 0x381c0fec1c709f1 0x23fc28a89af03b6))) (q (q (w 0x51c08e81c10a9e 0x51c59681911c1a 0xc7454480a28407 0x21c0ec88671d86) (w 0x644101896f193a 0x51c08e8b2d0382 0x80e1de883e8147 0x71c27c81e10bd9)) (q (w 0xb7c27741e1894a 0xb7c2c142b1822a 0x2a21d9c4f909ee 0x145421342f385e6) (w 0x144438d8562893f 0x52c27744a388ee 0xa4c0338b3c8297 0xe3420a44c7871a))))) (q (q (q (q (w 0x13d6033897109c7 0x1506263837314b5 0x1b6036833b02e9 0x2340f0c4d303c1) (w 0x24ac68c8ab689a7 0x2bd4024806d0536 0xe3427a84c7049e 0x29cc4aa40498a82)) (q (w 0xe3427a817515ea 0xdda024c0490a82 0xe34144806712e2 0x6d4269406d8092) (w 0x2d342878761059e 0xe34036816d006e 0x5b2036c9710092 0x5040828289871a))) (q (q (w 0x131e0998176820b 0x134e024838d006e 0x25c22a0cb1909dd 0x10522a1c415001a) (w 0x15861c6855187de 0xedc2b080c911f5 0x8bc20388cd166e 0x1f722b0c049040e)) (q (w 0x134c2b08563880e 0x101c4a64105820a 0xe340ba4105820a 0x15861fc8b1089a7) (w 0xe34167850f0ec1 0xd2c1f145918092 0x9942c8810d0092 0x138c1f783fb12e2)))) (q (q (q (w 0x2432086cb4d0512 0xdcc20a42658066 0x992086c38d021a 0x1242b18b3d05ea) (w 0x1ec2f64265871a 0x2340dd871709f2 0x25c41ba876103c2 0x1054287806d169a)) (q (w 0x8c411781fb080e 0x12400481f9045a 0xe342b081050a3e 0x1b41bb4049821a) (w 0xe340a08a25021a 0x12602482650646 0x25c4036c2f509dd 0x150c20a85ed0b32))) (q (q (w 0x52420284d2820b 0xe82024c4f50092 0x1f4a086c39b0dce 0x6dc27741e18bde) (w 0x19c05e81770a82 0xdec13a859e836f 0x101459141f986ee 0x118c20141fb870e)) (q (w 0x262c1258467045b 0x9962e98004845f 0x121476a8683164d 0x19bc16f85710dbe) (w 0x1b8434182f88513 0x19ac17a83238dbe 0xdce23b89c48697 0x1d2a1bac4fb1d01)))))))) (q (q (q (q (q (q (q (w 0x1d2a1bbc39f0b1e 0x454144437b897a 0x25cc3ab800c8513 0x51c27b438d882a) (w 0x4cc0b8439b8266 0x9961328e328743 0x32842c284c309dd 0x1f3a271c14709a7)) (q (w 0x2afa27ac9c3023e 0x7dc1d644fb84b2 0x152c5c685490a2a 0x47438a831907ea) (w 0x6741ea88b3028e 0xeb608a81f78656 0x150637f88191165 0xacc4538b171ce5))) (q (q (w 0x321432889970cba 0xe4c41e42b38e6e 0x380c22c887b198a 0x22cc255889b0566) (w 0x47438a88ab0a82 0xcac0ce83d50632 0xeb445188af1cbe 0x7020fbc1f708ee)) (q (w 0x9243e7818d028e 0xcac1ea81f7046e 0x37b20c6c11d033a 0xb7c08a848b013e) (w 0xace11b8c4683ef 0xc2418580251761 0xc2e1978aeb1966 0x1e6412fc2eb04bd)))) (q (q (q (w 0xe4e3b386470c96 0x97e323825f0c95 0x1d721d6c4771941 0x1c741fd8735043e) (w 0x22ac64988a28917 0x31cc30681930562 0x1af430188a70a83 0x31cc4ff88af0d6e)) (q (w 0x150e1fd86f30e22 0x15022b0c7331779 0x27fc35b83fb0c02 0x144460188aa8ac7) (w 0xfc46ba88a30a02 0x174c63986ad0ac6 0x158e38e83fb0eba 0x2a4209808107c5))) (q (q (w 0x16463ae8cf3048e 0x15022d6cd4f0a9d 0x31cc4ff86030d6e 0x13342d6454187f6) (w 0x1c1439b874d113a 0x16b60c981c709f2 0x1ab42b1859109ad 0x16b42a088af1b12)) (q (w 0x15844538193038e 0xcac454848b0a86 0xac2245c71d07f6 0x122c4594541828e) (w 0x150e1c184148917 0x122e245889916aa 0x21722b1caf31165 0x2fb444e83d30b6a))))) (q (q (q (q (w 0xe2c41e80f315ca 0x122c2b183831132 0x75c5f64591876e 0xe2c41e8327113a) (w 0x122c2b183831132 0x122e459871d0b22 0x25fa2b1c5b117b1 0x1646245889b0e8a)) (q (w 0xbd40e3834f114d 0x1c6c10084f912a6 0xfde00c83f68b67 0x27042dfc04710ad) (w 0x226438983f710f6 0x122c44d86950b22 0x1a5c45786750cee 0x22ac3928df887ef))) (q (q (w 0x18743a18a8d0a5e 0x158c44f88b30be6 0x22ac2d485b28b23 0x10ac45989ed0a5e) (w 0x16421fbc67307ee 0x21721fbc3f710ee 0xe4464c459191b2 0x171e1888e1e8b67)) (q (w 0xd622edc63314b5 0xc641eb83d50566 0xf5644c871310ba 0x22721ebcb131139) (w 0x17a64598b131552 0x1c944558b471545 0x37e22f9c48b1136 0x25cc12c84f70d82)))) (q (q (q (w 0x2ac14284750402 0x17e405880b31156 0x2fe40b18a7b026a 0x17cc451805d172a) (w 0x122c44d830d1002 0x15dc54688aa8be7 0x16a40a684bb114e 0x105c1c8883d0be6)) (q (w 0x22742f488991872 0x22cc43d819d1626 0x226440c889c8bd3 0x22ac548871b011e) (w 0x17a442e85b5151a 0x75a047c3f71166 0xc9c20b889d071e 0x1c4c6e94327876e))) (q (q (w 0x16d41c780191836 0x19ac4bf86451132 0x122c44d8d55115e 0x228c04783f70a3e) (w 0x23c39283270033 0xcec00c43278e36 0x25cc1db82f5036e 0x23c1ca8415082e)) (q (w 0x16a474483b28033 0x226c00c883d151a 0xc9c455851f0916 0xe3c4d440199166) (w 0x20f40318ebe811f 0x30e418e87cf01da 0x1c4c64383570bc6 0xcac00c80db047e)))))) (q (q (q (q (q (w 0x2bc30a4327871e 0x101434a88ab0dc2 0x16d417a85170e96 0x11b461c89731146) (w 0x36c4008417082a 0x2be45988af0032 0x20f21fbcc1b082d 0x1cb41fb80ed015e)) (q (w 0x22cc04787c5113a 0xc9c1c7832b0032 0xc34187837c815f 0x122c44d889f1002) (w 0x1d042e386b2864f 0x16c430186251bf6 0x38426d86ee86fb 0x20f4186872d01e2))) (q (q (w 0x31241ea8391113a 0x16ac60d837d115e 0x149c29185b10b6a 0x36c44f88010b52) (w 0x2bc43d832b0032 0x22ca1bec48b1136 0x1c042b783d58402 0x306c141820706b2)) (q (w 0x96406d80ed02ba 0xfde095848b1136 0x17bc1db8675199d 0x4f41c8878b1892) (w 0x22ac22b83f7107a 0x140c4e0864b06d6 0x14a426d85010dda 0x36c44f8801183e)))) (q (q (q (w 0x2bc43d82590032 0x1c4c1be848b1136 0x182430589a28b8f 0xc3439686ef0e96) (w 0x20041db83cf113a 0x178e245889b113e 0x1c3431f83d508f9 0x81c1ac870b0e02)) (q (w 0x4d40ae88ab0506 0x226c12c80db0256 0x22720aec7130916 0x5741b5830d0efa) (w 0xe4441e80ed10ba 0x10ac29285e31892 0x96400c80db0b8e 0x122c44d80af10f6))) (q (q (w 0x32da23ec8af06fa 0x1d8c3f287970456 0x1bac1878c671382 0x21ec195889f1002) (w 0x1254245889b015e 0xe4441e449588fa 0x57606d8c4902ba 0xf3c3a5872d1139)) (q (w 0x12fc0ae85c7876e 0x13ac02d415d8856 0x1e343dc85c308b6 0xbb422b83f7027a) (w 0x140c4e0864b1156 0x57429485010dd2 0x12541ad836b03a2 0x96400c880108fa))))) (q (q (q (q (w 0x122c44d80af10f6 0x16e457871306fa 0xa0a0aec31116b1 0xd6200dc01b0042) (w 0xedc1fa8737101e 0x1b9c186874b113a 0xfde245889b0606 0x744176872d07d5)) (q (w 0xfdc1ad836b0dde 0x36c29286231166 0x2e0435b860306fa 0x8343b587a5040e) (w 0x227c00d880100b6 0x2bc43d825902ba 0xdf6245889b0032 0x1bba1fbce4f0d65))) (q (q (w 0x1e742f78c670e56 0x2b461a86970602 0x10dc1be8a6b147a 0x180c5c083f70a4a) (w 0x9640ae801b00b6 0x21ec00c889f1002 0x16e245889b015e 0x22cc180c4670869)) (q (w 0xdf630e805b1bf2 0x20f407880e10cad 0x16c42da8c1b08f2 0x2c941be8c1f0a52) (w 0xfda1bec0191002 0x20f21fbc6e90a0e 0x1acc42e80e111b2 0xfdc29485b10b6a)))) (q (q (q (w 0x2bc43d889f1002 0x641be8021040e 0x3942c8883c88fb 0x1cac29d449581c2) (w 0xc9c3a544eb8e52 0x20f407684eb0dde 0x1dac2e383510722 0x10dc3108623092a)) (q (w 0x83423e85270a4a 0x20041be82070042 0xcac00c80db113e 0x177a193c0af10f6) (w 0x11c02a437d8142 0xacc23ec48b1166 0x1ecc21e846906fa 0x2bc44f880112ea))) (q (q (w 0xc9c457871300b6 0x125600c80230856 0x149645787130b7d 0x1c6441e8cbf1155) (w 0x171c23e89e508d2 0x1c4c02d889f1002 0x22bc159830f03d6 0x226c057887b064e)) (q (w 0x16c29286950916 0x64293842b064e 0x2c0409c843e88fb 0x228c38c88ab15fe) (w 0x1eec249842d08ba 0x1dac4ba84950faa 0x8dc011889f1002 0x10ac00c837d08fa))))))) (q (q (q (q (q (q (w 0x16c19388af0e26 0x2fc245889b015e 0x1c4c02d837d0566 0x2fe2158327115e) (w 0x2bc02385d700a9 0x22bc159805b0916 0x1aea02ac8b3064e 0x228c02e847108ae)) (q (w 0x2bc43d837d0892 0x20f4459805b017e 0xc743e78c490722 0x6406d83590636) (w 0x15419388af0e26 0xc6c63f8272817f 0xe441ab8c8b0e0e 0x2fc61c80ed107a))) (q (q (w 0x1c4c02a88b30ca2 0x2bc02d8327115e 0x6406d848b0656 0x1a9425f852880ab) (w 0x744705813d04d2 0x2d2455f878b0e96 0x82c69f8c150fc6 0x264c0738259065e)) (q (w 0x20f40a983a71146 0x2004182801901e6 0x122c44d80551132 0x2664332405b913e) (w 0x2274396805b008e 0x3e442e88b307a6 0x226c4c988af0032 0xedc02a88990916)))) (q (q (q (w 0x118c2a9813c80b7 0x22cc64586bb049e 0x82c3b3878b074e 0x200437784db065e) (w 0x122c44d8305113e 0x13aa057c8af107a 0x227c40080af1caa 0x3cc07380fb060a)) (q (w 0x122c44d89930032 0x16c42d580551132 0x6402d85a90a46 0x4ac51c405b876e) (w 0x296c1f289731176 0x2fe245889b015f 0x36c02d887b1166 0x15444c80f3107a))) (q (q (w 0x75c1eb405b8032 0x75e5a3839e81cf 0x39c44e81790e5a 0x54c4598b130382) (w 0xc1407c885d00b6 0x6406d80551132 0x75a00cc48b1136 0x1560a381c102f2)) (q (w 0x3fc2e9840d1155 0x20040ac839b1062 0x674245889b113e 0x7c4454814701b6) (w 0xcbc45780210e22 0xc14195887b1326 0x64454848b1136 0x2afc174826080b7))))) (q (q (q (q (w 0xc1409a8aa3058a 0x80423b844083af 0x75c45585110e36 0x3bc06f87670f32) (w 0x16c13d80bf107a 0x122c44d889f1002 0x22a42a088a301b6 0x4d441e405b8032)) (q (w 0x4ac3e083a11156 0x25cc20588bb05ea 0x51c245889b07ca 0x1cd42d688a6817f) (w 0x37e639886d0de6 0x22aa0ebc71b06e5 0x4ac0eb81f19542 0x96c305804b157e))) (q (q (w 0x15405f805b01be 0x36c245889b060a 0x6445485411146 0x156589889d0e5a) (w 0x322c6ac86150869 0x122c44d89fb049e 0x277c08a855e80b7 0x1c145c68db31ab2)) (q (w 0x1d7c38187070de6 0x92c02d83e518e6 0x16e06d88a90ca2 0x4cc45582c51079) (w 0x2fe245889b08ee 0x183445582c504c5 0x227c40080bf171a 0x36c454848b1136)))) (q (q (q (w 0x7bc30681f084c3 0x2fc1308b8d03da 0x7c601080db1152 0x3fc130c2c51155) (w 0x7b409580c103ae 0x7c41f289fb1176 0x16c2a088a30096 0x22a444f8801028e)) (q (w 0x674245889b0032 0x366c3ad405b8042 0x19ac1f286b71a86 0x27ec324887b0e22) (w 0x7b40f7820b115e 0x81c245889b0426 0x1d7c3e483b083db 0x21720f7c24b0c2a))) (q (q (w 0x39e19583c901ce 0x64c0f8c47b114d 0x9a61ea84f284c7 0x1832159c575038e) (w 0x9a445982f512e6 0xacc2c286f304d3 0x22ca159c57508d2 0x112c3e782691b9a)) (q (w 0x1c445228ca1136e 0x9a628885750566 0x36c08889e310b9 0x300a159c48b1136) (w 0x13dc28082e98ba6 0x9a445581330a96 0x1aec45943278e22 0x11a423182b3064e)))))) (q (q (q (q (q (w 0xba461542b384d2 0x140437f844b114e 0x4cc2a5854913de 0x226408b88b30d76) (w 0x118c45587110566 0x2a2159c46904d2 0x15741178c7f00da 0x1bfc0b9887b1c06)) (q (w 0x2e342a58a1d0e1a 0x11a4245889b0266 0x45c38a82691156 0x22cc44c82b3115e) (w 0x39e07388b280db 0x116407187771bad 0x10ac02a89df10ba 0x227c0998a1d0a92))) (q (q (w 0x21ec234846302b2 0x25fc01080db1326 0x39c19788b30426 0xacc457806d060a) (w 0x122c44d82691156 0x1be4644406d9002 0x9a618d8e2c82e7 0x138a007c3d3001d)) (q (w 0x39e444e42b388ee 0x17e40748188864f 0xc345fc8b9506d6 0xa0a0c4c16502c6) (w 0x81c0c6805d06be 0x227408789af10f6 0xc1418688991872 0x2174245889b0606)))) (q (q (q (w 0x1b42a088a2821f 0x64454418d828e 0x22ca1afc5410607 0x228c2318e0313a2) (w 0x22ac45781f506be 0x1444598823d162e 0x226438a854b0a2a 0x152450e848b1136)) (q (w 0x32c456f41f59152 0x7c0b3423d9402 0x1dc200fc05f0046 0x11dc2a5405f822a) (w 0x98463943738a22 0x13ca1cdc60d04c3 0x8042bb858103e2 0xec62b982df03e3))) (q (q (w 0x2d2411486e90a11 0x174c1f287971806 0x7b43ac875b0ec6 0x122c44d889f1002) (w 0x1475b816e83db 0x11bc23884e9009e 0x10ac39081ec8453 0x22ac22c82290e66)) (q (w 0x19cc2bb86bd107a 0x217445380eb01c6 0x2fc02d819308f6 0xcbc4bf802101b6) (w 0x122c44d83051146 0x35fc41e405b9166 0x22cc02d806d00aa 0x122c44d88a312fe))))) (q (q (q (q (w 0x18544c9887a80ab 0xbd440186df115e 0x122c44d80df12e6 0x15645980550496) (w 0x37b4356809f00c1 0x291c1d882df114e 0x111408a805f0cd2 0xa2443d405b8e22)) (q (w 0x122c44d809f1326 0x22cc1d8805b115e 0x15402d830100aa 0x91c17940559166) (w 0x153202dc4f709de 0x18638a8447023e 0x37e1c881171b55 0x226c1f283f5064d))) (q (q (w 0x18413441ed8916 0x31c426e42298e1a 0xdac05681ae8513 0x1d9c63382ed041a) (w 0x29c22d87b50122 0x83612c8b81177e 0x45416f81f11165 0xc061b0836a85e7)) (q (w 0x174c180432798ca 0x1d7c1d8c25909ca 0x1ccc35e81ed18e6 0x1f1c453887b1166) (w 0x4d4158819308f6 0x122c44d82f31156 0x119a179c2df022a 0x21ec2dd830d1dce)))) (q (q (q (w 0xf3c236812b113a 0xe4408b893d0742 0x45411482f3107a 0x15444c848b1136) (w 0x145428881568453 0x1a9c31a86e085e7 0xbcc2a687811496 0x11ec00288a703be)) (q (w 0x1b409983a10326 0x1c542458391022e 0x7b463941df9146 0x1ccc45582c503db) (w 0x11ec45388b303e2 0x20f445184ef0326 0x15444c822903be 0x8ba0f8c48b1136))) (q (q (w 0x22cc3288c730e06 0xd8422c836b049e 0x226c4b2855b07ca 0x4d445585d30916) (w 0x228c0f884771156 0x226411481df107a 0x7c6245889b00aa 0x22cc39980bf03d9)) (q (w 0x77c41e84771156 0x8a445180551132 0x2fe13184f880ab 0x7c405f80550009) (w 0x22cc4b98d4a80ab 0x2fe02a82f505b6 0x15dc399897304c1 0x22cc451848b1136))))))))) (q (q (q (q (q (q (q (q (w 0x228c05f806d107a 0x2fe02a82f50452 0x22cc4b987350735 0x98c453806d107a) (w 0x1540e382f5017e 0x8a4451848b1136 0x1b639288b280ab 0x226202ac0550605)) (q (w 0x2fe02a87150792 0x1541e1835f10b9 0x21b41d8887a83bf 0x22cc1fa808f077e) (w 0xc6449e883d026a 0x51c42e83c91132 0xedc245889b04c6 0x22a403688ab00aa))) (q (q (w 0x1b60ef889d0032 0x1b400c82b11151 0xe3c75c8ac280db 0x16845f1408f84f6) (w 0x69c1ac8165040e 0x1741db80db01d2 0x11dc1ea8a4083bf 0x4ac09a88ab0a22)) (q (w 0x20f402e81df02c6 0xf0c44e8319127a 0x228c05f83c91132 0x226c02a83b700da) (w 0x36c20efc89f0916 0x34cc27686431cd2 0x11dc52083cd0a9a 0xd6445582070a22)))) (q (q (q (w 0x2e2406d812b026a 0x122c44d81df17e2 0x20f405f806d1146 0xf0c44e8319127a) (w 0x1541e48899076e 0x27cc27a808e83bf 0x22640ef887b071e 0x2fc02a83b70792)) (q (w 0x39ba05fc30310ba 0x95444e8be3040e 0x228c245889b172a 0x21ec0c6883d00da) (w 0xedc05f811d011e 0x2c42fc41df80aa 0x22ac09a8ccb02ca 0x81c0fa828708ee))) (q (q (w 0x7140c88269135e 0x17408781df028e 0x47438a808f10f6 0x122c44d88011132) (w 0x20f40ce8055076e 0x228c00c88a9031a 0x15407380bf00da 0xe740e787688033)) (q (w 0x1274151872f0fae 0x174c27c4055860e 0x23e65d887c80db 0x9bc2cf86630459) (w 0x19a437040bf8c2e 0xbb471240e785be 0x213c23b8850821f 0x64623b89ba831b))))) (q (q (q (q (w 0x73e3b5813909bd 0x16423980b302c9 0x77e6258b6280b3 0x7b616f84670b81) (w 0x22da0f8c3d10031 0x24cc45b41f59846 0x1cdc1fa875a8453 0x30941fb8528845b)) (q (w 0x9b440a42558862 0x172400c426186c6 0x8ee11d801884c7 0x5400580130849) (w 0x8d403a82ca84d3 0x1b4427784f90266 0x3c1b7808d0caa 0x12944da893f08c6))) (q (q (w 0x153a11ac47b0e76 0x8d4227863f006e 0x1c4402f847b0a26 0x4d40b140378142) (w 0x4d465e8e14846b 0x1014288878084df 0x16d455d88748597 0xd7e3358e108607)) (q (w 0x621b0c47b1765 0x1c5449f43638d5e 0x916122801886df 0x1d7a1cdc2010d8d) (w 0x2c1c00c43b18402 0x9ae356826a877f 0x1adc64943d1808e 0x169c145841487ab)))) (q (q (q (w 0x180c1ea8d4d0702 0x11641fd84690c3a 0xb8417f85f48517 0x11ac53482850456) (w 0x4f400080c10a5a 0x17bc2f8878b0f2e 0xdac0e885ab0b62 0x4f622c835b04b2)) (q (w 0x6c1c0c15d1901 0x96422c813d0a56 0x10ac34a8afa827b 0x20e42da85290e96) (w 0x212420983b707ba 0xcac3fa8845027a 0x1b8c30088550e26 0xf94304860b0dd2))) (q (q (w 0x1ba09ec6eb06b6 0x2162037c1150cd2 0x212422c88510946 0x115c09e884f00de) (w 0x2e0442a89c10c9a 0x3fa037c25904f6 0x57600d813d82ba 0x210c1ebc3d90031)) (q (w 0x9ec1cb8203078e 0x62101c83f06ba 0x20e420b83df161e 0x20fc1ae827b072e) (w 0x21221ecc06f0406 0x213c3d681d71a1a 0x115c1978b41040e 0x2704326812b0c02)))))) (q (q (q (q (q (w 0x20fc182825906d6 0x21641ec806f0406 0x2154101899283af 0x1be037883f03ae) (w 0x7671f801d18f9 0x183438d82011099 0x4ac09a845712a2 0x259c1b5864d07ca)) (q (w 0x964375860312be 0x1c9402541d79382 0x75c03742038946 0xf6604a879e83af) (w 0xcb421d84bf06f5 0x1ecc3cb822b01e6 0x11d400d89750ec6 0x17405880b514f6))) (q (q (w 0x9641e6867907b2 0x2c617081310082 0x1764028801b1841 0x116c3da87bb0ece) (w 0x7417081310162 0x1b8c30582590082 0x38d44e0864d12d2 0x187412c80a7135a)) (q (w 0x1e8200dc06f03ae 0x6e037801b04b2 0x2b400ec2e107b1 0x2cc42a6406f8502) (w 0x1c441c88117156a 0x2d600188c28163 0x75e4628c691179 0x54c1d3896f10d1)))) (q (q (q (w 0x964634801b1682 0x645a483e5060a 0x39c490422b9a82 0x350400c86af0456) (w 0x2522170c25918d2 0x270430182e10456 0x64c5948b828457 0x257c16f83a708f6)) (q (w 0xb7c6f68b810036 0x355a170c01b0676 0x25fc2fd80db0156 0x26846e28b5f11d6) (w 0x18040378d3f12de 0x4ac0e8813707ca 0x9ec55f8b491382 0x1abc47e82b90266))) (q (q (w 0x31a440b8b81124e 0x8ac170801b04b2 0x1bc6a0801880df 0x25fc10d838080df) (w 0x21c20e8c305065e 0x182c0e883c912de 0x9645a489c107ca 0x64485801b02b2)) (q (w 0x27c03788251a82 0x6c33f896880df 0xb8662780188457 0x8ac462432d8722) (w 0xe345ad437b80de 0x257c16f8417076e 0x249c19d83a70b52 0xe444e08b810dc6))))) (q (q (q (q (w 0x6c12c837b18d2 0xdec5c088c886f7 0x1dec1d3437b80de 0x75c4e7833b05be) (w 0x9641bd861d0456 0x5da037c06f0036 0xcba066c175019a 0x5d618281d10416)) (q (w 0xd6c1f28413076e 0x1bc2a9815904b2 0x246c41a801b060a 0x4ac1f28a2083a3) (w 0x1c6c100836b06b6 0xc14037840504b2 0x3a720e8c1d10036 0x75e38d860d16d6))) (q (q (w 0x75c1f283f503e9 0x80427b8005098a 0x6c0378405119a 0x308c47b41d183a2) (w 0x297464c83e50cd2 0xe9c00284ed082a 0x75e1c8840505be 0x1024272812b19c1)) (q (w 0xd7420a8c9907ca 0x10140eb839104f6 0x74611581d083af 0x7d641c813510e1) (w 0x8ae3af820112de 0x11dc38d82010ad1 0xbfc3f5437b8a22 0x86c105813c8703)))) (q (q (q (w 0xd745368aa917d2 0xbc039413d861a 0x15240b784810176 0x4cc0a3811109de) (w 0xe343c3885e871b 0x9ec09e80b50266 0x564186836b0256 0x2c42278422827b)) (q (w 0xe4431c89e513e2 0xfde11b8b16871b 0x27ea212c4230a99 0x32a175c2eb05da) (w 0xc540be80dd0a16 0x16ac2d8853a82fb 0x30c3a580ff1232 0xe741cf82a30576))) (q (q (w 0x83c11083310e5a 0x9e45ba40c3865e 0x10d611f8a4a862b 0x62130c59f04c1) (w 0x1443b3443b942a 0x117413787b5046a 0x32fc57f830f0622 0x3845674235826a)) (q (w 0x1dac0e484de81c3 0x85c27282ff05fa 0xf3433c8e3f1736 0xfaa137c25900ba) (w 0x192c22d8b7b03aa 0x1e8c3da86eb061a 0xbfc00b431185da 0xc441b581310932))))))) (q (q (q (q (q (q (w 0x29c10b876705da 0x116a098c20904b2 0x259c1b6864b026a 0x8243b387b50262) (w 0x4c612c80a7042e 0x13941b58c670621 0x2b461a8051035e 0x74413781310506)) (q (w 0x2fca028c259014e 0xf6c00c40ad80ae 0x6be1ef80188263 0x6211cc2390031) (w 0x90c00c426f859e 0x8ce11980188487 0x62141c6b10031 0xae41f142cf8d52))) (q (q (w 0xb7616e801885db 0x6216bc2d70031 0x21c00c40838106 0xb6616c8018810f) (w 0xad2188c98f0031 0xae404542b58572 0xaae15580188117 0x62042c0850031)) (q (w 0xb4400c43db8d56 0xb4e169801885a3 0x62156c2ad0031 0xae404642af855e) (w 0xaa61548018811b 0x6203fc07f0031 0x27d400c43df93f2 0xfae560801887c7)))) (q (q (q (w 0x62220c2b915b1 0x2e1c00c4449968a 0x117615c8b4a8897 0x62235c96f0031) (w 0x32ac00c446f94de 0x11f65b7801888e7 0x62245ca890031 0x13f400c44938996)) (q (w 0x12665068018892b 0x6224eced30031 0xae476a44a39c5e 0x131639e8018894b) (w 0x62265c8070031 0xa6400c44dd975a 0x138e33880188533 0x2062272ccb50031))) (q (q (w 0x371400c44f58572 0xea61d4801889fb 0x6203cc0790031 0xa400c41a38346) (w 0x14265b480188053 0x620dbc2b9036d 0xae401b45239046 0xae64d08018806f)) (q (w 0x621afc35f0031 0x13442a340198456 0x90c3ee422b899a 0x13741aa8351063a) (w 0x1336121849e86a3 0x90c119849f1a65 0x25b441c44dd868e 0x13341ac452590d2))))) (q (q (q (q (w 0x90c66444cd8932 0x13342a74243823e 0x394295452d91fe 0x19ac6a145078a0e) (w 0x186415686928abb 0xc8e1918414855b 0x15a627c87510829 0x15ce12d825310fd)) (q (w 0x332082c1450209 0x6fa003c00700e6 0x143c3704145831e 0x15d61e58ae68a1f) (w 0x1a422c2cc590c7d 0x102420945918bb2 0x3a9458f8dd48b57 0x1c443b745ad860a))) (q (q (w 0x3ac2a088788b77 0xf5c1c488968b7f 0x77c1e288e5043a 0xf164af897f066e) (w 0x349404f86ad0ccd 0x37b402f85bb148e 0xb7c3888669088a 0x88c04345bb822a)) (q (w 0x36c0158121066e 0x151c2a484d70a2a 0xcac0ac87651a4a 0xac32986d68057) (w 0xb7c24785bb12be 0x13842a4402b822a 0x3492043c0db01d6 0xcdc1118283059e)))) (q (q (q (w 0x257c08a802b010e 0x1a1c36d402b8b76 0x293c05f849f0e1e 0x21e32981950b3e) (w 0x3ac2bc84e10a95 0x264c4bf889701b6 0x111c593808711ca 0x257c08a82df0056)) (q (w 0xb3c2b8402b8b76 0x276c10e8223112e 0x27c242842b164e 0x16ec4af811505be) (w 0x4862df897e810f 0x225c10e878f1965 0x1b3409088e504da 0x16ec4af82df0ca6))) (q (q (w 0x1d940a58d248243 0x21c01586f10242 0xb7c1bc402b822a 0xc2a015c02b0962) (w 0x20d43378897043a 0x29e4323408788d2 0x89c3b387b508b6 0x180c68a830b0426)) (q (w 0x21c01585530966 0x11a416f85bb12be 0xae28f891b106a 0x239447d8cf910f1) (w 0x21e4bf8aa9078a 0xf12090c1af0389 0x2dcc554414b81d6 0x23ec1f283070e5a)))))) (q (q (q (q (q (w 0x51c0d7802908d6 0x187419f814b10f2 0x2a414c83968297 0x70403f81d912e2) (w 0x6bc20b846b0242 0x51c01488fb1a9e 0xae20ecc32b02b2 0x23ec472822787de)) (q (w 0x21e40758aa912fe 0x9b60a5895f03b2 0x225c02783891d79 0x23941038a7b02ce) (w 0x24ac14cc97f066e 0xc2e0a5895f0056 0xdcc00783ef15f9 0x36c0758879028e))) (q (q (w 0x52c4af87110616 0x1a9c17a86be8617 0x19ac2f68d8909f2 0x2a40388a02878b) (w 0x78c3ee82f50462 0x153c1e285a5031e 0xdcc3358c6f1d86 0x1dd20f1c711028e)) (q (w 0x61c3ee86130462 0x19ac63781e30316 0x78e0e38eba8317 0x23941278135157d) (w 0x25c31b8833052e 0x35c42d186a70a9e 0x2dc27c86e10dbe 0x22c04d809905ea)))) (q (q (q (w 0xdcc4aa818b037e 0x3ac43c814718de 0x78c388815901b6 0x23ec1dc88970cd6) (w 0xc2c47d83070662 0xac0a5895f04da 0xac5f6894c8057 0x25342b582a6816f)) (q (w 0x59a0a5c92b0056 0x21e419a82071c46 0xbe404b8afd05ee 0x1b7c34a86a70296) (w 0x3cc49582df0ae2 0x23ec335802b129a 0x25340798299016e 0x3cc04340978056))) (q (q (w 0x25e015894d012e 0x2de10a802911f5 0x2a445318bed10f2 0x25340798097112e) (w 0x2aa405b402b8056 0xc840154097866e 0x28f43a281aa8057 0x2efc12b827d0c5e)) (q (w 0x19a422b895f0c96 0xb7c0f6848f090e 0x13c374842b0692 0x14ac29789551256) (w 0x29ec5f8816702c2 0x225c07685b51362 0x2de01588cd0076 0xa4235848911f5))))) (q (q (q (q (w 0x52e48d883500a2 0x15c2308b711255 0x17dc3da895508be 0x257c1f280911546) (w 0xc341e084c508d6 0x23940a5891b106a 0xec44b894d1dee 0x5942d082bc80af)) (q (w 0x1bec692409180ba 0x30ec4aa814d0976 0x246c41a892b046a 0x2846ff41618296) (w 0x257c1038713008e 0xb040488a29015a 0x15c47d83190052 0x52c1ee8e211236))) (q (q (w 0x3bdc472816108d2 0x225c4a680b710f2 0x15e01588cd0076 0x11c275899910ad) (w 0x12dc21585270e26 0x2dc406b847112be 0x1dac3b387b508be 0x225c02e891b106a)) (q (w 0x2b4423540918076 0x2441878b9b04a2 0x594070813500ae 0x52c0b0805d14f6) (w 0x2dc43c8ef711ca 0xec44b894d1c42 0x24aa02bc02b119a 0x4d40b2805d0a82)))) (q (q (q (w 0x51c08e837312aa 0xec44b80570e2a 0x2392048c02b119a 0x233402b80910956) (w 0x83425940918056 0x255423b8d0508d2 0x2de4af891b106a 0x1d9421589db0995)) (q (w 0x24ac08a8ae10a9a 0x2dc09a816500ba 0x122c103895f18e2 0x127c3ee810b093a) (w 0x225c04888790e2a 0x138c18c81310076 0x2de01588cd00ae 0xbd41bc8a7b1255))) (q (q (w 0x8cc06d83df059e 0x2dc24c82ab0876 0x24402b871509c6 0x2334098803b112e) (w 0x36c14440b78056 0x1c5448d81eb0932 0x4c4048887900ae 0x225c05b88fb172a)) (q (w 0x62e01588cd0076 0x81c21589db08cd 0x11ec272854d14ba 0x1f74570831d0216) (w 0xb7c08a8243093e 0xb3c16e41ab8e2a 0x15343b288c103db 0x11dc288837309ba)))))))) (q (q (q (q (q (w 0x36c09a835112aa 0x24ac02e8a7b02ca 0x4c438a895f0356 0xec44b80570316) (w 0x29020c5c02b119a 0x11dc288837305b6 0x255406d86dd0256 0x34b453d86b706d6)) (q (w 0x1314495801b04b2 0xc340c585bb06c6 0x1c540ac80b711f6 0x233401d889700ae) (w 0x8cc3ee40b78056 0x12a4239811f0216 0x1c5409880b711ca 0x2de01588cd00ae))) (q (q (w 0x7c30280dd14f5 0x18b429d87b118e2 0x20d410c8c05179a 0x239200fc51f1236) (w 0x255431b813500ee 0x59406d83730a9e 0x349402e8a7b0a26 0x16ec35686a71256)) (q (w 0x16dc2d7801f12be 0x1c5434a874b0b52 0x24443c83cb00ae 0x233401d8897016e) (w 0x18d4287418b8056 0x338c11b849f0a9e 0x4d4472838300ee 0x8d638a837312aa)))) (q (q (q (w 0xa1c1d282fd1839 0x20d4267865f015a 0xb1c14342439236 0x90c0bf81ad0586) (w 0x1d943a586730d46 0x36c06e82350b52 0x17453d8c7102ca 0xf2c02b85bb1256)) (q (w 0x225c05b809110f2 0x62c01588cd0076 0x16bc00f41ad8e5a 0x257c34f874b0b6e) (w 0xf2c02b872d035a 0x225c05b809110f2 0x6b601588cd0076 0x29ec0b280db0469))) (q (q (w 0x257c2dd892b00ba 0x1d2c2d485b7003e 0x2dc04888790796 0x233401d889700ae) (w 0x197a00fc18b0056 0x17453d8b9b01ba 0x8d64af85bb1256 0x7c34f86a30d36)) (q (w 0x2394638891b106a 0x2dc0d688fb0cc2 0x225c048887900ae 0x7e01588cd0076) (w 0x28442b8e6906dd 0x4d433c8955008e 0x16ec495805d02ca 0x16bc3a5869f12be))))) (q (q (q (q (w 0x1c5448d818b003e 0xc6404888790796 0x6b447d866111ca 0xec44b8057016e) (w 0x8d200fc02b119a 0x246c41a869f0d46 0x23ec33088e518e2 0x21e402b80b7035a)) (q (w 0x233401d88970122 0x7c394872b0056 0x2554050836e8123 0x1740b281350cf2) (w 0xc6448d85bb1256 0x6b447d866111ca 0xec44b8057016e 0x7c393802b119a))) (q (q (w 0x15c5e6895e80af 0x2dc00f86e30122 0xac466803b112e 0xc74085848a803f) (w 0x13f4385848a8057 0x139c44b4057823e 0x23ec10380790aba 0x1c441908c4b066e)) (q (w 0x51c3b2887901d6 0x2e7203cc153129a 0xafa048c6a7008e 0x1743538a470856) (w 0x59605e8970816f 0xe0c2a68415063e 0x1f7424f88e50216 0x18d41e6808d00ea)))) (q (q (w 0x81c1228249046e 0xec44b871302b2 0x1d64958193028e 0x239436e86b70035) (w 0x151423a807709d2 0x1a9c03a86410856 0x2dc048805d0c22 0x1d942dd892b02b2)) (w 0x2334389803b112e 0x1b80f2 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,14228562004),(2,14899937488),(3,65289373785574159936544912),(5,128657491853445),(6,14899937425),(7,9371909876875248713885),(9,128657491853459),(10,128657491853475),(11,89843684283268340711779820202187607392262),(12,631421358132258336026961084439),(13,1144040214266290201),(14,2324510453860413865990),(15,17045913625),(18,37937178124293),(19,3726571090403085459461),(20,139650527371308),(21,8449568155845845475372),(24,529893349174646373061598748805),(27,2832517266449487280482315453284746375239352365),(29,17047134377),(30,89070240825351),(31,9408870903073757012071),(34,604183956225704701319283187732),(35,15638241382),(36,12282306713),(37,13423403111),(38,819747502366670951),(40,255041340201673087950111580166),(42,145651820390217557081939158696569407062020),(43,71335072925418967153025068),(44,328801257382920209),(45,1148538865755693230),(47,125908779966665),(48,7969952822025367494789),(50,8449545644995675234437),(54,14765654111),(55,963830800309477417),(56,900803498022609028),(57,900812294115631236),(59,1098978926540390548),(60,1144040214264979481),(61,9076897086833958805682),(62,1025924123647601394702031883896034481875845132),(63,86321394720812),(65,112709673787436),(66,86321126219820),(67,76775202021967890080800788),(69,918813498284212269),(70,918820095353978925),(71,54407860475112470654386221),(72,15772459110),(73,3800421132487614685207),(74,1823983139865886726),(75,9371653087574855327764),(78,3136212235147154759699),(79,14362927207),(80,15369789542),(81,73752334156246776601092240),(82,486444290798067748),(83,30239120105491),(84,11678236816),(86,202684525636165649),(87,9408600670051469025333),(88,69218973125751847695622290),(90,14227767348),(92,2028448957263903506897302731145220),(95,1071974371340607590),(97,10967388623191620680687718280586264582),(98,1360489753783627899612408929167579705587580932),(100,32989308690468),(102,972878684850643080),(103,122608030015637),(104,117658147291287),(105,963870387829194903),(107,360328107062009881),(108,7859114700806403817619),(111,7969952817076222763153),(112,382836206574133256),(115,15839568073),(127,1703885825068828578298268649308164),(129,463909248217538583),(130,628938829847339654264703484057),(134,279256166205571098),(135,56631426015279),(137,905324691513966745),(138,14564368585),(140,76775792588064603965399197),(144,990878239617548332),(146,3800421126440300650521),(147,6641512495602214141981),(148,11990680904179520684036),(152,12685058092),(153,14564368537),(157,163424406938735201178414628868),(158,378835041898774231678798053404),(159,25993897577256564964868112),(161,14967087321),(162,8117553767072192946316),(163,14832803997),(165,76772582287085591947714585),(166,14832738461),(167,819742003801809042),(168,963857191877664914),(169,14831755317),(170,963870386419859607),(171,963870386419851410),(174,13958232730961254888886522223502991366),(176,76772582206013651829465113),(178,936853738135584904),(181,8634058123377506631851),(185,990910679572963476),(186,1744450652135146001436618755604486),(190,3209999197148073345043),(194,10662623415065137864722),(196,1338785127389888688170238402953222),(198,977364687795159064),(200,1108007568553976006),(201,14832804045),(202,15772442726),(209,1067472972682002476),(213,628937922673305552530168389676),(215,12684861484),(216,302090315028092314434369003546),(217,135805726416998),(219,65289668933479889045168173),(220,105014568083506),(227,1712333),(228,34636696854536),(231,14456693229382109350876470473903882244),(232,60480052191273),(235,628938526398187928024301101097),(236,76775239113667747418308633),(237,122608030015634),(239,102258138390553),(240,3911137635074149203998),(241,15571132621),(246,1058449277532078124),(247,1148527868894322790),(248,12685107244),(249,30527553908795554704728099),(250,7895909108656132816919),(251,1031441976707850421),(252,470472832268456844783858786454),(253,968374537346556052),(254,14899970253),(255,75566940623001156505100451),(256,17114587351),(257,140202162692199),(262,17115859182048210539405743432115732484),(271,17114587355),(275,12550856748),(276,6862999477441431765030),(277,9003078579843499704525),(278,140204243271867),(279,9408947487359381061734),(281,99516876611628),(284,99517145063468),(285,125905424130092),(286,4949452701291341164198335277867049),(288,201218077835327),(290,125906229436460),(291,17114587295),(293,17114718310),(294,14967038111),(298,250091696365773243590698541062),(303,88859848212345678522023970),(304,8449509606851800801382),(305,1044961020786016300),(306,7969930245195707359305),(307,92919941062758),(308,128657491853511),(309,9003083092240293970125),(311,103914922942508),(312,100617059360870),(313,819750800968704162),(314,783718705347731559),(315,9076870068534930620518),(316,819750800901554279),(321,15906480172),(325,77076584989718194240020553),(330,64078824508306475905859612),(336,9076870068534930358374),(338,59379802406971),(340,129204361715756),(342,9224444023324233981996),(343,129205167022124),(344,14765695177),(345,9003038046897097474205),(346,1053944579064422445),(348,12752216108),(354,9408303396187145691161),(356,382836206641291283),(357,8412683688642851807385),(358,1067481769849749549),(359,15906725932),(360,130303202009132),(361,130304812621868),(362,589316889133182604779551416375),(363,1062952877562298412),(364,1062942981554798636),(365,14967087313),(366,1062952877159448620),(367,1712329),(368,12349513772),(369,56631425900591),(370,1031424932129775700),(372,1004359347591594057),(373,61026586763311),(374,851282596235280429),(375,100067035119783),(377,959382731321753751),(378,1712273),(380,1144045712696664167),(384,3468379733663284510742),(385,8412530533263460769877),(392,71335257280268613582946348),(394,3732414029840716127839049508495463),(400,17046151221),(401,1144041862661079143),(402,32439150084125),(403,3468379729264097042454),(404,5071211541165355067697820354396340),(406,12147957804),(409,14967054545),(413,14564270233),(415,55529364168749),(418,12482740282),(420,14564384969),(421,9371977418773823103079),(422,100059182432284),(423,1148553159607959696),(429,463904850171019305),(431,1112518865701904428),(432,8634071639125399076916),(433,15906676780),(439,75566202622626670157643878),(441,1098999269787607188),(442,110512261177484),(443,36876222404827766069878834),(445,140202162692246),(446,1099004216314462310),(447,1053962173263609884),(448,274854727063562318248893726726),(450,46732801187865),(454,73752924578159024384712788),(457,17115798295203504495743465237627584516),(461,140204511518822),(464,959367885968556180),(467,14765596825),(468,76775792403414820018397228),(469,959379432719794325),(470,1098999269787607236),(472,140203706212542),(473,999920077918339224),(474,619035913110464153747476168850),(476,32439150157865),(477,6973711518758127083548),(479,130855642210348),(482,5152299082364480814956679066362014),(486,3800358072196287201305),(488,9003083090590825029734),(490,1076416942367760457),(491,12550864940),(492,1807988108997664309254),(493,130307900350508),(496,101716972601368),(497,1031425481080111148),(499,959366236768223379),(501,9002853380617388851244),(504,1062975421309165769),(505,140204511551590),(507,1031432628711235730),(513,9076870065234516426854),(514,14564384921),(515,17114259625),(516,1144019321196298385),(518,51682885427219),(524,89070240825411),(527,25692736069540179337207812),(529,108312768168068),(530,604180029024783584518598705284),(531,116009349562500),(532,124805442584708),(537,3136275280045185146885),(538,69218973125745250625986708),(540,486435492020330516),(541,1062952328544673836),(542,11953940561512800755716),(543,192420910940190),(544,131403116462125),(545,1099004218328064201),(548,17114292268),(549,102816619372588),(550,3726656667043953483817),(552,116561655931021),(553,130857723297993),(554,125358554259597),(558,1026849855118843941),(560,1026938926769184870),(561,14362935495),(562,100067035111527),(563,15638012006),(566,905324691513876628),(567,56826376494399497153118252),(571,14564384981),(572,12617949337),(573,14832853205),(574,1058449277532266540),(575,954863183339356201),(582,1480727328062925576919530055319558),(584,14765719757),(585,524947030216845896109068943404),(586,125907236102188),(587,2089303610692521377466390006595588),(591,117112149655684),(592,1053963823135244342),(593,125908041408556),(594,130307430506541),(598,120407396073604),(599,129203489095812),(601,118211795820646),(605,14832853149),(608,55531578957860),(610,125906228920364),(611,959367885968539784),(612,5704687645),(614,604179122256532828507451064364),(617,73752887702700670920073416),(620,122060287844497),(621,31133492715769044853112836),(622,4949472509238775189835501465280556),(623,1783450743219552262),(625,959369537114906668),(626,9002826357370357186604),(627,238715522013962260),(630,14967070935),(631,14765719760),(632,130857253314761),(633,122060556402896),(634,1148553157460533293),(635,14899970264),(636,14899970256),(637,463901001746030614),(638,8707894651364685422636),(639,98966515982395),(642,15973810377),(643,50583239368723),(644,71335257428897847586537516),(647,129757942841527),(651,972870438513442961),(652,73753109117679898526916813),(653,75566940623001157109194899),(654,1058473471150522470),(657,65893393955510407503380524),(658,529898789820440977057503322140),(662,604181237950540163048855994412),(665,17114259637),(669,1783483732595408962),(670,140203572109414),(673,12752183477),(676,990910679573102740),(680,12550865079),(686,1099007517063979172),(687,122610110759111),(688,17114685623),(689,59929088598036),(691,8191327264457341788313),(692,1148555908454416568),(693,110513200898150),(694,495452590168531017),(696,15839338665),(697,819747498070695971),(698,549494685581025309),(699,17114685655),(701,17114472639),(702,140203639161041),(704,122060287942861),(706,40546159957512831619463159430811893924),(707,9002871395016837988500),(709,51133398310982),(712,269898131830331637137984847878),(715,51683154108442),(719,16577388646),(723,1049464070926041191),(725,1144017671928856721),(726,100059115315228),(729,12550840473),(732,32039965719555534158839836),(733,139653346402505),(734,122060489294037),(738,108307264643142),(741,846776797584752792),(742,1031423831812808851),(744,15973720269),(746,201218077835310),(748,1841997538375368710),(749,1148545459670949991),(750,17114710175),(752,9408902432110982610985),(754,47834460495901),(755,125909316288644),(757,1053962173263822902),(758,1144036915530088606),(762,262470491963644309505084358662),(763,163426825565241273669977767940),(766,2324550987356571828230),(767,163424709428498568361369796612),(770,30529029805961730265759748),(774,140204511518910),(775,8221794228148720679760861250675234560308156694534),(778,15637749862),(779,15235047526),(781,1067478471247413351),(783,1144040212923621478),(788,262473817026188621641226010630),(798,255035597656455968619560566788),(802,486439342995636244),(807,128106460668006),(808,17114783846),(809,16040943718),(813,9002835366218879410324),(815,262470491963644302907209203716),(816,12550856885),(828,255037713424214244062587461655),(830,2251510887994791519974630409420804),(832,36876296268389996135145517),(840,1837528577391214637),(857,2048733842747596854597500652273668),(860,1480779325776148022475750358810628),(861,140203102093414),(865,1099008066819752038),(867,140204511576166),(868,454893802491289629),(869,8560320674033044758661),(873,75566866754951270469378150),(911,855784545454309478),(914,17114521801),(920,409874299294556180),(927,14899937481),(934,1148555909528281296),(943,140203706269886),(944,936841641494454412),(946,139653682012373),(947,14499438098204019703812),(949,14647012050793696116740),(950,14794586003383372529668),(953,2150187987981889525463080228667396),(954,8560320698775345209508),(960,68916741670855888258637977),(961,15053020601789300105250),(962,9371977432520671756390),(973,6678410462054654074921),(981,15973843089),(991,15973843149),(993,216197523877076997),(994,140200283381929),(995,8154442784059604672681),(998,1053962173263970376),(1000,14899937485),(1004,756693807639068712),(1005,359033743667864827568477904900),(1006,139648849559684),(1007,69218862314674768766509204),(1008,59380406312996),(1012,729668911339962396),(1015,1148532267679080617),(1016,963859390498111574),(1017,8449568153646822359193),(1019,1108014714238320742),(1021,810737003167514676),(1023,9076829517442761146470),(1029,130856783577293),(1032,819744202422255670),(1033,729666712316706840),(1039,9002839869818506862740),(1067,9003074085041038983270),(1078,140203504681062),(1083,6107602964),(1098,454896551270391844),(1104,1053962173800874068),(1112,140201222611046),(1117,34088551882774),(1120,125357748953229),(1125,129757741711529),(1129,8412471988114417819676),(1137,55528894341156),(1148,5071211524843159262822410688315495),(1153,1130522268021661844),(1156,8707894651364685938852),(1162,9003078578194030895252),(1164,119988322805685195720671236),(1177,34088820334630),(1179,119988322837214792702468102),(1181,486444288650321940),(1189,454896551404675117),(1193,17114579119),(1198,1108014716520284262),(1200,73752850809212523366490214),(1202,423386197889835030),(1203,54429986775078),(1205,68916151253383460843855930),(1208,12819292304),(1209,17114325136),(1210,15089733908562725355524),(1212,8560284664479895593158),(1213,129207449059484),(1215,32989040254996),(1220,104466222588073),(1224,8744815141316982169778),(1225,454896551404675113),(1229,110511187435660),(1230,454893802491322397),(1231,55528894382125),(1234,270245118056177705),(1237,1049448671051579432),(1240,47834460299284),(1241,12752167065),(1242,120409074065540),(1243,9003002018649833939091),(1246,8449410519962276364451),(1255,1049449226176331828),(1256,1148542163082330214),(1265,30240126771220),(1267,9002857885867424555155),(1268,30240126771225),(1277,34088551882790),(1283,9002984002600916123795),(1284,905332389907341457),(1291,118210050842777),(1292,1044936279962443912),(1300,3984951630217771065385),(1302,9076793500193768792262),(1304,3726625148993857298457),(1305,51682885672982),(1308,761192459732680849),(1310,59380540940324),(1313,270245118056046617),(1315,1099007517265797316),(1316,75566940622974765004636292),(1317,69218973125745250625945748),(1320,414379000178384921),(1323,9003002020299101339717),(1324,73752924596188818204934349),(1325,12752068761),(1326,8560284665580145475785),(1327,29140413947940),(1328,1126003273486491802),(1329,382838957232390169),(1330,12752183449),(1331,12550856857),(1332,463901000940683272),(1336,270248416792387625),(1338,486444291267723300),(1340,15570960495),(1341,328785314934104084),(1342,454914145604149268),(1345,270246217769000985),(1350,50583374045204),(1357,123615100264523036400721926),(1358,60480052568134),(1359,15839395951),(1360,463924643527991334),(1361,391847256133091353),(1362,50583239548948),(1363,414377898519330836),(1364,3959857172),(1366,30240126902308),(1370,65289853454972069885542548),(1372,65289853454974268908798100),(1373,12147990681),(1374,1112510068736827588),(1375,30240126844950),(1380,995381289220677764),(1381,65289927187899670831767700),(1393,12752183465),(1394,414377898989232148),(1397,454900949786730532),(1400,12550856873),(1401,17114267831),(1404,17114259609),(1406,12752216221),(1407,47834460635158),(1408,16949563708187679802494784191038799876),(1409,414379000178581533),(1410,73752592536779443454361757),(1412,972888033719558289),(1413,9224480056517621768355),(1414,247727119583649812),(1415,270246217769132073),(1418,1026913077574344741),(1421,486439341317857316),(1422,828718959976398889),(1424,6789226077372994969736),(1431,83016819294246),(1432,1031440325292630162),(1433,391826912818913288),(1434,12617851033),(1435,12617965721),(1437,382838957366747165),(1440,46732801359901),(1441,995415378645057565),(1444,463904850171043881),(1446,12617965737),(1451,125906229469350),(1454,382838957366747161),(1455,102265050865717),(1457,102258474131485),(1466,6789163018732612755589),(1467,1112518865702125732),(1468,391843407506751513),(1473,1053967671761666148),(1474,12550865053),(1476,184663529318694929),(1478,1130524467246309524),(1480,117659959255191),(1481,7969822195092963901585),(1482,32439284391977),(1483,454889953663721480),(1484,604184865318429938479321612420),(1487,414377899861417989),(1489,954846687443263509),(1490,1053962173263855674),(1495,382838957232504857),(1497,1053962173263806516),(1498,50583239335955),(1499,463903200232415267),(1506,75566940623001154357485715),(1507,609133602644441523639749345288),(1509,4990076932854822215647017906151432),(1512,1053962173263708200),(1514,8187830322),(1520,100063745957947),(1521,328785315336847385),(1523,1098981675453816996),(1524,3959857188),(1526,382838957635182617),(1528,184663529318678545),(1532,32439284260889),(1533,26391030816776),(1534,454889953395154949),(1535,486444290798026772),(1536,9003074083389556687011),(1537,463922444504809545),(1538,58830650449961),(1540,247724370804678691),(1541,8052280037359399938320097612021766),(1542,12617965749),(1543,328780366661976081),(1547,99517815881782),(1549,103915995889692),(1550,76770700660638330011238416),(1551,6107603012),(1553,463904850439495721),(1554,454910294360268805),(1555,9003042532902390931589),(1558,463918595072901142),(1561,148635831811342344),(1563,549494685379813411),(1564,103907338846236),(1565,139652741382216),(1567,8117490738670326751380),(1568,1067479020399444026),(1573,32439150026777),(1576,486444291267928132),(1577,486444291267928137),(1581,55531914240041),(1585,140200484757606),(1586,391847256132993049),(1591,8560320691625230835845),(1593,140204511314022),(1596,604183656060523895077528502472),(1601,102266796204086),(1605,140203101831270),(1606,53881573171255),(1609,495452590436966473),(1610,604186074354943536047022768328),(1612,12550865077),(1613,495452589698629654),(1619,16624574878776449472577556),(1623,55529028624429),(1625,486444289120182308),(1627,1648378493626818596),(1629,486445391383207977),(1632,3800421139085892444185),(1634,391851654649405465),(1635,3800421132487614578713),(1638,32989040255012),(1639,486439342995701820),(1640,128107467563110),(1641,6715371477258046119973),(1644,139650460254269),(1645,17114267792),(1646,954865381221572661),(1657,140204511772847),(1663,127557309145285),(1666,604183655912936430039030988932),(1668,9002839869818506780819),(1672,549498533871845405),(1673,463926291654434851),(1674,32988905807891),(1676,463926292795432998),(1680,1112518865903722660),(1682,139653681987788),(1685,534854781291855228593566269585),(1686,3800421132487614603289),(1689,604183655912936430039031128212),(1695,119988322805682997972582406),(1696,30240126902313),(1699,549494686050910253),(1702,15973810381),(1704,414377900465627161),(1710,391847256133115929),(1711,8412616117598292582454),(1713,9408970009754893353000),(1717,819750800968704165),(1718,1107989974220185766),(1732,1053968221517553861),(1736,1053962173935091798),(1744,418878750978547782),(1752,619044377030187124733630783666),(1757,1053962173263577112),(1760,604183655912936430039030988937),(1761,114903864606728),(1768,108306794856465),(1770,103366307266588),(1771,79791797634489647120973828),(1773,534852968530387177594783252633),(1778,7379400247656378327068),(1781,47833453600787),(1782,8449581680390435315910),(1783,56631627194409),(1784,8634058127776761315525),(1786,8449428540408032542774),(1787,1031423831544315944),(1792,4161200135),(1793,3800484190580187258921),(1799,6715430087282637553718),(1803,1144013822027309205),(1806,76775239001092608731848850),(1811,6678482553739794333720),(1813,9224227824150620053674),(1817,463922444504834121),(1818,7382818883),(1825,7248584771),(1828,46733271146515),(1838,611616132294680556470953148616),(1852,391847256401567769),(1853,8117454704923425013893),(1861,574473397570472579474476269700),(1874,102266795630643),(1875,9076798001593163866135),(1876,47834460299289),(1877,486444291670581253),(1883,122605680648262),(1910,837769590276005924),(1912,130307497607301),(1915,12282405021)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2445874 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x95c1c1859f1795 0xa142ff84df11ca 0xec44b8bfb0ed6 0x239203ac8351236) (w 0xec44b8ef702c2 0xd8c0768438816f 0x2dc07388790d2a 0x253403c88cd1256)) (q (w 0x10e41b1410b8036 0x1ae409f418b8d2a 0x4fe02e816305fa 0x4fc26282e307b1) (w 0x3b403a852b0dd2 0x20d40f281e71d52 0x2ed4389801f1236 0xec44b805d173e))) (q (q (w 0x52c0238c94827f 0x349447286a70c22 0x21e40a684bb1dee 0x25340858469027e) (w 0xec38988970036 0x6e2d48079119a 0x215c64a8347187d 0x28402387130d86)) (q (w 0x7040c787dc80f3 0x42e1248237068e 0x2e641be80391cf5 0x1ab43538d250216) (w 0x52c02380a100f2 0x3bdc44b811911ca 0x6c01d871307ba 0x78c64a40398a3e)))) (q (q (q (w 0x23ec578889680f3 0x25fc554809711ca 0x2334079810b8642 0xe643c84690072) (w 0x52e2b583890645 0x23940a58097112d 0x233419080f316ba 0x24ac05b82df0cd2)) (q (w 0x30ea01cc8790072 0x25e01c801b1d52 0x25c09f83851199 0x2a0a01cc0390b6a) (w 0x25e01d88cd0642 0xa5a09fc1090289 0xf120a2c23104ce 0x11dc2a781bf030e))) (q (q (w 0x127c5828109027e 0x1c404581450fba 0x31bc0f185bb0e22 0x93c55f408b8cd6) (w 0x42406c87010ffe 0x26f438087fe81b3 0x3643ee823104ce 0x5542d28135056a)) (q (w 0x157c2f68955001e 0x13bc27c851d08ee 0x22c04d809905ea 0x31bc1ae801b02b2) (w 0x25c43c81d90cd6 0x233401c894d0b76 0x10fc2ad408b8076 0x16244aa81c908b2))))) (q (q (q (q (w 0x34943ea83731176 0x246406d815f02b6 0x8844bf8d150aba 0x7640458ccd040e) (w 0x78c190809710f2 0x20d401d866b119a 0x1c4400d801f1236 0xe44a685bb1256)) (q (w 0x13bc2158dc28117 0x1ea04bc477075a 0x26d401b86df0366 0x1b840c4836311f6) (w 0x11d427480b309f2 0x144c2a7842b089e 0x24406d85191a4a 0x34b40b180470142))) (q (q (w 0x17404b8955026a 0x246c41a808b112e 0x24ac388801b003e 0xd7401c894d0b76) (w 0x12340e58556806f 0x269410a815b0dda 0x233419081d90216 0x239441a819d05ca)) (q (w 0x17404b8955006e 0x253438885bb1256 0x1ee00f801b0072 0x16dc08682a31839) (w 0x1624348874b0342 0x1cb417a84f90bda 0x105447d83f912e2 0x23341f683830cc2)))) (q (q (q (w 0x2542ec89370f52 0x246c41a82fd09be 0x2cca045c3cb11ca 0x1f0c03a409181ba) (w 0x23941c182e10116 0x2440f381e5006e 0x25c4aa807b10f2 0x17400f801b0e22)) (q (w 0xe44a685bb1256 0x139c11388fa8037 0x6c46680eb1552 0xdc472807b10f2) (w 0x25c41a582608037 0x6c44b838915c6 0x25342dd803711ca 0x312c43c401b8072))) (q (q (w 0xfbc47d833f035e 0x257c5a68389082a 0xec46683210036 0x21e462588fa806f) (w 0xc8419f81af03e2 0xda40ad80868073 0xc8400d801f07ca 0x233401b88e5060a)) (q (w 0xe420940378076 0x233400d895f006e 0x16ac05140378076 0xac438a82b3001e) (w 0x1aca007c3dd1dee 0x1742d88c2501c2 0x25340b0843104aa 0x20d477b88e5001e)))))) (q (q (q (q (q (w 0xdc44b895f1236 0x95461d400f8036 0x246c41a85b51d52 0x6c01b889712be) (w 0x86400e836c8073 0x3a403e85ff00ea 0x58c0d381a5033e 0x79448d8835026a)) (q (w 0x2e5a00ec09103ce 0x23941c182e10116 0x740d4816280eb 0x25c4aa8075026a) (w 0xac438a892b00ba 0x7940f38039129a 0x225c4af800f10f2 0x3e00f801b006e))) (q (q (w 0x336410c869f14e9 0xe61c1866105c2 0x86434f83cb14e9 0x102408f8ac880eb) (w 0xb5c46082af1572 0x255423b84dd05ba 0x257c234805d003a 0x21e43b287150b52)) (q (w 0x7609888e5028e 0x24ac0d5823308f9 0x4c41678413003a 0x21e401c807505c2) (w 0x225c4af8765028e 0x16a400f801b006e 0x834230401d801e 0xe475488e512aa)))) (q (q (q (w 0x95449580b710f2 0x16a400e894d184a 0x257c48d8835001e 0x3e00d8037112e) (w 0x3ac47d802910f1 0x32cc19b8be90d3e 0x3c4668321043a 0x6c4af8037112e)) (q (w 0x2d7c1fa8320801f 0x218200dc3b70826 0x761f283ef1692 0x5d4120867b1541) (w 0x74412c8b490fce 0x216c434801f9a7e 0x2be443080af074e 0x2ebc72480db10f2))) (q (q (w 0x2fa41838aa9052a 0x147c43287f909fe 0x21e2014c1530656 0xde01488630892) (w 0x16b410a840710b5 0x147c41c829514c6 0x2c3c52d885a80f7 0xfd403d8a6710c2)) (q (w 0x218c01b83c710f2 0x14843a540298052 0x180c34f86250dde 0xfc58e885a806f) (w 0x1cb41e0803710ea 0xe445798861061a 0xa442f85b310c6 0x1f610f837e80f7))))) (q (q (q (q (w 0x21e014853310bd 0xc3401b803f10e9 0x105c43183b70e5a 0x14442d838f0f8a) (w 0x1ec41c808710c2 0xa442f88650ff2 0xd6c1c7885a807f 0x218c430830d05c2)) (q (w 0x104c1f283f507f6 0xa442f803f1872 0x74c0f0402990f2 0x82c184832e807f) (w 0x21e1c38b2080f7 0x2a9a045c65110f1 0x3cc531893b0e92 0xc1453388608123))) (q (q (w 0x20e400d832f012b 0x234c5f488630122 0x3542048c27b10ea 0x25441c8a630e8e) (w 0x2565f488630dda 0x25604a801b065d 0xd8c014853d10f1 0x2460488095042a)) (q (w 0x1cd41bf82830f7d 0x2561258c7310da 0x3042d880210c09 0x2ffc62980a50c4a) (w 0xda42188695183e 0xbd418688690dba 0xfec4b988611162 0x8b443187f907ca)))) (q (q (q (w 0x8601486510496 0xdfc43484671a99 0x86434f8735014a 0x8404a8c7310da) (w 0x8601488790496 0x31cc436873506fd 0xfec4998860812f 0xf44431809707ca)) (q (w 0x322c12584f5049e 0x1c4c05088790ca2 0x8443a8029098a 0x25a010c09110be) (w 0x92c6a686df0af6 0x8442d861510f2 0xd3c2e740218052 0x1f603e86c68053))) (q (q (w 0x1b0a048c6970be9 0x12e46d0409786c6 0x1562051c58b0b72 0x9640ae403f807e) (w 0x145459840a592fe 0x2be38880770a9a 0x15fc08b8a070161 0x13ea058c4450e22)) (q (w 0x64c27c40b383ea 0x217c00e82b8816f 0x10ec3f4401d90b6 0x21bc00e84e30056) (w 0x218a00ec3630042 0x216c1dd8259027a 0x1af443286d90cd6 0x118c35d82c51072))))))) (q (q (q (q (q (q (w 0x21bc30883f110d2 0x15dc43886a70042 0x36643c856110c2 0x217c00d807b0149) (w 0x36459a838d10b6 0x1aec16288390266 0x2184438846310d2 0x1a9c2b0857707e2)) (q (w 0x1c4443287f90c22 0x36643c802110de 0x742d6801b1349 0x4f41c6886310be) (w 0x21bc38888650266 0x9641ae827b0042 0x2cc1f283b08037 0x74435b88791692))) (q (q (w 0x80c0fb8524803b 0x14f400d801d10be 0x21e4010886f06ba 0x21841fd84128037) (w 0x13e200dc8790036 0xdfc23d821f0afa 0x21e4010886f0d5a 0xb14438401d81b2)) (q (w 0x21a441c88610406 0x15c459a8b4d0a7a 0x84437801b10b6 0x218200dc01d10f2) (w 0x25cc4388ae3058a 0x21a417a82031072 0x15c4465853d0bb6 0x21e4010886f0cd6)))) (q (q (q (w 0x39c29240b3803a 0xeec1018863027a 0x2194430853d04b2 0x7443c802110de) (w 0x366059885b0036 0x11c425b80250171 0x17406b8d1500f6 0x20e4438845910be)) (q (w 0x2be410188690706 0x1fe429e80e7082a 0x1874010886f10ca 0x2cc42d801b076e) (w 0x7443c80d907f6 0x217c4698be88037 0x1cdc1c4838310c6 0xfec00d875d082a))) (q (q (w 0x37bc224401d8e3a 0x252012c3fb18c6 0xe0c17688690516 0x21d420a84130562) (w 0xdfc0c983fb0036 0x844378561043e 0x9400e820110e2 0x101c42d801b10ea)) (q (w 0xe6c0dc822e803b 0x37bc300808b18e6 0x21d400e886118b6 0xb3c03e40258036) (w 0xf942f0835b0506 0x1f6012801d10c2 0x1adc09e801906d5 0x1834639806f04b2))))) (q (q (q (q (w 0x2194186802500fa 0x6600e88610042 0x21841fa83bb0825 0xd0c2094025803a) (w 0x245411e856910be 0x13e43a687510d2a 0x1ccc1bf81c70326 0x6437987050e6a)) (q (w 0x84437802510c6 0x6c43a801d10c2 0x9608a873e8033 0x2a7410188711bca) (w 0x21bc3af86b70496 0x6e00d88750042 0xb7c3f787c700b5 0x37940f7405b822a))) (q (q (w 0x21c40fa855b00b6 0x6c2e9821f0402 0x2184010886f14b6 0x6e00c885b003a) (w 0x16e09983951725 0x4ac02d837b03e9 0x25cc431830d06d2 0x216c00d83e507ea)) (q (w 0x21bc00e88610032 0x21f200cc8790042 0xc9200dc3950722 0x865b1801d843a) (w 0x2d8c440838f116d 0x1be007885880b7 0xbe4719897b00d9 0x7e428786dd008e)))) (q (q (q (w 0x24ac039809b05ea 0x5044aa81710676 0x1f7403b81fb010e 0xe0c18b851f1c2e) (w 0x21643898c271dee 0x36c022407d801e 0x1c4c03e82370cb6 0x4c401c869512be)) (q (w 0x1cb459b85b50e96 0x23ec66c88590032 0x9ec330800f1dee 0x116196806e8073) (w 0x1f609883910751 0x29d2043cabb00dd 0x86434f83cb0b6a 0x11401d88970117))) (q (q (w 0x256043801912be 0x29d404dc5a90561 0x2544a6869f0796 0x11410c80870032) (w 0x21e01d889712be 0xb4039809905e5 0xe842638781156a 0xe441658133020a)) (q (w 0x1a7c316842b022e 0x3c42c807d0432 0xec44b808712be 0x1a7c51440958e2a) (w 0x257c04a894d008a 0xec44b80871256 0x1c4c4f38e1c808b 0xe4408c4087808a)))))) (q (q (q (q (q (w 0x1c4c00c806f07ba 0xbd43c24095808a 0x131c003804f14d2 0xec44b80b10266) (w 0x8dc3ee82070722 0x1e2003c0450492 0x1c4c05080470c3e 0x16d43a58695008a)) (q (w 0x1e604a83cb129a 0x308c14083e90701 0x1a6c03c825903a2 0x1c4a685b50e96) (w 0x1cb41e58835040e 0xec44b8b95012a 0xe4404383cf11f6 0x1e022871300fa))) (q (q (w 0x1904095802f02d9 0x1d2c12c869506d6 0xf2c28f85b500f2 0x1c2c01d8897012a) (w 0x34241ab831b0fba 0x2532017c0450e26 0x1cb4003802f0fbe 0x21c1e788fb061a)) (q (w 0x114389807d0722 0x26c40eb8954800f 0x36c08b894d00f2 0x23ec396861d000e) (w 0x1f41c88087079e 0xec44b80450e26 0x5041fb4007812a 0x4cc1d080af0cb6)))) (q (q (q (w 0x239401c894d022e 0xec44b8391000e 0x1e03780450e26 0xe2c003855105d9) (w 0x6740078859166e 0x2e1453888fa805f 0xbc00c8007119a 0x1c46683c70716)) (q (w 0x112c037402f80de 0x3e400c4039805e 0x4cc0d78aa9129a 0x23ec0078859166e) (w 0x1c466802f0072 0x5240348104805f 0x36c4b8817102ee 0x21641c58aa9082a))) (q (q (w 0x1c466827b001e 0xe447d400f805e 0x1ba007c8e5001e 0x3c44b88e50092) (w 0xbe0a38018801f 0x36c0b8812b1175 0x2334190800f12fe 0xe5420a83e5000e)) (q (w 0xf9406181ae8073 0x2e1452d841711f6 0x25345a08019072a 0x246c41a80390266) (w 0xc840ac800f060a 0x98a01cc007119a 0x6bc02380850926 0x54c00c801f0242))))) (q (q (q (q (w 0x20d44a68b3b1c92 0xcbc10381591236 0x24ac4bf80db060a 0x257c587836301ce) (w 0x225c190800f1326 0xee00388cd0072 0x25c05280e3003d 0x24ac01d851f0e22)) (q (w 0x81c105836301ce 0x2c3c197897f12be 0x246c41a83211326 0x3c00388cd060a) (w 0x1bc01c889702b2 0xe60d78018800f 0x44400c403b9676 0x19c0668d2a808b))) (q (q (w 0x1be1f9800680d3 0xa203cc47b17a1 0x13dc4a982f5038e 0x1c6c1008405000a) (w 0x1f617a8cda8053 0xa7c0bf817b0b21 0x1cb41ce839f0e96 0xf944b980ab010b)) (q (w 0x16d41db87fd1106 0x2bcc43f8415061a 0x22041ee80190262 0x21e1f08007079e) (w 0x197c2b7825b165d 0x1a6c0258501012b 0x14ac43b8b9f0ac6 0x62c04e84390a7a)))) (q (q (q (w 0x1ff444185751126 0x1c6c076872d0b6a 0x14cc443887f061a 0x1c94003888f0402) (w 0x3b44d8888f000e 0xf3c00c8881010e 0x62043c13107ba 0x2bcc007409787ba)) (q (w 0x2661c1800f86ba 0x1c0c1b5824f13a1 0x92c32883e50eb6 0x4d400382c51546) (w 0x118c04c887f061a 0x11dc08a888f110e 0x21c44681331076 0x13ba052c3cf1102))) (q (q (w 0x93c5bc83e100fa 0x1d2c2d4896113a2 0xedc35d88930d3e 0x4c4043888d0e2a) (w 0x118c00380a50e5a 0xf3c440830d0aa6 0x1f475b8004815f 0x20ec1f081170742)) (q (w 0x22340578459058a 0x11a400380a5010e 0x1f4299887e80fb 0x16046b1407d800e) (w 0x8042bb82030d8e 0x2bc03e888e815f 0x21c44680a5000e 0x1a7c04d874a80fb)))))))) (q (q (q (q (q (q (q (w 0x221c0fb88930137 0xedc00380af00fa 0x1cb40988087111a 0x1f605283cf1102) (w 0x1a043c11d0031 0x11fc44640a5843e 0x2c600d8414815f 0x1cc2059c45d1dd9)) (q (w 0x334c19740b981da 0x2b2a066c8b51d4a 0x23c46440d9880a 0x3b407588c2811f) (w 0x16c434e874a81c3 0x3ce154869281d3 0x41600881510e3d 0x236c46e8ea91081))) (q (q (w 0x1c440c98a588217 0x26c41d88922821b 0xd6c00386b707ca 0x44618684c503a2) (w 0x1cc432280e90121 0x21245ca8bf917e2 0x2a3400389230052 0x205c39685b50786)) (q (w 0x2460ce851f11fa 0x14f4028879b1091 0x4443a58695000e 0xf0c2da88fd102e) (w 0x221c04889270e5a 0x16d454689228123 0x22f42d9884881d3 0x18344918b0314a2)))) (q (q (q (w 0x4462da873707ea 0x1aec21e860b0251 0x14a43a58927097e 0x3dc07286ef00ea) (w 0x248c23180e90a06 0x23f440b832d0052 0xc342da819d0a3e 0x44447583c30e5a)) (q (w 0x2124076809081cb 0x444475827b01ca 0x212401480e88123 0x24445e8c4b01f2) (w 0x147c003811111d6 0xe445254029833a 0x13f2048c1170266 0xf3c4c840e587b6))) (q (q (w 0xd24276800481d3 0x46634c86808223 0x152a08ec1c50031 0x486289813308f6) (w 0x1c542a581730999 0x177417a80a88253 0x92c2778b8d19e6 0x215400f81330ca2)) (q (w 0xcc40ef80db01c6 0x26940d781f10032 0x244c1588927065e 0x7e1db8305105a) (w 0xc1419782150075 0x7e00f8949076e 0x392407d81cd0bfd 0x27ec45d839f0156))))) (q (q (q (q (w 0x25cc1de872d1552 0x112420988f707ca 0x25246a083051226 0x54c003851f003e) (w 0xee57e8018803f 0x139a07dc22d000d 0x804003412b81d6 0x1cb41838bd4827b)) (q (w 0x1464384810c827f 0x19a46f68a4704d2 0x17c08a844505be 0x2afc404405f8e22) (w 0x33fa021c0410086 0x38c32f410d838e 0xb9c33e40f581ea 0x55c0698bc48283))) (q (q (w 0x51e09a8326828b 0x1bc416d833318f1 0x11ec00541498dfe 0x1bcc5c68d051206) (w 0xd8c1af414b8e0a 0x39630880e482a3 0x13620adc0470a39 0xf3c4c4415d8676)) (q (w 0x58618981f282bf 0x1b2a063c0c70275 0xcec39f413b8cd6 0x5c6389838c82db) (w 0x4620b9c7150a59 0x12cc23041198e5e 0xc6024803082eb 0x5f2024c3c70899)))) (q (q (q (w 0x10843b9412f825e 0x5ee253850882ef 0x189a0bec7130b09 0x1cac1bb417f8d3e) (w 0x15624d8054830f 0x1a042c3c10109 0x1c74003418b8e6e 0x67e38d8006831f)) (q (w 0x1a0d0c733000d 0x194400341a58e6a 0x6a62008006834f 0x1a0d5c74f000d) (w 0x1d4c00341ad8eae 0x6ce1258006835f 0x1a0dcc6bd000d 0x1d4400341bf8d8a))) (q (q (w 0x7263aa8006838b 0x1a0e5c3fb000d 0xff400341d787ea 0x7861ff800683b3) (w 0x1a0f2c247000d 0x1d6c00341ef8ebe 0x7d63ae800683e7 0x62003c759000d)) (q (w 0x41c00c40818102 0x4260848018820f 0x62080c1010031 0x6d400c41f787a6) (w 0x46e08d8018836b 0x620ddc1bb0031 0x12ec00c407f80fe 0x5360a6801883f3)))))) (q (q (q (q (q (w 0x620e0c1c10031 0x6f400c41c38386 0x6660ce81988033 0x2220cbc19d032d) (w 0x6740464089833a 0x48e0ce8122811b 0x3120cec19d05d9 0xc1c06140c597aa)) (q (w 0x6f60d986d68187 0x2a20fdc5a70365 0x1a4c0f982f10f56 0x1bcc37886f50372) (w 0x6cc3018c928403 0x7ec37042038d6e 0x7ee08a83330dba 0x13e2105c2cf0db9))) (q (q (w 0x794054420d83f2 0x100c09e8462843f 0x8b60ca8653000e 0x8be02e8c3314f5) (w 0x1522118c6b703dd 0x7ca119c045005e 0x116423841a98352 0x8f62338504846b)) (q (w 0x90e0d9846708a5 0x7fa123c07f0385 0x11541ba41ff8c2e 0x28c4420424b9412) (w 0x235445a88db11c2 0x20fc1dc884284ab 0x27ec11442579076 0x14e42c34229819a)))) (q (q (q (w 0x96e18d871503fe 0xd9c186896b11e5 0x2d0c04b813d1baa 0x35ac139825b0006) (w 0xf940eb81d90b32 0x16a412781f3000e 0x119c02381b3034e 0x104c166813084b7)) (q (w 0x7640f782db0dba 0x6940d0801504e6 0x96e02381b304b6 0x29c5f08b95002d) (w 0x6cc2e8825a802f 0x96e1348276814f 0x69c38181a50342 0x99e16d800684c3))) (q (q (w 0x29c2e886df04c2 0x123a053c1a70366 0x3032136c2df08ce 0x72c0fa4273812e) (w 0x25c20b427d831e 0xa160ec80a88503 0x1f420b428785ea 0xa2e0c780068513)) (q (w 0xa560d281a11705 0x98403781a704b5 0x1c16d86de84b7 0x141214cc615034e) (w 0x784142429f8cde 0xbd42c18004850b 0x7bc0038285033e 0x8fc1668238854f))))) (q (q (q (q (w 0xaa62f38e8a8473 0x67417a82d30ec1 0xaae59a81d7050a 0x342403187f30551) (w 0x18e389829b0226 0x3032089c1d10365 0x8e403142a98262 0x1d2a031c6830d9e)) (q (w 0x6cc11cc1d11906 0xa2420b800f076e 0x1adc34a85a91932 0x1a0c17082cd00c6) (w 0x7446fa406389a2 0x1dd400781b31bee 0x11ec00580130bce 0xb8416686cf0d6e))) (q (q (w 0xa02157c68309a2 0x8dc40f42b39686 0x48e3898123095a 0x9e45ab823900f9) (w 0x16a400781bf0366 0xb8416686b70d2a 0xedc64c868309a2 0xb3438983530473)) (q (w 0x44268868305c2 0x6bc20a42b5863a 0x1c4c15a86310a36 0xacc2ce82e1059a) (w 0xad62688683055e 0x48c0048239082d 0xabc15981f9056a 0x134417082cd00c6)))) (q (q (q (w 0x109c21240638d06 0x1c5400580150026 0x48e23d8133022e 0x8e61f081d11081) (w 0x75c44083c30c89 0x3b40e8807d0826 0x14bc1b18d5e855f 0x2a3446e84390222)) (q (w 0x6cc11c80ed055e 0x1b4435b86950b52 0x18c1c8838f0706 0x2f4211cc00303f2) (w 0x8e42f582af8226 0xe0c34186b709a2 0x128211cc063071e 0xe3c11c847b055e))) (q (q (w 0x1adc34180630706 0x1854053406389a2 0x69c12d84030473 0x4c214826900c6) (w 0x134423d80150016 0xb340238276855f 0x10a415782a90b3e 0x2c13480150026)) (q (w 0xabe23d806309a2 0x257436a81650829 0xb4019826d08c6 0x14c405f83571492) (w 0xdbc29c85370a2a 0xe0c18b859f0da6 0x1a14343871500c6 0x8e43fb402d855e))))))) (q (q (q (q (q (q (w 0xce01682af12ba 0x1a1c233864f0459 0xa6a05fc033055e 0x370469980a7071e) (w 0x14440ff84af023e 0x47e38a846308ee 0xa8408f829f014d 0x1a9c0318033017e)) (q (w 0xb415786850d0e 0x69c387402d834e 0xc7434287150a2a 0xb61578687005a) (w 0xbd4019c2850829 0x284353825a817f 0x18c05f86de823f 0xb3434382a6817f))) (q (q (w 0x2fc1c8802d09a2 0x2fe03186df05b6 0x2fc09882850825 0x47c03186df05ea) (w 0x8f205fc06309a2 0xdc4140411f80c6 0x8b45a181f3014e 0x18c26884b10d0e)) (q (w 0x47c05f8615005a 0x10a42014165834e 0x2c13480150026 0x7fc2ce806e83ff) (w 0x59416682a9014e 0x11c03184d1034e 0x29e08f80bf0c2a 0x23ca05fc28503dd)))) (q (q (q (w 0x964611884318ca 0x47c6f788e0823f 0xa1409e80df023f 0x105403e83e5001e) (w 0x29c1708005082e 0x17c031829f05be 0x238206fcc99022a 0x37bc42a8951028e)) (q (w 0x1842578205049e 0x1a241f381f30dfe 0xb340cc86870d0a 0xce4098807d079e) (w 0xe440aa84130682 0x4946c840618706 0x47c1678dbb0942 0x220208fc47b09a2))) (q (q (w 0x21fc44781259cf2 0xf940eb811f1076 0x142e981e500c2 0x11ec14f82df09a2) (w 0xe0c08a805f005e 0x18c05380df0722 0x18409e802480c3 0x210c4068050804b)) (q (w 0x2d0c6ea8c2311ce 0x62030c4d1094a 0x1fc237819b068e 0x665a180150026) (w 0x42c12c8aa506cd 0xb4427280db01bf 0x120c38086f1017a 0x7e40888005000e))))) (q (q (q (q (w 0xb3c00c85990b3a 0x29c26885a900c2 0xe441c180250006 0x6603182df0dbe) (w 0xc343018eab0c79 0x220c43f88811126 0x76405580191076 0x102c0f081d7050a)) (q (w 0x29c34a83830722 0xf940018063053e 0x12941594019804a 0x64170802509a2) (w 0x1865a180968033 0x6408fc6690dbd 0x36ea00cc2df00c6 0xf420c839100a2))) (q (q (w 0x2f44606840f1022 0x25c00580150026 0x16640f7403d83f2 0x94001803d1686) (w 0x1a9c1b184d1053e 0x1d2a01ec0a700c6 0x300c20986e5076e 0x166409e87cd1b22)) (q (w 0x29c01e81ef0ba6 0x134434a85a900c6 0x26945e8403d8d4e 0x300c20a83950dda) (w 0x4f42a68d91024e 0x1c440f785d30286 0x109c21188a1005e 0x5400987cd02a6)))) (q (q (q (w 0xd8c2688bb30016 0x3a201ec03d0d4e 0x6a2074c31903ae 0x4f40034127831e) (w 0x50e14c81a7111e 0x59609e819f0321 0x1164217803f1805 0xfc07488bc807f)) (q (w 0x1b94396872b068a 0x1894721874b0446 0x180c339869514ea 0xe5415584148323) (w 0xb342d481908337 0x21fa0c8c3cb09a2 0xb40e5887d1296 0x64414c81a703e6))) (q (q (w 0xb3434386830796 0x2c6a0c8c02f09a2 0xa9447941a98446 0x5940d488c501d2) (w 0xf2c0c881430096 0x1a1c01786950b52 0x50e26882cd0d06 0x174c0c8c1d703dd)) (q (w 0x1b943968c03068a 0x12c0b289510e96 0x224c49383cb0532 0xb3434386830286) (w 0xbc26886950b52 0x6a61c78c988287 0xf241e18bb3174a 0xfc0d98298840b)))))) (q (q (q (q (q (w 0x1b94394872b0c4a 0x8143a587270dc6 0x2f440b284190fe2 0x2c00a80130f9a) (w 0x50c1678b8304d2 0x11ec26886950b52 0xfc0164143805e 0x1ca43958bb30c4a)) (q (w 0x1d2c10e86e30dca 0x106434a85a914ea 0x9a40b280130fe2 0x134423d800b002a) (w 0xb470185ea807f 0xfc1e48bb30552 0x4c3e681650fe2 0x2e0c134800b002a))) (q (q (w 0xbc23d84d1059e 0x3a4464400b8286 0x1b9c39689a5068a 0xfe34a8def0e96) (w 0x72c0eb80b31191 0xfc0d381f3005a 0x16a40a1802f0796 0x2c16686830d0e)) (q (w 0x50c2d4807509a2 0x1a005c00b005e 0x14a2016c13d033e 0xf240fc403f8a06) (w 0x88c059c74b0346 0x189431680b50dc6 0x3a634a85a918a2 0x1bac371899f0165)))) (q (q (q (w 0x3d2059c6950b52 0x236c3a589e30e52 0x16740fc827d0792 0x84c0d185890b32) (w 0x208405986270446 0x3a4218842f016a 0x2ce34a85a91c86 0x1436882f5017d)) (q (w 0x2ce00580b2817f 0x3a60d281a10f99 0x18c07ac1531179 0x50e00580b31242) (w 0x81c64683eb11d5 0x28f437888d5117a 0x1c14585e50c06 0x1f342cc81f900de))) (q (q (w 0x36c2818695059a 0x248c49085a9151a 0x13440748143005a 0x23aa0d1c00b0166) (w 0x23541ac8c8d079e 0x1c14587010de2 0x7341e08182800f 0x1cac2cb87930e96)) (q (w 0x155c060865f0eda 0x188410880070ba6 0x140c40b88fd040e 0x8c06d802d1246) (w 0x28f40534007886e 0xfc5468695000e 0xb449185a91242 0x19cc05980e90286))))) (q (q (q (q (w 0x68c2588b43059e 0x248407a800b09a2 0x2322003c00b0166 0xa12053c153014e) (w 0x238404984970156 0x7bc14581d307ca 0x38cc22c85d30ab2 0x140c01f8023014e)) (q (w 0x16a40168951151a 0x2c4a489271226 0x24e2688007052a 0x2e0c46484c903f1) (w 0x2524049868300c6 0x1e268800b000e 0x94c2b9801b01b1 0x22dc32f88c5142e))) (q (q (w 0x1ca441f8c930c92 0x38421686e30e5a 0x333c3a580db0046 0x141c1e58439100a) (w 0x16a42c481f90992 0x2eca005ce350a3e 0x134434a800b02a6 0x1c07a86a706c6)) (q (w 0x6cc0df80630d6e 0x278c0cd8ba28017 0x9f446d81d1111a 0x16642ce847b03f2) (w 0x1dd41038b1a8037 0x228400a80130852 0x16a41e3801b1de2 0x1a9c1b184d10d2a)))) (q (q (q (w 0x24e1b080b48037 0x18c0d9800b0036 0x1a9c26886b70d9e 0x2ac042400b800e) (w 0x75c14288f11d4a 0x2d4483882107ca 0x11ec0fc81ef0516 0xd8c2d485990b3a)) (q (w 0x310200dc0070016 0x1d2c01e872d03ae 0x2c00386950b52 0x29e023825a807b) (w 0x10a401783cb007a 0x3bc445080150026 0x1a9c00583630036 0xd1200dc4d1000e))) (q (q (w 0xf2c3a5872d03ae 0x16a42cc81f903de 0x2c00383630d2a 0x174c0c88c408167) (w 0x140c01e8c030782 0x1f3400d800b06c6 0x1c35384d10166 0x7740e5814e8037)) (q (w 0x15942b7840503de 0x4c134813d033e 0x364400d80a6807b 0x4c2148427007a) (w 0x2c0598ef1002a 0x1e26880070d4e 0x2e00382df023d 0x64009c1310825))))))))) (q (q (q (q (q (q (q (q (w 0x2f4451e821d1766 0x2e0c28284670cde 0x1c2688695059a 0x18420940158016) (w 0x1c2688019004a 0x7cc0c783968037 0xedc1974025882a 0x1861cb8ea5082e)) (q (w 0x2c5401281cb03ae 0x2340174025811e 0x266c6ed8455006a 0xcec16f828503b2) (w 0xd404681ba814f 0xd60548ddb1336 0x3bb2057c0af1291 0x1db43c480fd162a))) (q (q (w 0x106c18080410182 0x2a3401f82290046 0x67401780cd015e 0x13400881eb076a) (w 0x1c0401a82fb049e 0x104c0f9838b076e 0x174c0f280a7082a 0x940ac833b017e)) (q (w 0x134434a85a90036 0xb3c343800b05be 0x27c33780150d12 0xb7c36f800708ce) (w 0x6c4624015800e 0x16a414f888f0092 0xb3c0058951000e 0x2e26880151b22)))) (q (q (q (w 0x105c01282d30179 0x1b7c1cb86690906 0x64142800502ba 0xa2c16f8695053e) (w 0x1674037859903de 0xf2005c0070016 0xb438281a50342 0x2282005c4d10016)) (q (w 0x29745d9811502a6 0x1b3c00382df09a2 0x5600580630d06 0x54c4628a51107d) (w 0x27a442740198b52 0x6405a801b91b6 0x18c16f827d0222 0x5b40fc847b0b3a))) (q (q (w 0x2c00380150b32 0x1b7200ac6d90017 0x660058005035a 0x4a2011c8c10239) (w 0x960438c1b005e 0x7ca01ac0230465 0xb4231403d8366 0x4f40fa404184ee)) (q (w 0x1361e088ce8093 0x6ca031c28503e5 0x7bc22b86b7153a 0x159a037c13d02ca) (w 0xf2053c40503ca 0x69c0d9828504c2 0x72c0c781f2815f 0x2314551883e8167))))) (q (q (q (q (w 0x13bc186813d0266 0xbd445b88b509f2 0xf9414281d70396 0x20fc09a855a8183) (w 0x13a42e240f5916a 0x3d409984ef157a 0x7cc05981a708b2 0x7bc09e88c50ba6)) (q (w 0x169c1c480f481fb 0xe5a088c46908b2 0x1fec08881050c2a 0x104c0ce81090236) (w 0xa0c48a8133082a 0x71c36e822b0d5a 0x1c140c581a11766 0x2942e980fd0de6))) (q (q (w 0x7bc0f2813d118a 0xb3c1418bb2820b 0x1b7434a808f0213 0x17c33782df08ce) (w 0x7bc0528105117a 0x22f40d080fc811f 0x1b7c6a682df1766 0x23e0f780a5011e)) (q (w 0x2a207ec5810529 0x76c0e1400d801a 0x2382082c10709f2 0xeac2a44111801e) (w 0x34444a4411b822a 0x12945c1810d0236 0x15c434186950016 0x23dc396829f0cde)))) (q (q (q (w 0x67c09e8094821b 0x14ac4a8869b0a02 0x27405c874b0ac6 0x16d40768ea9173e) (w 0xc343968913105a 0x256493804b11ee 0x326c08dc5d30461 0x116408fc3e50ab6)) (q (w 0x5944a881351546 0x249c02580951292 0xca04ac8f7061a 0x19bc0868a1900d6) (w 0xf3c09883b7012a 0xce0888417012e 0x1b7c6a682f5015d 0x2be30a806b8366))) (q (q (w 0x6f2019c8930066 0x34444a482b10016 0x43616f872d08ce 0x254409e80fd0059) (w 0x1adc4a4811516f2 0x4340e8825900a2 0x3f61868913105a 0x622086c47709a5)) (q (w 0x254409a81299712 0x16d44a48715021a 0x249c02e874b0b52 0x1cb4489882d01fa) (w 0x17409440fd91ee 0x4d4489882d124e 0x964121410d92a2 0x4d447b830d06d6)))))) (q (q (q (q (q (w 0x43647b810d12a2 0xb7c0ba8a9f03a1 0xa540e3880a8253 0x2540d9813d005a) (w 0x3f434a810d0252 0xf3c04b81110066 0xce20b83b70262 0xa545c181950e1d)) (q (w 0x4540114095834e 0x21c012802f02e6 0x9635b81128047 0x329a043c3cf0825) (w 0x5c0968259018a 0xbfc6058209042e 0xc342fa853b015a 0x3342062cb9517f2))) (q (q (w 0xbc150840306e6 0x37401281a70e2a 0x32c4a4860101b6 0x143409682c9191a) (w 0x964127830d0302 0xe0c470838f1126 0x6c43a540cb8066 0x2b4377858d0b2a)) (q (w 0x96406585ff02ee 0x20b43e18c09002e 0xf04186872d1226 0x23845fc838f1126) (w 0xe7a00bc0330706 0x62437783650b2a 0x94412c827f0f06 0x2e545fc85d9061a)))) (q (q (q (w 0x32e09e81ee815b 0xc345bc802512a2 0x5c17f80ac81bb 0x1cb4489882d018a) (w 0x23841c788930782 0x104a00bc0330706 0xf0407e80ad812e 0xe3c449808711ee)) (q (w 0x316019838311c2 0x21c47b801701b9 0xe0c470838f1126 0x31434d86a30066) (w 0x2c36e40138026 0xbd4043c4f9002f 0x254409e80c5804a 0xa1447b830d1546))) (q (q (w 0x224c1c188e103ae 0xcc00983e5071e 0x252418180848027 0x2c27780338266) (w 0xa1405582f50dba 0xcb4140841507ca 0x244c416830d004a 0x21542d988f70722)) (q (w 0xe4400740dd8026 0x2152007c01310aa 0x6da07ec0131366 0x105c04b82f50066) (w 0xf9414280ab05c2 0xc3406e889301fa 0x244c416800f11c2 0x21542d988f70722))))) (q (q (q (q (w 0x6b427c400f8026 0x6600c84ee8027 0x9f2019c1050239 0x75c0fa40dd814a) (w 0x4160528b8281fb 0xe4086c1d70825 0x91c0bc839e8223 0x1cb41838039050a)) (q (w 0xf9400788c9077a 0x23240a984130227 0xd2094c039001e 0xd60178133008a) (w 0x4a44a4802f0225 0xe4209811111ee 0x44e4cd85a68223 0x140c06a8c030129))) (q (q (w 0x34c2e980a50102 0x13e43b0895102ae 0x76417a8a3901b2 0x249c20a81e1050a) (w 0x7c449839508da 0x2324470871702a6 0x25fa04ac949001e 0x232408883c701b6)) (q (w 0x2564708095001e 0xbd40dc814900c5 0x130c0528b83074e 0x8cc2778b8d09ee) (w 0x2540228133005e 0x75c0fb8410812b 0xf1c5d7894881a7 0x232442a83050222)))) (q (q (q (w 0x2c5419740d5801e 0x3c4648305078e 0x4a60eb803a81b3 0x2a8c22c82411935) (w 0x5944a8412d826a 0x2bc3f3804b025a 0x83c68a891900aa 0x4a447b8ccd0442)) (q (w 0xbc06c82b1124e 0xf1c489882d01aa 0x232442a83050222 0x2564708095001e) (w 0x72c1dc803b11ed 0x44400788c91126 0x72c57140d5812a 0x25604a80d501b3))) (q (q (w 0x2c14a82670db9 0xa5403140d58ba2 0x354277849105ea 0x35340a480be80c7) (w 0x69c2d386d90dbe 0x2524099802500c6 0x224c00788c9003e 0x2544f4885511c2)) (q (w 0x18e470800f1192 0xb3c141810509e5 0xb7c6a086dd0016 0x25240318115004a) (w 0x3c46488e1003e 0xae40ef401f9126 0x215404a800f1192 0x18e00f81cb14ca))))))) (q (q (q (q (q (q (w 0x18c532812b10a9 0x2324449801f0396 0x13ca00fc095001e 0x145c14240638016) (w 0x25241ca8133082a 0x36c07580f910aa 0x7c04a800f1192 0x232404a83c912fe)) (q (w 0x7c06c88e1001e 0x5bc09e8b90801f 0x62c093401f89ee 0x8742188aea812b) (w 0x6e416d820a817f 0x6840dc802c81ab 0x351c371862481f3 0x48a082c69f0862))) (q (q (w 0xf2c08241118326 0x6e436b41058b6a 0xb7c03185708247 0x704240801e80c7) (w 0x11401a823309de 0x8c2e5802f0266 0xe44140401f8072 0xd604b810c8047)) (q (w 0xae2022c18b01f9 0x4445c640fd83ae 0x44608b81330342 0x38aa093c1cb14c9) (w 0x264a0a1c3cf0316 0x13da0a4c8c319ba 0x91c080816903b6 0x7fa080c07f023a)))) (q (q (q (w 0x9417a82ef0416 0x4040fc814d0a46 0xa1403f8417072e 0x69c01c835d03ae) (w 0x105a0a7c0390826 0xe40eb82850202 0x20ec0a9841302af 0x53c0aec88d10fa)) (q (w 0x44c00a414f8072 0x1fc20b839702ae 0x1adc2098039050a 0x57401c835d03a2) (w 0xe41ae801f029e 0x21c0528dba802b 0x7e17a83bf0416 0xa141408391004a))) (q (q (w 0xa02089c0390826 0x5600a811307c2 0x21c089c0a51765 0x9417a83bf0416) (w 0x55e17a8018829f 0x57614286c9029d 0xe9c0144169801e 0x2fe1db8153017e)) (q (w 0x1bbc61b86031601 0x2a3401f80f70862 0x174c09e88c50a06 0xc34396802503de) (w 0x2fc45c8805116e 0x7c41cb81490b6a 0x2fe1ae8413082a 0x2fa07bc13d10a1))))) (q (q (q (q (w 0x2fe00a800f02d2 0x2fc44684c910f9 0x7c401040bf802a 0x35404941498826) (w 0x9404781ef0326 0x2fc0ae81490a3e 0xa1200ac00f002a 0x64c248415d82ae)) (q (w 0x7cc1588e5c82d3 0x35416781b90402 0x7940528bd10342 0x6e403c416d82d2) (w 0x5a40b681ef09ee 0x5441d813302ba 0x7c1424015817e 0x20ec012801f8826))) (q (q (w 0x5600a8131065a 0x69c0d0865303e5 0x2fe10c8aac80f3 0xcec05a8a291179) (w 0x1a7c011815d0266 0x183a0b6c00f017e 0x103426081390b1e 0x29d45ca8369073e)) (q (w 0x21c2e9813d10a2 0xf04396802505ea 0x21143fa8843061a 0x75c14280ab02da) (w 0x3c10c869f07ca 0xb7c00b83a68273 0x2d451488bd004a 0x5e007869f017e)))) (q (q (q (w 0x4cc119842b0c59 0x86434f8023002e 0x2b441f416d801e 0x5409c816d017e) (w 0x22c05a40ad801e 0x4cc0ae40bf817e 0x18a205fc00f017e 0x1034602862d0b5e)) (q (w 0x8f40b080751092 0x174c09e88511976 0x210c01282f5010e 0x75c14280bf0fea) (w 0x3c00a82190d3e 0x26cc00b4075815a 0x2c16d86dc802f 0x7bc20a8391011e))) (q (q (w 0x3c00b8caf004a 0x2fe6f7800e802f 0x1c140a5891503f5 0x1e401e823d1b76) (w 0x10541a180bf034e 0x1c540f780a50826 0x213c012899d107e 0x2b403a80170116)) (q (w 0x21f200bc00f002a 0xe441444075995e 0x3c00b883b00ea 0x72c6ea4015802a) (w 0x103c1c58dd4802f 0x22d200bc039002e 0x75c0e588cf003a 0x7c41c58eec803b)))))) (q (q (q (q (q (w 0x128203ac413082a 0xf2403a408b8372 0x299445a4075843a 0xcb400b801d00ea) (w 0xe42094017801e 0x20fc0e58149003b 0x5c420800f0552 0x49c41d4017802a)) (q (w 0x5400b807590fe 0x72c65988b4802f 0x2d408288d4815b 0x8c0ae81330676) (w 0x72c02680ad0656 0x86434f801503ae 0x22d2026c00f002e 0xf1c65940238046))) (q (q (w 0x2fe10c88e2815b 0x29940114105801e 0x13400b8015020a 0xf2c10c88948047) (w 0x49c4d988b4820b 0x3c0268023020a 0x21fa011c017002a 0x8e00a8023024e)) (q (w 0x20fa026c0bf1075 0x21040e5804d0a86 0x5c00a800f0046 0x23cc09a8964802b) (w 0x18200bc5d3027a 0x75c0ac832b043a 0x1b7400580328047 0x37540a7802505ea)))) (q (q (q (w 0x17da019c03900fe 0x2e541ec8bfd17c2 0x5c186872d17f2 0x75c06283e51c02) (w 0x17aa00bc2850156 0x2940d683bf0416 0xd2406f404d85ea 0x1b8405a85a701da)) (q (w 0x6cc2d4800b0116 0x134043800509f2 0x8c019801705ea 0x5641f281d7050a) (w 0x4c41cb4017801e 0x5c011c4150826 0x1744049401782b2 0x72c059808f0342))) (q (q (w 0x4540b44033816a 0x6e41018bb3117a 0x231475480b50066 0x29420981f10042) (w 0x72c00e82a9027a 0xce00a8017001e 0x2312010c18b0041 0x2d40708349151a)) (q (w 0x142d481930b4e 0xa0c0e384f90dc2 0x740108bb30366 0x72c0f782a9001e) (w 0x5c13e81a1034a 0x2f4200bc0150066 0x6b417a83bf0416 0x21f2010c0a5050a))))) (q (q (q (q (w 0xae4154805b1896 0x8e00e8023082a 0x223a010c1590042 0x1b842d38aa30692) (w 0x14043800b0366 0x21fc17a830d09f2 0x75c0e582851102 0x84011803387ca)) (q (w 0x5e00a8159002e 0x93c5f1896711a9 0x180411e84630806 0x86434f8cbb18b6) (w 0x4f40d681c907ca 0x6cc04340218396 0xa140108cbb05ea 0x2de449140218d3e))) (q (q (w 0x1c0c201824f17c6 0x69c11e81f308c6 0x1a7c0128cbb0fc2 0x2f8a011c0210432) (w 0x23543818403049e 0x6cc11e81f308c6 0x4f40118cbb034e 0x3c01082190d3e)) (q (w 0x7bc65d81b28047 0x8434f802300c3 0x160c2484023801e 0x32cc00582cd011e) (w 0xbd41c183b70dba 0x9c405484150826 0x119c38184630806 0x1e403581b3007a)))) (q (q (q (w 0x5640f2813d1976 0x3c01082190d3e 0x5400b8023031e 0x1a7c00a802100c2) (w 0x492010c00f002e 0x4f444783e503ae 0x21f403e84128047 0x186011803d995e)) (q (w 0x3c03080330079 0xf603e8c0c8067 0xf443e82230159 0x1a7c010803310fe) (w 0x5600a800f002e 0xa7a00bc39500d1 0x32bc00f4021837e 0x72c0d68841107e))) (q (q (w 0x7e2058395071e 0x1fc12380cf0239 0xa340f683288067 0x53401780bd0e2e) (w 0xce03f803305b6 0x642c1800b0181 0xbd414f86dd195e 0xa140eb80331baa)) (q (w 0x7140d681c9014a 0xe541c781cb027a 0xce00780150816 0x2c0608ea51485) (w 0xa7c36e80190b06 0xcc02d83c305ea 0x9ec1c78395003e 0xa1400a81d7001e)))))))) (q (q (q (q (q (w 0x7e0e5813d035a 0xb3451c86850289 0x160c3b08081036a 0x2102019c0390e2e) (w 0xcc09980c1195e 0xa7c36e80190016 0x4f40e5800f05ea 0xa040e281ad0392)) (q (w 0x7c20b803903c2 0x62019c285002a 0x56417a829f0b06 0x3041118a3c807b) (w 0xf4017869f015e 0x3c14080390066 0x7c20b813d035a 0x36ea019c285002a))) (q (q (w 0x1b741df820b0556 0x5a01ec28505ea 0x4c401e40178266 0x160c0ab403d882e) (w 0x36446ae8bb280c3 0xbd402683bf0416 0x72c1f28131007a 0x105c0d680a5027a)) (q (w 0xcc1428015003e 0xc426a808c807b 0x2dd440940318ec2 0xa8c1ce406984f2) (w 0x12d40bf82250cbe 0xc6c38786191b76 0x1554280850b00d2 0x116471381871a26)))) (q (q (q (w 0x2144424872d061a 0x21143fa88411086 0x18f2034c6030d3e 0x23cc491830d004e) (w 0x305a035c8dd1216 0xe4a03cc31b062a 0x180c13d861b03d6 0x2064688809001e)) (q (w 0xd5c04085350e1d 0x1164013812f00f2 0xd1473c88d51c1e 0xf9c38a806900d6) (w 0x6401881550b06 0x2bc17a829f0dba 0xcc0cc803d033a 0x71400f8417076e))) (q (q (w 0x4f405281c9035a 0x75c1f2800f0ba6 0x540f081d90396 0x160a00fc2850156) (w 0xdd400c84f9005e 0xe459a807f05ea 0x13e400583108033 0x1fc00c82f501f2)) (q (w 0x540ec81d70072 0x351a00cc01f050a 0x5345d2872d0782 0x13e410681b90b52) (w 0x3c00c82f5010e 0x6600f828503ae 0xe7423d830d04a9 0xf0c16b829d02d6))))) (q (q (q (w 0x16c147817b0e5a 0x9ec1c783950816 0x9e005857107ca 0xa4c2cd8b0b04f1) (w 0x1c5c041826f0652 0x5e03380170ec2 0x11ec29f81930651 0x105c00b80608063)) (q (w 0xce5b188b6802f 0xc346468ea706d1 0x5c20282550066 0x105c17083b70062) (w 0x15c4370804b004e 0x6ac0d781b90016 0x21c301800509f2 0xf9400780af05ea))) (q (w 0x540ec81cb03ae 0x5e00c801f050a 0x13e42d482a50689 0x5c34f83cb05ea) (w 0x75c142801f0032 0x17801e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,14228562004),(2,14899937488),(3,15906611400),(5,1941725),(6,122060287623326),(7,1867876),(9,131406405173439),(10,1867944),(11,1867967),(13,7822239225953552605213),(14,12751044636),(16,13490315433),(17,8228108136765955833881),(18,16039469097),(20,7379080475038257061917),(21,8449568155845845475372),(22,16779165911),(23,14832803868),(26,12550840348),(27,36876037982435669631713325),(28,12683935772),(29,12752216092),(31,50583374045252),(32,75566940595982858349772902),(33,12214247431),(34,16510599355),(35,15638241382),(36,137455464014014),(37,13423403111),(38,8228108144468577140780),(40,255041340201673087950111580166),(42,17779641534292413463458726956549324804),(43,71335072925418967153025068),(44,328801257382920209),(45,837771239409123357),(47,15369674953),(49,122060287844521),(50,8449545644995675234437),(54,14765654111),(55,118211795730533),(56,900803498022609028),(57,900812294115631236),(58,92362600939544),(59,1098978926540390548),(61,32988905938979),(62,103915996905512),(63,79724055724060),(65,112709673787436),(66,1866145110361666494231606064185350),(67,15973728464),(68,918813498284212253),(69,1076481821272096822),(70,918811848412078109),(71,8781641088114508595252),(72,1031441424804249753),(74,15973441719),(75,12685058076),(76,1499317),(77,7859218266002358239277),(78,3136212235147154759699),(79,14362927207),(80,15369789542),(81,262471399063918469737959931932),(82,1827035),(83,118210788843673),(84,11678236816),(87,1384550),(88,104463872720936),(90,14227767348),(91,122060086575309),(92,409874299294556185),(97,1338792556541945883870262565470214),(99,19949268425138574362599428),(100,32989308690468),(101,15973671102),(102,56221766037663382831022125),(104,117658147291287),(105,12550864924),(106,129207583350828),(107,360328107062009881),(108,1499305),(110,16779010231),(112,954862078995406869),(114,1058471820808724524),(115,15839568073),(116,138002401132616),(121,75566645439072129009442860),(122,55012766304930989133578292),(123,122605747748888),(124,1925335),(125,16510730427),(126,1531948),(127,1703885825068828578298268649308164),(128,544750443662111254000213262364),(129,463909248217538583),(131,99515802738716),(132,1067472970534256684),(133,7896161326734449754141),(134,1540283),(135,56631426015279),(136,138003004956825),(137,1053964922042875956),(138,14564368585),(140,4058765636908144353325),(141,12751593567),(143,463918595073105942),(144,1098998719897084052),(145,129758144561360),(147,1499289),(148,1531932),(149,238715522013962265),(150,906204149091539281386903322649),(152,12685058092),(153,14564368537),(157,1031423831812808837),(158,1827031),(159,4496777269),(160,274842637620885214372311384068),(161,104466155479210),(163,423386197419933721),(166,14832738332),(168,135805055344684),(169,14831755317),(173,129207985897574),(174,1769663),(175,104466155479209),(178,14430150854),(180,14497259725),(184,8449581666644727636052),(190,4706086072897495897044092261384356),(194,10662623415065137864722),(197,2056379),(198,977364687795159064),(199,2023607),(203,981871590588432413),(206,851282596234371101),(207,2023639),(208,2056427),(210,2056411),(211,2023526),(212,12550840489),(217,1957990),(220,1958123),(223,1958063),(227,1712333),(228,16577716415),(229,1564855),(231,14456693229382109350876470473903882244),(232,60480052191273),(235,1564859),(236,1564847),(239,102258138390553),(240,1564831),(241,15571132621),(242,1826975),(247,15973728446),(249,137455464202430),(250,137455464071358),(251,12685107228),(252,14832853020),(254,14899970253),(257,131398418227273),(262,122060489228316),(271,14966702224),(275,12550856748),(276,460568707380538433251647528998),(279,328785314866995220),(282,463918595274473480),(285,125905424130092),(290,125906229436460),(293,8412670171246765613201),(294,14967038111),(298,564564738362090364282509688886),(299,6862999535722057539608),(301,8781704148957068361830),(303,88859848212345678522023970),(304,1130534363924627558),(305,1044961020786016300),(306,7969930245195707359305),(308,128657491853511),(309,9003083092240293970125),(313,12282404892),(314,783718705347731559),(316,819750800901554279),(318,16779034807),(320,12349513756),(322,1564816),(323,14027317406),(324,101167217836072),(342,9224444023324233981996),(344,14765695177),(348,12752216108),(361,130304812621868),(362,589316889133182604779551416375),(363,1062952877562298412),(364,1062942981554798636),(366,1062952877159448620),(367,1712329),(372,1004359347591594057),(373,61026586763311),(378,1712273),(402,32439150084125),(406,12147957804),(413,14564270233),(418,12482740282),(420,14564384969),(422,100059182432284),(429,463904850171019305),(433,15906676780),(442,110512261177484),(457,17115798295203504495743465237627584516),(467,14765596825),(473,999920077918339224),(486,3800358072196287201305),(490,1076416942367760457),(491,12550864940),(497,1031425481080111148),(514,14564384921),(527,25692736069540179337207812),(529,108312768168068),(537,3136275280045185146885),(538,69218973125745250625986708),(540,486435492020330516),(544,131403116462125),(545,1099004218328064201),(552,116561655931021),(562,100067035111527),(572,12617949337),(573,14832853205),(586,125907236102188),(591,117112149655684),(593,125908041408556),(611,959367885968539784),(612,5704687645),(620,122060287844497),(621,31133492715769044853112836),(630,14967070935),(631,14765719760),(632,130857253314761),(635,14899970264),(636,14899970256),(686,1099007517063979172),(694,495452590168531017),(696,15839338665),(697,819747498070695971),(726,100059115315228),(729,12550840473),(732,32039965719555534158839836),(734,122060489294037),(741,846776797584752792),(742,1031423831812808851),(746,201218077835310),(748,1841997538375368710),(754,47834460495901),(755,125909316288644),(757,1053962173263822902),(766,2324550987356571828230),(802,486439342995636244),(828,255037713424214244062587461655),(840,1837528577391214637),(947,14499438098204019703812),(998,1053962173263970376),(1000,14899937485),(1004,756693807639068712),(1005,359033743667864827568477904900),(1104,1053962173800874068),(1125,129757741711529),(1148,5071211524843159262822410688315495),(1156,8707894651364685938852),(1164,119988322805685195720671236),(1179,119988322837214792702468102),(1210,15089733908562725355524),(1212,8560284664479895593158),(1215,32989040254996),(1234,270245118056177705),(1237,1049448671051579432),(1243,9003002018649833939091),(1255,1049449226176331828),(1268,30240126771225),(1302,9076793500193768792262),(1305,51682885672982),(1310,59380540940324),(1315,1099007517265797316),(1323,9003002020299101339717),(1326,8560284665580145475785),(1327,29140413947940),(1328,1126003273486491802),(1340,15570960495),(1342,454914145604149268),(1350,50583374045204),(1357,123615100264523036400721926),(1358,60480052568134),(1360,463924643527991334),(1364,3959857172),(1366,30240126902308),(1394,414377898989232148),(1407,47834460635158),(1412,972888033719558289),(1414,247727119583649812),(1437,382838957366747165),(1441,995415378645057565),(1444,463904850171043881),(1451,125906229469350),(1454,382838957366747161),(1467,1112518865702125732),(1468,391843407506751513),(1484,604184865318429938479321612420),(1487,414377899861417989),(1489,954846687443263509),(1497,1053962173263806516),(1499,463903200232415267),(1507,609133602644441523639749345288),(1512,1053962173263708200),(1523,1098981675453816996),(1524,3959857188),(1526,382838957635182617),(1532,32439284260889),(1536,9003074083389556687011),(1537,463922444504809545),(1542,12617965749),(1543,328780366661976081),(1553,463904850439495721),(1558,463918595072901142),(1573,32439150026777),(1601,102266796204086),(1606,53881573171255),(1609,495452590436966473),(1613,495452589698629654),(1627,1648378493626818596),(1632,3800421139085892444185),(1634,391851654649405465),(1635,3800421132487614578713),(1638,32989040255012),(1641,6715371477258046119973),(1674,32988905807891),(1676,463926292795432998),(1680,1112518865903722660),(1686,3800421132487614603289),(1695,119988322805682997972582406),(1696,30240126902313),(1718,1107989974220185766),(1732,1053968221517553861),(1736,1053962173935091798),(1752,619044377030187124733630783666),(1757,1053962173263577112),(1768,108306794856465),(1770,103366307266588),(1771,79791797634489647120973828),(1781,47833453600787),(1784,8634058127776761315525),(1787,1031423831544315944),(1817,463922444504834121),(1852,391847256401567769),(1874,102266795630643),(1876,47834460299289),(1910,837769590276005924)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2445874 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x1164372809b1179 0x28cc07a8557016a 0x174c09e88c5026a 0x88c41f88b50796) (w 0x18a00cc69f147a 0x3aa445e80b5022a 0x67c54e88c508b2 0x640f781f50d6e)) (q (w 0x2bc51e8223107e 0xe5415c869f0316 0x6620a803b02be 0x20c6c882030f99) (w 0x1b743708291017a 0x13bc584800b01aa 0xbd405280af013e 0xb4c14880bc803f))) (q (q (w 0x2122013c6dd0dbe 0x2312018c8510406 0xc40ef88bd0406 0x4541254031801e) (w 0xbd400f80270062 0xe541c7800f0152 0x7e0f280af013e 0x116468c83650ab5)) (q (w 0x2144420884905aa 0x231422c80f4804f 0x8401381df117a 0x16c2e9801f037e) (w 0xe54209827b003a 0x7e057800f071e 0x15c416f800b09f1 0xe3c00f81ef0062)))) (q (q (q (w 0x20fa00fc01d072a 0x29f2013c18d1676 0x38445e80b50b6a 0xd2412a802703be) (w 0x1adc54e84570aca 0x1bc0fa81ef0e0a 0x7c2a9819f027a 0x1cb41ca838f015e)) (q (w 0x6413d805b0786 0x46200fc01d001e 0x2d42dc808f0d6e 0xdc2d484bd0b1a) (w 0x1cb41868c8d0e96 0x22e445b88b50c4a 0xedc0ce8a3d0446 0x6405786030826))) (q (q (w 0x5c00f869f071e 0x5c20a800f002a 0x122007c01501b2 0x442204015833e) (w 0x3ac5864011832e 0x375200bc84911aa 0xa1200cc097181a 0x1b6200fc3e50fb6)) (q (w 0xe420b4027837e 0x69427681f48063 0xe3c1404033833e 0xf601782b0806f) (w 0x3a024c137039d 0x4a445b405b8c3a 0x18e2e9814680c3 0x19e0d281a11765))))) (q (q (q (q (w 0x3a034c1a501b9 0x1c4c007406b8e22 0x1e611f800e80df 0x3a040c66b001d) (w 0x1844007408386c6 0x26e320800e8127 0x3a056c63b001d 0x1ab400740af889e)) (q (w 0x2d6334800e8167 0x3a05ec237001d 0x18fc00740bf8492 0x316353800e8183) (w 0x26aa067c05b139d 0xf8c007405b80b6 0x37e484800e81bb 0x3a082cb77001d))) (q (q (w 0x110c007411584c6 0x196032800e8233 0x3a08ecd21001d 0x3624007412596ae) (w 0x4de5cc800e825f 0x3a09ccdf7001d 0x30040074145892a 0x526278800e828f)) (q (w 0x3a0a5cdb1001d 0x11c007414f8946 0x286050800e808f 0x3a0aaca47001d) (w 0x56c00741578b9a 0x4ee09d800e82b7 0x3a0afc26b001d 0x54400740e781ce)))) (q (q (q (w 0x586122800e82a3 0x3a0b5c171001d 0x10d4007416d8476 0x5c60be800e82df) (w 0x3a0b9c1e3001d 0x15c007402b8056 0x5d62ae800e80af 0x3a0bbc8cb001d)) (q (w 0x394007405f80be 0x246048800e81cb 0x11c2007c5e7001d 0x106c20e88fd00ba) (w 0x5ee05285bc82f3 0xb7209fc13f11cd 0x10208ac11508a2 0x1060d380a10366))) (q (q (w 0x2840d9815f04c1 0x1b82020c0410de6 0x2eca0afc2df0106 0x4520bec1f9029a) (w 0x56c12d41158106 0x11c02082df0292 0x13da020c0a10366 0xea023c0a503f2)) (q (w 0x6140f440a187de 0xc74083835482b7 0x298406888f8820f 0x3460c5804103ee) (w 0x201441f805110f9 0x5fe02088b51172 0x46638186f30231 0x13e2013c0270151)))))) (q (q (q (q (q (w 0x2c06280b30226 0x44e43e857105be 0xe42e580830ae1 0x13e405288a08303) (w 0xb7c00580c50166 0x22320c1c05f0ae2 0x36ea01ec183007a 0x4a4052834517da)) (q (w 0xb7c06280b309f2 0x6160a983c70ae2 0x61441d8b5d10fd 0xf60c083c7007a) (w 0x2f420afc0b502bd 0x1a40738173018a 0x44c01e80d9016a 0x5cc0628bb2807b))) (q (q (w 0x230c0bf806901ce 0x57c13d80cf00be 0x16b419740cf807a 0xd12089c215078e) (w 0x8541e380a10192 0x57c06781130143 0x8c209403d807a 0x7e40918bd08047)) (q (w 0x8c27c814d0016 0xdc16f80b51076 0x8e195834d012e 0xe0c5f381070271) (w 0x8e011809700de 0x2d46ea8a7903a1 0x8c04b804105be 0x2972011c03d04e6)))) (q (q (q (w 0xcec1d382df016a 0x8e011833b008e 0xebc019824d0021 0x62c02280fb0286) (w 0x67c18c83cf03ae 0x180434a80ac8023 0x159408c8268806f 0xcc00a87050342)) (q (w 0x4f40cf84d9050a 0x4ac446403d8692 0x213c461815f0306 0x38454640478046) (w 0x326011883f118a 0x23427c8375043d 0x842b880650166 0x8616f815f0046))) (q (q (w 0x2b92032c69501cd 0x16d401e80c91746 0x8c0af83cb008e 0x2c010404780be) (w 0x19421c400b8ae2 0x57c011800301da 0x19601286de8043 0x36ec13a82f70291)) (q (w 0x63c03480771ada 0x55403288410396 0x2a3401f80db0856 0x1bc01088511076) (w 0xb7c01180030b6a 0xf404f800b016a 0x2e02f80470082 0x25e400285991685))))) (q (q (q (q (w 0x8c1d382df016a 0x10401e809f0676 0x23ca005c00b00be 0xa5a010c8511896) (w 0xb5c03f846500e2 0x5140b682dd015e 0x10400580390106 0x5b404081148047)) (q (w 0xfe2b68040807b 0x204011800b0079 0x8e01c8031072e 0x7443f382eb0ba9) (w 0x2d2201ec0411a7e 0x10401c841307ca 0xb640048088808f 0xe2423282f704f2))) (q (q (w 0x11d402780dd052e 0x5cc21584e905ea 0x5140a7816d0db2 0x2602080830102) (w 0x23aa027c1e7181d 0x211202fc8491896 0x4ac2d6406582f2 0x2401140719082)) (q (w 0x2ecc17a820c8013 0x4f400a80f9050a 0x1adc047407780ce 0x230c64d83e5005e) (w 0x330422c81351cf2 0x22f40308077118a 0x21f406c88b50016 0xc3404240618082)))) (q (q (q (w 0xf942da804f116e 0x5446180e1008a 0x12c0b2813d033e 0x2c45e88051172) (w 0xf9408d407f8082 0x4d466280f51936 0x18403f88c508b2 0x19c06c88b50012)) (q (w 0x21f441f808102e6 0x26020800b117a 0x7d438186f30159 0xbd4142802703ca) (w 0x2040a7815102da 0x27a443f40278106 0x9c41d80090046 0x312c15c88808047))) (q (q (w 0x20ec01181cb003a 0x472011c009004e 0x7bc0fa84f90da2 0x5d43e680a5004f) (w 0x248400f806b005e 0x2ab45f682070442 0x5cc07488fd078e 0x2c09488eb060a)) (q (w 0x1c00940618082 0xa1417a81770dbe 0x235400b80608027 0xd1200bc00b1092) (w 0x37c40604061878e 0x3e401987030de6 0x1040258165002a 0x2940d280268067))))))) (q (q (q (q (q (q (w 0x1ac01781751b22 0x1844288bed128a 0xeca013c033078e 0x147c0a98e330ba6) (w 0xd1402a812d01fe 0x11646f589190fce 0xcc4094813f004e 0xcc1078221078e)) (q (w 0x2040b98a5f040e 0x97a013c0410016 0x1e64035874b006e 0x1543b388db0146) (w 0x320c22c8d1517da 0x9c46e8841119e 0x5cc1e3800b0066 0x10c094813f0102))) (q (q (w 0x297c1078221040e 0x4a013c0410b5a 0x20401380138016 0x375c23d8a56804f) (w 0x1d9c0ba87791b76 0x36c071806b08b2 0x83c422884f10a2 0x27a44bf82070442)) (q (w 0x10426483c7199a 0xc2411083928067 0x116419883370dd6 0x234446e8d1501d6) (w 0x10c1e380331082 0x59400d40338082 0x5c01384c90066 0x8c004800b0096)))) (q (q (q (w 0x364020808102e6 0x154096888e802f 0x223444087ed02ca 0x34c110820f1536) (w 0x33344f4897f16ba 0x12c43f8397060a 0x345444187fd110e 0xf1c00b883b0016)) (q (w 0x6e02080090046 0x22340228bed1101 0x2c0258165027a 0x72c06840278082) (w 0x164c1d14033831e 0x1ba434882bb1806 0x1e64051825f0e96 0x83c4ba876700aa))) (q (q (w 0x2aa45f48bed01de 0xcc44083070e5a 0xd7468a88830ffa 0x63c013888f08b2) (w 0x2c44383c71076 0xf5404a40338082 0x312c19888810dd6 0x9c447803301d6)) (q (w 0x221c41d801b031e 0x2401183c7002e 0x1b72004c0410016 0xb403381c70166) (w 0x22d46968025118a 0x5e02088bd107e 0x9643048aa10041 0x2124420803d02ca))))) (q (q (q (q (w 0xcc407580e31746 0xf241eb8ea51dda 0x10c032804b0062 0x269200dc0410016) (w 0x6c1e38d4100e2 0x2413d8397002e 0x1c145e340178016 0x59409e801501c2)) (q (w 0x2ecc2e980b68037 0x1b7435b81b9007e 0x116446180d709d2 0x7400d88c51d52) (w 0x22f402e804b0212 0x7f2011c0410016 0x4f407c807702fa 0x1adc2e9803e804f))) (q (q (w 0x22f4017808f09f2 0xb601388c50016 0xb4461858304c9 0x231422c80d709d2) (w 0x20fc00588bd004e 0x67420940278082 0xb60c781cb008a 0x1adc36e8007011d)) (q (w 0x72c01685d3007e 0x35c274800b117a 0x231475484591186 0x17401180270036) (w 0x2402588bd107e 0x1a40c781cb0016 0x72003c041002e 0x5c00481cb0142)))) (q (q (q (w 0x4bc06f401b800e 0x7bc13e81b90e06 0x31c1d140238396 0x174c01f855b0282) (w 0x86c07184590046 0xc945548021040e 0x210c0b283070e5a 0x17c0ef87f5109e)) (q (w 0x1940258083044e 0x1ec264806906ba 0x86020800b0792 0x59435b8c9310a1) (w 0x95c42786eb012a 0x12c09589a51092 0x1324010804104f6 0x5c003801b0792))) (q (q (w 0x2c2003c00b0012 0x2613d80810026 0xf9437482e903dd 0x30b408183671542) (w 0x7ba00bc04108b2 0x231409e840502ba 0x21f412c8025002e 0x22d400588bd0012)) (q (w 0x4c20a40098082 0x6e04083950027 0x54c01780471119 0x740eb82850202) (w 0x6c01880391baa 0x1f6406a89b6803b 0x68407282ad03de 0x5ec0b48bd10372)))))) (q (q (q (q (q (w 0x2cec446806b0266 0x6c0ac80750106 0x1f3404980f28043 0x684079402381d2) (w 0x5c6c880258126 0xbd40e380a90046 0x4f40f280830dba 0x74435b81ef014a)) (q (w 0x2a2011c04104b2 0xbd40e385eb004a 0x7bc36e80a503ca 0x29c00640258106) (w 0x22c27b400d880a 0x23742f288db0266 0x2372013c1bf001a 0x9c2e9813d007e))) (q (q (w 0x8c46a80250d6e 0xf24005804b0042 0x2232010c041003a 0x6c0ae8b3b0266) (w 0xf9400e83c91692 0x21a012c0410042 0x9402682f5004e 0x12c00e8021050a)) (q (w 0x2aa200ec0410016 0x140c285822101fe 0x5c6018ccd0ae6 0x7bc2e9813d111e) (w 0x10444187fd078e 0x19341b280c28043 0x1041e384591936 0x223c09e800c804b)))) (q (q (q (w 0x8435b81bf004a 0x220444187fd02b2 0xec020804b110e 0x122006c00b1a82) (w 0x974082855b1ba2 0x81c110820f0ba6 0x33340f7801703e6 0x116406281b90342)) (q (w 0x5a40bd888f17a2 0x2cec44681650266 0x221c1e3804b001a 0x2c6a088830ffa) (w 0x12457f400d8082 0x884107825d08b2 0x33344468229111e 0xa1409984050156))) (q (q (w 0x340ae83e503ae 0x350444387fd1106 0x6c00e83c70016 0x32da006c0410012) (w 0x17ac64987e70ce6 0x5a40bd86eb126e 0x179446d89a50266 0x1044688809078e)) (q (w 0x67c02280cc8043 0x16b44d24025827a 0x334c01288dd0042 0xf1c00688d510fe) (w 0x24005801b003a 0x1e0038127000e 0x13dc3e88a2d1685 0x2609e819f080a))))) (q (q (q (q (w 0x45c0b7831b02e1 0x3c06081370846 0x1bc00580810276 0xe44144815700f2) (w 0x6a4475400d800e 0x6e003800b110e 0xf9409a80151245 0x93c074836706d6)) (q (w 0x6c0928173061a 0x1c443884900b6 0x204009401b8016 0x17f2009c007071e) (w 0x156c02c825d03aa 0x116409a8cc7198a 0x3f401a8011111e 0x1043fe80071102))) (q (q (w 0x1c0c0ec8014803b 0x11440a3809b056e 0x2c025816501f2 0x56020800700de) (w 0x116473c8135023d 0x5416e40218082 0x59a00ac08305ae 0x3c45cf858f02b6)) (q (w 0xe7c055800100a6 0x104c1f28285003e 0x1762000c041061a 0x1a8c26d8085021e) (w 0x19145cf804f0d22 0x16d4076809d0172 0x1041e08bf9061a 0x54000c3c10002)))) (q (q (q (w 0xc5fc872d0732 0x1c005804b02ca 0x40b0401f8082 0x223c0b28003003e) (w 0x743968bf90042 0x1f43fe88831076 0x2c025801b0026 0x3ea000c041000e)) (q (w 0x6e4218851033e 0x440f780631245 0x2c07e803503ae 0x32c4914011800e) (w 0xc341ad8b7907ca 0x964424801111d6 0x10400581d10d6e 0x1c1e7810c8023))) (q (q (w 0x1440988014803b 0x203447981650006 0x12c1e68207003a 0x6c02080070016) (w 0x6e02081d10d6e 0x8c0f7867901ed 0xc341ad836b07ca 0x19400880170036)) (q (w 0x40e882590d6e 0x21fa000c0410016 0x26a008c0010026 0xac02b842b001e) (w 0x5446e810b046a 0x1bc0b081310106 0x10400588d5000e 0x14ac20f8162801f)))))))) (q (q (q (q (w 0x10cc07685b5045e 0x1b401f401380ba 0x237446a86b70116 0x104005804b02ca) (w 0x31405285ea802b 0x6e36e80870166 0x116406b84e9002a 0x4c46d816511ba)) (q (w 0x74467800f176e 0x174003804b0032 0x2c00088d51082 0x34000c0410022) (w 0x15340e4814a801b 0x127c19e8415000a 0x2fc0b580730176 0x4cc2638121017a))) (q (q (w 0x147c08881170122 0x1c1c8806f0016 0x3e23c8006800b 0x5c1f28c2311e5) (w 0x16cc1c88029082a 0x240e886b704b2 0x3c04b800b0096 0x1c13d80050006)) (q (w 0x1bac649400f8082 0x6c35b80850082 0x78414282870156 0x16d446e841507ca) (w 0x202446888cf0012 0x12c007834d11aa 0xcb41c8832b0016 0x9ec00280030b66)))) (q (w 0x1040038001001a 0x70132 0x0 0x0) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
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
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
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
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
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
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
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
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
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
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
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
  intro h28 h44 h52 h56 h58 h59 h60 h62 h64 h80 h88 h96 h120 h126
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R u60 (R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59) 60)
  have u128 := (R u64 Z3264 64)
  have u63 := (R u64 (R u62 (R u60 Z3265 60) 62) 64)
  have u48 := (R u64 (R u62 (R u60 Z3276 60) 62) 64)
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
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2445874 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3901,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u65 Z853 65),Z1592,Z2488⟩,⟨⟨Z288,Z3983,Z288,Z288⟩,(R (R (R Z992 u28 28) u52 52) u148 148),Z1857,(R Z2722 u181 181)⟩,⟨⟨Z467,Z4081,Z467,Z467⟩,(R (R Z1206 u32 32) u56 56),Z2064,(R u121 Z2938 121)⟩,⟨Z618,Z1393,Z2267,Z3386⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3921,(R u1 Z43 1),(R u1 Z43 1)⟩,Z881,(R u37 (R u1 Z1678 1) 37),Z2551⟩,⟨⟨(R u71 Z328 71),Z4004,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1028,(R u101 Z1889 101),Z2772⟩,⟨⟨Z487,Z4105,Z487,Z487⟩,(R u121 Z1276 121),Z2122,(R u121 Z3040 121)⟩,⟨Z656,(R Z1471 u157 157),(R u101 Z2313 101),Z3601⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3943,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z906,Z1749,Z2592⟩,⟨⟨(R u1 Z389 1),Z4024,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1091,(R u37 Z1913 37),(R u120 Z2837 120)⟩,⟨⟨Z522,(R Z4130 u63 63),Z522,Z522⟩,Z1325,Z2158,(R u62 Z3166 62)⟩,⟨(R Z701 u80 80),(R u62 Z1509 62),Z2366,Z3665⟩⟩,⟨⟨⟨Z179,Z3963,Z179,Z179⟩,Z940,Z1799,Z2676⟩,⟨⟨Z444,Z4044,Z444,Z444⟩,(R u7 Z1137 7),(R u101 (R u71 Z1988 71) 101),(R (R u120 (R Z2911 u88 88) 120) u128 128)⟩,⟨⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R Z4161 u63 63),(R (R (R Z569 u28 28) u44 44) u140 140),(R (R (R Z569 u28 28) u44 44) u140 140)⟩,Z1353,Z2203,(R Z3262 u128 128)⟩,⟨(R u71 Z751 71),Z1543,Z2418,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3905,(R u65 Z22 65),(R u65 Z22 65)⟩,Z865,Z1605,(R u57 Z2499 57)⟩,⟨⟨(R Z295 u69 69),Z3988,(R Z295 u69 69),(R Z295 u69 69)⟩,Z999,Z1867,(R u101 Z2736 101)⟩,⟨⟨Z473,Z4086,Z473,Z473⟩,(R u57 Z1244 57),(R u57 Z2076 57),(R u121 Z2942 121)⟩,⟨Z628,(R u96 Z1425 96),Z2276,Z3417⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3925 u48 48),(R u65 Z62 65),(R u65 Z62 65)⟩,Z887,(R u101 (R u65 Z1704 65) 101),(R (R (R Z2565 u52 52) u58 58) u178 178)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4008,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1053,(R u101 Z1895 101),(R u120 Z2783 120)⟩,⟨⟨Z492,Z4109,Z492,Z492⟩,Z1282,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u62 (R u57 Z3110 57) 62)⟩,⟨Z665,Z1487,Z2329,Z3611⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3948,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z910,Z1754,(R (R (R Z2616 u52 52) u59 59) u179 179)⟩,⟨⟨(R u1 Z402 1),Z4028,(R u1 Z402 1),(R u1 Z402 1)⟩,(R Z1102 u150 150),(R u101 Z1935 101),Z2847⟩,⟨⟨Z529,Z4134,Z529,Z529⟩,Z1330,Z2165,(R u62 Z3178 62)⟩,⟨(R u7 Z713 7),(R u62 Z1519 62),(R Z2376 u126 126),Z3689⟩⟩,⟨⟨⟨Z185,Z3968,Z185,Z185⟩,Z948,Z1818,(R u120 Z2685 120)⟩,⟨⟨Z451,Z4052,Z451,Z451⟩,(R u7 Z1146 7),Z2011,(R u57 Z2926 57)⟩,⟨Z588,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2219,Z3321⟩,⟨(R (R Z782 u32 32) u48 48),Z1565,Z2430,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3912,(R u65 Z31 65),(R u65 Z31 65)⟩,Z871,(R (R u96 (R Z1655 u80 80) 96) u128 128),(R u121 Z2519 121)⟩,⟨⟨(R u7 Z315 7),(R Z3992 u48 48),(R u7 Z315 7),(R u7 Z315 7)⟩,Z1016,(R u37 Z1873 37),(R u101 Z2746 101)⟩,⟨⟨Z479,(R Z4090 u48 48),Z479,Z479⟩,(R u57 Z1251 57),(R u121 Z2093 121),(R u121 Z2980 121)⟩,⟨Z635,(R u96 Z1432 96),(R u37 Z2287 37),Z3445⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3929,(R u65 Z66 65),(R u65 Z66 65)⟩,Z894,Z1726,Z2574⟩,⟨⟨(R u7 Z342 7),Z4012,(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z1070 u69 69),(R u101 Z1901 101),(R u120 Z2795 120)⟩,⟨⟨Z499,Z4116,Z499,Z499⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2144,(R u57 Z3124 57)⟩,⟨Z683,Z1497,(R u62 Z2346 62),Z3635⟩⟩,⟨⟨⟨Z155,Z3952,Z155,Z155⟩,Z919,Z1760,Z2638⟩,⟨⟨(R u65 Z424 65),Z4036,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1121,(R u101 Z1939 101),(R u120 Z2888 120)⟩,⟨⟨Z541,Z4141,Z541,Z541⟩,Z1335,Z2169,Z3253⟩,⟨(R u7 Z722 7),(R u96 Z1528 96),(R Z2381 u126 126),Z3746⟩⟩,⟨⟨⟨Z189,Z3972,Z189,Z189⟩,Z961,(R (R (R Z1842 u44 44) u52 52) u164 164),(R Z2697 u124 124)⟩,⟨⟨Z455,Z4056,Z455,Z455⟩,(R u71 Z1169 71),(R u120 Z2049 120),(R u121 Z2930 121)⟩,⟨(R Z595 u80 80),Z1372,Z2250,Z3325⟩,⟨(R u1 Z823 1),(R u96 Z1581 96),Z2463,Z3866⟩⟩⟩,⟨⟨⟨⟨Z35,Z3916,Z35,Z35⟩,Z877,Z1659,(R u121 Z2532 121)⟩,⟨⟨(R u71 Z320 71),Z3999,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1021 u88 88),(R u37 Z1880 37),Z2760⟩,⟨⟨Z483,Z4094,Z483,Z483⟩,(R u121 Z1268 121),(R u121 Z2106 121),(R u121 Z3036 121)⟩,⟨(R Z649 u69 69),Z1447,(R u101 Z2304 101),Z3500⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3939,(R u65 Z70 65),(R u65 Z70 65)⟩,Z901,Z1732,Z2588⟩,⟨⟨(R u71 Z364 71),Z4020,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1076,(R u37 Z1907 37),(R (R Z2830 u56 56) u63 63)⟩,⟨⟨Z512,Z4120,Z512,Z512⟩,Z1315,Z2150,(R u121 Z3149 121)⟩,⟨Z697,Z1505,(R Z2351 u48 48),Z3647⟩⟩,⟨⟨⟨Z159,(R Z3959 u63 63),Z159,Z159⟩,Z926,Z1773,Z2644⟩,⟨⟨Z436,Z4040,Z436,Z436⟩,(R Z1125 u88 88),(R u37 (R u7 Z1962 7) 37),(R (R u120 (R Z2907 u88 88) 120) u128 128)⟩,⟨⟨Z546,(R Z4148 u48 48),Z546,Z546⟩,Z1339,(R (R (R Z2194 u44 44) u59 59) u171 171),(R Z3258 u128 128)⟩,⟨(R u71 Z745 71),Z1534,Z2411,Z3756⟩⟩,⟨⟨⟨Z264,(R Z3979 u63 63),Z264,Z264⟩,Z969,Z1848,(R u37 Z2710 37)⟩,⟨⟨Z459,Z4060,Z459,Z459⟩,(R u71 Z1175 71),Z2055,(R u121 Z2934 121)⟩,⟨Z599,Z1389,Z2256,Z3352⟩,⟨(R u65 Z845 65),(R u96 Z1585 96),(R (R Z2484 u80 80) u128 128),Z3897⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3902,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u65 Z856 65),Z1594,(R u57 Z2490 57)⟩,⟨⟨Z289,Z3985,Z289,Z289⟩,(R (R (R Z994 u28 28) u52 52) u148 148),Z1864,(R u101 Z2729 101)⟩,⟨⟨Z469,Z4083,Z469,Z469⟩,Z1235,(R u57 Z2067 57),(R u121 Z2939 121)⟩,⟨(R Z620 u5 5),(R u96 Z1421 96),(R Z2273 u124 124),Z3388⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3922,(R u1 Z44 1),(R u1 Z44 1)⟩,Z882,(R u101 (R u65 Z1692 65) 101),Z2560⟩,⟨⟨(R u71 Z330 71),Z4005,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1032,(R u101 Z1890 101),(R u62 Z2773 62)⟩,⟨⟨Z488,Z4106,Z488,Z488⟩,(R u121 Z1277 121),Z2124,(R u121 Z3041 121)⟩,⟨Z659,(R Z1472 u157 157),(R u101 Z2316 101),Z3608⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3944,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z907,Z1750,Z2593⟩,⟨⟨(R u1 Z392 1),Z4025,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1092,(R u101 Z1932 101),(R u120 Z2839 120)⟩,⟨⟨Z523,(R Z4131 u63 63),Z523,Z523⟩,Z1326,Z2159,(R u64 (R u62 Z3172 62) 64)⟩,⟨(R Z702 u80 80),(R u62 Z1510 62),Z2368,Z3666⟩⟩,⟨⟨⟨Z181,Z3964,Z181,Z181⟩,Z944,Z1813,Z2677⟩,⟨⟨Z446,Z4045,Z446,Z446⟩,(R u7 Z1139 7),(R u101 (R u71 Z1997 71) 101),(R u57 Z2923 57)⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z1355,Z2214,Z3317⟩,⟨(R Z754 u80 80),(R Z1551 u126 126),Z2420,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3906,(R u65 Z23 65),(R u65 Z23 65)⟩,Z866,(R u96 Z1633 96),(R u57 Z2503 57)⟩,⟨⟨(R Z296 u69 69),Z3989,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1005,Z1868,(R u101 Z2738 101)⟩,⟨⟨Z476,Z4087,Z476,Z476⟩,(R u57 Z1245 57),(R u57 Z2080 57),(R u121 Z2943 121)⟩,⟨Z629,(R u96 Z1426 96),(R u37 Z2278 37),Z3424⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3926 u48 48),(R u65 Z63 65),(R u65 Z63 65)⟩,Z889,Z1712,(R (R Z2566 u58 58) u178 178)⟩,⟨⟨Z334,Z4009,Z334,Z334⟩,Z1054,(R u101 Z1896 101),Z2786⟩,⟨⟨Z493,(R Z4113 u63 63),Z493,Z493⟩,Z1288,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u62 (R u57 Z3111 57) 62)⟩,⟨(R Z675 u142 142),Z1494,(R u62 Z2335 62),Z3613⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3949,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z913,Z1755,(R (R (R Z2618 u52 52) u59 59) u179 179)⟩,⟨⟨(R Z410 u137 137),Z4029,(R Z410 u137 137),(R Z410 u137 137)⟩,Z1108,(R u101 Z1936 101),Z2850⟩,⟨⟨Z535,Z4135,Z535,Z535⟩,Z1331,Z2166,(R (R u62 (R Z3183 u58 58) 62) u190 190)⟩,⟨(R u7 Z714 7),(R u62 Z1520 62),(R Z2378 u126 126),Z3690⟩⟩,⟨⟨⟨Z186,Z3969,Z186,Z186⟩,Z950,Z1822,(R u120 Z2686 120)⟩,⟨⟨Z452,Z4053,Z452,Z452⟩,(R u7 Z1148 7),Z2024,(R u57 Z2927 57)⟩,⟨Z592,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2220,Z3322⟩,⟨Z811,(R (R Z1577 u32 32) u63 63),Z2432,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3913,(R u65 Z32 65),(R u65 Z32 65)⟩,Z873,(R (R u96 (R (R Z1656 u80 80) u88 88) 96) u128 128),(R u121 Z2523 121)⟩,⟨⟨(R u7 Z316 7),Z3993,(R u7 Z316 7),(R u7 Z316 7)⟩,(R Z1017 u88 88),(R u37 Z1875 37),Z2748⟩,⟨⟨Z480,Z4091,Z480,Z480⟩,(R u57 Z1253 57),(R u121 Z2096 121),(R u121 Z2981 121)⟩,⟨Z644,Z1434,(R u37 Z2291 37),Z3446⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3930,(R u65 Z67 65),(R u65 Z67 65)⟩,Z895,Z1727,Z2580⟩,⟨⟨(R u7 Z343 7),(R Z4016 u63 63),(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z1072 u69 69),(R u101 (R Z1904 u69 69) 101),Z2798⟩,⟨⟨Z500,Z4117,Z500,Z500⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2145,(R u121 Z3142 121)⟩,⟨Z687,Z1498,Z2347,Z3641⟩⟩,⟨⟨⟨Z156,(R Z3953 u48 48),Z156,Z156⟩,Z921,Z1761,Z2641⟩,⟨⟨(R u65 Z427 65),Z4037,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1122,(R u101 Z1940 101),(R u120 Z2891 120)⟩,⟨⟨Z543,Z4142,Z543,Z543⟩,Z1336,Z2170,Z3255⟩,⟨(R u7 Z723 7),(R u96 Z1529 96),Z2382,Z3752⟩⟩,⟨⟨⟨Z190,(R Z3973 u48 48),Z190,Z190⟩,Z964,(R (R (R Z1843 u44 44) u52 52) u164 164),Z2700⟩,⟨⟨Z456,Z4057,Z456,Z456⟩,(R u71 Z1171 71),(R u120 Z2051 120),(R u121 Z2931 121)⟩,⟨Z596,Z1384,Z2251,Z3327⟩,⟨(R Z833 u145 145),(R u96 Z1582 96),Z2466,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3917,(R u1 Z37 1),(R u1 Z37 1)⟩,Z878,(R u37 (R u1 Z1666 1) 37),Z2537⟩,⟨⟨(R u71 Z321 71),Z4000,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1022 u88 88),(R u37 Z1883 37),(R u62 Z2762 62)⟩,⟨⟨Z484,(R Z4101 u63 63),Z484,Z484⟩,(R u121 Z1270 121),(R u121 Z2109 121),(R u121 Z3037 121)⟩,⟨(R Z651 u69 69),(R Z1468 u157 157),(R u101 Z2307 101),Z3524⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3940,(R u65 Z71 65),(R u65 Z71 65)⟩,Z903,Z1734,Z2589⟩,⟨⟨(R u71 Z367 71),Z4021,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1083,(R u37 Z1908 37),(R u120 Z2833 120)⟩,⟨⟨Z514,Z4121,Z514,Z514⟩,Z1316,Z2152,(R u121 Z3150 121)⟩,⟨Z698,Z1506,Z2356,Z3651⟩⟩,⟨⟨⟨Z160,Z3960,Z160,Z160⟩,Z932,Z1787,Z2645⟩,⟨⟨Z440,Z4041,Z440,Z440⟩,(R Z1126 u88 88),(R u37 (R u7 Z1971 7) 37),(R u120 (R Z2908 u88 88) 120)⟩,⟨⟨Z547,(R (R Z4152 u48 48) u63 63),Z547,Z547⟩,Z1340,(R (R (R Z2195 u44 44) u59 59) u171 171),(R Z3259 u128 128)⟩,⟨(R u71 Z746 71),(R u96 Z1537 96),Z2412,Z3757⟩⟩,⟨⟨⟨Z284,Z3980,Z284,Z284⟩,Z970,Z1849,(R u37 Z2712 37)⟩,⟨⟨Z460,(R Z4064 u63 63),Z460,Z460⟩,(R Z1177 u88 88),(R u120 Z2056 120),(R u121 Z2935 121)⟩,⟨Z602,Z1390,Z2260,Z3382⟩,⟨(R u65 Z847 65),(R u96 Z1586 96),(R (R Z2485 u80 80) u128 128),Z3898⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3903,(R u65 Z19 65),(R u65 Z19 65)⟩,Z859,Z1597,(R u57 Z2493 57)⟩,⟨⟨Z290,Z3986,Z290,Z290⟩,(R (R (R Z995 u28 28) u52 52) u148 148),Z1865,(R u101 Z2732 101)⟩,⟨⟨Z470,Z4084,Z470,Z470⟩,(R u57 Z1239 57),(R u57 Z2070 57),(R u121 Z2940 121)⟩,⟨(R Z621 u5 5),Z1422,(R Z2274 u124 124),Z3390⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3923,(R u1 Z45 1),(R u1 Z45 1)⟩,Z883,(R u101 (R u65 Z1698 65) 101),(R (R (R Z2562 u52 52) u58 58) u178 178)⟩,⟨⟨(R u71 Z331 71),Z4006,(R u71 Z331 71),(R u71 Z331 71)⟩,(R Z1046 u5 5),(R u101 Z1891 101),(R Z2776 u56 56)⟩,⟨⟨Z489,(R Z4107 u48 48),Z489,Z489⟩,(R u121 Z1279 121),Z2126,(R Z3050 u124 124)⟩,⟨Z663,(R Z1473 u157 157),(R u101 Z2317 101),Z3609⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3946,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z908,Z1752,Z2594⟩,⟨⟨(R u1 Z396 1),Z4026,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1094,(R u101 Z1933 101),(R u120 Z2841 120)⟩,⟨⟨Z525,Z4132,Z525,Z525⟩,Z1327,Z2161,(R u64 (R u62 Z3173 62) 64)⟩,⟨(R Z704 u80 80),Z1517,Z2370,Z3668⟩⟩,⟨⟨⟨Z183,Z3966,Z183,Z183⟩,Z945,Z1814,(R u120 Z2679 120)⟩,⟨⟨Z447,(R Z4049 u63 63),Z447,Z447⟩,(R u7 Z1141 7),(R u101 (R u71 Z1999 71) 101),(R u57 Z2924 57)⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1358,Z2217,Z3318⟩,⟨Z759,Z1553,Z2424,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3907,(R u65 Z25 65),(R u65 Z25 65)⟩,Z868,(R u96 (R (R Z1653 u80 80) u88 88) 96),Z2511⟩,⟨⟨(R Z298 u69 69),Z3990,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1010,Z1869,(R u101 Z2740 101)⟩,⟨⟨Z477,Z4088,Z477,Z477⟩,(R u57 Z1248 57),(R u57 Z2083 57),(R u121 Z2944 121)⟩,⟨Z631,Z1428,(R u37 Z2281 37),Z3427⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3927,(R u65 Z64 65),(R u65 Z64 65)⟩,Z891,Z1723,(R (R (R Z2567 u52 52) u58 58) u178 178)⟩,⟨⟨(R u7 Z340 7),(R Z4010 u48 48),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1056,(R u101 Z1898 101),(R u120 Z2791 120)⟩,⟨⟨Z496,Z4114,Z496,Z496⟩,Z1305,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u62 (R u57 Z3112 57) 62)⟩,⟨(R Z676 u142 142),Z1495,Z2336,Z3632⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3950,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z914,Z1756,(R (R (R Z2619 u52 52) u59 59) u179 179)⟩,⟨⟨(R u65 Z415 65),(R Z4033 u63 63),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1111,(R u101 Z1937 101),Z2858⟩,⟨⟨Z538,(R Z4139 u63 63),Z538,Z538⟩,Z1332,Z2167,Z3251⟩,⟨(R u7 Z716 7),(R Z1521 u32 32),(R Z2379 u126 126),Z3701⟩⟩,⟨⟨⟨Z187,Z3970,Z187,Z187⟩,Z952,Z1831,Z2689⟩,⟨⟨Z453,Z4054,Z453,Z453⟩,(R u7 Z1149 7),(R (R Z2035 u48 48) u56 56),(R u57 Z2928 57)⟩,⟨(R Z593 u80 80),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2221,Z3323⟩,⟨(R u1 Z814 1),(R (R Z1578 u32 32) u63 63),Z2434,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3914,(R u65 Z33 65),(R u65 Z33 65)⟩,Z875,(R (R u96 (R (R Z1657 u80 80) u88 88) 96) u128 128),(R u121 Z2525 121)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3994,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z1018 u88 88),(R u37 Z1876 37),Z2753⟩,⟨⟨Z481,Z4092,Z481,Z481⟩,(R u57 Z1254 57),(R u121 Z2100 121),(R u121 Z2982 121)⟩,⟨(R Z646 u69 69),(R u96 Z1437 96),(R u37 Z2294 37),Z3469⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3937 u63 63),(R u65 Z68 65),(R u65 Z68 65)⟩,Z897,Z1728,Z2583⟩,⟨⟨(R u7 Z344 7),Z4017,(R u7 Z344 7),(R u7 Z344 7)⟩,(R Z1073 u69 69),Z1905,(R Z2804 u126 126)⟩,⟨⟨Z503,(R Z4118 u48 48),Z503,Z503⟩,(R (R Z1313 u58 58) u154 154),Z2147,(R u121 Z3143 121)⟩,⟨Z695,Z1499,(R u62 Z2348 62),Z3644⟩⟩,⟨⟨⟨Z157,Z3954,Z157,Z157⟩,Z922,Z1763,Z2642⟩,⟨⟨(R u65 Z428 65),Z4038,(R u65 Z428 65),(R u65 Z428 65)⟩,(R Z1123 u88 88),(R u101 Z1941 101),(R u120 Z2897 120)⟩,⟨⟨Z544,(R Z4146 u63 63),Z544,Z544⟩,Z1337,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3256⟩,⟨(R u7 Z725 7),Z1531,(R (R Z2406 u48 48) u63 63),Z3753⟩⟩,⟨⟨⟨Z191,Z3974,Z191,Z191⟩,Z966,(R (R (R Z1844 u44 44) u52 52) u164 164),(R u37 Z2703 37)⟩,⟨⟨Z457,(R Z4058 u48 48),Z457,Z457⟩,(R u71 Z1172 71),(R u120 Z2053 120),(R u121 Z2932 121)⟩,⟨(R Z597 u80 80),Z1386,Z2253,Z3328⟩,⟨(R u65 Z840 65),(R u96 Z1583 96),Z2472,Z3895⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3919,(R u1 Z38 1),(R u1 Z38 1)⟩,Z879,(R u37 (R u1 Z1672 1) 37),Z2541⟩,⟨⟨(R u71 Z322 71),Z4001,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1023,(R u37 Z1885 37),(R u62 Z2770 62)⟩,⟨⟨Z485,(R Z4102 u63 63),Z485,Z485⟩,(R u121 Z1271 121),Z2112,(R u121 Z3038 121)⟩,⟨Z652,(R Z1469 u157 157),(R u101 Z2310 101),Z3546⟩⟩,⟨⟨⟨Z88,Z3941,Z88,Z88⟩,Z904,Z1735,Z2590⟩,⟨⟨(R (R Z386 u80 80) u88 88),Z4022,(R (R Z386 u80 80) u88 88),(R (R Z386 u80 80) u88 88)⟩,Z1087,(R u37 Z1910 37),(R u120 Z2834 120)⟩,⟨⟨Z515,Z4122,Z515,Z515⟩,Z1319,Z2154,(R u64 (R u62 Z3160 62) 64)⟩,⟨(R Z699 u80 80),(R u62 Z1507 62),Z2359,Z3661⟩⟩,⟨⟨⟨Z161,Z3961,Z161,Z161⟩,Z935,Z1788,Z2646⟩,⟨⟨Z441,Z4042,Z441,Z441⟩,(R Z1128 u88 88),(R u37 (R u7 Z1973 7) 37),(R (R u120 (R Z2909 u88 88) 120) u128 128)⟩,⟨⟨Z548,Z4153,Z548,Z548⟩,Z1341,(R (R Z2196 u59 59) u171 171),(R Z3260 u128 128)⟩,⟨(R u71 Z748 71),(R u96 Z1538 96),Z2414,Z3773⟩⟩,⟨⟨⟨Z285,Z3981,Z285,Z285⟩,Z973,Z1852,(R u37 Z2716 37)⟩,⟨⟨Z461,Z4079,Z461,Z461⟩,Z1183,(R u120 Z2057 120),(R u121 Z2936 121)⟩,⟨Z605,Z1391,Z2262,Z3384⟩,⟨(R u65 Z849 65),(R u96 Z1588 96),(R (R Z2486 u80 80) u128 128),Z3899⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3904,(R u65 Z21 65),(R u65 Z21 65)⟩,Z864,Z1598,(R u57 Z2497 57)⟩,⟨⟨Z293,Z3987,Z293,Z293⟩,(R (R (R Z996 u28 28) u52 52) u148 148),Z1866,(R u101 Z2734 101)⟩,⟨⟨Z472,Z4085,Z472,Z472⟩,(R u57 Z1242 57),(R u57 Z2074 57),(R u121 Z2941 121)⟩,⟨Z626,Z1423,(R Z2275 u124 124),Z3412⟩⟩,⟨⟨⟨(R Z61 u130 130),Z3924,(R Z61 u130 130),(R Z61 u130 130)⟩,Z884,(R u101 (R u65 Z1703 65) 101),(R (R (R Z2563 u52 52) u58 58) u178 178)⟩,⟨⟨(R u71 Z332 71),Z4007,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1051,(R u101 Z1892 101),(R u120 Z2780 120)⟩,⟨⟨Z490,Z4108,Z490,Z490⟩,(R u121 Z1280 121),Z2135,Z3105⟩,⟨Z664,Z1475,Z2325,Z3610⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3947,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z909,Z1753,(R (R (R Z2615 u52 52) u59 59) u179 179)⟩,⟨⟨(R u1 Z398 1),(R Z4027 u48 48),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1095,(R u101 Z1934 101),Z2843⟩,⟨⟨Z526,(R Z4133 u48 48),Z526,Z526⟩,Z1328,Z2164,(R u64 (R u62 Z3174 62) 64)⟩,⟨(R u7 Z710 7),(R u62 Z1518 62),Z2373,Z3670⟩⟩,⟨⟨⟨Z184,Z3967,Z184,Z184⟩,Z947,Z1817,(R u120 Z2680 120)⟩,⟨⟨Z450,Z4051,Z450,Z450⟩,(R u7 Z1145 7),(R u101 (R u71 Z2000 71) 101),(R u57 Z2925 57)⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2218,Z3319⟩,⟨Z769,Z1564,Z2427,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3908,(R u65 Z26 65),(R u65 Z26 65)⟩,Z869,(R (R u96 (R Z1654 u88 88) 96) u128 128),(R u121 Z2516 121)⟩,⟨⟨(R u7 Z306 7),Z3991,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1011,Z1870,(R u101 Z2742 101)⟩,⟨⟨Z478,(R Z4089 u48 48),Z478,Z478⟩,(R u57 Z1250 57),Z2086,(R u121 Z2945 121)⟩,⟨Z632,(R u96 Z1431 96),(R u37 Z2285 37),Z3441⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3928,(R u65 Z65 65),(R u65 Z65 65)⟩,Z892,Z1724,Z2570⟩,⟨⟨(R u7 Z341 7),Z4011,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1058,(R u101 Z1899 101),(R u120 Z2792 120)⟩,⟨⟨Z497,Z4115,Z497,Z497⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u57 Z3123 57)⟩,⟨(R Z677 u142 142),Z1496,(R u62 Z2339 62),Z3633⟩⟩,⟨⟨⟨Z141,Z3951,Z141,Z141⟩,Z917,Z1758,Z2630⟩,⟨⟨(R u65 Z418 65),Z4034,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1119,(R u101 Z1938 101),(R u120 Z2886 120)⟩,⟨⟨Z540,(R Z4140 u48 48),Z540,Z540⟩,Z1333,Z2168,Z3252⟩,⟨(R u7 Z719 7),(R u96 Z1527 96),(R Z2380 u126 126),Z3706⟩⟩,⟨⟨⟨Z188,Z3971,Z188,Z188⟩,Z958,(R (R (R Z1839 u44 44) u52 52) u164 164),(R u120 Z2692 120)⟩,⟨⟨Z454,Z4055,Z454,Z454⟩,(R u71 Z1167 71),Z2048,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R Z594 u80 80),Z1368,Z2222,Z3324⟩,⟨(R u1 Z821 1),(R u96 Z1580 96),Z2462,Z3854⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3915,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z876,(R (R u96 (R (R Z1658 u80 80) u88 88) 96) u128 128),(R u121 Z2529 121)⟩,⟨⟨(R u71 Z319 71),(R Z3998 u63 63),(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z1019 u88 88),(R u37 Z1879 37),(R u62 Z2758 62)⟩,⟨⟨Z482,Z4093,Z482,Z482⟩,(R u121 Z1265 121),(R u121 Z2102 121),(R (R Z2998 u124 124) u126 126)⟩,⟨(R Z647 u69 69),(R Z1444 u124 124),(R Z2299 u173 173),Z3488⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3938 u63 63),(R u65 Z69 65),(R u65 Z69 65)⟩,Z899,Z1729,Z2586⟩,⟨⟨(R u71 Z361 71),Z4018,(R u71 Z361 71),(R u71 Z361 71)⟩,(R Z1075 u69 69),(R u37 Z1906 37),Z2806⟩,⟨⟨Z509,(R Z4119 u48 48),Z509,Z509⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2148,(R u121 Z3144 121)⟩,⟨Z696,Z1500,(R u62 Z2349 62),Z3645⟩⟩,⟨⟨⟨Z158,Z3955,Z158,Z158⟩,Z924,Z1765,Z2643⟩,⟨⟨(R u65 Z430 65),Z4039,(R u65 Z430 65),(R u65 Z430 65)⟩,(R Z1124 u88 88),Z1957,(R (R u120 Z2906 120) u128 128)⟩,⟨⟨Z545,(R Z4147 u48 48),Z545,Z545⟩,Z1338,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3257⟩,⟨(R u71 Z742 71),Z1532,Z2409,Z3754⟩⟩,⟨⟨⟨Z261,Z3975,Z261,Z261⟩,Z967,Z1845,(R u37 Z2706 37)⟩,⟨⟨Z458,Z4059,Z458,Z458⟩,(R u71 Z1174 71),(R u120 Z2054 120),(R u121 Z2933 121)⟩,⟨(R Z598 u80 80),Z1388,Z2254,Z3351⟩,⟨(R u65 Z843 65),(R u96 Z1584 96),(R Z2482 u128 128),Z3896⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3920,(R u1 Z39 1),(R u1 Z39 1)⟩,Z880,(R u37 (R u1 Z1677 1) 37),Z2548⟩,⟨⟨(R u71 Z327 71),Z4003,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1025,(R u37 (R Z1888 u5 5) 37),(R u62 Z2771 62)⟩,⟨⟨Z486,Z4103,Z486,Z486⟩,(R u121 Z1274 121),Z2117,(R u121 Z3039 121)⟩,⟨Z653,(R Z1470 u157 157),(R u101 Z2311 101),Z3550⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3942,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z905,Z1737,Z2591⟩,⟨⟨Z387,Z4023,Z387,Z387⟩,Z1089,(R u37 Z1911 37),(R u120 Z2836 120)⟩,⟨⟨Z519,Z4123,Z519,Z519⟩,Z1320,Z2155,(R u64 (R u62 Z3162 62) 64)⟩,⟨(R Z700 u80 80),Z1508,Z2362,Z3663⟩⟩,⟨⟨⟨Z162,Z3962,Z162,Z162⟩,Z938,Z1791,(R u120 Z2674 120)⟩,⟨⟨Z443,(R Z4043 u48 48),Z443,Z443⟩,(R u7 Z1135 7),(R u37 (R u7 Z1974 7) 37),(R (R u120 (R Z2910 u88 88) 120) u128 128)⟩,⟨⟨Z557,(R Z4157 u63 63),Z557,Z557⟩,Z1352,Z2201,(R Z3261 u128 128)⟩,⟨(R u71 Z749 71),(R u96 Z1540 96),Z2415,Z3774⟩⟩,⟨⟨⟨Z287,Z3982,Z287,Z287⟩,Z976,Z1853,(R u37 Z2719 37)⟩,⟨⟨Z462,Z4080,Z462,Z462⟩,Z1194,Z2059,(R u121 Z2937 121)⟩,⟨Z609,Z1392,Z2264,Z3385⟩,⟨(R u65 Z851 65),(R u96 Z1589 96),(R (R Z2487 u80 80) u128 128),Z3900⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
