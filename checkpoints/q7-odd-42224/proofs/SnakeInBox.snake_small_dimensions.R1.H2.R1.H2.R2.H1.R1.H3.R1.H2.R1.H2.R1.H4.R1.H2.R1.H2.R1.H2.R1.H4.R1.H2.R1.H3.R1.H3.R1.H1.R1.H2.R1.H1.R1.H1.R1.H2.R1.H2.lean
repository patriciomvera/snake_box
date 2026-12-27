import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2446918 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1695924) (lf 155653) (lf 155653)) (lf 96218878664867) (lf 990910679573217476) (lf 140203773452463)) (node (lf 3288604689) (lf 12282388643) (lf 68725718605909) (lf 16846250171)) (node (lf 88520954929301) (lf 680003) (lf 436899747296051232) (lf 3211559)) (node (lf 6644097059) (lf 1053962173398220994) (lf 7047258153) (lf 1474567))) (node (node (node (lf 4630814725) (lf 15033876576) (lf 4630814725) (lf 4630814725)) (lf 97318390292621) (lf 1777753) (lf 974899)) (node (lf 10403094675) (lf 100067639099544) (lf 139103322218715) (lf 572024230805094494)) (node (lf 1286173) (lf 97926681115943859833552900) (lf 106993846205060452603936802) (lf 3162431)) (node (lf 125905424130211) (lf 14832738445) (lf 7315742763) (lf 16912449543))) (node (node (node (lf 1368199) (lf 1597519) (lf 1368199) (lf 1368199)) (lf 4228243495) (lf 6510288969) (lf 1859763)) (node (lf 117108257235091) (lf 68723570860077) (lf 8265136760400524181660) (lf 141304291885280)) (node (lf 6375612447) (lf 98530627489893313900199942) (lf 130307766132901) (lf 3244363)) (node (lf 56627600613411) (lf 5436416017) (lf 59930565189677) (lf 12080873500))) (node (node (node (lf 95118293082253) (lf 15033172047) (lf 95118293082253) (lf 95118293082253)) (lf 3288702993) (lf 6376104027) (lf 8523849851)) (node (lf 47830836387863) (lf 17114325175) (lf 140202833862871) (lf 3293455)) (node (lf 53328528777241) (lf 128107668971721) (lf 9076870068535266394310) (lf 3195235)) (node (lf 26940786647049) (lf 14295916691) (lf 139104127590573) (lf 126455112319016)))) (node (node (node (node (lf 1204357) (lf 15302295652) (lf 1204357) (lf 1204357)) (lf 129204227498147) (lf 990910679573102740) (lf 1144045712428351662)) (node (lf 14026940557) (lf 12148170917) (lf 68725987057749) (lf 68727664902236)) (node (lf 1269787) (lf 1728707) (lf 8302034753247350751392) (lf 3195179)) (node (lf 11476983971) (lf 7315529805) (lf 860201) (lf 12483354682))) (node (node (node (lf 11074117765) (lf 17047142526) (lf 11074117765) (lf 11074117765)) (lf 130303739076749) (lf 53332287348809) (lf 811091)) (node (lf 14161207443) (lf 2287666513556575436826) (lf 139103053766813) (lf 572022031244836926)) (node (lf 51131384569877) (lf 125908377215173) (lf 15772475619) (lf 3350935)) (node (lf 99517413531813) (lf 647239) (lf 4501501009324950700074) (lf 92369177608216))) (node (node (node (lf 40133852209157) (lf 15033983072) (lf 40133852209157) (lf 40133852209157)) (lf 11879702699) (lf 123709622509781) (lf 974951)) (node (lf 117108525703317) (lf 1423205656064000028) (lf 53332690034719) (lf 3227907)) (node (lf 6375858207) (lf 7896134315035445444742) (lf 1062975421309026468) (lf 3178833)) (node (lf 127004935774371) (lf 114912724066449) (lf 8389501005) (lf 138548935098396))) (node (node (node (lf 253969) (lf 17046683727) (lf 253969) (lf 253969)) (lf 11879702701) (lf 14967087323) (lf 8523833451)) (node (lf 118209782210711) (lf 140200551866551) (lf 140202699579551) (lf 3227927)) (node (lf 10625756950164884652048) (lf 8560262138234951729288) (lf 1908841) (lf 3211631)) (node (lf 468400752277372936) (lf 8043744303020015894674) (lf 1135037413930401964) (lf 102266124582956)))) (node (node (node (node (lf 1335443) (lf 12483739706) (lf 1335443) (lf 1335443)) (lf 1053944578930204834) (lf 4353827965996922093590) (lf 7315529777)) (node (lf 1204243) (lf 9076653868811560468630) (lf 68725987057693) (lf 139105067180253)) (node (lf 87421711769747) (lf 55530505183301) (lf 9445746396616225063072) (lf 3178801)) (node (lf 55528088969251) (lf 14027432133) (lf 128108608659625) (lf 13422878792))) (node (node (node (lf 13221798021) (lf 116560715481146) (lf 13221798021) (lf 13221798021)) (lf 1062944631225090188) (lf 48934106505241) (lf 2056439)) (node (lf 15944596496403) (lf 4501275802401721630746) (lf 139103322218701) (lf 9445881521099733975230)) (node (lf 720662262378037388) (lf 117111747289221) (lf 59930162520133) (lf 3342661)) (node (lf 125905424130181) (lf 1695943) (lf 15906726059) (lf 10201096216))) (node (node (node (lf 110510650499205) (lf 17046683715) (lf 110510650499205) (lf 110510650499205)) (lf 16040452263) (lf 123709622509721) (lf 7986798679)) (node (lf 117110136348821) (lf 1432179320012783646) (lf 69825364451415) (lf 3326211)) (node (lf 12819095707) (lf 44535120437257) (lf 61029808136231) (lf 3342675)) (node (lf 127005875364007) (lf 5839167571) (lf 68726792429613) (lf 12215189544))) (node (node (node (lf 647199) (lf 125359358771296) (lf 647199) (lf 647199)) (lf 1466419) (lf 14967070875) (lf 8255135803)) (node (lf 1253401) (lf 2105535) (lf 1843297) (lf 3277083)) (node (lf 15100813469) (lf 876611) (lf 860263) (lf 3252619)) (node (lf 32438747504683) (lf 51132995510293) (lf 7449960495) (lf 125355869110316)))) (node (node (node (node (lf 1409359877) (lf 1491023) (lf 1409359877) (lf 1409359877)) (lf 59926672416805) (lf 9076798002144061571222) (lf 59380607877168)) (node (lf 1812127763) (lf 1499305) (lf 68725718491165) (lf 139105000063196)) (node (lf 120407060603027) (lf 55531042086981) (lf 6778806307) (lf 3244349)) (node (lf 55528088969221) (lf 14832738501) (lf 128108407095464) (lf 14362001415))) (node (node (node (lf 319495) (lf 126456320278586) (lf 319495) (lf 319495)) (lf 4228259887) (lf 53332287332377) (lf 2056419)) (node (lf 46731190542357) (lf 1126004372998078618) (lf 121510330736797) (lf 141304359002337)) (node (lf 1302559) (lf 8412634141899923931268) (lf 486445941139456036) (lf 3260743)) (node (lf 125906229436549) (lf 5436448841) (lf 7315742821) (lf 116558433779736))) (node (node (node (lf 9887797112474236461060) (lf 117661166649416) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 3288719405) (lf 977398781112287384) (lf 16577781975)) (node (lf 7822230218758660702340) (lf 12819325087) (lf 105785658228184424664121374) (lf 3162383)) (node (lf 18144022470681) (lf 3837319128084159954952) (lf 4353900032388126785574) (lf 3244383)) (node (lf 8486322024707362447494) (lf 5839151123) (lf 139104127639781) (lf 109962437656616))) (node (node (node (lf 1187857) (lf 139653278580836) (lf 1187857) (lf 1187857)) (lf 12550840499) (lf 1810525) (lf 16980598971)) (node (lf 396334361072549908) (lf 140750240481440) (lf 436900847076180048) (lf 3326241)) (node (lf 2885984291) (lf 1925325) (lf 7047274537) (lf 10470088732)) (node (lf 58827831861283) (lf 414379549934518292) (lf 110621361574202983892762670) (lf 1474627))))) (node (node (node (node (node (lf 286725) (lf 14228553812) (lf 286725) (lf 286725)) (lf 102816082665643) (lf 990910679573217428) (lf 1144045712696983758)) (node (lf 5436088337) (lf 12282388627) (lf 51133398294557) (lf 16846119099)) (node (lf 10268876937) (lf 811075) (lf 123710025212121) (lf 3227943)) (node (lf 3615787041520735256611) (lf 1679437) (lf 7047258185) (lf 1474695))) (node (node (node (lf 10000343173) (lf 15302312036) (lf 10000343173) (lf 10000343173)) (lf 95119232770189) (lf 53332287348821) (lf 1007715)) (node (lf 12013707411) (lf 1531963) (lf 123709890977949) (lf 572024230805094462)) (node (lf 18143888236565) (lf 117111747322053) (lf 15504023779) (lf 3211583)) (node (lf 99517413499043) (lf 15906480269) (lf 7449960547) (lf 16912539772))) (node (node (node (lf 1630343) (lf 14228676692) (lf 1630343) (lf 1630343)) (lf 7449468967) (lf 53332287234073) (lf 1728691)) (node (lf 99516339626131) (lf 68723570860061) (lf 1826911) (lf 3162371)) (node (lf 2080595991) (lf 98531217785703672605851654) (lf 1062977070778040516) (lf 3260747)) (node (lf 56628003282983) (lf 6510223377) (lf 8389501029) (lf 12215091228))) (node (node (node (lf 95118293049477) (lf 15301640271) (lf 95118293049477) (lf 95118293049477)) (lf 3288670225) (lf 6241869907) (lf 8389615723)) (node (lf 10256777031044682629126) (lf 17114325167) (lf 123710025162911) (lf 3326223)) (node (lf 53328528777233) (lf 8560262142083443769540) (lf 9076870068535266394278) (lf 3228003)) (node (lf 468400752277372964) (lf 14698602707) (lf 130307497500845) (lf 138549740404776)))) (node (node (node (node (lf 1335429) (lf 15436513382) (lf 1335429) (lf 1335429)) (lf 129205167038635) (lf 1761367) (lf 7449976913)) (node (lf 10805715081) (lf 12148056213) (lf 53332555767837) (lf 68727664902204)) (node (lf 50031738724379) (lf 1859779) (lf 9445746397716005191840) (lf 3244331)) (node (lf 8338730055520019054755) (lf 6241755205) (lf 7047028777) (lf 1597447))) (node (node (node (lf 13221601413) (lf 13087752250) (lf 13221601413) (lf 13221601413)) (lf 792728653582860428) (lf 6510288983) (lf 811059)) (node (lf 12013756563) (lf 4501284810151336230954) (lf 123709890928845) (lf 141304358887647)) (node (lf 88521223397525) (lf 117111478853765) (lf 15504007331) (lf 3178821)) (node (lf 125905692598437) (lf 778319) (lf 16040960235) (lf 12080840728))) (node (node (node (lf 22541666230281) (lf 15301640259) (lf 22541666230281) (lf 22541666230281)) (lf 16040468655) (lf 119311441764553) (lf 974935)) (node (lf 117110136316053) (lf 1564735) (lf 69825498701911) (lf 3252619)) (node (lf 3468267126628559306774) (lf 8486430125394151096454) (lf 1062977070777794724) (lf 3211601)) (node (lf 127005875314855) (lf 123709085524113) (lf 8389500973) (lf 139648446742556))) (node (node (node (lf 385041) (lf 17047347326) (lf 385041) (lf 385041)) (lf 11879686313) (lf 14832853203) (lf 8523833435)) (node (lf 6715326495144419672198) (lf 140200551866543) (lf 8265145767599913156766) (lf 3277079)) (node (lf 10805829789) (lf 8560262142083443769480) (lf 7047274597) (lf 3285391)) (node (lf 468400752277356552) (lf 1744981) (lf 1957999) (lf 13087637548)))) (node (node (node (node (lf 1597587) (lf 1491011) (lf 1597587) (lf 1597587)) (lf 1053944579064422562) (lf 4353854988144777674774) (lf 60480388137040)) (node (lf 1543675923) (lf 1499317) (lf 68725718556749) (lf 1153060609606910172)) (node (lf 102815008792731) (lf 55531042054213) (lf 1859683) (lf 3211569)) (node (lf 55528357404707) (lf 14832771277) (lf 128108474212521) (lf 1105999))) (node (node (node (lf 1105927) (lf 117660227125306) (lf 1105927) (lf 1105927)) (lf 1062946280693858444) (lf 5973401625) (lf 2023651)) (node (lf 46730922074131) (lf 4501284809600976371738) (lf 123709890863261) (lf 9445881521099197104318)) (node (lf 990879889489084564) (lf 125907840311429) (lf 55531981545509) (lf 3162439)) (node (lf 99517413499013) (lf 1827023) (lf 16040943787) (lf 13087473688))) (node (node (node (lf 6198790635083801870468) (lf 17047249022) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 16040583343) (lf 123709622493385) (lf 17114783975)) (node (lf 117110136283269) (lf 1432213954964602910) (lf 69825364451359) (lf 3350935)) (node (lf 14966579355) (lf 3837319128084159971396) (lf 4353927054535982596166) (lf 3178845)) (node (lf 6715398561535624495238) (lf 6107603027) (lf 59930162339885) (lf 102265856147496))) (node (node (node (lf 9961593105864873607174) (lf 138553498501216) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3959840803) (lf 14698569883) (lf 17114833147)) (node (lf 18143619768341) (lf 1450145) (lf 53332690051153) (lf 3326235)) (node (lf 15100813457) (lf 12175328519692063703106) (lf 7047274569) (lf 3187075)) (node (lf 32438613270563) (lf 414379549934633028) (lf 8523735143) (lf 139649520484396)))) (node (node (node (node (lf 4630585349) (lf 1695926) (lf 4630585349) (lf 4630585349)) (lf 3984766962290204688420) (lf 9076770979996205891734) (lf 1007735)) (node (lf 5570224147) (lf 1499289) (lf 105180088500219139439820828) (lf 140754468831452)) (node (lf 120409073885339) (lf 55531042021381) (lf 7181492323) (lf 3277117)) (node (lf 10773348923200854310916) (lf 15906480325) (lf 1925227) (lf 14362402902))) (node (node (node (lf 581639) (lf 139650460008506) (lf 581639) (lf 581639)) (lf 7449485359) (lf 5973385289) (lf 2056403)) (node (lf 46730922074117) (lf 1126004372998013082) (lf 139103053717661) (lf 17249067261)) (node (lf 2214846491) (lf 8412670172895966150788) (lf 468429893160960036) (lf 3342663)) (node (lf 6641602578041397330052) (lf 6510223437) (lf 8389501035) (lf 117657945423896))) (node (node (node (lf 9887797121271134789636) (lf 138551887888456) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 3288719401) (lf 1008925627905540248) (lf 16577781943)) (node (lf 1237015) (lf 17114325179) (lf 105785658223678075989245982) (lf 3211535)) (node (lf 53328528793629) (lf 128107668906183) (lf 4353927054535982366758) (lf 3277151)) (node (lf 1384489) (lf 102157552558725185994768402) (lf 130307900350637) (lf 13892911144))) (node (node (node (lf 2214731785) (lf 139653412798566) (lf 2214731785) (lf 2214731785)) (lf 12148170915) (lf 53332555817045) (lf 17114816747)) (node (lf 396330512580509704) (lf 1597507) (lf 436900847076180000) (lf 3178789)) (node (lf 3422855203) (lf 1794243) (lf 57731273269289) (lf 11274616839)) (node (lf 10994520702001000833058) (lf 117112149942421) (lf 140203773485287) (lf 1597620))))) (node (node (node (node (node (lf 286739) (lf 14362771542) (lf 286739) (lf 286739)) (lf 129204361732267) (lf 972894631594852500) (lf 1076488969238724782)) (node (lf 5436219409) (lf 12550824099) (lf 68725718605853) (lf 2072701)) (node (lf 14563877013) (lf 1614019) (lf 123710025212113) (lf 3309863)) (node (lf 11208532131) (lf 5436448837) (lf 7047258153) (lf 1490951))) (node (node (node (lf 11074084997) (lf 15436529766) (lf 11074084997) (lf 11074084997)) (lf 130303739125901) (lf 5973401685) (lf 1007699)) (node (lf 14161191059) (lf 34638710399027) (lf 139103053766869) (lf 572024230804963390)) (node (lf 51129505521685) (lf 125907840344261) (lf 15772459235) (lf 3277119)) (node (lf 125905692565667) (lf 8707854109071898083468) (lf 7449960491) (lf 17046683655))) (node (node (node (lf 1122313) (lf 14362001475) (lf 1122313) (lf 1122313)) (lf 7449600047) (lf 6510288921) (lf 1126035161941164210)) (node (lf 117108525670547) (lf 68723570745373) (lf 53332690034775) (lf 3187075)) (node (lf 4228112407) (lf 98531217821735768159698950) (lf 1062977070778040484) (lf 3293515)) (node (lf 56628003266595) (lf 101553310987325458780586000) (lf 7315693645) (lf 13087506460))) (node (node (node (lf 112711552966797) (lf 15435874383) (lf 112711552966797) (lf 112711552966797)) (lf 11215841098488869093392) (lf 6241869851) (lf 8389615707)) (node (lf 118209782161559) (lf 17114325151) (lf 140202833862815) (lf 3326229)) (node (lf 53328528744465) (lf 7969930299079227113608) (lf 9076843046387410583718) (lf 3178861)) (node (lf 3837138962656239321096) (lf 14430134419) (lf 139104127393965) (lf 12081004588)))) (node (node (node (node (lf 1597573) (lf 16912908412) (lf 1597573) (lf 1597573)) (lf 129205167055019) (lf 4353854988144777773126) (lf 7449976881)) (node (lf 14026940553) (lf 99517749035156) (lf 68725987057741) (lf 68727664771132)) (node (lf 10404224882845128286226) (lf 1613893) (lf 9445746397716005126304) (lf 3260715)) (node (lf 1351717) (lf 7315497029) (lf 7047028777) (lf 1105987))) (node (node (node (lf 11074183301) (lf 109963645616186) (lf 11074183301) (lf 11074183301)) (lf 1062946280693907620) (lf 53332287348761) (lf 679987)) (node (lf 14161240211) (lf 4501284810151336230938) (lf 139103322218709) (lf 9445881521099734106334)) (node (lf 88521223397517) (lf 125907571875973) (lf 15772442787) (lf 3195205)) (node (lf 99517145063557) (lf 909391) (lf 15906726115) (lf 12215058456))) (node (node (node (lf 40134926016521) (lf 16912449603) (lf 40134926016521) (lf 40134926016521)) (lf 11745452199) (lf 119311441764505) (lf 8523800679)) (node (lf 99516339626117) (lf 69823216705583) (lf 53332690001951) (lf 3285391)) (node (lf 10805829783) (lf 8486466157489704943750) (lf 1892455) (lf 3244369)) (node (lf 100617059360931) (lf 941365585509941392) (lf 7315497005) (lf 94569274638376))) (node (node (node (lf 253959) (lf 117661971955796) (lf 253959) (lf 253959)) (lf 97318390276241) (lf 14832853147) (lf 8523833403)) (node (lf 7895918115861830975622) (lf 140200551866527) (lf 9371954918371161129118) (lf 3326231)) (node (lf 15100813471) (lf 8560262142083443753096) (lf 7047274597) (lf 3309935)) (node (lf 15637749925) (lf 51132995624981) (lf 7449960551) (lf 11543371820)))) (node (node (node (node (lf 1597603) (lf 1597622) (lf 1597603) (lf 1597603)) (lf 1417261) (lf 9076798002144061571270) (lf 60480388137008)) (node (lf 1812111379) (lf 12282405033) (lf 51132995575837) (lf 140754468946156)) (node (lf 120407194837147) (lf 46734143692805) (lf 6913040483) (lf 3178813)) (node (lf 24741763391493) (lf 15906513101) (lf 128108541542568) (lf 1695879))) (node (node (node (lf 73735) (lf 123157785346106) (lf 73735) (lf 73735)) (lf 1433647) (lf 53332287332425) (lf 2023635)) (node (lf 46731190509587) (lf 855786745484361882) (lf 139103322218653) (lf 9445881518900173848766)) (node (lf 990879889489084556) (lf 125908377182341) (lf 59930162274341) (lf 3211591)) (node (lf 125906229502117) (lf 1958095) (lf 9224444023324234498218) (lf 109961363914776))) (node (node (node (lf 1155085) (lf 13422420040) (lf 1155085) (lf 1155085)) (lf 8781505959783715651750) (lf 123709622493337) (lf 17114783959)) (node (lf 6641530511650192507012) (lf 12819325111) (lf 69825364418591) (lf 3178765)) (node (lf 14966579351) (lf 3837319124235667931144) (lf 4353927054535982596134) (lf 3277149)) (node (lf 8486285992611741450374) (lf 5704933395) (lf 68726792233005) (lf 11274838056))) (node (node (node (lf 1433759) (lf 139653010145376) (lf 1433759) (lf 1433759)) (lf 3959840787) (lf 16846119067) (lf 16980599019)) (node (lf 13745439023113) (lf 2105521) (lf 53332690051105) (lf 3178785)) (node (lf 1335331) (lf 1679555) (lf 7047274537) (lf 3219847)) (node (lf 58827831877675) (lf 414379549934632980) (lf 7449927727) (lf 1491124)))) (node (node (node (node (lf 2483200005) (lf 14228570196) (lf 2483200005) (lf 2483200005)) (lf 3984712917445207425036) (lf 9076798002144061472918) (lf 974947)) (node (lf 3025491222364862709779) (lf 1482921) (lf 105181121517887267174711324) (lf 2089087)) (node (lf 981871590655615122) (lf 97926090784102505085681668) (lf 6913024035) (lf 3309885)) (node (lf 95119098552483) (lf 13758931085) (lf 7449976939) (lf 15033491552))) (node (node (node (lf 1122439) (lf 13422362691) (lf 1122439) (lf 1122439)) (lf 3154468903) (lf 48933972287513) (lf 2056371)) (node (lf 46731190509573) (lf 1126002723126591642) (lf 139103053652125) (lf 17249067233)) (node (lf 2214846487) (lf 1630279) (lf 486444291670442020) (lf 3162443)) (node (lf 1368103) (lf 6510223433) (lf 7315742765) (lf 123155503644696))) (node (node (node (lf 86321394720901) (lf 139651399532616) (lf 86321394720901) (lf 86321394720901)) (lf 26941055115281) (lf 1008925627771322520) (lf 16577650871)) (node (lf 17044108140563) (lf 12819292335) (lf 123710025195735) (lf 3244303)) (node (lf 53328528793625) (lf 119311039013061) (lf 131407277777063) (lf 3318163)) (node (lf 26940786663461) (lf 14430150867) (lf 139104127639725) (lf 117659019165736))) (node (node (node (lf 3288473609) (lf 139654889193596) (lf 3288473609) (lf 3288473609)) (lf 12148170899) (lf 68725987057755) (lf 17114816731)) (node (lf 396334361072549896) (lf 565315) (lf 436900847076114464) (lf 3309861)) (node (lf 6644080675) (lf 1925315) (lf 860261) (lf 11275395112)) (node (lf 10994736874783114616866) (lf 119311307415701) (lf 131407411994799) (lf 13423247432))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 15033860192) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 102815948431523) (lf 990909030104334484) (lf 1144045712696787118)) (node (lf 2951695242168969035784) (lf 12550824083) (lf 53332555767885) (lf 68726792364093)) (node (lf 7969714099905612644488) (lf 1630403) (lf 123710025212065) (lf 3326247)) (node (lf 11476967587) (lf 6241787981) (lf 860233) (lf 1491079))) (node (node (node (lf 13221568645) (lf 16912924796) (lf 13221568645) (lf 13221568645)) (lf 97318390243469) (lf 48934106603545) (lf 1007667)) (node (lf 10403111059) (lf 34638710399019) (lf 121510733455517) (lf 572024230268092478)) (node (lf 51131384602653) (lf 112713432342661) (lf 15369789603) (lf 3309887)) (node (lf 125906229436579) (lf 663631) (lf 7181459499) (lf 17046757502))) (node (node (node (lf 22541666164741) (lf 14362894422) (lf 22541666164741) (lf 22541666164741)) (lf 4058562945784431853606) (lf 5973286937) (lf 1040503)) (node (lf 117110136283283) (lf 1423171021246398492) (lf 69825498701915) (lf 3195139)) (node (lf 6375596055) (lf 127008023060679) (lf 1044961022799544484) (lf 3342667)) (node (lf 10847144907794593103878) (lf 123709085556937) (lf 7315693613) (lf 13892812828))) (node (node (node (lf 139271) (lf 16913129596) (lf 139271) (lf 139271)) (lf 97318524526761) (lf 4501428942933745877018) (lf 8389615675)) (node (lf 118209782145171) (lf 105015911309487) (lf 140202699612319) (lf 3211543)) (node (lf 10625473221738958618640) (lf 8560226109437932765320) (lf 9076870067985174806694) (lf 3195245)) (node (lf 468396903785332744) (lf 14698569875) (lf 1067481769849749676) (lf 12215222316)))) (node (node (node (node (lf 1335431) (lf 17047126142) (lf 1335431) (lf 1335431)) (lf 129205167022243) (lf 4353854988144777773078) (lf 7449747505)) (node (lf 7674638256168252833928) (lf 12819292311) (lf 53332555702301) (lf 68726725247036)) (node (lf 10404368998033204142098) (lf 46734412161093) (lf 9445746397715736690848) (lf 3309867)) (node (lf 24741763391523) (lf 7315628109) (lf 128108608659657) (lf 1597575))) (node (node (node (lf 13221666949) (lf 13893058618) (lf 13221666949) (lf 13221666949)) (lf 1062946280693907596) (lf 5973401673) (lf 549504032302579762)) (node (lf 1220629) (lf 4501284810151336165402) (lf 123709890928797) (lf 9445881521099734106302)) (node (lf 121506572230805) (lf 125908377247941) (lf 1876069) (lf 3227973)) (node (lf 125906229469349) (lf 1712335) (lf 16846266603) (lf 102264782405656))) (node (node (node (lf 40134926082057) (lf 16913031292) (lf 40134926082057) (lf 40134926082057)) (lf 16040452267) (lf 123709622509769) (lf 8523800663)) (node (lf 117108525670533) (lf 69823216705567) (lf 69825498701855) (lf 3293443)) (node (lf 10671579287) (lf 1646665) (lf 61029808365639) (lf 3342673)) (node (lf 127005875298467) (lf 1728595) (lf 68726792429645) (lf 12080971816))) (node (node (node (lf 385055) (lf 138552827412566) (lf 385055) (lf 385055)) (lf 11879686289) (lf 16846151899) (lf 8255266875)) (node (lf 7896026205551422750854) (lf 1564849) (lf 9371950412022486253726) (lf 3195163)) (node (lf 10805813393) (lf 745549) (lf 57731273498665) (lf 3342703)) (node (lf 1400875) (lf 46734814781461) (lf 8523735147) (lf 13892943916)))) (node (node (node (node (lf 873787397950718084) (lf 13423263816) (lf 873787397950718084) (lf 873787397950718084)) (lf 33538393350181) (lf 8191327264458147414166) (lf 60480119504944)) (node (lf 5570207763) (lf 12282405017) (lf 68725718556701) (lf 140754468946140)) (node (lf 102814874558611) (lf 55530236715013) (lf 7181475939) (lf 3195197)) (node (lf 55528357437477) (lf 14027432077) (lf 128108541313192) (lf 14228185172))) (node (node (node (lf 188423) (lf 125356808634426) (lf 188423) (lf 188423)) (lf 3288719399) (lf 6510288981) (lf 2023603)) (node (lf 15944596496389) (lf 1126004372998078634) (lf 139103053717709) (lf 9408965512754617893054)) (node (lf 990879889489035404) (lf 7822338331541218279556) (lf 486445941139456068) (lf 3227975)) (node (lf 125905692565637) (lf 1712209) (lf 1941613) (lf 13892780056))) (node (node (node (lf 42334217805837) (lf 116561655005256) (lf 42334217805837) (lf 42334217805837)) (lf 1450033) (lf 1008925627905638552) (lf 17114783927)) (node (lf 7822122132367603810436) (lf 12819325103) (lf 105784551419033653416149022) (lf 3326221)) (node (lf 1318945) (lf 3837319128084159971336) (lf 4058752127208773959718) (lf 3211615)) (node (lf 8486322021408760414342) (lf 6107619411) (lf 110016824868412175078228012) (lf 13087604776))) (node (node (node (lf 927837191354318982) (lf 126459138850916) (lf 927837191354318982) (lf 927837191354318982)) (lf 12282405043) (lf 9224371956933029675162) (lf 16980599003)) (node (lf 18143619751945) (lf 2105505) (lf 53332555735073) (lf 3211553)) (node (lf 2617548835) (lf 1794253) (lf 7047274569) (lf 10201653272)) (node (lf 32438747488291) (lf 396363501956268052) (lf 8523735087) (lf 12483723322)))) (node (node (node (node (lf 4630683653) (lf 14362787926) (lf 4630683653) (lf 4630683653)) (lf 3984766962290204639244) (lf 9076798001593970114710) (lf 974931)) (node (lf 10134659219) (lf 1482905) (lf 123709890978005) (lf 69827243663423)) (node (lf 981886983952621714) (lf 97926681079912863791333380) (lf 7181459491) (lf 3326269)) (node (lf 99517145063587) (lf 15906611405) (lf 7315742819) (lf 15301640199))) (node (node (node (lf 1237127) (lf 13423370312) (lf 1237127) (lf 1237127)) (lf 7449468971) (lf 5973385241) (lf 1859795)) (node (lf 10182981046450943836164) (lf 33539064438813) (lf 9298167940976811344076) (lf 17249050849)) (node (lf 4228128799) (lf 56630687899719) (lf 486445941139210276) (lf 3195211)) (node (lf 25841275035683) (lf 53331750363153) (lf 68726792478821) (lf 92369446043676))) (node (node (node (lf 95117487743109) (lf 14228774996) (lf 95117487743109) (lf 95117487743109)) (lf 3288703017) (lf 1794139) (lf 2056315)) (node (lf 47830433718291) (lf 12819292319) (lf 140202833862875) (lf 3260687)) (node (lf 18143888220177) (lf 114912455598217) (lf 128108608413863) (lf 3342687)) (node (lf 26940786663433) (lf 14698586323) (lf 139104127590605) (lf 125355600674856))) (node (node (lf 5435957257) (lf 12550856883) (lf 53332555816989) (lf 17114816699)) (node (lf 396334361072533512) (lf 581699) (lf 436900846807679008) (lf 3326245)) (node (lf 2886000675) (lf 1925339) (lf 7047258185) (lf 11543830572)) (node (lf 10994736881380318601250) (lf 121510330671253) (lf 140203773485231) (lf 1474639))))))
set_option maxRecDepth 524288 in
private def p2446918 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ecc00b4773902a005a3b8c7fb002d1d9e42380168ec71f1400b476190a6005a3aec7d7002d1d463f580168e8b20fc00b473f9082005a394c78b002d0dee1bd8016860f0c1c00b42fb85f6005a184c309002d0dd61ba8016860b0c1400b430b8616005a302c7290c091c7e394871e8e0f1ca438346ff8e521bfa37cc7290df11bce39486f28ddb1ca437646e58e521b9236bc7290dad0dce3ae837280e71d7403940078eba001a26bc77109ad1c0e3b887028dd31dc437447378ee21cda36cc7750db11cce3ba873e8d8f1dd4363472d8eea1d9a390c7750e591c5e3ba87168da31dcc36846e18ee61c8236ec7730e65135e3b184d68db31d8426b43db8ea20f6a1b9c74506e501ce37080728da31b6403946cf8dba01ca003c6cf000d1816368800680b30e9c02c45f9860624da21ac435122d1486212891c89db15b447044db84fe234226cc27b117d071e01c81c687b70c041ed44d78606148218fc2fd063d0f361d685f8878b0eac26d43af8756135a1a2c3ab09b10c8617e8320863b0bf418e434380760d121a0c03b06850cde01d834083b30e9c1e240e3806e038a029c305066d00f601e805281db0ebc1e6403f807e03b2077c03f01dd03ae01f80ea808301040ec41d5808207521dac3b50c09074e02081d287670ecc27643e986120fa219cc3050671180e1da86028c0f0ed43034609876a1822277c3b309dd13ae1d984ea869b0c1c1a64349860e0d220ebc04103ad0d2e183834a91b30ecc46c489f807e227a20ec8c50d7a1394359841d0a19266e2f985150aa92666499868c932f1af4270850a932b19641a385609327167435042bb857601ca46fc00711be1b9a4c8c6bd1041263e351861504b61a8430a814904c61b7e36f82d08d8f1b1c003498d8be61a8a4c5c3030c5d262630986190bde098c4514987841208b24c2c4890d11260e27886c093031224346497f8a4e062a4bec10f056125ee10382b692f31a0415b49778412062a4bac4c3082925ce33185bb0d110e861cf83a1045d25c613f868104160ada4b7c6610d1125b626a84d1114525ae293854892d325a4039416780e6059c4b4c6d90ee61bd220ec3b70bd6185a20bc4170c6a10723b5c6c50e551c962c785428dbf1c9403942bb8ed61b7a15ac2bb0c7a0ad24b3c5b70d11259632388288f7b10dc21f87bc9077192c40f4835906a20ec265883286770c1419d496385960be24b0c15705f1257e462807704d20be24aec3d1084a0fca4adc62907de14ea4acc46b08d2105243dc64710f51ad61cc839306c50b7e16f82dd00ed1ace35a86310d65255e13f82b892ab18941f9495387a210424a8c3bd0c31253e330868c929b036c261841892970674103822a9293081c0c5494787ae131420649458cc21a92361c7730d86001a397c7710e5d250e33384910d191d1e3a38372928309e4146493f8b6e1a6249ec635080124ee1ee844b080524e62028643051924de28d851d111124d624483f4926718941fa493183821562497c26f04d201da388c2650e2201ca496c1610a0124ae22189149217110c48548758d7e21d236dc6db00e524a619f89278a2a154a492c8290526203a082c63b08020414203411f82a6047a491c0730e921dcc36c490f8ada243a490c48b07e9247e1ca83930d3524761e883f4923706d41464919873a152248bc0b9121524561de8500920719cc414829312051d063a083729227145429b4911862615fc29f48fb814e23ea487c5150b8e14e2486c53b0c520fda485c1611209242618683f8920f10f4482c04f01fd240e339880e90f7192443d4901874604da47fc32f0a911d560ca81ea8e871d54366c3730d9a1d0a47ec63b0646112c20048fb829e047a47cc04f088e03ea47bc32d0a8d23d6311853891e7162c478c3bd06ad1cf62918659068e163c2b246d58c9e1984463405987760f0c1b980590e7a1dcc36a48e9894a23a2477c27f05aa0ae2236c46d02391c9636f876b0e4923b62e1868a91d70cbc20048e987be101a473c5230652163c2a348e583620cd42a346c58d8a1cf41b948e38be6132c35348e18a2a14e246fc7750d8d23761e1861891b7198434548d982a611c427646a987a2103a353c6a90c361a9a468c20311a1235e194854291ab17cc30948d3868e107a39fc73f06e5234617382b6919f169c15948cd8cf219fc36048cb89120fe2464c207057921f633c867f10f90b6616b82d8918f132c352426784ce01da462c2e305ca01da461c4890a0123062918542917f068c14648bd836a22ee2f0854491730e6c1cc86928e731dac39c48b7868e196420d48b58cce1a32459c631057122c6194854685b30b6403b48af8b8e1862377c7750ddd22b61e783f69157178434a48a9891610dc1fc47098eea1c22421c843002d20ae1e8842507ed1e264158789002d1c363b5870c914f14b432248a58bea17b4451c07306e61b6c3ba873e91430f7420d489f829e029c075489d8be6185244dc4cb09f522662db8694912f10cc42c489587ba1052449c4970d192246068828c911f11e434446e38e761b4e03986d30dc5223624884fa911708cc117818704251b2e00380730d8e1dd436d46c9800e1b2c3644889800e0dcc36487710e81221e333868a8e231b643b98710910b05c417c437d86fa005a441c3bb091e1402440c42b088a1eea43fc3290801) (ReplayFast.packedGroup 6 0x43c39985a30b4e167c158861504be0b22396c005000209d44c546d987ea0e2c1fb459d9366065621f8647009603fc041808100d627744e185890c3207a430b81eb0b3a17cc0bb81950c5a09d41fb81c700421b1c380419582ee277433686d914161cb44f186c7004206541fc838f0bad282e38081c68db305dc1ea83f70c5e071c29a86d90e0126be30289ae940727544ee809901c61b9c3778733021e121c45483850a0126ce4d989fe82170f4c085848313da119a4ffc29313fd27ae4f683ae9367191c21f89e713ba27e433689f11366276a4eec30105fa0fda4edc43f01fe011c48389c30da21cac36d85890cda191c4ef89dd0a42276c41549b382c210fc32389c313f219b44f889e70da21c544ea85890db6264c18089e9059218b437783d5021e0ac44ef83d10c521b3c39b82bb0dd61a7407188f901f60cdc02389eb02fe156414988171046209440f86590b1e26ca4c9c9d513e20fd41fb848709ee13d417e898913261cca46cc8d9140528264e186d105761cac375831f0002281e0238a0581c603ea501c6bb101d27ce2f086989317162421f89d51316270c36d86cf13ee1b1c39b804f11f20ef41ac835707aa037c187834313e618ba500c6bf100d27fe35f882093f319b44fa89cf01f127b61e9846107e927964ef80b3017627b436349df93aa277a46cc6470cda27c44f287810d7e201c4f7858913ce27e405780b9016602ec3e0813700aa236436d808782ca021a46cc66d100e02bc099810913fa1fe43c089f10d8e27a44f687e511b220224fec3d308f6131c23349fb84e6063c0bc82c9056127e6323843f13ce162440389ef0ff21e0433689f113aa269436d89df101227a43f288d90f8210d40b0848b0a42277246cc5e1100e1fe44f8869d13961a6431d86310cee24dc1c180650e6604d42f788d911f61a8420c84cb1009237e46f80e2939f19b40a389ce93ef1b4436d872b0d8e0f541fa83f707160c7a4fac13f02821a924b4c96902d127ce28d873293e30eb41d586a093170c044c549eb93aa1b6c36383d507ea121c27a87330bde1a824f2c43f0c8e19b44f587810ff21ffc35f880708ba115c4f7834f081616244f389dd015e02e405980bb0f8204dc02a80870db61b1c4f6880913ca1f9412f818f03c606f40e0873d1015021e02582630786021a4f6c27313d9277607c80ff13aa269402386db05761c844ef86eb13ba038a4f7c66d099e273a4f5c43f0c8e19b43c087f90ffe1afc403845d02c205740b285890f82279c36d89eb016602ec07b86c704e627b440489e50fca097c0c781ea93db064428c895b0c5d27ae3ff87f90f0219b44ea89df101227943f289e984be26b42de85cd0e6526b630c8615077626b24f3c66d059a17dc35149df93be18b4139827507ee0c6c36349e59396178434c86390cee24dc19280650a860d841d249df93c6275c4ef890c93c706440cc86c707aa18bc29983f693c3275c29f89df86321cca4eec3d507ea0fdc4edc487063d1f6e3ed800d002a004c3a249d98be6193435049d78b72145c29c49d587a611ec1fa49d385e20a424e8c5ef0b7218524e7c2cf0d491c961928724913b15d444e49cd8a72078c28981bd0ac5272e33a85d90d311d8e006876293931a6c34b85b7113a240a4e3c1bd01b60a424e2c3d112411d76006875c938700dc01a80fa93830cf42f58560937f177c2ec8937900224da4dec1970a7126ee2d583b49373206c00a800d00261dc2490c439017224824dbc1b911ed26d62b0856504a2181a4d9c3470a461cf42b082510c0e074c2d581850a8926c612f85c712a1092e12583b4935f121c3a349ad8bde1cca463c64f118d2636326898c93571b3c39b83409093003442449a9876e18624d3c4c7099e228a4d2c04b1347059407f49a1809e162c0f5499f808e079a45fc00d117d26761ea83f4926f0054009800d0ecd245e0b0815d02ca0b2438b86da909f20bc42749158b8e2442479c1190025234613d8774909f234442748e18776228a468c6970d3619d433b85e5001922fe00980150e7d22ce21c804f0b160ef4483835907e2140244bc5b70c31214e00a80130ee5213e34b869b0cea19dc2f28849802a004c3c4475d802a004c3ae4443809e110c4794763802a1d8a1b6c3b706d9211e18a83f89087097c30c484187521b8c1a1483f8a8e15141cd805281df053c05380ee902b18ec20143b185f60ec436547fb840e25e400a47eb8d0611da3ebc817088e1eb2217c42f112e1ed2217c42f088e1eea3e2c44508821ed23d9c417083219641a547a38a4a19123cec287050a0dea3cdc797074208bc1ce84068f2f0e7c1cd84068f2b09fc17487938cfe0ada3c8c26904de1dfa3c7c5170c5d1e3631b88b28f171464317477f85b201dc08982b48efb190c203476380261d8a3bcc305080d1dde2208914802f1e7400b47758f461e2a3b9c7770ee91dc63c387728ecf1e0c3b847638f2e210a3b0c79b0ecd1d763bc87628ea31e9c3b047458efa1d7239fc77f0ea11ca63c8874487031e541c043b18f261cfa019c0330e510c1e021830685f71e3417d434d87620d321a4c3b106910d2e1d8834a86870ea41a1434187520d0219bc3a9066d0d0e17f834286830bfc1a0433785fe0cda1c0c78f0701005600a8380801b00341c0401380260e0200bc849002d1e2e42780168eeb)) (q (ReplayFast.packedGroup 6 0x1f2a419c6490aa51fce4eb89e10b8a1cca3f4c43f0166037407c47cb8526209a3dbc5c50b7214d43a3860507aa02cc1fb47a784ea1b223d2c6150c32090c3bac92303b11d8e4338015001a004c3ba4007800e1c9a3a8c4c30d491cb62f5858f13291c9e40186f385262072157c85f0ec5001e003822880e319dc33a87b7001a0aba003c007087e01c441786970c7218c433986750cee240c42486470d36213c48f85b70bbe1fa441b825f032e16244e486151342078c29c88390bd620b40de8629139a159c19e834706b620cc28888350819097612e81ea82bf012c0af80fe8c43113c4cb410f8c961aa2038c62100e202bc05c810f0f821a6c09b83a3032b1a5c33a8677126d043e05786970d3619d433b8293137224043e140718c8e10fc2c4866d13e2279c0ca89c313f21b6c369875f00e210fc2c4864713ce270c4fc866d13e2065436d89dd13aa043c165869b0b6e1c744d6410f887e191c2c489f90cda270c4f389f1032a1b6c4ee89db132618b44ea81610dde2794396810f13d2245c15640718de60b2c34d85b700e21c7612b82f88de727744f886a50d4627b41d785ef07a2262a038c9c30da61d3c36d89dd0cda186430a807103b217bc4838733021625a236cc7e50bca177449b462192061a5a003c0070c370c543fb459d832214e218ac29310210b4e0a280f8800f001c11442af8f6e19d433b88528453075c3d542118c3226b41e186da83af0a4c3d640298d8e1b2436d85f10e81001e46c800713fe02ec05980b9015e075c01441f38b4a0aca0f7c04f03cd075e323866d087e27c42c482931026075c033804b02ca098c1e181eb03d213fc30b850102ee131c2f789ae83af19b4149881313ce27c44f787850f861b6c09987170d8e27940848273104627f44f482c90fce0ac40da85e103de0bd41164115806e00d407e4029817202bc4818699022a097c01441158d761f2c3f98229026d00a648180b90d3216dc2c480bb016602bc30c83bd0b12240c34c85b70c2a17ac35d87a510a221743e58137026601541d182290fe600a443c81f3032e087a014c6bb10d6272c08a8029034e23cc3a84115852621ac3d3828d0c8209f413d82f105ea1d44108832d001a01742a381150b1e01dc0eb825483e716dc29785e7032e08742cd84ed047e07cc3b783cc8453136411480630ea209f414642ab899213ea003c8d90b3a001c154843f1349001e00382a98d7621d211ec3a7075a185a038c387070a0fe2036c17f03c5001e21f89df120627744ea80070c42186c30f83f712421b64038806d02ba162407c814501ba050c15682b3120e03fc023869903e616dc3988747063e16944eb81e10c2901ce184830b0c8901c621f80070c3e1b6449083f707ea1924325861b0c421624038859f06360c5412d8a0880e310fc2c489dd120601c4039825b0de501ce4e186d100e61b6c42087150e561c9c169823d063e013c478423d9386275c2dc8191032e1b1c16482ab055a169404c861503c203ea038c43f0b12270c4ea89dd0e661d1c36286db0e3e1cac4fd831f00e213dc07c8a03047a0acc15681f1059108f612d8241048a078c29a861480e3096c30b8619048614d40f14007887e27544e1823d00e2057448380f901fe05140a380dd0286011c27f84fb0916121c4ee8589000e189c31186250cde0fdc3a386c50e3e1814395831f032214e430885c703c60b240bf82a8800f2774157862d05660ab40f9874703ea07e416480070e3907ce38f860503e60b22157c9dd07ee168446782730d921b0c38c872b063e275c2dc819705920abc0f085a50c29233e467862e8b431d1c36286050e5614c6139878b063d135e1d383ab09fd08f621f89d513ba240c4ef85890b42096c379823d0e660eec2438619071a0fe211ec43f0b1227ec12d89c313aa277439a84d70c4e188c31283f70db2167c3a386c50e560c7c298823d0c2a181429a81f7037e060a4fdc25b009e24fe1de81e90486185a11ec43f13aa277436c86c50e561d1c38f858904b60fdc2cf892107ea0c7c29886170c2a13dc29a85c701f2078c1648099047a09041544531887e27544ee86d90d8a1cac1fb858904b6167c18f87470e3e24841fa82450bea08fc121834103c614d40cb8619059213cc27b82a9081a280c07c44d78eae1b9c12d8589087e270c4ea84d707a20f541e28a051366011c29846f38be224fc30a4531887e27544ee87470d8a1cac38f86f3087e27544ee8605037e07a40f1804f03220c7c454810f13f5135e12d89c313aa27741fb86d90a62167c26b862f04e61b2436187410e5617c430b8615077a16e418f44d784b614cc26b459f808e00840f54533837e05f40f1453184b6001400082750c5e135e26b85a30b3e185226bc25b0d8a1d0439584d70c2e18541de8531063d135e12d85f50486135c29981e293bf1aec43445a1887e270c4ea89dd0db61684312866f13171b6439945a1887e270c15d86eb0eb61b6c37780730e4e1c14368872b0e2a16244ea89dd13be1cb44c5862d04e60fd41fb89210db20b4c3638021021e1ccc02381e703d603fc0e3825f09ee17b416486130b420aba4c5c43f138627742c489df13aa262c1e883c513661ccc50386ef087e270c4ea89dd0d8e07e45068435063e22a2506c10f05a60aca4d9c3bb090e13e24c5c6ef13aa2774490862f0db2) (q (ReplayFast.packedGroup 6 0x10fc41c8647120205a4166890701f203fc3528047075e0f4441580df0b41001621f89690db61b3c48380f901fe1c8437480470c1e27dc18f800510d5183e28b87a70a7103d647980f50de514ce02783548937111c42b42358bde1a8a0f9c743093503d6333892301ea23b4345868d0b6e172c2dd84970912120411a80b30176264c149870b102607cc3c284d6846b14cc37a8293103210fc4ee86c50e561d1c37685330526183c11a861d0002011c2cf80fb105604f4071461d8dfe1be421f89dd13861cb43024235852605d430e82348c1f098c307472d887e00141ea819b07ee21a418f826313411bd621f890701f203fc0a188610fda07cc42a86bd036a245c43d4143808e10fc4ee87470d8a1bb4395831f07ee20ac31683d501c605140a182ac8c3b1f0c06185f1819a1dc2299c43f13ba218c43887330d7a21e432389e71072212c1d8c04b04c603fc0bb81e90106185c2f98a0a84e3013c1ab4183887e199c3448481131627744918921030505fe29989a502fe05742f840f585860b04333843f1246187429780f507620a4c38581f310261cb405780b3017609c43c285a70b6e16ec34384d707a60fcc317830d0a2626242a445a7858202bc1388785017602cc33388130586248c344876b09020fb431784d70a3e169c36186dd0dea05a2491c493123f1724344472d887e2774333870b03e60b0c160872d0b761a1c1fc83f50c5a0f4c1ea89c30e8e1b1437c872b10d2155e025826301f605dc315859f0aad21a630781690c5604f447c472d887e27744e186670d12262c240876b0c1e1cb430c895f0e6605dc3a5876d809e07623b5c26301061862396c43f1316183c2d2470b932225922d2c43f1316270c30a895f1246169413986dd827e04ec159460f9386096c4b488390eda20821d8c52f05860b0421f8667091205740b286890b9216ec2f880f705261e1421f852f0be202ec05980af0a6606fc26b83d307e6183c395831f13f61b6c1d886c68c1f1b0c368825b02ed17c629981bf13860fe44ea81808a670e9c1d584f88303228c362825b13f61cac31540f58a5e0b0c160843f0cce03d42e485bb0d0e06040fc8293103202bc1498271017602cc21f81bf022a14bc26b83d307e614cc02780fd0762155e36486c30d8e1c2c37d819b1342096c13186db03fa247a299c0af052614bc18f872b07621b0a26bc0af0e8e18141d8c175046b1f9c3e181b5026e0a34031827d0ee107e60df83f5135a187c1e9872b0d8a07ce43089f10d7a21a20c0c687037e16ec2e485b7022a14bc16088c309f6135c45983c30c1618440bf8293030106fe18082fd07e5060605d80b30a5e06041e984c9098a0fcc315872b0dba1b0c368833702ea08d40df85330aae074c41288170e7a207a0c0c0bb0a5e1ccc36287350e560c7c1f9861f0c520f4419b87e7102e154c0da8917104905fe4ee89d50ed626b207ac2c30582199c34484890902124c07a81798526204a07ac43f131604542978183015e02cc05d83f107da0a4c13881f30e8e1ccc30287350e9603d402780fd06b20f040bb825b1146247c0bf817903cd03d6310862f0a2614740c0817d0682078c0f3826301ea07642088613103e205c396882483e70a4c1388115132e013c1aa80fd06b20f040f9851f03f218bc2d4891f0c9619242f8884083e70a4c08a852f0c0a1b0c3a786fb0fce1f0c0cd81b5026e07cc146806304b6183c13e827b0761265e310862f0a3e168c30286150c261d3c13181d884e309c41468989836a1f9a310c83b12ca208431088168c1f0764307804f01fa051c0a288210d4e1db635e882883e718644d081d8830710fc07f804b008e241c4c4818306e61ccc362876d0e6a1d2c39581d9063e184c30c83f71056096c0ef861f0c520cdc2ac83cc830710fc07f804b01f2241c08a81f304e6147c0fc85a90be2247c368874903b218640f081df0305247e0a28143056507ce21f80ff0096011c07c8907022a247c12d89f70fd205140a186c30e561d2418f81d907ee184c31681f28c3b265c30e89928c57167c18f461d8586199c2e1868909121204249898b0b3a027405980bb07e20a4c29b83030a2e1d1c3c28604813b10fc2ce89c313ba257c12d826312d204f409d88f901f6011c0f0853913ae14fc315861d0c5202742d049ad920e03fc1fc8047063d265e49089938526208a4c4c43f0c8e279c08a890701fe20e402587751311248633385c30d12122424084931242262e1d383ad0c25248621f859d022a248405980bb07e214dc18185171111248621f859d022a2774490459d8a3216724afc43f0c3218540418923027a04ec47c80fb03b2011c4af49098b6e1a1c484854892bf1d34364827507aa0272491c16912d21bdc2f88732924310fc48380f901fe011c025891f04b6078429c89d70a7e187431488a30fd2168248fc6190c2a07643a6874b0e921b2439980dd0be21b4248bc5230b1e1512480c9c313ba228a425c86310961e7c45148f3800e2362478c44f0a1523663e788d385261f42467c65911a521d62f6855290d720ac0714755808e1d52433c6fb033518f631e828c883b10744af485f904e2176149880c90a70cdc2ac4851808e06640f5417783d605dc0f4484f83a2095241cc64713f120d60e381e88f4f06443d389e2800f001c41a880c906f17c430a4835800e) (ReplayFast.packedGroup 6 0xcdc39b8740876315542a981c307610fc607c894d09f50ec63718336829b053407542dd880600bc19c40b7808e02dc07f40058b820012166c65d01ca2282156c28105060c12153c0e101be1b2a139c4cb09f1090e32784cb0d41089e327840d13821a820fdc25103a507e629b862907e5066e2e5868a830f17c43e1417f81ce0f9445b414381860a3209cc427123903ce21c83c302ca230a04ec6190c2a0f0c1dd88a480db12241e8864f099624d420780f309f5000e2c4800280cf0f9c13e864480ab0b044a7400380061fdc0018314800b145c4de400380061eac001880311e6001400180550cce1a3424488070926120403587c110021e0c34585bb0b961f94033880f02860a82033c7c10fca1ffc3fc87470f0201b202ac8f3000a000c3fa8667087e248c03587c110021e0c3ff87f90f020b043f2817f100e050c407809d0b6e1a1c2dd85c300aa0be416e82df00c204dc09a822f0466222c0508187005a0df202ac43f0c8e279c12b892f027201541e983f307ea007c05985a700ce013c36d87210c55015632389e700aa228c05980bb00cd027621f82c10fca1e0c400806b0f82199c0bf88070286203c49187ff0ff21e043448481033607e42f7809d0e8e02bc05980bb0c0a04dc099817500c601843b382df022224bc44241f98c2a07e4351414385c2050c442419b8c8e192c407880505c21384442850d04ae26a20bfc92310021e0c3fc87810fca122434485bb0b8620240bf80af016602ec09b813300c6018416f82f904ae24bc110822702221d9c0ba852705021b0c0c586fb037a066c0f140038006075a0b4c13d028e13ea0a1c25704de1072001c0030de50506139878a800723cc0028003028104ee121823b03c501ae33382c31125000e2e185cb00d6000a033c0670b5101ae05780b90a3d000e2e485cb0b8616ec2db843f0cce270c4ee806b0d1a05fc1fa83f9058618b41e983d5061a04ec36280030e56155a09dc7ed10c60b340da8548800710fc1fc873306e61b1437b870f0e5626b40b4806f02f21b7418f800303f901ae21f89dd0b92172c2e185bb0cce1a1c24b848909020dc41b986cd02761c3c37e86f100d601a4025826302ee07ac0fe819b03f6167c1fb413b887e27743998143054e1bdc1fb81690c5a04fc09d82ac854f10fc4ee87330dee050c153804702d204f407d437185262062153c43f13ba1ccc36281430dee1cac0b48179063d07e612b89628307145c29b417991f204f448341418cce1a2424984810d160b0c160898b03f2027405980bb07e205041b88179131602bc26487f10526135a0a0c59d0a6e0c0c3a3860505261e1204ec43f1316199c34484930902122434582c3138627740c182a70e661b1404e876b0e6a1bdc3a587690e5605a40378141027a043c47c80fb066e076402386130c320c7c1e681df07ee1924314855883f3199c34582c305820ec40fc80af0a3d16a602582630b4f05dc0f585a58d86219a28fc4c90a270a4c3f344c98992134e14987c2899304dc0318993036a0a4c146846784fa09ec3b843ed84b620da1b8c43f0cce1a241f8898b09121a2c01d8035022a1e7c1aa82930c42169a0fcc371087e262c333868909261204244868b0586270c0c1876b0b4a096c4b48293028204f441c88f9021e20a4410881f03f2205a1d8c98b0cce1a24249848109121a2c16189210a2e02741f88536828710fc07f80f9120e050a166c3ad0752144c291883310c908163a085190d9107ee31683d512f907e627088f0800b00143fb80050629060628b89d10bde096c0fd85a88233196c29581cf0ac50016002822881eb0c6c0cc890c8157071c0f2400591e603d4401866712460014345868d0f021fe43ff85cb0b76125c24484810fca1f0440387470d7a203c036c64700aa02bc05980bb026e04cc030806300ca01b202ac43f0c8e279c39983b105990016333843f12461a1416082c30fca1e043fc87ff0f8200141f685b70b861a1c02a88070d7a203c32389e7015602bc05980bb026e04cc030806300ca0424036873b0e621d1c1e9846707e6134c268831f009e046413183c10c2e0d5c2f9834282330aec4b486eb01c603f2036c10913ce16dc40087830ffe1fe43c0860502ea1d9c08c8111002624bc03b8205045a063403682cf0da6012c131817680db09cc35182b30c1a01b2055c43f07ea0fe441c81f907a60f5448080810e8e012c2cf81770c09015640087830ffe1fe43c0843f09e205fc36080af016602ec09b813300aa018403180650212021c46280ab08be0f4c233893707e6130c26484c50cf6201432a86b70bfe01dc088876702ea1b1c36186db0e5627ec18f40ab887e05fc05d80b3101220043c187ff0ff21e043a381810c0a25740ba88050ece1fd432a80ab023204440538013052201dc33d852504a208142da41818d8a0604395815d11660c7a1f6c00505861f0440087830ffe1fe43c082c10fca199c49186890912120440387410d7a203c32382a7015e02cc05d83ed026e04cc364806100c601940ba82730ece18bc3fa8119022217e416f8013125e01dc40582050bfa213a153c6670d1212042448923059a1dac0c140058ffe1fe43c082c30cce248c2dd86890912201c35e880f0c8e279c2f786150d421a8c1318149054e1b3c00285a9016602ec28f86c8859b1ccc3ab87470df2)))) (q (q (ReplayFast.packedGroup 6 0x1a3a3bfc77f10351e460b184fe8eff0a4c400470b82c213ea381c703038d180e31289d884db19e434c4255834e06e41f0830883a706240e9422b89220726162894e833b06d44a0412f862614fa095c65d1129040e129860880ff20242c287ce801f0674103826d06f2003c3ca860305aa01fa007c12f001e002c3ce8207039227943c8822b031a1e4c411407f840e072400787910456068c0c2826d045e0e541d0812b0016004412a877f00fe023c09b810301b109b60078207039209b43c8822e84db0724103800f0e160634136470b801e002c3ce85b70392081c3fd89e5033a0b543854793914a2092385c82309da20921cdc4810051067610381c9001e06743c8822b03461f3c14282070392003c005879d13ca04ac09787910456068c0c6822f0b6e1e4c10a82a302421fe43ff88091006203c2c0887911b6120424982c70e36275c36642678e16276419e8974825f003c005879d040e07243c8822f0456068c448880c82572784095812f05aa209a097c00f00161e7410381c913ca04bc0ce8267050a21dc4f4812b0a560e6c0c5818d045e16dc2c48215024220243cd8793101d1e6e32386610ffe1fe416582a312de236c16389450d461c6c23085ef13be0e2c366439b8392003c103818504db1e44115412b801e002c3ce8207025e1fec26b863b056a06743c8812a8393003c005879d00ca278c3fd419d83920672133c28510ee1f3a097c207001e1e44007800b0f3a27b43fd8065040e0ad4089812f09ae18ec095c12b0f3504be007894b04da099a095c0c902560a1443b82a1040e0ad4089800f00161e743fd806509ae18c431d8285125e0be4117822b119a0e6c0c2812f0522112401f49ed93c62784007800b0f3a081c4f289e90456063416a8825104e229441149e9801e081c3c848798d12188c330853910f127960d287e1046123fe0d285e311fd1f862ed87e093c7003c03082d893c3003c005879d0cf212ec34c88918bca177400a4877834622423f0c5e300291f7e4c6880a8ad715ac2c0857510ed15ae3ef856b0fc104be200812f0809277e2e1853e93b71a541cf869693a3129425b89b8919319dc34c479d82361a0c3ce88c881eb02ec07a499d816626724e6c26304b624a24e4c60b0bee140427c81651251270633584c70d42182c27c49b185ee000a4d7c6c7141526b6160868a8f270b6c3c949a987a2132c327840c843b0f3c1fa405980b208724d3c3350ef9266e2c18997862610ec1fb4991834e0a3216bc6a5048a1a82106c2d7041a0ada4c7c04f102d261e341811b057125e62d8897880bb05bc02e813692db024c07e494985761bac071419d850a14ac0ce89488fd7046c3f549438c7e150a11ec039047920de0258836883b0bfc20e47a78912253a2d0c2fd0b411e964f8898e875b27744fb423d847a1e9204ec23d013900a61d6802880db108c036458b8b1626c2316c3ad0f4d13161d3862c87570eac26242a7806e0a9a338c3ab12d9042e338810a92530eac4d3441d8756107241cc2fd1071001e0ed80068ff70a143fd48718b2221c245fc2c312851d0e12d87428dfb15ac37e48498bb6261a0a1c27d02851c9633589fc884b148c392410f884a043a420c03b108120ce32e89288fdf1fbc45f482f905e21221a6c2791065010e021834c8697010c1a54987834a261a43ac3d307aa181439d8747066e21d24c4c20b05790236046803c93030ca4202497d8bba1a52435c7fd10d620124bdc1cb0cb6169a4b2c5e104650d6e20f835b0831107626584c70839258e2e382590c29257e06780c50ecd169e2c885a6929b176434a434980860d2249ac4bd0d3521ae2b985f310d524a61f280e7083d24861df84fe923b00bc02949198cc21a82486c3e90c89241e0b084910a0123c640682c10fc900fe053803e91c319844c647c78cf21f1a459c4030802031c18248a58b8613b2449c5c312dd1bfe32686fe911b170c4c2414f8a2a15ac2aa403f829e00fa013c0270675221624b813890f70a0418348718a4606c40d083070ac91f1e13c82b88ebb1f1c3ae486b867e193c26585530c461a82434c489126a219431289091301219e1d1891890cb24cc34448638cc616fc34543f787ee18a429b447f88fe131c27d4861877a13e2102c5170409215e2f98554889b039432e844d1141215633088ec90531214414484f88f21a6a425c47f098e13e241cc6c30e560c72381c7030d9d08de11d82370aa901fe0b7816b00ed01f603e807f0c310b361a382cc8eaf02e429043458eae0d1241bc16501f91fb623c87ec906709ec13e87889053199434644c5899a131445148198df214da3f6c30d080d1d0e2ba87428f4f17dc2f788a28f3f0ef42b988d48f170584446476b809a0f0439647438bea185a396c573067e0d5a385c56b0c9a17cc49346ff8ad6266a37ec64f0be624a237dc4790d191be631186888def0a0432d81cf05211bd61de84fe8de3106c20a8155013e03aa310c6210a851b2e33486ca8ddb0f4420646e387ba100236ec5f3131a1a9c33489a68d9719ac45146c1894a100a343c66b0d4118b61e188e08c4300c4029461d867e154a307c3bd0b16185a2ffc5c70c2917e633b84a50d2d17c612f89a08b5306940db837c8b4f148c2b2459f8c86100a2abc8110cce209a28fc735066d135e142897a89930a1c08b82b8883b) (ReplayFast.packedGroup 6 0xed22b3c56702c5158e2b181628acb15940b145618ac2058a304c54d0c1114a629481628a47148c0b140438a9a010a2cac54d0b290d2e2a6834a8b2f15342cb426b85f209ac1504a3b890228ea502c6770d2d0e5e1cb80ec92e71c6c1634887891225ca425c1b50a4a2812405c57d0c2d1e1e0b285008f071e1c14987828e0f0b0c44340a18142047a236c4790a41066e38383cc8207199c0cd407586fe054432085b50206182415a807508d91fee15082d504fe0ada247c3c304c618620b1c7fb1015056e1de884b0852132c24784ff02c6056c3168a490c2d24b6245892c94cf18b4524861494cb170c4324a638cca11f434448438b96210a3aac25f0ea92986012808e83370b040cd4a5f892e224a52ec2c511b524b60ad84fa904b122c49647fb852620921fdc3df07f61fea51fc7e112d51fee31f83e1147e0c223f6c40f081a037c3fd42bb8a7e1fb44b7411f88e2047a0a6c25b04c60aea080c49114a5027e080809f02992796195832313c9296e40682c30f81192e325880494b316ac1c0c381002a0034009830506121002327c63500e5180e32786028ab717d40e1855a94af098c0f448478176211a518c68114612956131825b1145294e2e58a51858a1a3a527c6630b7e1a22526c72f0e99289632c83dd0c8a09ec51249fd8d2e12944fe4a2f8bda28ba525c57d13bd083e10782b6921b004429583471219028e05080a3131121ce12f887294931a8435382390d95291e0dc81a70611291647381a703720c1a497c13f125d285e2ed8a1694870cbc2a44a41852a1f4a51fc7e10a911be637c8538947b188c04548858172221250cc487143116ce0c886c68aab15c42aa424f8b66093c1da4073870201ca51dc3d307e901ce009807290e716040cb81e28f931f24259887285a704fc16948b98c961bb20a1c143001e1f0a0cfc19f1171289e0f080fc93131a044c4439d873a289a310c6210a8928e600787e6946f202c1a38804913710b444d49e9914a100419189e8946b18fc2958a248133026407c4a338d061912518c683065d28be28d85528ae715cc2ba87d8941b28342014035807600d41ab4a2d849a1022512c8a51165283620088a5018a0c1243ac46107ae1032018c03106091dbe31d86810d060cbc2004559807600e42ac47078e0e1dba1f4c0ad07d101ce006801500e506ae2c881aa8eeb0f4443a43a7874e1dd24d4c423135124860d2892090eb187c43a49c98bde2722434c43710d11dd601a87749363076c4d843038c9a2832102c3030409169e32d85a68007076c001494b873e252a1d4c03b07510b3622582cc91ff149c47f4a078cba28923dec4f10f79005e256801693f709fc50343398cb627ea126c39d0671074e12681d288cf09dc23341ab8a4606aa515c58903d128a630a8617071207624e3c9c701f9173e24985cf0d1128862f185db126d20fe2a2883f0bc6176c0064975802600344ba4a118bca26e2487c1b3128120d60bb8834917328844a0475f85fa0c0c29b43af8ebe0eba3bac04b009e1dd23e6c035007207a20a1c7c30286061c4a0433b91720cea39fc3b90ce115be17f83030aa506b60cb890e835306bc50841a38a2a15bc4de419f834606a40cf81ad0e7d068e3e681b303461d12513c02b00a5252601b8948808f02ec0234a2587ca039c20c4a23849e222a510c7bf0f9a003c06180cd0e89287e13c82b6943b09042aa4a1b8cf21a5a023c04701fd286618c83f8942f14942a2438f8bca1a621c5c38b071d1ef622287bd0f710956194825511cd24e6194893904ab095420249f78a4a27da360c3df0d810f6e30283da85bb0b7437149cb858623b2493c56d124d10a6265842910c1054615b815105791fc63f789cb0fe128362f98a0c82a3054408e4a158b7a131229dc1990a75005e2528016942717343164a0f834e283a19cc02b06711fee3fd8340871f0e3c29f41858aca15840c281fa8ef302043bc453b863614ea508c1b9034e1d12507c1b90ee128362aa862313b1180e301840e941714942da49ab828a103a1f4c47307d11de604284fe831309fc0c4430186121de20eac2ff06022114265840c831306240ea4953806e00ec20949218bc225aa0c4c29103120ada0eac291056e09340ea416382c624821d4c3a913551e6601b803b12a61e62504c6790d291fae1ef87ea940f196c0e882e7052127ee29589fa93fb12dc006801513f91c0e01c8702940b176c2a44a03850627c24ffc335117706dc2a441ab835622ea4fec0130ee5252e3df894b0f9927ee0e78564893710fc24d49f78bb215222d3c5910a4623942d38644802f12dc00b45a7839621ec2d349f187ca191243dc28310f51d860068013002a1d8200bc013001a005400b49ed801a06ea197c335065e27a61c089e58026005418249e38a4e19124f0c32f0bc6152a4dac09f01a925d600a87288dcf1b9c071494b895217743ed492f828a03f243bc47908111dfe1ee8876801f1dfc00748918efe22423f0c77f0fc100363bf800c80271dfc00948cd8efe24ba00ac77f00290b7e3bf82de918b1dfc46242d98efe0b6203bc77f00ed2296200802f080521e629189cb136921de225887e904700ac43380528117160429c403d811600f240dc3290811200625d84a5096e1d723fdc6050e751e76075841e8f37172c4b74795867e10323c9c5c90932)) (q (ReplayFast.packedGroup 6 0x18e434285430062004c14f839901961a6a072c04d120619cc33b86750c6216dc2ef85410bc21a440098015001a1fbc18388790be615c44df8a25035103060ab8510809b00cc06086770cea24dc31c89bf0a920c942a2886712061fc42c887f50cf21fdc32387fd100615a44f387cf08760c3433b8675126e197c318863b020a201402686bf126a1f04072845107821d441aa804f11e70a6c3d54751867a210420f82cf0ea11146318863b06a60d6419e804f083611443d5404d93ce27bc1de835306b2013442041058ffa200c323843b0cee19d449b8399061a20ac05788f3020a1f02479c3710ffa15a433b8675126e0e643c087f902b6227635f869a8fe3030433b8675126e18e44df8549064a1ca42a240e581b603943d580b911f11ca62cb82fb85321fd2082c93505ee04da060c0c10c72177c2a48399006619e4342869b053a0a7c065c2f711e5030633b867500e3004c00a800d14d100ce33b86750c720cbc01985490bbe004c00a800d14d226fa019ca810cea19dc197863b142a01c425b840705f61f3c065854100e212dc34d86750cee0cbc50a863b080e0bec05780330d7e04141ba895f01821f0448587aa820b19d433b832f142a01c431d84b7080e0bec0c6803312421f9412f89a1020a1eaa17dc1a7018e0dd2038c6750cee06340198a810fb624dc0da829f0fde17c403840cb80662a0433a8677065e18ec31c852f0a86151c4f685df0bc21a440c687db0fe2097c20380cb134201c2019ca810cea19dc19786730c6218ec31c82fb0a86151c4f685df0d2228540d380130fb60c1c3948879002e15d401942fb8cea19dc197863b0c7222742a48a1505f629f43948013096e101c06387fc94fb227417d86390cea19dc1978549034e1ff217dc6750cee0cbc31c8549142a2a041f5858f05f6069c53e4a158cee19d431d802d001a12dc20342fb8cee18ec33a80170b1e18e419785490ad22a041f58033096e0dd420380c714f900ce481864d150219dc33a86790cbe004c41787db00660bec2f98937036a1fbc12f89d913ce27bc30a8617098e285244eca81120619dc33a85b70bbe17840098015001a1f6c3f7872904be22742c74a818cea19dc19786391502150c2a381af137d2a0e09080d4950319d433b832f0c7207b42a4829d137d29fe2db879e93db19dc33a86390a86151c2ef85e1002a27b253ec9030cee19d432f8937100612dc34d86bf0b2e17cc3bf82431009291614987ce88eb0f2c1b2447388e611d4322450f8bea096430b4369879605cc28742dd868e113c1b1425587ba0b72046c58f08a6291419488e704aa0da41b181af0372032c04648d78b1e148c46b4a6b868e29aa3ffc4b10d350dc61b887fe94f3191c3504a678fd6262e2568696900f262c533401788a6005a3cac6510f29156e2ba855a8fd7114c53c44f1894e1faa22ec4f108b9115e2788456898313c426044bf89e212fa22dc4f108b50ece27883b289d713c4275450f8a1e201a284c509100d143628688068a17142c40345118a22201a0b9c173100d05b60b6880689bb137440344a38946201a250c4a1100d127e24f880688931124403445188a2201a227c44f100d0f2e1e588068a0f141c40345058a0a201a271c4e3100d1396272880689bf137c40344e189c2201a255c4ab100d12ce2598806896312c440343c7878e201a257c4af100d12d625a88068a07140c403445588aa201a256c4ad100d1ae635c88068d7b1af4403417182e2201a35fc6bf100d114e229880694f7176446b44258bbe109253cc63b0cea19dc00b49678cb20d1c2b242718b1a111c13843358c820cd43be854908f2259a51ec5c3147a1a22487c0d3121d29de05185a9142d1cb6218872c94eb19641a386f0949b0e1418e8a4d03b126b633389ac94e7149c1854a718a461912522ca45018e0952410c44b116d201e4108293100d005e00b89e8842f14ac32d82810c89079e16c82b882a3079c10b81e8801f0044103800f02a129be1a783a8948f196c148478387ba196432243fb8f060fea51cc783148d058e3c1816293cb1e0c4f240318f0600c2506c783141928d63c18a3484ab1e0c12a49398f0624e2180c783060122ce3c188b2855b1e0c15645a98f0616a2466c78311990c163c1830486171e0c185437b8f060dea1bec78306f90c263c1830886eb1e0c1ba47b38f061eca16fc78305bd23163c188c485b31e0c16c40778f0601da46fc4890d1d1f0e4088a390f8500de01b88de94db133c4fa84fa94d7112c20a4a6985261dc2512c25f0c29153612782b680eb153403a424b8a9a092a127c54d049d058e5128162921b24340b14a45948a058a4ddc54d137528d651a816292f725ec0b141ab8356058a12ac25502c506262a68188830b06140b142cd859a058a4fdc9fb02c5169e2d3816286730ce40b1487990f2058a2b5c54d0ad5233e46781628fbf15343ef487190e2058a4cac99502c5230646081628def1bdc0b14227844e058a0bfc17f02c510962128162922f245c0b141198232058a473c8e702c51cf639e8162916f22dc0b141d183a2058a2afc55f02c5073e0e78162868f0d1c0b1455d8aba058a300c60102c517ee2fd81628bfb17f40b1452b8a56058a0e5c1cb02c5194e32981628cb319640b145918b22058a32dc65b02c5163e2c781628083153402043b58a9a) (q (ReplayFast.packedGroup 6 0x1d60158855101900ae4068661087e200c219880507ba111c3fe8445084203c401587f714b623c425781710efe202403a865910420d1c20a84e309ba23ec09a813300c201944af8a7500ee24dc29581cf0bfa159a03ac80307ba099c32e87f480571a74406843f100610cc40283dd088e1ff4222842100562024194849f10fe101425784ab0f8224dc16286810fca29dc510820b014601d42c7402b901a198421f8803086620141ee84470ffa111421080f101aa0b143e084af02e200ac41084c9053229d444f8132899310fc22281eb0f9d00ae0b884af0c8e17cc350898d09860b2c2788509078e24dc340820f005613243b340d58fca0bec40685c3088a10cc402843f1006111c3fe857d0546198432383dd084203c43c087cf12de11e454b8659068e105426184dd0d4a0b2c28c897101aa0f1c49b451987ba208453a889f102a167c15c40d5868e05fc4b8893713ca23f41b2840909ae008c28c80d4952f17cc3d2485385ae020c0d0473981c600dc375851d03821ce442948578a3a070442b48bb91761f924a8c5c312a10f361e68614952b257c3e0453b89122674531853a8847108c1f948598eee2162400c69712fa2002209c2fd0e8e0c821ebc33f0f2a104c1eb80e10ce52a4e22488948d0f131c3434a1d88f60fca2e0c3f307aa0f4c36e4583848a287205ec5d30b82160c18981bf0179237613088dc952318ec33a867713ca101a547c29f0f5928562f98a14834720240d187ce951b0a643e74a8b8526200a457c25f115d0176203805d08112a2614e82fa841b0f0430c405d87ba116a015c681095e05c40678133026e0174089802b00ee1df4106420f8d020a1410748c582c20fc23f7c44f09c21fbc1b488c489d70cac069840482a711c40a984ea94cf1afc5334a8787ba1124201449f88a6127a542c57101392a0618e801f003603fa53ec61304761b3a155c15d055529ee094812701f129c644f87b28fcf28e414643cd8a6e060c28a83cc8fcb1f943f346638cc6199406540858c2a021430947e585261f920f7c58d03dd29ae0198a70871b0e341c48358905316644144085810a1b3a534c28113c5297635f898a8b47168c20441938a4e064a52bc4bb141921d603c82de8a330314067837488231464348434588620cfc43a84110f2a0d6c070834494ab077430a4a4d87a2108c265822694930a4c3d549b5914a26d42014a358bbe17640094a238692159a50ac66d048513be27785089423130c41949f189960c0a017c02f05591a7e1f0830887970f2c28845a387c20cac18441f583ea0d0412187350cd20d6a0fac69f0c5e07d42d183410a9f1cdc0654083810613ea0fac4cb0c521034311854f048507c60fa81f10ce5020e04184f88ef3132c3bc49ed818e034c1ba49698546000a03dc0f900f603ea3adc3a70eb5256e13e89f08a77293c2ce86890c4614dc29d83190db92536137805f0465252612d81e28b2706644cf45198096295a0c9c5931161007621d8583062614dc4cb853f030618a428c801d016a0fcc3028483092a0d4a05ec3f307f20f4c1ea80bd12b6064c36e493583c606f42b149218b961852485c5cb14b9240601986969147172c2c4888984be254243cc0331299219e16c82b686a312c434941eb8afa171c0cb825f03d614fc30c807d00360d44526482986921582411c1b5122d1ffe16188288fe7148c48b88230a911fc6511822e8ea719641a3895882db05b40b98076893b127422887528fdf195427086b08f9b17341ad449f87be127c43f428984ee196c32241af835e0a24145891b031a0a4c3f385f10fa11efe1948a7b11d2004a3dbc65907ba29aa3bac7410fe91d4618e87478e5e032a3a0c29d0fa1058e51a81628e671c8418e47298bba28421b8c4ab093e26e203dc07b0d21056e1b8815a8e070dc4381414d86e20532388c37114a91b7e1b88a488dbb0dc444446db86e22522365c3710d9508161b882048da70dc436f416786e2059a368c3710ee91b3e1b887108d9b0dc436e42a786e20a9a1d8c37107611b161b887b684230dc4108469186e225a21d6c371075919ce1b888a28b430dc42d041f386e207ca2b4c3710fe515061b8890086e70dc41b9445186e21b121d3c3710d990d6e1b8873286a70dc43a341ed86e21b4a0d0c3710db503961b886d081970dc43a0404d86e21b3a019c6770cea032c49b80cb0fea0a6c0728513019600cc4018437009a19e4318863b0c721eac0d087c1091610d405c8161115204e427d87fd01f20c3440284c301b60d6c2a141a1897a26c449a404d834201320d8c009002206ea026c0e5009a19dc33a8639002600543ed803103da150a0d0c0cb074e00cc40180e50a2601340d881a106ea10dc1a985910b261ca21a9c0e50a26240c339865f0c6218e42a1830d07320c943fe8587077a0d4c19e887910d6276426188330fe90e9e06587ce820b161c3ec40cb81ca013401986770cea19e434281af08a2041421d83a70fb60a7c3d48513077a20943df84bd019624d2289c6bf0ffd0e9e02681b50a260414026818d05260a7c2f887ac820b041402681af11b20134481829f036a06340eb85690cbe0a4c40988170b1e26344ec81490fce17cc12f81e303d61f3430a86170386012c2e685bd12520e9a228c0330de506a60c685f0820b01340d381af01ca00cc33b86750cf2) (ReplayFast.packedGroup 6 0x1d422bfc57f12a122be2c088ae8bff16042ff48578c9a215a392c1a50e49211e1e98a1c8fcf190c3f3477988561de2412c6610d45208e2238904887310e441241cd834a0732007c285001d1a9629186a4887b10f4423480b8d3e22ca271c67509c5086e292821a8a3b128428e439784f2202a044c089072d1e5e4f6879689c7176450544df8d2e1a544ed85dd1171106626f892481d3197407484e30831175623787b6871f12dc1c7451d8d7e2812270c51d0aa90d9e51b836687130e141c4853e87c70f8c466447b89c22492041c47b0105124e24985d50d111ae62f7892089df1ae427745b58c86208a201c4030b3e208a216c98709a504de09b84d2826704cc26941a78a4e069c458421f899610b4113421b8bb621220f8c1d30b69015e10f821b00ae07c2254c4a909a523961ef86770511132626484d2919b09fc51944a7894e134a23bc4dd14e211da45ec0f1002e0a4c3eb48bb895623aa0e8c1d10ac509ae091816d04d51fb619688ba8ddb207440f88850f590fde03f88031012265c3fe407f8172200a01dc6ed00760bfc03f843f01720fdc40287cf03460c6c1e8859d0fd91bb621f86ed1009007621d801c9173128449b4761894212c43b044c9824213222c8c6610b2122ae0cb8a3c908b0bfc45c88448b4f21c4146830d031a292a068c0d109a516462e589848aa70f742258980864f0ca424f86fa817b0d8c1b58327004d007605e801c8193032426944af89a61a7c50641cb8066154a0c9c97b0b22072c291865b0b4e23940c940c1876e0302100c4af09a507360e6820112fd229e3e086be83cb02bc0688905024e134a0b8c17109a5066e0f2807d03b104ee2e3819710e604ec002859d0336071a433c2c3116908b64b58207050a28c4433826f045922860a380fc90ab09ec4f1482187c228e2405c3df10a91f061de844106b11e3e32389e68e3f0f7441041679082110c0b3466f8cde1e3a1a9c2c70e3e0d4a269c4d30f8115b634e898283bf15b432485f30dfe0c0c34381c31016235413181df0b721714366892f0ce51bee0d286fa913f034c42486410f91224613e80c70f910f160a383c481bf037c05880f88c3b1a7c203457b8af61872296c6c902ba0132104c52d041216d2445c1690e7102d61ea80b507e921fe0da83b50a9121c63be8823080d215631d8215001e1a7a411c4d910460a322d1c5a30805208e0d9869e8fcb19d44114427884e134411347258e4a1512378c6f10fc9214e51087e4909725943f2480190021f92394c7290fc90e3e1c787e48fe31fc43f2484993fe1f9241fc94d0fc9085648787e4801f003c3f241b1842a06c21fdc3fb0fc9208e4be87e484d709ac3f2436f86de1f92407ca170fc91fbe4c487e48fd720fc3f241ab83561f920a1c1430fc91f864f087e4833b06743f247c992361f923b2c8910fc91c963f087e48ddf21243f244d789ae1f922f4c8ff0fc916a62d487e48bcf22f43f245e5919a1f921d0c3a10fc9178e4b887e489b7136c3f244d989b21f92030c0610fc9017e02f87e4844b08943f2422384461f92100c2010fc9088611087e484d309a43f2420b84161f92104c2090fc9178610a85e88bbb17743f245db8bb61f92298c2150bcd018e03187e4840f081c3f241bb842a06ea295c88b0fc908c611887e4845f08bc3f2406580ca1f9227ec5e30fc90f0e2f287e4845b08b43f2423384661f921dac5e10fc906ce0d987e4836f06dc3f2426f84de1f9212ec3f50c5226f210cc04b04b9054602781ef03d2054410c868a84a7094c1da436f8a5a25da101c52b0fc9048e10187e4821b0f0c30b808109f9020e1e984c70cd60dbc32386a10bee1c94536885313aa28743b2808309f6013439086ef003e048c04a86c90a6204323b2c44110c1175e22887650bad08d63348234802f005c3d5475d8fca233417c46fb947e1f9219dc5b70bc21bea193c32706751d3e0f6874e8eb709ec4c846fb944a1f92378c97d13f917fe12f85fe8dc71a7c14186448dbf098410646cb8df6000a353c5b70b9615240dac1b50fc91a960dc858f11ed1a06229887e8c4f212c3f2455393e61f920c9c3dd07c21a7c1a488710325147e25686988477186411d86128a37192449343038aea17cc1de83c307761a1c1d883030d4e1a840e186230c4a19a4365855306b607d428f43b18aea17cc1de83c30776132c26783b10a3624a420e855a8993128c26445fd90461f920d2c1a50fc914d600a800d00260c1a295c033115514660e8807689e3263c3e8437586ea0dec25f44c9899212c43e444c98ec612d43ae4255898a184a0fac4cd1355035626582430d0e1a9c313862503ea1032051c5c50b72162432383bd009e0d6429a89a10c1a273413186f50d4e04fc36f409f88fa27045314075891a247a017ca3b0eb627aa015c52f08920f7413389d90cba24f42618a8704aa1ecc1c8809f0a11005e222802b140210842228433100a10fc40184470ffa00ac256877f101215f4371830d0fd603c434985b7005e005c4898658805f1fac25686930b6e20143bf88090afa1b8c1868913146d005e25686e312761fac1ee841511421bc426e89b5005e005c4538a568057111c3fe843f100610cc40284450056203c35e87ef0cf619f449b84ab11f900ae406843f100610cc40283dd088e1ff4210802b00ea202443f8479129d))))) (q (q (q (ReplayFast.packedGroup 6 0x140c28286f3017a00740cb8911102d00763ea877b003a1f62258c5ff019219fc481825d0d5e1a5c25885d10d2917fe064867f120609741e4898f0452262c34b8479096a128425887e5055e1d5c3b045078cfe1394283875c8ba316ac2984309896222e212ec0c9120619fc40482e51316104c4c782290542147434a86970de6276c44c8479096a10fc05c8521061214c42d586ad04ba1f72184c67f0fca1d9429a8761001a004c328847b06121e7226fc0c90cfe137a209c57d10110f2632883c88193032414c80c905db0a743fa426b82061fda050c0610d92028409b40c98192217441380c991b2202406481970ba219fc2768653135a17fc2f5826b0d5e0f5c30d426b8ba226b416d82e1102103264c480c910120bb452285c30afa03c433f8413130e09ac38387d285db0b843e8426b8cfe0be40b683d7121e09ac3fd40c99012161433f85c301920b841498413130e1c1c3fb83d709b60bb2209c67f0825032640485c30192264c3fa80ef1022155c4e549939012161433f8413130d03264c4880905b620442ab89cb01e203220b9c0b914c9032640485c30b0a1d7c478817305b60324393800308f208824c8c29b104d263e14f87f49313260c114498782e20be24c1c29f12770a6c3fa491b935a1fda35dc6530caa17ec357445580d61fda209c2570bca185427286ba823b19fc1eb82790d62191415c84e508320f8408e435f87ae287a176c16d05f103be33f82db04f2243c0b682f9127625c2064c171120a0a8410081710cfe1154064891b08261444099835f01dd0bae17682eb00ed223e24b8a5089bf240c26f469d8bba1f6a332c5eb06a5153617484d68553125c05c843f14c9077648182a8829f16142f586010c2a19240ee814e8443088434742a98552262a1d0c6530caa1a721bac88f026d0d4e1eb854c820f0f5c00781170ecd03be285810708f603ba110c8190d12293c18c86650cce0d4a103c2e90bc5017e03081370262046c08b84bf0742017c10383748227044c110491b84021154064891a93031ac417c893b89ca1792404c993101116b625d83dd12761af40678677042e0dea260c06102de12f4260802d026d0a162d685ab1329003e142800e89830f0c260422582361b2409a82d9044a0ad24bfc4b5143525f616d86ae88e3139c23885e50d9223c417c497b91e21ac24bbc41906c50eae25a869682cf11141c983bd12560c3c27c81650756059a4b8c3d70d560adc358824f0ca5243e13c82ea920b0344487820110e2114c482407b80f627d407c49658ae217cc490495f85b60ada4a8c1e7022601da48fc16f00ed0bb61eb82ed12990bae1eb82eb123d253608982b8924f0f7c49b49258caa1ac2263c27109f20d0c263854e84e710ac13948d185c2111c35746e38a4a069442486e30b5120fe32089b704fa23421e4c47b0d610e7e067832b0ef90a1e14382850ecd0e4e027858680bf017c1cf839314c208ca047c1b709fa20fa028c0510792023a09dc13b0bfd247e09182b6923b08042248171145a04da48dc90508250e161c287509227036c38f452b8d3219d4295475381b61bda0b1c44b02c61d4c35e490f81a208042014905849a04da35ac3ff1239009e35a80268d5b11ec32886ac91ff11ec3288a928a9b111c2a648fb893610ec3da48f78ca61aba478c2e505c601da1b5c535069211ac3d942898a460a221b1c44705c21ac20aac44b02a9009e1b1802706d523ae114807f02c203fa35ec71f0d7a1eda439c11b11dd1d3625e869a89a7081c269800e8d93018409a4389832e1614323843f043203d42e3891504be21cc45788f50b3a0e240ec823d0e9a27d43f486c89167191c4f785850b8e097c4f380830421088609a82210569006600f80190b0d10c6067869e86ab0cfc21883548a9b0ba435744138192080420442bd85d215341d9400f840e003c08d82bc87670f5c17486b28093104c3398049003e268a0aac3dd0e3e1edc53a81550d820eca458c5eb09861ab23f7c41b0d7b05541d946bb8bd61aaa35bc1170fdd0fa61f4864488470f4421143e987d20ae234ec5290bf61ab42b3847b0691134e31c818a8983019411942538d5a094c3584345867e28bc1a241218242130206bc12101ad0476090811c826304c42694135826a134a25ac4b509a512ce25984d28947128c269416b82d6134a030c06109a5018e03184d2819f033c26940cd819a134a0b7c16f09a512ee25d84d2818b031426940c38186134a032c06509a512e625c84d2897b12f4269411b8236134a089c11309a5044608884d2825b04b42694117822e134a1d9c69d0765182634e86088c0f1a7430346b38d6e2492356c6ad12491ac635889248d5f1abc49246ab8d662492272c4e5124919fe35e89248bf717ec49244e789ce2492175c2eb12490bb6176892485cb0b9449242e385c62492274c4e912491806300892485b70b6c49242e185c2249233ec6ab12490ba617489248cf71aec49246538ca6249232bc67d1249195633d89248ca3195449244478cae24921ebc67f1249059e0b38690857f254c1eb4057857e015a213c66b084d00be4ee802e8147111c05143458ca20d12368c6290da117060df85c080f7270c03d43038c9a0c0a1d8c64d076113be27785108f83162451245558c9215522bdc6510af5161e2c387c0845b0694116475185fa) (ReplayFast.packedGroup 6 0x292c00285c70b3a1d7c0d6825f0b16027c3a8835b00361c040554039901201bc0cb8027003a104c2e3809500b2026401c87b9025e032201cc8090b8e104c00e806f0ebe097c0cb81eb0072078a064c099003a20242e38413004e025402c806f00a2210c4558197071616743af81ad04be1ee424085690e021d2c0e3819a81330a7c04ac06f004e104c00e88090b8e1d7c3308781100622341c48146811701bc404809907d607ac04c808b1012007403781ad0b16111404a88810f6a1af42ea81628133022c0378027003a20242e38059013210fc0f540998116075c04ac29f011724ec00b406f863208da02cc661130a1bca013c809004e02540cb891500dd014600e841301162022013c01d082620242e38027012a065c12f8051045207ac0f1875f007300e41c44051853e0162013c059003a202404a81ad00a202643d0884d10b6209c4378027068e1bcc32d844b112a1af4237816281330a7c1498051101200740d688170f0a204c40f802702aa207204ac31900b1022e2fb896280b3202402c808b05f61f3c0cb891503d5022e40483bd115e08da037c58b03d501664048059046e07ac3c087f90fea202400e838911e5016600e8809046e06b43c087f9101a1ff43fa8027100601444028029059a0f7438f86bd0896039c25286c1114a2a0a028c809003a06b40cb84130c8e171c265842b11ea29e42fb88c700a2022a013c25f1012065c00e84130b8e10dc041802711661674002853f06e61f0446e88af06361c3c2fb862d125207fc496805880a32374314840d03ea0ea201dc995050a259c12886068053112c0bf85ac804f121c2e981f8803b202400e8027012a02642228585005212440b0806e8053025400e8445013220242c28027027600a434285c300a20324149881d0076063431e8941051a155c31b84670d12018c23c8137073e055c17b8309102d03262c285c300a20344379403b8b86161451e803b08f2169a028c48900a102f606884b9066221c204cc31900510256086802880a31d7c11040299012009c00e814701e2005c014849102c201442c2806f816e0aa42e1877702350146013801d0052051c07880170f0204ec404816109221ddc0b982e880530074013814701e2005c3fc8781101204ec2be85c3046e076c29d859d14c6200c3fa844705c2123c028834f07260ef42bf84430622166418b823b0c2601bc388802908f2293a037c3bd0afa170c0ae8099104605b4057803a805317ac19e87f90f021c4401485ed0122210419c85610ece102c31f845b114901463fa857d01e2005c3c087f90b8614ec40187fd00de1fdc1eb827f017a081c47782eb126e041c137806102de0142037c5c30afa298c2ce853b0cce01d43448479012a0574064819900de145c0c1830d107209d406e80f9015e025c204862f0896192a037c19900de16741ad86dd0ea21da406e8a27079902660ae861909fe078445040958afa170c333868900ea123c531859d0a760abc0cc83c5072a096c1f686150dba08fc12282750566025404c43c582ca13dc11d83958ce606843998182855f170c2be8a63019211644eb8165047619ca096c12d0569051e49d87aa804f009c3e5813b003a19ec48182930fca1a5c4ed810d055e27440b0844508f21bcc09080b9138a117c38580f9078a051c3ac86e9133a038a157c67b12061a5c4ed87e505260a8625489b8821b0a4c5474027804e0434406424780ca0e920e0c1c109c218340f141c38ca614a42fd8562821b04ec00e867b12061f9434b8801071e17e423c800d0026005434f8305021a1bc4541840508421c2c261836313a1043609d867b0fca240c34b829b13a1009e4068803004e24ec00e87bd120619ec24587f514920d8c261870a804f203409d867b120608dc0ed893b021a0a8417083630d76009c0e1867b0952091a0e1c6d90e9a24da086c01d12761ef411b89030cf604ec08682ae829f13ec2f28960821b202428a8585120619ec00e87810ff21eac07a87f511a20d8c2f584c30aaa070c0e0810d109e16dc4dd814f09d904364ce810d0a5a13ea157c7e513b61a5c25482ae848f11c4273891e827720241ca8581048e04ea1cac3190729116637c84f701910fde16d83d70ca625f401385eb1242095c17c816b123d0e561238809082604ec11b438587ae25f2123c809035a091c18cc2930e81091e40481ad046f0bec3e741f791d21df43278406838b160c2fa81c503ee08dc123416982d2133435441f9863207e2184c3bd0dea22c430942e98b86298c2be844510321be452780210ea2046c1dd816502ba29f430c425d87861a720d1c69512961a5a05ec2e9017905b602789c703dd046e5318501149e0e1440c40c9888a298c37c853f0a72123428b8747150102f608d82b8807714fc37c830d08f21df2013c60111ed0076544801d05360a4c064822909be19fc481898b0756009c34d85b70346032433f82291206262c170897711a20f241b184e509be0eac013869b0b5614c41ca85b71012130c300816d09de11641a7864b0076200a013c67f01920b8401386bb0611009e33f80c912060d8c282850309be0b841e488090ad6165402180270b8e0fda00ec0c9120619fc12e85ff003a1aac34a89db0ba100762ff80c90cfe240c12e83c9131e202425886530542165402186950d2e262c2db8479096a)) (q (ReplayFast.packedGroup 6 0x17bc10887d90d9e01f406e40958532003a048c00f0532008400284bb0d3219dc33a869b001e1f6c3ee806511fa166417a86990cea18e432d87f103a214aa00dc021000a006c007c051103a00744c487750c8e2024003800f0f0a27bc2c280950b3a008425d80050f1e02ac24781a10fea1c0c06888710b26136418686c70726024440b832b0601003e4088005004212ec04a88090eea161433c826d071e003c2ee809703ee0c3429f818d12821fd204bc0d11529025601084bb13121dd42db86990f0a202400e8007014612ec3fa881701a22a42010c02110ba0252010c02100a21c9a010c09501ea0a4c00e89891012001c222878103be02643c0801d0c8e202400385850cc2014423e848d025216fc28b88630b3a14e40cc8123128a0b5c01089ef054a19bc093804f012e26bc36383db03d21de40d040978136025c47c412790121614003859d088a014408d8395013620da010c809000e16142228005058e1c5401086e1009e24bc16841238f02007400384450986132c27a812702461cd4027882312da1b1a094c007091a11f43c0801d0c8e20242c28661000a0e9c065835b0e361cdc09382d711da012c4f782c6824f007400384c3099613cc1a18271024720143db87fc823f129c41740f5814e025607a8827012a1dd2010c05110121c6438d872f074e145c0c1853900420c7204ac01d0cc2262400384450c8e202400280510b0a1e143fa85c311da026404f807501a216d42ce848f057611e4203809503320c344f389ef07260e5208dc0511012081441c8536821b05ac0b785e505b201dc091812d045d03d6028881c81bb001c1de844110120d5c2c383430622153a064c0cf018a1dca028c0dd052601443e7829901b9006e064801b148103763fa829d00a21f4200dc29d0036067c17881170f8d014602880f501ba0a4c3c040f580a203a614987f881bb014400e8809000e10dc2be898901ea001404180e901ba0434089c29301931fdc13f82d5019219e42f18957129a135c4398951022e17943b384c1126d037606e885c80a31e14409801d1012001c21b857d131203d404180e900a2043624580b502c202e44e2870b022603e426786e681d300743238809000e10dc2be898903be020c07a89e713de012c2b4811303221b141ea80b304ea123c3378a190a81012e38081a10096098c41a4051821a1fd400288110cf209e40a1808b0516014408b81e700c203a2089c5b30ad104464c787ac821b037441340e982de04c206ec007003a198444688088057044c2f240078056001c393408b836603341464007800e0074330880900de16142e7808b02e200ac2e188ed12de1d7c2ce8479090202544c18968812b00144b98005003a20243868181074d001e003808b000a264435f84b5113a0f0c14f8194800f022c00280dd000e0b542f184c905260252003c0dd00de022c0b8802b000e12d442e40dd811605c406e88270d7e25fa06ec06f011600ac00384b5104d032633c84da814f0c64546409582e2203444e82250db1022e015808b1006022c01586f281170254002808b0526209c35f851d0fca1ca428989b88133007444988088117025440489830452007405c843f01160fe418983f5079e24cc2908005101a1ff440286bf089e1fd432e80e904ce179445b80db051e258407c408b88f2029c1a784950906260c11480b9087e202400e82370b0a27740af89c301ea02642ce808b0c5a184c30a81d904b61d3a053c983045202e440487fd133602662db889d1019025600e8a5f1011022e05c843f0c8e056416987e9046a1b7203dc80b01a6168a02cc15f13f219ca015c983005501463e1877080570074028866100de202432380050b8600ac2298059040205c404c87ab002e1fd404587f70f1e02ac04a80db00f602bc099803f014e047c3db409582e208042298095152a04cc09b859f0812018c030810d060902ae4048585003a17cc2768a550dfd0256140865b039e1bdc4e983cb05bd022e16a808b0bc6025454a405980b20d3c40485c3003a19841f588db12de0b0c24c848505261eac40485850ebe16740948127003a191c3c080170f4a29ec05b815f0bee17bc36e80dd072901663d688090b86161400e88db12de049c242849908f20b0c3308647000a1fd4201878510221e941cb85f3080229d4186881f13be14dc21980df03320812015c0511012170c00e866100de16140ed80050b320164100817101321eac00b87fd005602ac32d80c9015e24740998137069200fc126806300c20ce43be8767021b0b7c07dca4702221462064c0f1009e1e0432380fb1046036c09e80c90d22279c3fb40f184c60832064c2a305aa09fc3d282910bee06f420840ab80b202643fa405980a201bc02c88090b86007446d896f024e04a4524882305261ff202cc8090b86007403788db12de049c09487ad1046205a028c00500a20a4c02c4099800a05c44824059800a209c35f8058812b0254007408b902a003c04540958c761a0c4f4408b826e10240998063022e0c1202cc4ad0bf21ca434d4051901a1afc25685f90db21a6a01cc12313f60b9c01f82b480571ff440485c3003a25bc23c86610dfa00ac402402792b21fbc20a401b8fca068c33b825d0e9a1f6a002c80900de00e41f581eb00720fac00e8647101201bc0458051004e22ac0cb84130716) (q (ReplayFast.packedGroup 6 0x1fac002412d92720012094ca0f0009049e4fb8004824b1dfc0024123833a001208fc6ef000904762f480048237250c002411990d20012089c909000903ee003862a81eb001c1d640f1937e001206fc7a3000903762ed8004819f176400240c58a8e0012060c1b9000902f619680048163001c18f40ab800e0c82053c3330009028e27e80048137177c00240998a860012048c545000902162a4800480c3152c002405d8a4e001201cc52500090086192800480370ca4002400f901a007414d800505321f3c32d85230b12006c007825f020624843fb85eb04fe0f5c1a983b30f0619fc0a988ee801f001400d82e10f560a643e787810cb6148c01087f7007219fc00786bb0ffa016449b832f0bd2017442983830a9202bc54a818d10461c1c3ff89a102b216ec388405d800a024429180610e0e16dc424861c80b319fc32b8976807300143d5865b0a4622fc01c87fd07260c34028805d015e2a543a988f880a3001425384b910a624dc04686e30a9100e6002832911ae239c42981a507be129c04b84068043001413f83d7012a15340108644803700143d582990f9e162432d85230cc200e412f81030f3624843fb84790bd609fc04287fd02a2228c0de801b144500e632387ab0532005c3e785890f02196c028800f0ffa013c01c87f713ce024402c8061015e2a5441188f913f20a040e7869101b621d4148405993ce219c38387ff093216ec02c835b024a012c4e780fc80c32a1c0b88133026e00fc031806105be1bdc180828301f5024623c8867040100e6002800f0ffa1eac14c87cf0cb6148c16a85e301220d2401c86070ace06f40f7818d012a214c521409587be2332048c00507ba0f8c22488bb126d014600386470cc21eac14c80170f9e16243c083eb013e01d402887fd07260ef448380910fee27bc4f380490bde16ec3094091800a1eac14c87cf0ffa0e4c186865b0a4609fc16a85e301222a540d281cf09a502463fe8091100a116c43b842881230f741f18407097224da028c0050c8e16243c0865b0a46235c02885b710a6201424783df119a132c36a87f7059e201a00ec7f5003a2a3a046c6570caa24da028c0050a46235c2c7803a803b209c002877503b6148c3fa80510122023445e8589012a194c33f801d102e13c4408855702061c1c43386a708f200a418683fd015e0d640608822812b0014048808d117a1984323890b112200a43c28817015e034c3b880950b6e17242dd822d1022279c3ff8058812b25bc0f288da812300140b084910eee04040da88e7102d0146002852307d603440288201011a2a1c03e8103012a194c0488810812b162441d825f1242210c3aa85cb117a076c3cd86b90bee0e1c0f9846108c6205c278881f01e205dc153840e80a3001406885230b120144329807d0b96097c08188a30f8217ac048808510590246002827907ae0a344108644810b001429188e70b1e063449a407d800a03443ad81b511221f2403e8667066a0c0418284790d4e1a2203ec00501a21f240ce88910eb61e2410d89a7017a047a028c0050eb6198401488a30f36205c23c83290d4a1872014c0050eb606d444887c9066a1dc2010c85307c221243b3401d85b6047200dc0050a4611243b78782801f001424f88d7011a214a003c52f000b00140748813000b001c14d8004800f263c002c05100362a2c007801b149200841498007088a202400e800502c202dc2c2847f022a220c0ef865b0052167403e86f502461dda03ec007000a058408a87fd023602c406f80f912262012014c809003a001c0028161088a04540ef88830c8e16dc05187fd0052132c06a860b09fd00a6003801d100a28dc1ee844b0d7a009c4644021814e006a007c01b001e217200dc051103a1eb400e800710121dd400d800502c2111408a81df000e111400e8647101200140b0847f022a1614014804f02b6028c1de802101b900a60038445003a191c404800502c211fc08a80b700a2205c4418155103e132c06a80df09fe17bc10286dd0c161d440c8853c804317bc309401b904e003e003800509220262002c00501d2204c002c051000a2a2c00740059312001c222801d1012003c149801b0f02077c404800f05260084209801d0c8e2624003844500361e0403e89ef000a16743c7848f009607b4381873b0b261b1c01484cb054e0f642074029800e00741a18805088600a43fe400580fa003c14980210826262400d87810d0a20242dc85c5003a191c00384450f1e27bc336800500961c2438b835b0d0e2704306846308ca21440a086c703fa0b2413a82b080fb003c01080050225006e00e8647101226240038021000a104c3428051003619b43c789ef00fa14542f9851b13b2156434380850b8a16e420e8929093a0594495407d803a191c4c48007088a00840028413003627bc3c7866d001e01f420584cb0486254c2f58091012a0a6412e845f04221de43674095801e196c010800509761a6431c863b0cea19dc14c87db105201941918a91074a100406780c506c204643a240918042007400d866d000e191c4048989088a12ec03e82430bde17ac26589530816003c32d89ef0f1e1a1402885b70b8a182c34c89c909fe18e424e81650532251c537882880fb0074323800700420014209801b13de1e3c151800f012216dc04a877b04ba1f74042845f0052) (ReplayFast.packedGroup 6 0xc0314089894612cc35a815280c705c433f80a10a1a022409a847302a60e443ed400b814e03bc0b8800f0016018c0018479094612cc3448667105d018e05387d30e8a199c066806306e9029e13e80c303f1019e0d980670b9626b41a680a71021019e0ad81710cfe194c0b6801d04f6077c23986570832128c364897a803b05fc051815b02da06d4062813b0366194c00e83050a6a195c0334069904e01a43fa800f103a125c0e4800f036a207424b866102da25bc2db817f00d61a3440b881108762504057811280d30bb43fa80830fa2204c3c2800f103a19840b8898f02221624491818304be1e6c42186b9124212042fb845106e60d6c3a48705009620d4034876c83071984007881d12461f442c4843f0f0a05b40da8143000611e44b7894f0b6e07442dd811302fe060c119830d017613c412b81770b81064e0b685fb0caa03740c941dd82e219fc28580a182e219fc27280a10bca23c44c3419383e2064a0e9c4a3096624da015c26f05b200aa0cdc72b01610616235812081d700cc34c800f02da05ac1cc8132814f194c007816d07ae0b6c4af83e903a60552041c0830ca6003c0b687f5014e00cc122867b053a1bcc34a8697032a276c2db8479030a0484033846b08d207fc358837b05ca06cc14f80eb045211741b5841b02c2271442c4185830a12a402487db111225d2053c7f501060bb405387d1001e20740cd8817086a2a3a053c7f50106003c40e88270eea066c40b88a3014d066e007881d104e194c0b6815b0366119c0ee85cb020626143e088110cbe17ac0cd40a7886e06d40b684890232221c0df80af024607e4112827d0016237c53189850386199c163882d0e360c3c1d3400b836a003c0b685b703a2060c119800b060a0bd417780a70d7600320eec43702b6194c0b681b502fe03142db830d038608ec0ac81f90cae02bc4568644838710dc24489551309066e16d899507d106160b7815b0066065434b84a90a6a005400e41738066276c01981950d2e12a449b40d58e5e02c2041c7f5053e07743fa819b053a003c019864702da1ef43e8881d0f0a204c3d685890106061440f84cb135226cc06a8173049906163e8858902da19644ad8129049a205c0e18184833707ac0cd40f787f203dc453419b80661a5400781b503060bd40cd40d581aa0d042f7854e835307ac3d581a90ff907ee111822c83bb209c0ee85b7001e19844c2872683bb209c3fa829f0cc21fd40ee89850b96003c0b6817f036a04640c180af046608c409184d905e609a4109800b06320de425f800283bb003c37987f4838705b40ad803a834f1eac3fe84430f9d002e007816d010a0dfc1bb839d00a608cc118800b04d2084a0cbc8030f561ff421a87ce830b19640b6815b068e06140b1400f832e263c00741978536003a0c9c3a102b6070a0acc0a301ba1d8a04ac67f07ae0b6c4c0401d82da15940fd8560801f025400781dd02b2025400782170066064c149867b0f9e234412f85890bd6183c0f981970ff9003e0ac800f0f621fe417e82ff003a20f414a81a68303073c0d2836f002903a617e82ff107a22f4082409582b203a404a40cf806612ec34c4095801e06040ac800f0cb6085c019816d04ce026c067826d012a09dc4728072812b16dc323878101e2097c2c4845f012a1fdc4f389ef042109b6067809b0066064c0b687cf11ca1f6a133c159042e00cc0c9819704bb08a40b682930f9e1ff411f830d0be20634042421782da06ac019825d023a0a040e781a506de249c10b425d82da07ac0f381ab0cb61a7c3b38283033109461de896f0b9216ec2634159902605620d4c7cf03520942122c67b03d106ae0f581e7048a07f20acc00f02b206060198a5c82b3003c1768159030206340d5825d0f5906060b6815b02de1fd409480c7030105663d682ed02b2003c02481ab02da1f4440b824d877a0e4c12f830d049909763e885f1102d0946024823f0ffa1f3c186825f077a093644b8084835706ac0da87f4835707ac019851f02da07ac042830d032e06ac3d687d10726205a122c1eb0066083434c830507fe136211fc7cf0f560e4c3fe41a7917a1f54082c58d0a6501262c48104803b065c0ac815b034e06cc0da869f00921e5c2d785e0801f0074149800e800b29cc002423b907e0012047c08f000901261448004800f001c02442359176001210dc21b000908be3f68004845b138c00241a7834e0012112c75b0009088644f8004841b2244002419383260012102c5530009080e193800483ff215400241fd90fe00120e6c1cd000906de0db800483f31f2400241f78b5200120f9c33b000907be2f3800483d70ed400241b5836a00120d5c1ab000907a6101800483cf212400241e58fc200120f0c0070bad077e3928004834b069400241d98c4e00120e8c6a70009072e3408004838f072c00241b9800e16920d9c6a5000906be4298004835b28d400241a3920200120cfca69000906763f380048337212c002419994d600120cbc8d70009065643c8004806700cc0024191893e00120c1c7f3000906063df800482ff17f40024173835e00120b7c425000905b6291800482d72304002416587f600120b1c9170009056e2c7800482b3239c0024157903600120aac73d0009054e37d8004828328e4002413d92d6001209dc80f000904ce3108004825f)))) (q (q (ReplayFast.packedGroup 6 0x28542238050803f18e4320803900e5004e2038635080e1df431f863b07be1a7c0f3821b014601ca007c44511020324102400b85aa09fc26d88ef129a254408b85e500be023c06c400980160a4c004400d861a0312004c00b0536002c00f8229001e00cc14c800900fe0034009802b05c219ec35d8363098600c402c8067126d00c624d870b0916200a015c049001e126c03f8803032e018c3e7815f0ffa1fdc12f804f02f21e3c51581770e05004e00f800b001e196c114849b03d6091400881e9038e03ac0b0845d08f203e406d84fb1136130c42c87b3082e190c2af89d2801b002400f800b053205b40ad816f001a00ec01582e10cf61aec0098059006100ae005801f001200341a7800f04520a64009880300c61f3c012c43f0c8e01fc4e1815f13ba1fdc12f85890eaa1e3c08589f901ea03940c7874900ae284c51440138012056c007822900fe1ef44758045100622a421c848b02720c341db8366801b05bc0ad865b001e05b40f58011038e05ac1178185055a0662004c01f00160094004801d053205b40d4825c8013007414c81c7095212f4004800d05020602004c1c7097a12a40f580eb03d2196c00780090506004c0298199024e02a405680a513a60bdc098855d03f500363b381b7001a049c186823e804b003c00f801d0f7a002c14c822902da056c0b7802b0076009433d8195034612a4018c015001a00c2012c00b003e0a64007865b045200743de802b0076056c0198083004a0a040e7833902aa0cf448689a900d212a43ee89b10d2d00ee32d8283036206640b183e703590096005801f0532003c00e87bd045200ac0ad816d151a097c2c48031017a026406285b70076009430c845706d900c60dd8305018900ae0b7815b003a00cc32d800f02da07ac12281c702d6058c117847909520c340d28031055a01cc0cc86b7079e0f941f9886d106219b410f401f803e0a4c005401f80160a6c406801f0056002c170800f10061eac24b807f009619fc290880507920f5c22a404b801e200c24b800b01ae1eac0b0800f00fe005c40185210e1603e440284c301b60874467402b8016007c015829905c2196c3d587fd0f9e012c451858d001e200c244804f0f021fe43bb815d00aa1fdc33389850b76059c12d893e80ab09fc1eb8069040e0bac4778937011e041a015c00b003e0b8432d8299010600ac025c0590cfe1aec0b8867f001e1f3c49b85890966000c1fb80948057122400787bd0532056c1a787f90f021eac3e7858901e600dc01587f70cce248c4c285b70b76019405d80550c3e192c1f98155061a02c40de80610e561c840c6845103c60aac12d804a80cb1fe4244815b069e232c4ea8521061a032c40280610e5e05540c680b1037a267a02ac15b01860a643e78589133a1e041a7865b017601540de81cf0ece019418683ef016201842d0872b031a0aac4a480e480cb056c170865b02da108c1f98805146e0f3c4ca80e7083e130c274867d029d01563c0815b069e05b40aa8565100a0cf41e8895d128e1682015c3d700d200ac47740378b1212242e5875510861a241dd866301aa070a015c1af0186041a00fc01f001600ac40682990106003c24b88fb0ff21e043d587fd0f9e01fc21e858d009e23e40bc8885016a00dc0718177029a1baa015c01f001620343308647001e200c3d5849712de16dc4428088803f026c005801f005605c4323800f10061fe43c0880d002e1eac3fb87fd0cc20a643e7858d009e000c23c84a3096625bc02a899d087a24dc1c6859b0f1e019405989a10c22183413182710d421a8c33882cf1081044614180cd83ee0212059c04f037205ec0be81770c5e098c1e983ef02f21502032c38d06b2170430881768057003c14c880311f60b5413f82a30c8e1fe43c0880d0f561f3c3fe86610b1a013c0108151092606f452380db11f203f405980bb13ea172c12f879b0f4a1b7c0bb839a804301a416a8171035e178c49b84b300ca00ac09b8135046600b408b80d8803f026c005817105320084041815b069e191c32d800f02da1e0440680170f561f3c3fb8661000611e425184b3133a25bc02a89370b6e166c06180cd12460f44213852112ba007c2d0402181062034330806905aa09fc14c815b069e05c43fc80170f561f3c088849302fe16dc4bc896f126e11e42408021078e0e8c16e8137100a162412f86b9015e1d54228819b105505fe323866105aa01a4088849305321f3c0ad834f0cb605b404483d1044e13540b1818d0b12172c12f8219047a078a088c5e3035e24dc2598021078e091a06bc299032d026e04d800b0532020c406800f0f7a12240df87ab0f9e1ff403682508137026c00540cd82b605b44028a37132a0ce42f5876714221a82061c0bd036e018204dc083101a056c323865b02da19844c28a4d0b6e02260ad816d100a28dc4ca83390bd61a8426188330ece02f404c4083801e200a034c27f05aa10b2005c08300161afc28e8067032a26e2033c03301360d42031c6bf1412286c25080f0803b1afc01983aa80231afc0f4400b904e1fd414f82ed0fea020c034800f0de6002c24b8a53001e1bcc24b816d036a03bc00888fb00d61ebc05c886502262662008c00f0366007400880d709b1002e33f80670092002c08183f71021002e007867f02e2194c0b680ef0326002c13d84d90112) (ReplayFast.packedGroup 6 0x52013c00902c21c2c280811507610056004864d03aa17cc3c087ab100a1f3c18184cb03e613fc0b080ce8027006c01983dd024a081432e844b094a12dc013801f0a6a1914093802d10f5003e252801e8017003c00587ca801f2034005c00b053e24ec005c013002a00f4379800b092e003c529886701de0c5201ec0150026003c01d800a805f002424b8661131a27644b781490b761724017403b8012198447089d902920a4c40e8497124625bc2dd87ad005f02e421f8885005d005600780150026002c4018023892e19fc43387ab0fee221416d83d70792201200ac0130016008c00a8013001e002c20580090cc223844b785bb0b9227640a487ab002e200c03f802e80471eac402888510050056009800b092e200a009c009001e002c00d819108a6004c021802300760054255803d08f2006c09680d3018e00140e8868e807b0b1416180ef03b220ba00ac67f053a114c0c8801b039624f40ab807b0c7e190c31d83e10282034c09e8041007a0f1c00a403d86ca00f42884041801216c42d5818b11a21abc17180408077003c011801b001600ec23c80448077003c2298023001601ec4858202804700240098043001e0644005803b004611e42558937011a219c52987f704360b6c143820b056d008e007867f08a6064400d800b039624f40ab863f0c760f845418023005a11d41b2808511e20f1c52c86ae807700240098043001e0644005803b08f212ac0048661126e1a344c687f50f360b0c16585e30fed00ee22981910036072c0ab83e11506008c1b283c70702242c10d4013801e114c0c8801b00160f74092823508f2004c01d804594a60764149837080770024330812508f2006c49b896f13b200e43fa85b70b96130c50380cc8027114c1ee8235032219fc47f847b0ca20da429a88f11249003e4c180130f96004c007803b00160a4c376403b8026003c0eb82930016058424888bf103e226c080820d10220f5c16d821509ae1dc2009c80d001e002c44088bf0fea1eac004878b100a1fdc26184cb04fe0f5c22382bc801f217c0078293001e002c1a780130f5a00243de840b00761e2c26180450ca20b6c1eb835f049e1aca022c0090f7a00ec3248161092219841158a6d02460c640578579016e03e4409881d016a1ce201dc8bf1021004e007800b0f5a081406380af08960f74275801b092205842228501076e0fc407f8651008a08ac4b78365036a16dc09e8306801f102c005834f001e0bec00484910ff21eac00b88030f9e192405c81610af202dc07c899d1115003e3fa865d00160814057844b07ba12443d580171189002e005829b131e002e005800f0f960a4c00483190af2014400985cb04be040c30a85eb0bea17cc37987ad001215e43aa8811087e19fc0b88279070a0b6c4b886510f1a0d7c17c84c309ca045c124884500ee01e440f8129021e0a341538175030d004e3d6831900a2012c05381b502e20d3c00980ef0de600ec21f84790966128c2ab89b90d961a2406e8046802706d433087851026050c40e8923000610fc23c896f0b76004a028c453040203440ab404783a2044c1178305015e089201dc67f02e202840ee850d06c20d74062400f901a002c11b800f006f00242bc825f0b961fd44b28921123619fc332400f869e003c0b887f90f021eac00b88030fea008400187f708f212cc0e986670b36248c009844705c219fc04685070d61004e004899d0af227644c688570292004c01780bb0c0a00ec2e0401389a2148405d86dc801f006c22982010406102421884008017002c0078297131d003e3fa829b0017003c00587cb05261eb42448437037e004c1a780370631004e1a78293053a011c46987ad0f0a004c408404b814e190402e808b0615011e05381b504f2048c04580af000a0462005c7f50016003c4068299069e1e043d587cf00261fda01dc7310161004e00486490cce26142bc8437091226740df80f31246004c42389d5055602ec058872b01ca1b0c0e0817d0389004e0048579110e122421b81bf08a20d6c3958735002602c407d804702ba1c42009c0090af2122421b8649037e232c4ae83f301760cdc31489310da1002e005800f0fea0a64406834f0ff21eac01b87ce8017002400783eb086e1fd416a80690532178c01d87a1109a05643b187e3021a002c2bc801310f900ee0048649086e122414c82a3069e1e043d587cf00aa1e9c3308a6d00da0b1c38c87370fbe0cdc079855b0da5003e00786f3001e200a009c56d0be60c0c38e8616801f003c14988270526006c0688049080e11e4009803b10220b0445a404987c2067201dc01305260344112801b04f20a34060869f080e11e401d403f8c66007a01dc79b05b60f5c15c81170ee1004e06881f90c8201f2007c2fb0fea2034009800e8063002418188d4802700243e780310b96246c16a8069041e24dc25c812504be259422383d7002500c6004801b023a054c1ef8069094e1fdc0928805142a111c046819e80270024477803f0311003e009801b0f9e025c007840708f212e425389370f36111c04680df04fe09aa007c009012e081440285790f561e043fc8649001e0f3c31d85cb04be246c531809d11de057407081f5099a04240a5402b8fb61f4c16a85e28027002400d8097040a004c40284b9094e06bc49b8039043604441be86b70fee)) (q (ReplayFast.packedGroup 6 0x414f80090eea15d40ed800f0cc2193400080050696165c3eb88170f0a1eb44ec84c30016001c40f81b50276000c01d80290892034c0b28a9303ca0dc431884771371000e0048001036a00140ed859702e2012c0a1801b025e128c001400f93060044037800f000a11042488025004e1eb2008c00f00de076c4518009000200140da804b0b2e29fc04840019276004400987f50012000402c84470cfe0014406803300ce03c414c801f0a3e165c0994013801215c40028001002219241a587f90ffa1eac00a80130b960b14529888f0d161e4c401862511fe0d1440240138012005400880010fea016400281af05321f3c2cb80090f5600143fe87f90ae2004c324867f0696008c40188ff100a0cfc517855b04e204141e083b9061a0afc04c84c30c720d8a00ac0090f5600143fe87f50002004414c87cf0b2e00dc00482e10cfe261c12b85e5134213940c686ab0276092a009c009069610bc47f801c802324ec00482370af2076c0008005002a17cc2cb801104be18542db880d00661afc28f86930026019c250803e80230044406400b8012013c2f9856f067e1cb4005876b145e156c39f4015801208dc0028661004a00544ec84d109aa0024205842f0af219243c087fd0f560cfc3b58271145e156c0d083b906b50056004823703b619844ec84c3000a165c34280010696201400c87f50cba005454981710042000c25981d300720374099402581d21ec200ec8bd11f61ee200dc171000a11241ee8201003608d4284826f01d9006e004834b08920f741008235114a12bc08f838109ba2a4c095863108ed00663c0800710190056004800100222034330800506961eac4ec802f0986200c224812b0fe9001e00485cb0cc225944c689d912de0964130814908c207b41d74001800e00143fa8001006619ec12288d10bd60a6400485710ffa1f3c1de802c80031fd414d80050f8a000440687fd0f560ef44834001801200143e282fb0b2e001c3fa844706961e0440687fd0f561f3c0d3823f002a0ef43a1833f061a015440287f70cce01d4000801907d612244c2845d09f216dc261811b0829006602780ab0e621cbc36b86e500b6021c026815d104603f404980be8003000400c882311f226940ae86da802b00243d580050ffa0ef422087810ff215c42e5850f1236184c46e8a6305b60f5c2f585ed0d66130c37a84f902ba1234339401382660e6404c4007802a004c0034017801219342f98687077a1e7c01a86170a1e17342de82610d9a19cc494813f0de9004e004864d0be61a1c2b8856f000a1ff41de879f0c2e051c00485b7000a1ff41de87810ae210dc0198685087205cc34c8479097a12a44308501002624dc26780f70b360c3c339825903c100560038015002e16444c84017801219342f98571000e15bc004864d0be61a1c2b88437000a1e0440687fd0cc212244918825110e0ef4536835b0c2e230c38982390e22020413240158012001c32687f50be615c42b780090ae217cc32680050f0220343fe87ab0cc2248c48c888701e60ef414c89290c2e096c3e74013877e1e1a007c005102d001e40187f50026001a005c0090f2a18a42bd4007801200143e287f5000e0a642b980330ff21e043fe87ab0f9e17cc1c9886b0016165c0f9830d0cba071c04c838f001d001e40187f5000e004e004800506961134435400785f6001400485730c9a1fe43c0880d0ffa1eac00b87cf047e19841de809f13b2133c03a80310e8616ec0034005800a0a7c49d8004801700242f9803c800b002c00286bf00ce004c28e819500e1004e005800504520074009807f0fea006c00a880300661afc4bb80f1100a11b4349401b800a08a43fa800b002200740098803069e018c0128a8c802b002c35f8033089e11ec1e4836911e1004e533800a800b0024005801300661924002867b048a1a5434b829313b606542db8479002a1ef437981bf0036048422f846904a6194414e879900561ea43dd825f02d22a12015c9c5103d006e33d81950066276c14982a10d2d0056005867b032a00cc14989d10d2d0016009800505261eb43de8015103a122c14e80090c9217cc2b8856f004e1f42002c013002a002c14e800505261f4412f87ad001215c42f9864902c211142b78115003500160f581ab041a088400240158526005200dc3030c2d0056004800b002a15c42f987bd0c9220742b7801b001217cc3c2803d0ee9006e00581eb014e071c025847903fa08bc186830507f202bc26c4015803612ec0688049080d004e114800b0026005433d80330fea23441b184c3001217ac222857100661c2c23c869303e62a3200ac67b02e5004e004802b002a004c32687bd100a132c2b88a1513b2188c334866b0c0615640ea88e3028a160c36984c50f2100ae00a80130fea002432687bd0be615c40ea8687005620142658a1513e2254c47182430c0609040a282d10cd209543e68722805700243de864d001607540e3829908f212a425e8805099628544a98273060600aa00ac7f50452004c3de8041001215c400a864d0be615bc00581c708f2009c5464015802a0106004864d0be615c42b7878105321f3c01ec303005b097c30b401580121974005803303d6071c25484bd003e08bc00a8767126e0a040e686090411005632e80331405004e00582fb0fea004c00485711102) (q (ReplayFast.packedGroup 3 0x209c019867b0d2e06544ed89d11372207428e84a9086a1d02001c009000e00143eb88170f5a15dc3ba81db009e165c005867f0006097c0818921134228ac40885eb0aa206341c281050c660032001c009000a1f5c40b87ad0eea002c0ed8597009e15dc0038001036a03bc4088003103e0d541868061018a16dc383804a8007002400080050fae205c3d687750016001c0778811069623fc23d881d00d6000a005c009000a076c2cb8001114606d41de8393120e0c3402580c4800f000414f80090be6001c00080050ae21f5c40b88130f5a209c019877503b6165c0f986990d2a11e435f8777002e058402581ee800f) (ReplayFast.packedGroup 0 0x10526000414f80070002001400188170f5a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2446918 : (runProg 6 (evenMask 217) (s2446918,get4 s2446918 0) p2446918).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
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
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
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
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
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
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h27 h28 h32 h56 h58 h60 h64 h92 h94 h96 h122 h188
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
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
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u157 := (R Z3589 u205 205)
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
  have good : Claims4 f s2446918 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4024 u26 26),(R u1 Z5 1),(R u1 Z5 1)⟩,Z1050,(R Z2164 u122 122),Z2850⟩,⟨(R u7 Z342 7),(R u121 Z1276 121),Z2335,(R u121 Z3149 121)⟩,⟨Z573,(R u37 (R u1 Z1677 1) 37),(R (R Z2461 u64 64) u176 176),Z3500⟩,⟨(R u1 Z827 1),(R u101 (R Z1904 u69 69) 101),(R u56 Z2660 56),(R Z3903 u26 26)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4043 u27 27),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1105,Z2223,(R u57 Z2922 57)⟩,⟨(R u65 Z418 65),(R (R u92 Z1444 92) u124 124),Z2358,(R (R Z3232 u64 64) u191 191)⟩,⟨Z652,Z1737,Z2511,Z3606⟩,⟨Z894,(R u101 Z1940 101),(R u37 Z2710 37),Z3935⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4083,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u7 Z1146 7),(R u60 Z2240 60),(R u121 Z2943 121)⟩,⟨Z470,Z1509,Z2377,(R (R Z3311 u120 120) u124 124)⟩,⟨(R u7 Z714 7),Z1787,Z2580,Z3665⟩,⟨Z921,(R u56 Z2030 56),Z2760,(R Z3962 u26 26)⟩⟩,⟨⟨⟨Z287,Z4118,Z287,Z287⟩,(R u56 Z1198 56),(R u37 Z2278 37),(R u57 Z3106 57)⟩,⟨Z500,(R u96 Z1586 96),Z2414,Z3388⟩,⟨Z771,Z1861,Z2641,Z3767⟩,⟨Z982,(R u121 Z2100 121),Z2797,Z3994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4028 u26 26),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1056,(R Z2169 u122 122),(R Z2857 u120 120)⟩,⟨(R u71 Z364 71),(R u92 Z1316 92),Z2341,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z599,(R u101 (R u65 Z1703 65) 101),Z2483,Z3519⟩,⟨(R u65 Z849 65),(R u37 Z1908 37),(R u60 (R u56 Z2665 56) 60),Z3908⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4049 u27 27),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1121,Z2228,(R u57 Z2926 57)⟩,⟨(R u65 Z428 65),(R Z1468 u157 157),Z2365,(R (R Z3236 u64 64) u191 191)⟩,⟨Z671,Z1752,(R u121 Z2525 121),Z3613⟩,⟨Z901,(R u37 (R u7 Z1971 7) 37),(R Z2722 u181 181),Z3940⟩⟩,⟨⟨⟨Z156,Z4090,Z156,Z156⟩,(R u71 Z1158 71),Z2250,(R u60 (R u57 Z3001 57) 60)⟩,⟨Z479,(R (R Z1526 u26 26) u32 32),Z2386,Z3321⟩,⟨(R u7 Z725 7),Z1813,(R Z2592 u122 122),Z3689⟩,⟨Z947,Z2050,(R u56 Z2767 56),Z3978⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4130,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u96 Z1210 96),(R u101 Z2304 101),(R u57 Z3116 57)⟩,⟨Z538,Z1592,Z2427,Z3425⟩,⟨(R Z782 u32 32),Z1868,Z2647,Z3820⟩,⟨(R (R Z995 u28 28) u148 148),Z2112,(R Z2803 u120 120),Z4001⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4034 u27 27),(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1074 u69 69),(R Z2194 u171 171),(R u56 Z2875 56)⟩,⟨Z387,Z1393,Z2345,Z3192⟩,⟨Z626,Z1724,Z2487,Z3545⟩,⟨Z868,(R u101 Z1932 101),Z2677,Z3916⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4056,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1127 u94 94),Z2232,(R u121 Z2935 121)⟩,⟨Z441,(R Z1472 u157 157),Z2369,Z3260⟩,⟨(R Z699 u94 94),Z1756,Z2547,Z3641⟩,⟨Z906,(R u101 (R u71 Z1997 71) 101),(R u101 Z2736 101),Z3946⟩⟩,⟨⟨⟨Z180,Z4101,Z180,Z180⟩,(R u71 Z1174 71),Z2256,(R u57 Z3013 57)⟩,⟨Z485,(R (R Z1574 u27 27) u32 32),Z2394,Z3327⟩,⟨(R u71 Z745 71),Z1831,Z2613,Z3706⟩,⟨Z961,(R u57 Z2067 57),Z2771,(R Z3982 u27 27)⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4147,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1235,(R u101 Z2317 101),(R u57 Z3124 57)⟩,⟨Z546,(R u96 (R u92 Z1639 92) 96),Z2435,Z3446⟩,⟨(R u96 Z800 96),(R u37 Z1883 37),(R u60 (R u56 Z2652 56) 60),Z3854⟩,⟨Z1025,Z2135,(R u56 Z2810 56),Z4011⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4039 u27 27),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1089,Z2219,(R (R (R u56 Z2885 56) u64 64) u184 184)⟩,⟨(R u1 Z398 1),(R u96 (R u92 Z1425 92) 96),Z2349,(R (R Z3209 u94 94) u122 122)⟩,⟨Z632,Z1729,(R u57 Z2497 57),Z3601⟩,⟨Z880,(R u101 Z1936 101),(R (R Z2699 u120 120) u124 124),Z3923⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4060,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u7 Z1137 7),Z2236,(R u121 Z2939 121)⟩,⟨Z453,(R Z1496 u94 94),Z2373,Z3293⟩,⟨Z705,Z1761,(R (R Z2563 u58 58) u178 178),Z3647⟩,⟨Z910,(R u56 Z2023 56),(R u56 Z2754 56),Z3951⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4106,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u56 Z1186 56),(R Z2273 u124 124),(R u121 Z3039 121)⟩,⟨Z490,(R u96 Z1582 96),Z2406,Z3382⟩,⟨Z759,(R Z1844 u164 164),(R Z2618 u179 179),Z3753⟩,⟨Z968,(R u57 Z2080 57),Z2784,Z3987⟩⟩,⟨⟨⟨Z334,Z4157,Z334,Z334⟩,(R u121 Z1268 121),Z2329,(R u121 Z3138 121)⟩,⟨(R (R Z569 u28 28) u140 140),(R u96 (R Z1656 u94 94) 96),(R (R Z2456 u64 64) u176 176),Z3475⟩,⟨(R u1 Z817 1),(R u101 Z1892 101),(R u60 Z2656 60),Z3898⟩,⟨Z1041,(R (R Z2143 u58 58) u170 170),Z2832,(R Z4020 u26 26)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4025 u26 26),(R u1 Z6 1),(R u1 Z6 1)⟩,Z1051,(R Z2166 u122 122),(R Z2853 u120 120)⟩,⟨(R u7 Z343 7),(R u121 Z1277 121),Z2336,(R u121 Z3150 121)⟩,⟨(R u92 Z586 92),(R u37 (R u1 Z1678 1) 37),Z2462,Z3501⟩,⟨(R Z833 u145 145),Z1905,(R u60 Z2661 60),(R Z3904 u26 26)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4044 u27 27),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1108,Z2224,(R u57 Z2923 57)⟩,⟨(R u65 Z421 65),Z1447,Z2359,(R (R Z3233 u64 64) u191 191)⟩,⟨Z653,Z1749,(R u121 Z2516 121),Z3608⟩,⟨Z895,(R u101 Z1941 101),(R u37 Z2712 37),Z3936⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4086,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1148 7),Z2241,(R u121 Z2944 121)⟩,⟨Z472,Z1510,Z2382,Z3317⟩,⟨(R u7 Z716 7),Z1788,(R Z2588 u122 122),Z3666⟩,⟨Z924,(R u56 Z2031 56),(R u56 Z2764 56),(R Z3963 u27 27)⟩⟩,⟨⟨⟨Z290,Z4120,Z290,Z290⟩,(R u56 Z1201 56),(R u37 Z2281 37),(R u57 Z3110 57)⟩,⟨(R Z519 u27 27),(R u96 Z1588 96),Z2415,Z3390⟩,⟨Z773,Z1865,Z2642,Z3769⟩,⟨(R (R Z992 u28 28) u148 148),(R u121 Z2102 121),Z2798,Z3997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4029 u26 26),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1058,Z2170,(R u56 Z2862 56)⟩,⟨(R u71 Z365 71),(R u92 Z1328 92),Z2342,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z609,(R u101 (R u65 Z1704 65) 101),Z2484,Z3521⟩,⟨Z859,(R u37 Z1910 37),(R u56 Z2666 56),Z3912⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4052,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1123 u94 94),(R u60 Z2229 60),(R u57 Z2927 57)⟩,⟨(R u65 Z430 65),(R Z1469 u157 157),Z2366,Z3245⟩,⟨Z679,Z1753,(R u121 Z2529 121),Z3632⟩,⟨Z903,(R u37 (R u7 Z1973 7) 37),(R u101 Z2729 101),(R Z3942 u26 26)⟩⟩,⟨⟨⟨Z158,Z4091,Z158,Z158⟩,(R u71 Z1165 71),Z2251,(R u60 (R u57 Z3002 57) 60)⟩,⟨Z482,Z1553,Z2388,Z3322⟩,⟨(R Z728 u143 143),Z1814,(R Z2593 u122 122),Z3690⟩,⟨Z952,Z2055,(R u56 Z2768 56),Z3979⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4131,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u96 Z1219 96),(R u101 Z2307 101),(R u57 Z3117 57)⟩,⟨Z540,Z1594,Z2430,Z3427⟩,⟨(R u96 Z787 96),Z1869,(R u56 Z2648 56),Z3823⟩,⟨(R (R Z996 u28 28) u148 148),Z2117,Z2806,Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4036 u27 27),(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1075 u69 69),(R Z2195 u171 171),(R (R (R u56 Z2880 56) u64 64) u184 184)⟩,⟨(R u1 Z389 1),(R u96 (R u92 Z1421 92) 96),Z2346,(R Z3205 u122 122)⟩,⟨Z628,Z1726,Z2488,Z3546⟩,⟨Z871,(R u101 Z1933 101),Z2689,Z3919⟩⟩,⟨⟨⟨Z88,Z4057,Z88,Z88⟩,(R Z1128 u94 94),(R u60 Z2233 60),(R u121 Z2936 121)⟩,⟨Z444,(R Z1473 u157 157),Z2370,Z3261⟩,⟨(R Z701 u94 94),Z1757,Z2551,Z3642⟩,⟨Z907,(R u101 (R u71 Z1999 71) 101),(R u101 Z2742 101),Z3947⟩⟩,⟨⟨⟨Z188,Z4102,Z188,Z188⟩,(R u71 Z1175 71),Z2260,(R u121 Z3036 121)⟩,⟨Z486,(R (R Z1578 u27 27) u32 32),Z2398,Z3328⟩,⟨(R u71 Z746 71),(R Z1839 u164 164),(R Z2615 u179 179),Z3742⟩,⟨Z964,(R u57 Z2070 57),Z2772,Z3983⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4151,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u57 Z1253 57),(R u101 Z2320 101),(R u121 Z3132 121)⟩,⟨Z547,(R u96 (R u92 Z1649 92) 96),Z2437,Z3449⟩,⟨(R u96 Z804 96),(R u37 (R Z1888 u5 5) 37),(R u56 Z2653 56),Z3866⟩,⟨Z1028,(R (R Z2138 u58 58) u170 170),(R u56 Z2811 56),Z4016⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4040 u27 27),(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1098 u150 150),Z2220,(R u57 Z2919 57)⟩,⟨(R u1 Z402 1),(R u96 (R u92 Z1426 92) 96),Z2351,(R (R Z3210 u94 94) u122 122)⟩,⟨Z635,Z1732,(R u57 Z2499 57),Z3602⟩,⟨(R Z889 u26 26),(R u101 Z1937 101),Z2700,Z3924⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4064,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u7 Z1139 7),(R u60 Z2237 60),(R u121 Z2940 121)⟩,⟨Z455,(R Z1497 u94 94),Z2374,(R u96 Z3294 96)⟩,⟨(R u7 Z707 7),Z1763,(R (R Z2565 u58 58) u178 178),Z3651⟩,⟨Z911,(R u56 Z2025 56),(R u56 Z2755 56),Z3952⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4112,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u56 Z1189 56),(R Z2274 u124 124),(R u121 Z3040 121)⟩,⟨Z493,(R u96 Z1583 96),Z2408,Z3384⟩,⟨Z762,Z1852,(R Z2619 u179 179),Z3754⟩,⟨Z970,Z2086,Z2786,Z3989⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4161,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u121 Z1270 121),Z2330,(R u121 Z3142 121)⟩,⟨(R (R Z570 u28 28) u140 140),Z1659,(R (R Z2458 u64 64) u176 176),Z3488⟩,⟨(R u1 Z819 1),(R u101 Z1898 101),Z2657,Z3899⟩,⟨(R Z1044 u5 5),Z2152,Z2843,(R Z4021 u26 26)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4026 u26 26),(R u1 Z15 1),(R u1 Z15 1)⟩,Z1053,(R Z2167 u122 122),(R Z2855 u120 120)⟩,⟨(R u7 Z344 7),(R u121 Z1279 121),Z2339,Z3158⟩,⟨(R u92 Z588 92),(R u101 (R u65 Z1692 65) 101),Z2463,Z3505⟩,⟨(R u65 Z840 65),(R u37 Z1906 37),(R u60 Z2662 60),(R Z3905 u27 27)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4045 u27 27),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1112,(R u60 Z2226 60),(R u57 Z2924 57)⟩,⟨(R u65 Z422 65),Z1448,Z2361,(R (R Z3234 u64 64) u191 191)⟩,⟨Z665,Z1750,(R u121 Z2519 121),Z3610⟩,⟨Z897,Z1957,(R u37 Z2716 37),Z3937⟩⟩,⟨⟨⟨Z141,Z4087,Z141,Z141⟩,(R u7 Z1149 7),(R u60 Z2242 60),(R (R u121 Z2945 121) u122 122)⟩,⟨Z473,Z1520,Z2383,Z3318⟩,⟨(R u7 Z722 7),Z1791,(R Z2589 u122 122),Z3668⟩,⟨Z930,Z2033,(R u56 Z2765 56),Z3967⟩⟩,⟨⟨⟨Z293,Z4122,Z293,Z293⟩,(R Z1203 u32 32),(R u37 Z2285 37),(R u57 Z3111 57)⟩,⟨Z529,(R u96 Z1589 96),Z2418,Z3420⟩,⟨Z776,Z1866,Z2644,Z3810⟩,⟨(R Z993 u148 148),(R u121 Z2106 121),Z2799,(R Z3999 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4032 u26 26),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1064,(R Z2191 u171 171),(R u56 Z2863 56)⟩,⟨(R u71 Z367 71),(R (R Z1339 u94 94) u122 122),Z2343,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R Z620 u5 5),Z1712,Z2485,Z3522⟩,⟨Z864,(R u37 Z1911 37),(R u60 Z2667 60),Z3913⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4053,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1124 u94 94),Z2230,(R u57 Z2928 57)⟩,⟨(R u65 Z431 65),(R Z1470 u157 157),Z2367,Z3258⟩,⟨Z680,Z1754,(R u121 Z2532 121),Z3633⟩,⟨Z904,(R u37 (R u7 Z1974 7) 37),(R u101 Z2732 101),(R Z3943 u27 27)⟩⟩,⟨⟨⟨Z160,Z4099,Z160,Z160⟩,(R u71 Z1167 71),Z2253,(R u57 Z3010 57)⟩,⟨Z483,Z1568,Z2389,Z3324⟩,⟨(R u71 Z736 71),Z1817,Z2594,Z3691⟩,⟨Z954,(R Z2060 u120 120),(R u56 Z2769 56),Z3980⟩⟩,⟨⟨⟨(R u7 Z311 7),Z4132,(R u7 Z311 7),(R u7 Z311 7)⟩,Z1220,(R u101 Z2311 101),(R u57 Z3118 57)⟩,⟨Z541,Z1595,Z2432,Z3430⟩,⟨(R u96 Z794 96),Z1870,(R u60 Z2649 60),Z3824⟩,⟨(R u92 Z1011 92),Z2124,(R u56 Z2807 56),Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4037 u27 27),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1076,Z2217,(R (R (R u56 Z2881 56) u64 64) u184 184)⟩,⟨(R u1 Z392 1),(R u92 Z1422 92),Z2347,(R (R Z3206 u94 94) u122 122)⟩,⟨Z629,Z1727,(R u57 Z2490 57),Z3598⟩,⟨Z876,(R u101 Z1934 101),(R (R Z2695 u120 120) u124 124),Z3920⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4058,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1129,Z2234,(R u121 Z2937 121)⟩,⟨Z447,(R Z1494 u94 94),Z2371,Z3262⟩,⟨(R Z702 u94 94),Z1758,Z2560,Z3644⟩,⟨Z908,(R u101 (R u71 Z2000 71) 101),Z2748,Z3948⟩⟩,⟨⟨⟨Z247,Z4103,Z247,Z247⟩,Z1177,Z2262,(R u121 Z3037 121)⟩,⟨Z487,(R u96 Z1580 96),Z2401,Z3372⟩,⟨(R u71 Z749 71),(R Z1842 u164 164),(R Z2616 u179 179),Z3746⟩,⟨Z966,(R u57 Z2074 57),Z2773,Z3985⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4152,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u57 Z1254 57),(R u101 Z2322 101),(R u121 Z3136 121)⟩,⟨Z548,(R u96 (R u92 Z1650 92) 96),Z2439,Z3469⟩,⟨Z811,(R u101 Z1890 101),(R u56 Z2654 56),Z3868⟩,⟨Z1032,(R (R Z2140 u58 58) u170 170),(R u56 Z2813 56),(R (R Z4017 u26 26) u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z4041 u27 27),(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1099 u150 150),Z2221,(R u57 Z2920 57)⟩,⟨(R Z410 u137 137),(R u96 (R u92 Z1431 92) 96),Z2354,Z3211⟩,⟨(R Z647 u69 69),Z1734,(R u57 Z2503 57),Z3603⟩,⟨Z891,(R u101 Z1938 101),(R u37 Z2703 37),Z3926⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4079,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u7 Z1141 7),Z2238,(R u121 Z2941 121)⟩,⟨Z458,(R Z1498 u94 94),Z2375,(R u96 Z3300 96)⟩,⟨(R u7 Z710 7),Z1765,(R (R Z2566 u58 58) u178 178),Z3661⟩,⟨Z917,(R u56 Z2028 56),(R u56 Z2757 56),Z3953⟩⟩,⟨⟨⟨Z284,Z4113,Z284,Z284⟩,Z1194,(R Z2275 u124 124),(R u121 Z3041 121)⟩,⟨Z494,(R u96 Z1584 96),Z2409,Z3385⟩,⟨Z765,Z1855,Z2627,Z3756⟩,⟨Z971,(R u121 Z2093 121),Z2788,Z3991⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4167,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u121 Z1271 121),Z2332,(R u121 Z3143 121)⟩,⟨(R (R Z571 u28 28) u140 140),(R u37 (R u1 Z1666 1) 37),(R (R Z2459 u64 64) u176 176),Z3495⟩,⟨(R u1 Z821 1),(R u101 Z1899 101),(R u60 (R u56 Z2658 56) 60),Z3900⟩,⟨(R Z1046 u5 5),Z2158,Z2845,(R Z4022 u26 26)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4027 u26 26),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1054,(R Z2168 u122 122),(R Z2856 u120 120)⟩,⟨(R Z360 u136 136),(R u121 Z1280 121),Z2340,Z3178⟩,⟨Z594,(R u101 (R u65 Z1698 65) 101),Z2465,Z3506⟩,⟨(R u65 Z843 65),(R u37 Z1907 37),(R u60 (R u56 Z2664 56) 60),(R Z3906 u27 27)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4048 u27 27),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1114,Z2227,(R u57 Z2925 57)⟩,⟨(R u65 Z424 65),Z1449,Z2362,(R (R Z3235 u64 64) u191 191)⟩,⟨Z668,Z1751,(R u121 Z2523 121),Z3611⟩,⟨Z899,(R u37 (R u7 Z1962 7) 37),(R u37 Z2719 37),Z3938⟩⟩,⟨⟨⟨Z155,Z4088,Z155,Z155⟩,(R Z1151 u151 151),(R u60 Z2243 60),(R u60 (R u57 Z3000 57) 60)⟩,⟨Z476,(R (R Z1521 u26 26) u32 32),Z2385,Z3319⟩,⟨(R u7 Z723 7),Z1799,(R Z2591 u122 122),Z3670⟩,⟨(R Z943 u27 27),Z2048,(R u56 Z2766 56),Z3970⟩⟩,⟨⟨⟨(R u7 Z303 7),Z4129,(R u7 Z303 7),(R u7 Z303 7)⟩,Z1209,(R Z2299 u173 173),(R u57 Z3112 57)⟩,⟨Z535,Z1590,Z2424,Z3424⟩,⟨(R Z779 u32 32),Z1867,Z2646,Z3811⟩,⟨(R (R Z994 u28 28) u148 148),(R u121 Z2109 121),(R Z2802 u120 120),(R Z4000 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4033 u26 26),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1067,(R Z2193 u171 171),(R u56 Z2869 56)⟩,⟨Z386,(R u92 Z1373 92),Z2344,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R Z621 u5 5),Z1723,Z2486,Z3524⟩,⟨Z865,(R u37 Z1913 37),Z2676,Z3914⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4055,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1126 u94 94),(R u60 Z2231 60),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨Z440,(R Z1471 u157 157),Z2368,Z3259⟩,⟨Z685,Z1755,Z2541,Z3635⟩,⟨Z905,(R u101 (R u71 Z1988 71) 101),(R u101 Z2734 101),Z3944⟩⟩,⟨⟨⟨Z161,Z4100,Z161,Z161⟩,(R u71 Z1171 71),Z2254,(R u57 Z3011 57)⟩,⟨Z484,Z1569,Z2392,Z3325⟩,⟨(R u71 Z742 71),Z1818,Z2606,Z3696⟩,⟨Z958,Z2064,Z2770,(R Z3981 u26 26)⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4145,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u96 Z1222 96),(R u101 Z2316 101),(R u57 Z3123 57)⟩,⟨Z545,(R u96 (R u92 Z1637 92) 96),Z2434,Z3443⟩,⟨(R u96 Z798 96),(R u37 Z1875 37),Z2651,Z3825⟩,⟨Z1023,Z2126,(R u56 Z2808 56),Z4007⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4038 u27 27),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1087,Z2218,(R (R (R u56 Z2884 56) u64 64) u184 184)⟩,⟨(R u1 Z396 1),(R u92 Z1423 92),Z2348,(R (R Z3207 u94 94) u122 122)⟩,⟨Z631,Z1728,(R u57 Z2493 57),Z3599⟩,⟨Z877,(R u101 Z1935 101),(R (R Z2698 u120 120) u124 124),Z3922⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4059,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u7 Z1135 7),(R u60 Z2235 60),(R u121 Z2938 121)⟩,⟨Z451,(R Z1495 u94 94),Z2372,Z3263⟩,⟨(R Z704 u94 94),Z1760,(R (R Z2562 u58 58) u178 178),Z3645⟩,⟨Z909,Z2011,Z2753,Z3950⟩⟩,⟨⟨⟨Z267,Z4105,Z267,Z267⟩,Z1182,(R Z2272 u124 124),(R u121 Z3038 121)⟩,⟨Z488,(R u96 Z1581 96),Z2404,Z3380⟩,⟨Z758,(R Z1843 u164 164),(R Z2617 u179 179),Z3752⟩,⟨Z967,(R u57 Z2076 57),Z2778,Z3986⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4153,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u121 Z1265 121),Z2325,(R u121 Z3137 121)⟩,⟨Z557,(R u96 (R u92 Z1651 92) 96),Z2450,Z3470⟩,⟨(R u1 Z814 1),(R u101 Z1891 101),(R u60 Z2655 60),Z3896⟩,⟨Z1034,(R (R Z2141 u58 58) u170 170),(R u56 Z2815 56),(R Z4018 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R Z4042 u27 27),(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1102 u150 150),Z2222,(R u57 Z2921 57)⟩,⟨(R u65 Z415 65),(R u96 (R u92 Z1432 92) 96),Z2356,Z3226⟩,⟨(R Z651 u69 69),Z1735,(R u57 Z2506 57),Z3604⟩,⟨Z892,(R u101 Z1939 101),(R u37 Z2706 37),Z3927⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4080,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u7 Z1145 7),(R u60 Z2239 60),(R u121 Z2942 121)⟩,⟨(R Z465 u26 26),Z1508,Z2376,(R u96 Z3306 96)⟩,⟨(R u7 Z713 7),Z1773,(R (R Z2567 u58 58) u178 178),Z3663⟩,⟨Z918,Z2029,Z2758,Z3960⟩⟩,⟨⟨⟨Z285,Z4115,Z285,Z285⟩,(R u56 Z1195 56),Z2276,Z3105⟩,⟨Z497,(R u96 Z1585 96),Z2411,Z3386⟩,⟨Z769,Z1857,Z2630,Z3757⟩,⟨Z976,(R u121 Z2096 121),Z2796,Z3993⟩⟩,⟨⟨(R u7 Z341 7),(R u121 Z1274 121),Z2333,(R u121 Z3144 121)⟩,⟨(R (R Z572 u28 28) u140 140),(R u37 (R u1 Z1672 1) 37),(R (R Z2460 u64 64) u176 176),Z3496⟩,⟨(R u1 Z823 1),(R u101 Z1901 101),(R u56 Z2659 56),Z3902⟩,⟨(R Z1049 u5 5),Z2161,Z2847,(R Z4023 u26 26)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2446918 ok2446918)
