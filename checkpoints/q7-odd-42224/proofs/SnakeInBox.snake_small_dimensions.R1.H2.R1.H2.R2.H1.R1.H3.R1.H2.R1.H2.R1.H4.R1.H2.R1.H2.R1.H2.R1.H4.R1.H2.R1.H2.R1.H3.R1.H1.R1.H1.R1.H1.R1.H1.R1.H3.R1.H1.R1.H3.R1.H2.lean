import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s2461467 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 13087637548) (lf 286725) (lf 286725)) (lf 26941055082509) (lf 647239) (lf 1711436586065690716)) (node (node (lf 647215) (lf 17047347326) (lf 647215) (lf 647215)) (lf 3959840787) (lf 14967070931) (lf 3326221)) (node (lf 85837127537679366701088780) (lf 139100906021021) (lf 127558517031076) (lf 3375433)) (node (lf 29139809902597) (lf 13758963909) (lf 69826438324327) (lf 3408255))) (node (node (node (lf 4630618117) (lf 126455917625396) (lf 4630618117) (lf 4630618117)) (lf 8707655931444491223180) (lf 6107603027) (lf 1153060609606779068)) (node (lf 14026940553) (lf 103916265447589) (lf 68725718556749) (lf 3195163)) (node (lf 8117414157133615890572) (lf 35738356244511) (lf 1071984270166999238) (lf 3473749)) (node (lf 99517413499013) (lf 44535120437257) (lf 974899) (lf 16912449543))) (node (node (node (lf 319495) (lf 12885549120) (lf 319495) (lf 319495)) (lf 12819226795) (lf 121510330785989) (lf 1153061709118554334)) (node (lf 29139004497941) (lf 1515701) (lf 8523604059) (lf 3522857)) (node (lf 2214830097) (lf 17114325179) (lf 7315742763) (lf 3424615)) (node (lf 26940786663433) (lf 12175328519692063703106) (lf 205617131085926) (lf 17046683672))) (node (node (node (lf 1155085) (lf 16913031292) (lf 1155085) (lf 1155085)) (lf 4362477585) (lf 1777863) (lf 3285391)) (node (lf 116560313360516) (lf 138001260044443) (lf 1892579) (lf 3309887)) (node (lf 11208532131) (lf 9445602264933595545760) (lf 7315497005) (lf 3473779)) (node (lf 58827831877675) (lf 7315497029) (lf 8523833435) (lf 98967321215016)))) (node (node (node (node (lf 9518817198302440767492) (lf 116559775957036) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11068532857727317475340) (lf 1695943) (lf 1711436586065690716)) (node (node (lf 1695919) (lf 138553901154406) (lf 1695919) (lf 1695919)) (lf 1532083) (lf 1810525) (lf 3260687)) (node (lf 88521223397525) (lf 106115557073053) (lf 61029808365639) (lf 3490121)) (node (lf 95119098552483) (lf 14295867589) (lf 1144045712696787118) (lf 196615))) (node (node (node (lf 78582687194285503361908741) (lf 12482797626) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 1433647) (lf 14698586323) (lf 69826975227967)) (node (lf 1812111379) (lf 846777897163571348) (lf 121510733455517) (lf 3440925)) (node (lf 4228112411) (lf 69823216705583) (lf 1071983720075411622) (lf 3277151)) (node (lf 6641602578041397330052) (lf 1477224663142137864) (lf 811091) (lf 11543085080))) (node (node (node (lf 40134925950981) (lf 138551351017536) (lf 40134925950981) (lf 40134925950981)) (lf 1450033) (lf 121510599237781) (lf 1148555359906676926)) (node (lf 46732801155093) (lf 106115288703145) (lf 139652943790286) (lf 3457325)) (node (lf 4362346521) (lf 1581121) (lf 15906726115) (lf 3178861)) (node (lf 1333088032240467976) (lf 1925325) (lf 15638143161) (lf 102265050841116))) (node (node (node (lf 9887797112474236461060) (lf 13893173320) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 106114751783081) (lf 1777877) (lf 3449251)) (node (lf 153933775577096) (lf 9224227824150619963546) (lf 15504007331) (lf 3440961)) (node (lf 11476983971) (lf 581699) (lf 15906726061) (lf 3449251)) (node (lf 102816082665643) (lf 7315496973) (lf 17114833147) (lf 13087604776)))) (node (node (node (node (lf 13020446852) (lf 102266661453876) (lf 13020446852) (lf 13020446852)) (lf 103915460059301) (lf 5436448841) (lf 141304224768189)) (node (lf 3288473613) (lf 29140480991253) (lf 68725718605909) (lf 3227925)) (node (lf 121506572230805) (lf 139100905971885) (lf 61029808136231) (lf 3244363)) (node (lf 11611185315) (lf 7822338331541218279556) (lf 202317522370640) (lf 12080021511))) (node (node (node (lf 13221568645) (lf 13893058618) (lf 13221568645) (lf 13221568645)) (lf 4228243499) (lf 46734814781461) (lf 14093884496544902529086)) (node (lf 10109185075051814354963) (lf 12416606375) (lf 139103053717661) (lf 3178789)) (node (lf 2214846493) (lf 11732696719070832476190) (lf 15638257865) (lf 3408225)) (node (lf 10846892702916925472774) (lf 8560262138234951729288) (lf 2056419) (lf 548888))) (node (node (node (lf 40134926082057) (lf 1695811) (lf 40134926082057) (lf 40134926082057)) (lf 4362477615) (lf 990910679573217428) (lf 17249050817)) (node (lf 83418980732527781374738436) (lf 1531963) (lf 6241787937) (lf 3391797)) (node (lf 10805805200) (lf 175926223028256) (lf 15772442795) (lf 3441009)) (node (lf 8560118009301034123428) (lf 1925315) (lf 15571026104) (lf 109961632350236))) (node (node (node (lf 95118293082253) (lf 139651399532616) (lf 95118293082253) (lf 95118293082253)) (lf 106114751733905) (lf 6376104027) (lf 3547567)) (node (lf 32437539397651) (lf 106115557187757) (lf 15906660549) (lf 3547567)) (node (lf 15235113123) (lf 1630403) (lf 15906480301) (lf 3391869)) (node (lf 129205167055019) (lf 14832738501) (lf 17114816747) (lf 116559507521576)))) (node (node (node (node (lf 2483101701) (lf 109963242962996) (lf 2483101701) (lf 2483101701)) (lf 130304007577765) (lf 5436416017) (lf 141304224522429)) (node (lf 9731940489) (lf 1387137825643986964) (lf 6241820701) (lf 3473689)) (node (lf 6936696433977169445004) (lf 9298023808194401697964) (lf 13208364209366475784230) (lf 3227987)) (node (lf 11611218085) (lf 15503794375) (lf 202317387923504) (lf 13422362631))) (node (node (node (lf 13221666949) (lf 139650460008506) (lf 13221666949) (lf 13221666949)) (lf 11879702699) (lf 1531270608053633044) (lf 141304358985919)) (node (lf 46730922074131) (lf 1564851) (lf 1135028616763703452) (lf 3408169)) (node (lf 18143888220177) (lf 12953575599) (lf 1908905) (lf 3514795)) (node (lf 15503515811) (lf 630851) (lf 1859763) (lf 1695768))) (node (node (node (lf 110512261111941) (lf 14228676692) (lf 110512261111941) (lf 110512261111941)) (lf 3288702993) (lf 14967054547) (lf 3195139)) (node (lf 117110136283269) (lf 11585104749883086422042) (lf 193520355377184) (lf 3522869)) (node (lf 2885984291) (lf 141300197744817) (lf 7315742765) (lf 3539313)) (node (lf 1400875) (lf 5436448837) (lf 8389615723) (lf 126454307012636))) (node (node (node (lf 112711552966797) (lf 15436734566) (lf 112711552966797) (lf 112711552966797)) (lf 3959857203) (lf 14967087323) (lf 3227913)) (node (lf 120409073885339) (lf 103916399665309) (lf 15637979301) (lf 3342661)) (node (lf 29139809902627) (lf 46734412161093) (lf 8523735147) (lf 3506557)) (node (lf 1053944579064430763) (lf 14832738445) (lf 16846119099) (lf 98967589650476))))) (node (node (node (node (node (lf 548869) (lf 109962706092076) (lf 548869) (lf 548869)) (lf 11068262641749675245580) (lf 778319) (lf 208915598884972)) (node (node (lf 9961593105864873607174) (lf 126458065109076) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1482931) (lf 16846151899) (lf 3162383)) (node (lf 10478164982626875818004) (lf 106115557138605) (lf 129757540286628) (lf 3408201)) (node (lf 29140078338053) (lf 14295834821) (lf 69826438291503) (lf 3473791))) (node (node (node (lf 2483200005) (lf 138550545711156) (lf 2483200005) (lf 2483200005)) (lf 8707709976289488486540) (lf 5704933395) (lf 1139548160517701820)) (node (lf 11879587985) (lf 101716973625493) (lf 68725718556701) (lf 3244315)) (node (lf 2214846491) (lf 69823350956091) (lf 1071984270166999206) (lf 3490133)) (node (lf 12148121765) (lf 1477224663142154308) (lf 1007715) (lf 17046683655))) (node (node (node (lf 581639) (lf 13893107776) (lf 581639) (lf 581639)) (lf 16040452267) (lf 121510330785941) (lf 1153061709118554302)) (node (lf 46731190542357) (lf 12953526441) (lf 8523603999) (lf 3195179)) (node (lf 4362346525) (lf 140200551866543) (lf 7181459499) (lf 3457383)) (node (lf 26940786647049) (lf 1695949) (lf 17248887001) (lf 92369446043676))) (node (node (node (lf 24740957921293) (lf 17046683715) (lf 24740957921293) (lf 24740957921293)) (lf 91880723694654925561987088) (lf 14967005383) (lf 3326211)) (node (lf 18143619751945) (lf 7010609527555859234970) (lf 1925347) (lf 3350935)) (node (lf 11476967587) (lf 9445602264933327044768) (lf 68726792233005) (lf 3539315)) (node (lf 58827831861283) (lf 5167947789) (lf 8523833403) (lf 102265856147496)))) (node (node (node (node (lf 1335429) (lf 126455380754476) (lf 1335429) (lf 1335429)) (lf 11068532859376786243596) (lf 1827023) (lf 208915598770268)) (node (node (lf 13825851536) (lf 139653412798566) (lf 13825851536) (lf 13825851536)) (lf 1466531) (lf 6241869909) (lf 3293455)) (node (lf 88521223397517) (lf 139101174472877) (lf 61029808365607) (lf 3539273)) (node (lf 99517145063587) (lf 117111747289221) (lf 7449976913) (lf 10469212167))) (node (node (node (lf 9463472261) (lf 13087752250) (lf 9463472261) (lf 9463472261)) (lf 3288719403) (lf 1794259) (lf 69826975096895)) (node (lf 3422724115) (lf 828761849185206420) (lf 139103053766813) (lf 3490077)) (node (lf 6375858207) (lf 69823216705567) (lf 1908967) (lf 3318163)) (node (lf 1368103) (lf 128106595147973) (lf 811059) (lf 12080021528))) (node (node (node (lf 22541666230281) (lf 139650862661696) (lf 22541666230281) (lf 22541666230281)) (lf 3288719405) (lf 119311307415701) (lf 17249067261)) (node (lf 29139004465157) (lf 12953526453) (lf 6376104017) (lf 3522861)) (node (lf 4362346513) (lf 35738356162593) (lf 16846266603) (lf 3285391)) (node (lf 1333091880732508168) (lf 1794255) (lf 17181769944) (lf 105563585773596))) (node (node (node (lf 9887797121270329483268) (lf 116561655005256) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 106114751766697) (lf 1777865) (lf 3482023)) (node (lf 1261025489527668744) (lf 9224218816401005428890) (lf 15906709731) (lf 3473729)) (node (lf 12013854883) (lf 680003) (lf 139104127639725) (lf 3187075)) (node (lf 102815948431523) (lf 100344827939109294114897932) (lf 16980599019) (lf 109962437656616)))) (node (node (node (node (lf 1089541) (lf 105565196386356) (lf 1089541) (lf 1089541)) (lf 95119232770189) (lf 5436448841) (lf 139105067180221)) (node (lf 2214731785) (lf 1387137825643986964) (lf 68725718605853) (lf 3375385)) (node (lf 103914654638229) (lf 139100905971869) (lf 65427854647335) (lf 3260747)) (node (lf 12148056227) (lf 1630279) (lf 202317522370608) (lf 12482723847))) (node (node (node (lf 10000375941) (lf 116560715481146) (lf 10000375941) (lf 10000375941)) (lf 7449468971) (lf 51132995510293) (lf 14093884496544902398014)) (node (lf 1220629) (lf 1515699) (lf 139103053652125) (lf 3227941)) (node (lf 35736342749209) (lf 12953575611) (lf 15638257833) (lf 3440993)) (node (lf 11342766243) (lf 8560262142083443769480) (lf 2056403) (lf 1597464))) (node (node (node (lf 79791760533807327459983364) (lf 1597519) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 35737416605737) (lf 972894631594852500) (lf 141304291885248)) (node (lf 99516339626117) (lf 11585104751532957909034) (lf 193520355475536) (lf 3424565)) (node (lf 12886220956) (lf 1441187619047604256) (lf 9224444023324234498218) (lf 3457393)) (node (lf 8560118005452542083208) (lf 1925339) (lf 140753059381432) (lf 10469629980))) (node (node (node (lf 112710479126669) (lf 14227767375) (lf 112710479126669) (lf 112710479126669)) (lf 864788446912544912) (lf 6241869851) (lf 3383707)) (node (lf 50031738724379) (lf 106115557187741) (lf 15235326117) (lf 3178821)) (node (lf 8338730055520019054755) (lf 1728707) (lf 139104127393965) (lf 3416479)) (node (lf 129205167022243) (lf 15906480325) (lf 17114816731) (lf 126455112319016)))) (node (node (node (node (lf 4630585349) (lf 12080242740) (lf 4630585349) (lf 4630585349)) (lf 130304812884133) (lf 663569) (lf 139104127525053)) (node (lf 10805715085) (lf 1387137825643986964) (lf 8389369933) (lf 3490073)) (node (lf 8117414157133615939732) (lf 9298023808194401632412) (lf 13208400242012120989734) (lf 3277139)) (node (lf 99517145063557) (lf 1035941177416278210) (lf 1007735) (lf 1695751))) (node (node (node (lf 13221798021) (lf 12885450816) (lf 13221798021) (lf 13221798021)) (lf 11879702695) (lf 12544200348022960848916) (lf 141304358887615)) (node (lf 29139004465171) (lf 104465954128038) (lf 1135028616763637916) (lf 3424553)) (node (lf 35736342732825) (lf 17114341567) (lf 15638012073) (lf 3539297)) (node (lf 15503581351) (lf 745549) (lf 1728691) (lf 14227767320))) (node (node (node (lf 110512261177481) (lf 15435874371) (lf 110512261177481) (lf 110512261177481)) (lf 35737416572945) (lf 14564352199) (lf 3227907)) (node (lf 98966516703364) (lf 105016045559979) (lf 193520221159456) (lf 3359035)) (node (lf 6644080675) (lf 141300197728433) (lf 68726792478765) (lf 3359091)) (node (lf 32438747504683) (lf 6241787981) (lf 8389615707) (lf 138548935098396))) (node (node (node (lf 918828891648401540) (lf 16912449615) (lf 918828891648401540) (lf 918828891648401540)) (lf 3557187619) (lf 14832853203) (lf 3178765)) (node (lf 14631010459) (lf 139100906021045) (lf 15906414757) (lf 3211591)) (node (lf 29140078338083) (lf 46734143692805) (lf 8523735143) (lf 3539325)) (node (lf 1053944579064422562) (lf 8707854109071898083468) (lf 9372081034554964132026) (lf 102266124582956))))) (node (node (node (node (node (lf 286739) (lf 11543371820) (lf 286739) (lf 286739)) (lf 11068532859376786292772) (lf 909391) (lf 208915598884956)) (node (node (lf 1433745) (lf 138552693194836) (lf 1433745) (lf 1433745)) (lf 12550840499) (lf 14967070875) (lf 3211535)) (node (lf 10478164980977407000588) (lf 106115557138589) (lf 129757942939812) (lf 3424585)) (node (lf 10773096719422698307588) (lf 117111478853765) (lf 140203773485287) (lf 3506559))) (node (node (node (lf 4630683653) (lf 139650057355316) (lf 4630683653) (lf 4630683653)) (lf 8707709974640019669132) (lf 12470404363979179180050) (lf 1153060608667254972)) (node (lf 14027071633) (lf 103915996881045) (lf 68725718491165) (lf 3277083)) (node (lf 4228128799) (lf 69823350956079) (lf 1044962122311188646) (lf 3539285)) (node (lf 11611185285) (lf 12101424440460528091144) (lf 1007699) (lf 10469212184))) (node (node (node (lf 1122313) (lf 116561118134336) (lf 1122313) (lf 1122313)) (lf 16040452263) (lf 117112149942421) (lf 1153061709118423230)) (node (lf 29138736029701) (lf 1581241) (lf 12913288357382577569822) (lf 3244331)) (node (lf 35736342700049) (lf 17114325167) (lf 109412288176133265261609002) (lf 3506535)) (node (lf 10920688686960707141640) (lf 1679555) (lf 17248886969) (lf 94568469331996))) (node (node (node (lf 24740957888517) (lf 17047249022) (lf 24740957888517) (lf 24740957888517)) (lf 97318524526761) (lf 122060287918278) (lf 3350935)) (node (lf 153933775577108) (lf 9224227824150620029098) (lf 1859747) (lf 3375425)) (node (lf 12013838499) (lf 9445602263833815416992) (lf 13429788191944845393964) (lf 3211639)) (node (lf 10994736874783114616866) (lf 7315628109) (lf 8255266875) (lf 105564391079976)))) (node (node (node (node (lf 1597573) (lf 138550008840236) (lf 1597573) (lf 1597573)) (lf 97318390292645) (lf 1958095) (lf 141304224768237)) (node (node (lf 1187857) (lf 139654889193596) (lf 1187857) (lf 1187857)) (lf 12550824099) (lf 8389369947) (lf 3326223)) (node (lf 121506840682651) (lf 139101174472861) (lf 65428391780423) (lf 3162443)) (node (lf 11342749859) (lf 13758931077) (lf 7449747505) (lf 11274616839))) (node (node (node (lf 10000343173) (lf 109963645616186) (lf 10000343173) (lf 10000343173)) (lf 4228259887) (lf 1744981) (lf 69826438225983)) (node (lf 5570207763) (lf 846776247694688404) (lf 139103053717709) (lf 3522845)) (node (lf 1318945) (lf 11732417495893935505438) (lf 15638257865) (lf 3342687)) (node (lf 56627600613411) (lf 8560262142083443769540) (lf 679987) (lf 12482723864))) (node (node (node (lf 40133852274697) (lf 13422362691) (lf 40133852274697) (lf 40133852274697)) (lf 35737416622121) (lf 121510330671253) (lf 141304359002305)) (node (lf 46732801187861) (lf 12416622761) (lf 6376103969) (lf 3178801)) (node (lf 87045020344130017658339344) (lf 1441187619047604256) (lf 15906726059) (lf 3375473)) (node (lf 1333091880732491784) (lf 1925327) (lf 17181769912) (lf 10469531676))) (node (node (node (lf 86321394720901) (lf 126457259802696) (lf 86321394720901) (lf 86321394720901)) (lf 97318390276241) (lf 14564368585) (lf 3490053)) (node (lf 1269787) (lf 9224227823600260169882) (lf 15638225093) (lf 3506497)) (node (lf 15235080355) (lf 811075) (lf 16980484301) (lf 3219847)) (node (lf 129205167038635) (lf 14832771277) (lf 16980599003) (lf 11274936360)))) (node (node (node (node (lf 872488965) (lf 12080144436) (lf 872488965) (lf 872488965)) (lf 130303739125925) (lf 663629) (lf 141304224653533)) (node (lf 5435957257) (lf 169328347856932) (lf 6241820749) (lf 3408153)) (node (lf 121506840682645) (lf 139100905906333) (lf 13208400242012121219142) (lf 3342667)) (node (lf 99517413531813) (lf 12027628456416746422278) (lf 1657385143260282928) (lf 12885426183))) (node (node (node (lf 13221601413) (lf 126456320278586) (lf 13221601413) (lf 13221601413)) (lf 4228243495) (lf 1531274456545771588) (lf 14093884496544365527102)) (node (lf 15944596496403) (lf 1564857) (lf 1135028616763703500) (lf 3227943)) (node (lf 2214846489) (lf 106115691405487) (lf 128108608430249) (lf 3473761)) (node (lf 11745435815) (lf 8560262142083443753096) (lf 2056371) (lf 13422362648))) (node (node (node (lf 79791760605864921497911300) (lf 1695939) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 3288703017) (lf 990909030104334484) (lf 3162371)) (node (lf 117108525670533) (lf 11585104751532957909018) (lf 193520355475488) (lf 3473717)) (node (lf 12886220944) (lf 1441187619047604256) (lf 1941613) (lf 3482023)) (node (lf 8560118009301034123400) (lf 1053962173398220994) (lf 2056315) (lf 13892812828))) (node (node (node (lf 112711552868493) (lf 14228774996) (lf 112711552868493) (lf 112711552868493)) (lf 864788446912512144) (lf 6107586587) (lf 3178761)) (node (lf 10404368998033204142098) (lf 139101174472891) (lf 15906709701) (lf 3195205)) (node (lf 1351717) (lf 1859779) (lf 1957999) (lf 3441021)) (node (lf 837765199746654370) (lf 13758931085) (lf 17114816699) (lf 138549740404776)))) (node (node (node (node (lf 1409392645) (lf 13893009460) (lf 1409392645) (lf 1409392645)) (lf 6936768500368374268044) (lf 114912791199944) (lf 1153060609606910172)) (node (lf 10805715081) (lf 169328347742228) (lf 6241755165) (lf 3522841)) (node (lf 8117414157133615939724) (lf 1564735) (lf 108203214782563297027211302) (lf 3391829)) (node (lf 12148088997) (lf 1646665) (lf 974947) (lf 14227767303))) (node (node (node (lf 7231862348606289805445) (lf 13087801408) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 16040468655) (lf 1531274456545656852) (lf 141304358756543)) (node (lf 46732801122323) (lf 12953526453) (lf 1135028616360984732) (lf 3457321)) (node (lf 2214830105) (lf 140200686117039) (lf 15638012073) (lf 3359079)) (node (lf 1035923583082487970) (lf 745551) (lf 137454121795762) (lf 15435874328))) (node (node (node (lf 92368641532036) (lf 15436636262) (lf 92368641532036) (lf 92368641532036)) (lf 4362477609) (lf 1777875) (lf 3252619)) (node (lf 116558702747780) (lf 105015911211163) (lf 7181492323) (lf 3522875)) (node (lf 2886000675) (lf 7121298999747529801888) (lf 8389501005) (lf 3391859)) (node (lf 32438613270563) (lf 7315529805) (lf 8389615675) (lf 139648446742556))) (node (node (node (lf 647185) (lf 16913129596) (lf 647185) (lf 647185)) (lf 3557187603) (lf 16846135515) (lf 3195149)) (node (lf 14631256219) (lf 103916399599773) (lf 129757943185604) (lf 3227975)) (node (lf 29140078370853) (lf 11953832472922519257092) (lf 7449927727) (lf 3359103)) (node (lf 1417261) (lf 1695823) (lf 2072701) (lf 105564659515436))))) (node (node (node (node (node (lf 548899) (lf 13892943916) (lf 548899) (lf 548899)) (lf 11068532859376786292748) (lf 1712335) (lf 1711436586065690716)) (node (node (lf 1695889) (lf 139652204838996) (lf 1695889) (lf 1695889)) (lf 12148170915) (lf 9224371956933029675162) (lf 3244303)) (node (lf 10478164982626875768844) (lf 139101174472885) (lf 1892455) (lf 3457353)) (node (lf 10773132750418941878276) (lf 13490495621) (lf 1076488969238724782) (lf 3539327))) (node (node (node (lf 4630814725) (lf 105565599039546) (lf 4630814725) (lf 4630814725)) (lf 8707709976289488437388) (lf 1745107) (lf 2089087)) (node (lf 7674638256168252833928) (lf 846777897163571364) (lf 139103053766869) (lf 3391773)) (node (lf 6375612447) (lf 69823350956063) (lf 1071984270166769830) (lf 3359067)) (node (lf 12148056197) (lf 1477224663142154248) (lf 1007667) (lf 11274616856))) (node (node (node (lf 22541666164741) (lf 126456722931776) (lf 22541666164741) (lf 22541666164741)) (lf 16040583343) (lf 121510599237829) (lf 1153061708313116862)) (node (lf 46730922074117) (lf 1515689) (lf 17114587355) (lf 3391789)) (node (lf 2214797329) (lf 1144019871287689390) (lf 16040960235) (lf 3391851)) (node (lf 1333091880732508196) (lf 1794253) (lf 17248755897) (lf 98966515908636))) (node (node (node (lf 42334217805837) (lf 13422420040) (lf 42334217805837) (lf 42334217805837)) (lf 106114751783085) (lf 14564368585) (lf 3416479)) (node (lf 153933305774088) (lf 9224227824150620029082) (lf 15772475619) (lf 3408193)) (node (lf 15235063971) (lf 565315) (lf 16980484331) (lf 3252619)) (node (lf 10994736881380318601250) (lf 6241755149) (lf 8255135803) (lf 11274838056)))) (node (node (node (node (lf 1597603) (lf 139649520484396) (lf 1597603) (lf 1597603)) (lf 103915728511147) (lf 1712209) (lf 141304224768221)) (node (lf 2214731789) (lf 1482805) (lf 6241869853) (lf 3490067)) (node (lf 103914386186389) (lf 103915996946589) (lf 65428391780391) (lf 3195211)) (node (lf 99517413499043) (lf 14295801989) (lf 7315529777) (lf 11543085063))) (node (node (node (lf 11074084997) (lf 12482895930) (lf 11074084997) (lf 11074084997)) (lf 7449485359) (lf 51132995624981) (lf 14093884496544902529118)) (node (lf 5570256915) (lf 846777897163456660) (lf 121510330736797) (lf 3211553)) (node (lf 35736342749213) (lf 11732696719620923834398) (lf 15638257833) (lf 3375457)) (node (lf 56628003282983) (lf 8560226109437932765320) (lf 13651140118577370775602) (lf 12885426200))) (node (node (node (lf 40134926016521) (lf 13423370312) (lf 40134926016521) (lf 40134926016521)) (lf 3288719401) (lf 990910679573217476) (lf 17249067201)) (node (lf 46732801122309) (lf 12953526441) (lf 6376005665) (lf 3375413)) (node (lf 106113677893777) (lf 175926223028272) (lf 16040943787) (lf 3408241)) (node (lf 6789194545579406164104) (lf 1794243) (lf 17181638840) (lf 13087506460))) (node (node (node (lf 95117487743109) (lf 138551887888456) (lf 95117487743109) (lf 95117487743109)) (lf 106114751766673) (lf 1794139) (lf 3514795)) (node (lf 32437673631771) (lf 106115557187765) (lf 15638225061) (lf 3522881)) (node (lf 12013887651) (lf 1614019) (lf 16980484269) (lf 3375485)) (node (lf 102816082649251) (lf 15906513101) (lf 16980598971) (lf 13892911144)))) (node (node (node (node (lf 1409359877) (lf 13087703092) (lf 1409359877) (lf 1409359877)) (lf 130303739125901) (lf 663625) (lf 141304224653501)) (node (lf 5436219409) (lf 169328347856916) (lf 8389369941) (lf 3424537)) (node (lf 121508719730837) (lf 7084401006900703232156) (lf 13208400242012121219110) (lf 3457357)) (node (lf 95119098552453) (lf 12027736546106338197510) (lf 202317522141232) (lf 1597447))) (node (node (node (lf 11074183301) (lf 138550948364346) (lf 11074183301) (lf 11074183301)) (lf 7449600047) (lf 1531274456545771540) (lf 14093884494345342271550)) (node (lf 29138736029715) (lf 1515687) (lf 995415378645057692) (lf 3375401)) (node (lf 4362346527) (lf 140200686117051) (lf 1908937) (lf 3490145)) (node (lf 15503532199) (lf 647245) (lf 1859795) (lf 647192))) (node (node (node (lf 92918464454789) (lf 14227767363) (lf 92918464454789) (lf 92918464454789)) (lf 4362477613) (lf 990910679573102740) (lf 3187075)) (node (lf 117110136348821) (lf 11585104751532957843482) (lf 1585318752055590944) (lf 3506485)) (node (lf 1335331) (lf 175926222913568) (lf 8389501035) (lf 3506545)) (node (lf 8560118009301034107016) (lf 1679437) (lf 8523849851) (lf 116558702215196))) (node (node (node (lf 95118293049477) (lf 15435874383) (lf 95118293049477) (lf 95118293049477)) (lf 1466419) (lf 104576584825608357357961242) (lf 3211529)) (node (lf 10404369013426501148690) (lf 103916399665325) (lf 15906709669) (lf 3227973)) (node (lf 24741763391523) (lf 1613893) (lf 7449960551) (lf 3473789)) (node (lf 1053937981860438178) (lf 15906611405) (lf 16846250171) (lf 139649252048936)))) (node (node (node (node (lf 2483134469) (lf 116560312827956) (lf 2483134469) (lf 2483134469)) (lf 8707709976289488486564) (lf 1728595) (lf 1153060609606910140)) (node (lf 11879456905) (lf 103915996995733) (lf 8389369885) (lf 3162395)) (node (lf 8117414155484147122316) (lf 35738356244527) (lf 128108608413863) (lf 3424597)) (node (lf 11342749829) (lf 40136939708425) (lf 974931) (lf 15435874311))) (node (node (node (lf 73735) (lf 109964048269376) (lf 73735) (lf 73735)) (lf 11745452199) (lf 119311307530437) (lf 140203773386943)) (node (lf 15944596496389) (lf 12416622761) (lf 1826911) (lf 3506473)) (node (lf 35736342732817) (lf 12819325103) (lf 1925227) (lf 3408231)) (node (lf 1384489) (lf 876623) (lf 8523800679) (lf 16912449560))) (node (node (node (lf 109960827576452) (lf 16912449603) (lf 109960827576452) (lf 109960827576452)) (lf 3288670225) (lf 1827033) (lf 3260675)) (node (lf 116560313417877) (lf 102816351084699) (lf 6913024035) (lf 3277119)) (node (lf 3422871587) (lf 9445602264933595545776) (lf 8389500973) (lf 3424627)) (node (lf 58826892337187) (lf 6241755205) (lf 8523833451) (lf 94569274638376))) (node (node (node (lf 647199) (lf 17046683727) (lf 647199) (lf 647199)) (lf 3959840803) (lf 14832853147) (lf 3244301)) (node (lf 1286173) (lf 139100906021037) (lf 129757943185572) (lf 3342663)) (node (lf 24741763391493) (lf 11953868503918561476612) (lf 8523735087) (lf 3383707)) (node (lf 26941055131685) (lf 663631) (lf 68727732019293) (lf 11543273516))))))
set_option maxRecDepth 524288 in
private def p2461467 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19be2f4866f0f811a6e48584da8cdf17a4432888112f6199c49085390fee097416085b500a2283418987dd0276030c4ec80eb03561a6c0e5866f0d7d28362da82a7055205d4505c0b313e124862b685b109fe13f42e682a1124122c645886ba9413105c0a483a906aa281e4588704940b105c26d47118e220f02501c2bf054d27fe3e089f1829227c244bc865112d27c612e8051039a03ac46fc6bd0eaa1a6238ec8df0e3927b62f585e90b6227b2333c9f10ccd279e06489878292039244ac46b0b951c8e12e83568ce704f407246678bd220944f385e9104a19cc333865110961c8c3fb825d11291c8e2f486670ca2212c30887230fba20943398865110214e44c3880f04ae22564ff89648ccf17a443285eb11021c8c3ee8895104a17bc41c82790ce60a544bd8625061a212c33389ef8fee1b4629c82c70b99199e2d889ef09fa199c1c088708ccf1b4433386950f8228060a489f693df27bc4ffc1490f8127ee18e82ba8e4717a441285ef107209e43398295019a1b5c33787230da2199c34a849913f614dc29c88710fee1f044fec13d13ed27ee2d884fd13f30ddc21e49ef8a721fdc12e896493b714dc2e546738bd220942f7883904f22194440897b0baa16c40ba84ff0a0614dc29c83f110e21fdc0be880f13e6212c4f382970d9e1b4433986670db61a5437389ef0fba276c3e089f780a203aa4fac14306ad27ce18586510c4927c62f48865110215b44bd49ef862a01e4112822703b2092416c835701da04b408e49ed8a4a1484122858893d714bc27f49e9819210e24f3c0c90f8127962b684fe93c706cc15d49e18712140a389c17f039919861e086610e25277e03c822693bb1ce434d49db82761f024ecc2bb063a275e07289d5869a274e458869693a30bfc0f68224939f09e446649cd9362067c0e984ff0a020fcc01883909397105c1d3452d89c20e642968524939322dc1a749358b4e168449a49c785ca0b8c2fc80fa938b05244868602936f129c4db49c381920a724e0c28906660b9a4dfc47f01f526f61778285054d0cc604183310d121d2c36f49bb833e074a4dcc0a3011526de2148454936b0c1c4c749b3860e18824d8c19f071e14024d7c175052926b627184fc8e1b028c11e808a8caf195c38683c09357106c2cc49a98bae180a4d3c2790536231430149a58ed21dd24d1c485099118de06482970b5a10e231ac6370b3618d24d0c5e305a5267e2d085a70c652676122823d03a9266e3ba871f8ed21c7a4ccc5a70c09265e045898d83d226324cac38309f9264e2bd8590930f06644c349918b62188a4c7c64d12211c3e38783c0931b0cfc17246ab8cde1aaa4c5c64b0c4126260ce82aa930f15bc27f85b109c62254311498583d60baa4c1c4b1084e11424c0c335011525c6173897105d525fe180862092fb080c105854103cd25ee2f585ed07a925e6258830d0c4125de0ea816103ad25d624b84da92e7192c2e549718482022a4b7c93f06ad25b627084fc92d7063c15649698ade13fa4b3c18f12c11a9e3b986a692cb0d5c4b1c93f0539258618882a692bf17a430e495d8bea0bb24adc5f905d925662ee860492af0e0c28049558676190a4a9c269036a07524a8c66b0da90ece203840907651ab633886ac8d931d54364494f84d2022a4a6c18b054d252e19b82e692930a1c1534947885211424a2c49f020d1a863b686a08d8f1dcc363494389b6241e483871c928315bc30f493f91321b9a361c76d0d8524f62dc84fe917722ec353485990b2004249dc5b7089d24e643a808a905720ac008493790261944411493591ce0d3a499c2c10b9d24c629585ca925f1df41a946698dd219a434b80e4925b18bc495c8f90e5d24a614182a6924f13dc153492589d616f2491c56d0a0624861f88624923f0a0c156491d89ca140248dc08307821a143b6870e923311a42e749178dde0d5a48ac5b7087e1402489c4b10c4124462f4861e921f14ac2e6490d916e0d5a485c6ed0e6f1ce439b44f98b8613e4229490989aa1dc63b889078ee61cc2482c8b50e9d240e2c9862f120323e43a648e78c621df6473877c8e831da43a048ff8a7213fa47ec4990286135247dc8f1054d23e63bf877c91ef17bc2de48f58af6164a479c13b06ad23c60c981a7002123be21385bc91db12c431148eb88d21742474c4290b79239e3bf86e48db319c436c48e5884e1192471c0e711c31b4446fc7730d291d6e2d786050eb61dfc3b748dd91861b5a46dc4a30c0923663ad85ae91af05d427f48d581060154341876b0ce9234e06b82ac91a301c4113468d8dfe199604186650d19233e24f84d4919b05f414a48cb829e022a464c0b30551182613c8609118f0a5c462c89f0ee9230e3378722918309e414b48bf844e088c0b181fa9173052445c48bd916e0d4245dc7730dcd22e61a88605116f1b9c45ac7730ee122ce16085cc8e7b1dfc39e48b18ed21ba2457c1070206019407880ef115b002404186590eda1a12455c06b01e219fc32ec0090cb7197432d48a984f20a52453c34d0ddf19c437748a5894e12b41ea48a38ee61c72450c0090782196c3b38710913f19a4369489d8bba180a44dc0f905d522663b986d08d9b1a0c3b586cc85bb0bf416e8222912f062c0cd801087a30f440084895895612cc1ea4893882a127426d48918706113a447c257069d) (ReplayFast.packedGroup 6 0x1192573c051082e27dc219c3a90866136a572c14904ba0d52571c253069d290609e8499148223ea570c46b0fa12b7e31086250bd617b42b98add801e1d7256dc6210c4a17ac2f6857315b3003c4154ad7801e1d1a56ac05113952b4e31086250bd617b42b98ad1801e2162567c31d159b12fc32241db83b622b21dac43d09b60ddc20783b495970dec21e4ac981861944563c83f158b1264561c13d13fa290620b869714812b062cc86bb0ea12afe200868d072d2af629584e114f7140427f83f30721269e1ab899793a603aa4aec30712970b2c1544865893e050c08148618fda1f9c456485d85fa01c410e48558b661142429c2510aae246a427c2fd11a120f6332872c8aa716142738552890f17e4243481789c616f2400c289068225723f4c28d079d085e10b821500791f3e07c85f914f51ece13d827d0cb90fd61fa84548f2f0a241a0877f8bea0b923b9c057014d1db62fa894a8ed711fc2fc83cf0ed30a3417547678b7611523b2c87503d607b400688588ec70dbc22a476183d207ac38d808a8ebf0bf44cb43d58bba269a1cdc40907350e5e2008396872b10041ca439786d20e5a1cac3690729003e00783d4801b00341ea401190c200423aec7b300211d5641e80108ea7205c008474b90ba00423a3c7cf00211d0e43280108e731fa4008472b90020042393c84f00211c6e42a80108e1f214c00846e38f2e00421e7c3cf00210dc61b8801086e70dcc00843c5878a00421b7c36f00210dd61ba80108cc71b8c33146818dc61a02041c72b010500263a58008884b1d9c21246b58ece1ad2359c7670d651a463b386908dfb1d9c37e46f58eda1c3a32cc76d0cb11bc63b686f48cfb1db433e466d8ed619b234fc76b0d3d1b0637886c08d971bc4365468b8ed21a2a382c7690e091a1e3b986868a8b1dcc2a240b18e7202c2014c73900511c2639c870887d71d541f547198eaa1d4a38bc7550e851c1e3aa870688ef1dfc23b45c18eca17022d7c7610b5d1a3e3b185ae8d171d7c2d746878eba16ba2a2c7470a8911de3938476884b1c6421246838e3610921f5c71707d502c634780b081071a2c041466d8d06020a32fc687010500a633680288013197c00446638cc600224e6c00d1399265e1448996947b0db451e48d5807e235253dc33314f527462b589d0931b0a244c649538586254a0d8c041036110961b5842486fb0d9c1be44c5880613121bfc36706fd015601f805480a700fc029439780860e5a1cac04307292ade1a08ab68e1b10343864967850e259a1c8c36f07211076203841c8b0f10342c344c9881613222c4c40d0b110e6e1b8839a94db090c53649a38816268a55dca390c092ae61cc852085d30ba40414a9389462a4a55bc5f50c912ad613e827b03021972559c0c91181196632c8008956312fc32446dd8de21b7236dc77f0db51ac627281728cab00240c286550ed61ac246cc77f11b12abe07a82d8955b02f44564aab83d60b92554c5f705c9196e07a80090cb61a8a553c69501c92a9623e84790c8928ce519829687f30fdc1fc82229337266c3024aa385122a7e17e8a9e95430a2454fc5f703da0b9254ec26504da022a54dc0c90f5d2a662fb85470c852a5e0cc8504952b16143214a93819a2692548c5750b2d1a262eb860485d31d2c34442e385d216d41714a8f88fa11fc1734a8d87321192545c2990d7a071a544c3770a092a1e1bb80b308752a1620684090a4d1b4e2eb86d2950711ec23c846495030ce40454a7f86ee0eb253ec0cd0f49253e138894e94f70a2417982e694f318142d2843494ef09c40454a75882e1662539c59b0c0912f62708520897312f41e384b8937701644dd4a718b42167c52e49a5852e1b4e36989a50c0929be1a0864494db153c0fb4a6b833e13fa02dc05b03a929a613c829a94cf175c31946f78ece1bda532c1b70a4618ec15d46798ece19e2531c4e90b79298616682ae94bf1cf435b4a5d852e296e46e843694b31bbc1a84a57884e115252ac5dd14a7127c3024715818223821e0c715078129462138452949f03244704a4d850a0bdc1564a4b8ca6173a524c0e9148f274c1ab48e181d6238414b4a458aaa188a521c4530b760ab2520c73309b528fe18282ae947b137426f88a09477125c21b4a398b4a10da51bc051082e0ea251ac299146716b421b495193861af64a886bc9337266c21b4a318c0628be4828598945b14e428046cd86ba099e13782670115098e13186cd010528ae09e84da8d3b0c0c15346978ed21a5a338c6710d3925ee23484508d0b1a1404148a58bd2199c4438865110225ec1c488a48cd7073435e866b0d3203a2452c5e910ca220433388870bd622942d98a2988d2113a513c8990e0523c647080ea8cdf11a42e546678b6a199c478866f05820a9a337c5e90cde21c43338611144b0b044ff4a2380f20892478c6670bd221944784a218cd61af250fc2cd143b14f450dc46b0ba1229e4538724943306dc15d4a178622280e0ca8a02942b19442e64a13857a0a9a508c03701b9283e32882cb0b9927fe23585ce8cdf19bc30885e910ca22044bd856d0cce19444258a0d033a27fc3fb4a0d8b6a16c427f85c5054d27fe0ba82c113fd22c645881cc8d771da435d49ff8b6a0aa405989fe9243067416482a691f7030c4fe466f8bd2199c43285b5058219bc425830711f5)) (q (ReplayFast.packedGroup 6 0x209c3e584fd04f20ddc57c86d711862b6e24c843c959323041918ac895af24fc1a74a47801a2b5a46bc9f111ae0974064853716f620b40288b7915b61f2409d8a4713ed2dee12e80c91411235e12e89f10192052446b4b798ff605f44e186bd03992b6e18a8ada96eb27a401083e300d12d8e0be8b0c91af2db45b1856f0c3a25942d888d696db25bc4604b67864623045aac149159324fc1a849f18ca227c44138b6d04aa1ff45b385c30ca2192c29b852b0ade2b241cd87cb062a2d543114b678ca22db412a87fd04f219445b387cb027a2dd25b6cb050ca203245b685370a5620fc4238051082e15ec2cb875916ef19c40734b67862a2d9a5b6c27901922db45bac0c916e72be45b8c6d716df27740724b678ade19445b34b6d84f22c142f18651052e1b545b48847166e20fc5b5c417163d2da636a87190d9e23e42bd85bf0b2e133c3174b678c4616c427e84ff00762d960c8875493e3192c064825d141227c441c49f98dca23e431a49f1829209744f885370a5620b441a857b15cd27c6064825d02922d8c4f8856f062a25941ab87c902ea1b9c24c8505114627e25b1c7fb158f05f44b24ac5864a0c9c32f49f1906215bc31185b10bd617b427e84ff15b205d41c089f11059282646088990dce2bda492ca09043224945638813058a173c5b1830d0f8e030c2358ac510312d8e31286210bda2d62563c92504320b042e78b5f060e0c4c56387ca96c31b043388b56958f030c2358ac696bf0b042e6862509ee24a2492c21904ba249440882c10b9e2d6c37486970d762d5c0288b5d88d620b25adc25d15ed2496492821896b315b42b38b03903a2c0a5abc283039a05d415580b301cd2b962a38586924b0974572892515ee2bb45a8cb1510312bde0a48356924b097416082830626173c2e6846b02920d5c37388a315da2bdc3e8877d168e199c20f89250c392bde1608aed121e21b2572c25d0c4216d4452832315ca1df44108af7167e2062572c2c1055202cc5a18ae49413086450488110ca2209c0a482c104ba192c41c8b51106a15ec5738b2910592b9e20b85970eb21d443ab867115cd2d4641381490582097458d882d164b2bb41ab4a098432282449b8b2516a12d562d985ed16a713242324b51960a1944423857b05060b04594883f082e2d2c494896106261ff43e58255027a12645a7cb310b2d2d3639b87569697064c5a4c1a70ea92d1e0618499086d2cee028883e964b194416088431649282650482189673138429584fe963b0b042e84a0994122cec1608b1d16522ce25a2c35716871ba434b89869683002c06e4b1d9676192c58e817512520c4c59f832314821f7259fc25d15da0d3a59ec5e316312cee12e864b104a1df44104b3984ba192c436877d10e12bb637687370dd21c1434b8aec96470adc2924b1d84ba01440e686bf13ba1c2439b8aec9413192c270852b166e2c8c58e81750a0213fc1bb8617125220941918a08966f2c6c15b852c965b0e1c27e4b238a5621a440c82c1164524a61608928963b14ac12e8051039a1afc35d87090ea2105c58e4adf83462582556c5210a4a09142c442198f5a08645968aad0f5e0b142e7846b0f6a0b1456f87a902fa243c3de8255082e2cdc3e0823d8cce0cec30e864306c6159c11e8586966f09e42f1857b0b2e1d343ac88f90db22c6414d831d019a0d8418687a4966b122c24a83c0955b2cb45564aff8aaa2cca556c25d04f22ab43de877d0f82199c30e85550ade1ea457f89cf063a1b643218759166715d42c9477d8bc60c8c1a7877d16312ab612e87b70f121ec4498852b08d61ed420b8b1f0dd61b541a783571152230418f8321029605e40c08aac965b09e4328864b0f5e1f042f1832304ba0d3c57f86e50dce23e444c8b1911521ef4593c17512d31384295896884331eb43d58b2704321eaa493c41908222c4210cc2c10b9a0a0c10c8b2d0f5e0c1c4938624965b0b042e7846b0f6a105c48787bd165a199c310861d062615543d285990932050c598c7570e6e136a596c3490c4e178c1918b2c8433095412e82190f512c9e3d686510c961ebc3e085e306462c9a597c57f0cbd2c9e328864b164e2cb63d7825d0f820b042bd8b190f061c642cb841716571ed4594c46b0a6e174234dc69b06a52c9e3de82c10f722c962958b238ba22c8623089ed8a561384325828313da149429085bd037206ec2c483730a8e069c27f4b1d89c22c7258fc4e10e0e1c6458ec5990b2e15542ba84fd0a420ddc1c983a2963711ac29885d0963316fc2bd8630962f1c143a84b1588d6276a589c49516212b660068ad896231304261891a961f012c0a380ea961b01440e64aef90ea0c2c569caef15a52bae0068aea961709540e64b09884610da583ca2707512c16328864b10952c0e007800d0ea52c06007800d0ea922be360870a84330c4431286210b6a22bc165836504322582457c6210bda18942b9856b10862bbc00787548bcb1b5c35586cf0db6040c08380ef01e6018c0338665115e0f040ee85e505a52b7e3dc830b15bd2b6e4188ada95ff1ea457ecae315f71b9c44c88cc95f3032414b4af78a622252504c05104ba282257aca0707512bce143818f054d2b6e5778ada95bf2bbc56f4af1882a246a577c6210c4a17ac2f6857300192b9e382873715cd2bb60a48ae695d7003c3954ae98b6e) (ReplayFast.packedGroup 6 0xc4c3e54ba780ee1d0a4a5c28312952e961ff84050b2d0f6e1ed83d908792e8e33880e497430c4418987c4973f261c4ee86ed06a12e761b983750b792e6e3388986970b0ffc20184d896d3011c01381cc96cf21fc32688409663105424a84d2887310dc1ef843896430a0c15e82a914220a9a589c36b06ce10e256fc13306420d42567c24d063e0d3a512c80f141b15bc31149f18d0a27b6025814701d111de210848b098211da4c8c66d0d0a1bcc32c8423086e10e41ef837c914f1014201862e86db0dac1b688d88f07178c2618b848c23178c194857f0c6107fe4c8850283c307840ff87f484331fbc10c45e58aea148a22dc0d303420aba1cbc0c9159107fe3f181ff0fc21fc43d3845b0bca07fc3f082c10b9a0a0c51287eb0fe21e9c0a484170c22199c310831106261f7c3e1825709322cc41cb4611829218422f2c9f10fc9116e16087e316521fac32887e50c961fdc0a482c10506179422d85d10c230c8c29587f306c61e1c377835304ae2b7c3ef45e58166030c15483130f85116e32887e5082e192c3fb814906461f9c3c687ed08b616b430887f306c615ec3c387850f061bbc36e87370e320d4c4d084d909b617942c846118fde2c822f2c26104a21504589445b8b86105c32887e50c961fdc191845b0fe60d8c2bd87870f021e0c37788a30e320d4c21c859104ae0ddc2aa87df0346141222dc5c30ca21f9414187ef13da138422d85bd0c22183450684fd03460ddc3ef843904ae229a11ec4c3157d07fe3f881ff0f4d0866006800f0e7107fe06481ff0fca08642f2823d0fd5179606481ff0fca086458a436386462cf211ec0c91182226437386d70e6e052420b8ac906a213643fb8667159d08663258b670fed07fe13c82c50ca2173c3f782190fbe11ac3f580c90fce1e343f68417047a0924125836506c60c3418e833b0f861fdc24c813d09b61794397829b0db607fc4d0423d858a19442e7846b0fd6105c1cb874d11f2243c3f98b69047a1fda5b4c5e30af62c645ca831d0f860c341b043978b32165c2aa861d114a243c2bd87f284330c2c10c41e183c20e5a576c14906a22b5e374869701d10e5e3df8885072e0b0457685cd15ae212429b886f164b09740a48b2495af0b044428aed05061efc56b8b69111a0cec1b182bb06c208ec182890f037a002c0c980dd05552b5e124825515ae0d925b4c2c10b9a243c5b4853711121f6c4378b998af62e5609e8499169f105c5a74aed8f7e2e54446864f109209740a4835715da22ae5c8886e9127040c44988ab020d2e565ca825504ba20344248303173224a25cac627172a194a5ccc1a1172f063c0084b958f7e2da43ed813d09322e44437841709b61cd438c85970af622245c9c52b163d2e461608b28971f0aa45c3c161006e00425b4c3051252069c0c9801095af0c0c4064397906e1efc442882301920e5c56b87bf01922acc36b89dd16fe14dc058886e872f1efc4428823019220dc1cb888d0c9e2b5e4248a0984ba28221cbc7bf110a208c0648837072e212412e88c106462b5a1cbc837104609e43df8885058a0e5c1248255049e097c4068af90bc603243d086cf0dae23e44ee8709165221bc0288a4113ee272c3ed8135157e0c2458c831d06b90e5e1628837104609e43df888501920a5c2f180c910f61e8436786d70daa23e44ee870914421c645878b2910de01444fb89cb03962da45c386ff072d2e362bd85bf0c5d2e2e09e8b6e8b1b13642c68634971310842458436970f04d433282350afe165c2678634970b0cac3194b818dd21a5c569c0c301c925a639b86be920715ec48148d78186261a149c5eb0ace188a0f0c1e110661eec46b881f04f225a4569884516fe207c577880904aa05f42958537110621ac58686b90d7622643a882931702030418687d695a720cc56987ba970724fc14a4ad1801a2b42569cad3103d2de618e85750c852b4e12e8ad3101205f45bc8b0d16fb2c544354b7994421bac57b4ad390ea2b4c18a87d716bf030409d8b6c92d319443258845110e09740a4877d06ae220c3738899115205d40be8969101127c61838b5e924b0c4c31048d790661eec46b892510120b042e78b5f060e0c4c12a88450fae04ec1ab86e90d2e1aec5ab805108d621aa492c87506222b4a46bc2c10ca2192c422888702920c8c12e83550dca1ba447c86970d762cf44418b1b10d601445ab41e183c22492058c05101cd01960be89c30daa1b2436b820b040a019c03280b08d1f0b1410cc26706c9078610c88d703c1142e16289fe83c327c45bc81e10a56142c12482550ffa1fec4058279058a2be41b186cf063a0cec47c868e8a17078429b80c90a1605f43fd8b7d10051a3e59e880e8a17078429585370192142c4168b0d0a1f1ae444c829c8a17032413c8af915161b3c36b86d50db206ac47c8a210d921c6458681cd100620fc433884d10da011c1628b81061a1f4428585550c3a16d445282bb063a2cf2285c04104f2082c102859300ce02c4285850f0bce10843474b818c4a18842aa88f5114907865c1817d04aa270c36a8a21161a22545c040b1819209e40ee81e10e22197421180f101612e0e5bf87fc970320fc5bfc2c50b992c064218b0096f327c45bc80c90a6e15bc4f98827107e2df613c805111c62be25bdc2c514292de6064856f0c4a18744f983150b62))) (q (q (ReplayFast.packedGroup 6 0x5242e18cd319ae105c26084c319b232443f1815f0e0e1c641d48597008a06c20afc7e30b7e105c0a48793105220bc375873519b6136c32f8685092a1ad437a85df09ba337c1d4804502be145c39e874d0b2e06c6124825719ba075a0afc6990362057c2d7842f01c9337e26e87010e0a1cf43a885170b2e06ac124825703a233760cc87fa99b320bc414879319ae105c261883519b21bac66d8abf07461c143a885970b22097412b85550fc61fec0cc8b3899b70c94128835499b31c1c38c83a30b2e094455f4cd7882e130c2bd857f0af22afc588849506f2136c64283a299a7105c0a48261009a10cc2cb857b0c5a20d41aa8b1f0dd510ce3ac87510eae19c43828737086603aa618c5d118621744669852b1069245e48b873a99ab052c1ab4cd3873a32d432588391956209c2e885070736335425f8c5f10661eb46488cd299ab15ec20b85390fc6097465f87570e6e32e426c4cd38a721f8a668c427089d333e2bd8b190c6a177c58847178bc2246a267c25d0836133c38b868c999b17843174af188362bc2665c0c113f9332601d8390996b32d43f18c89196a328a663c5330b9933163208643097e0c7426c8cc392160d52660c53d112932fe20b8596997b050c0668357197724fc14b4cb982921eb265accb50f5932de4518436996b32ac413825d029232046558827029209741ab86e90dd61aec3828cb30a222c544164511882e01442cb8b1f0396272c2888834996714dc295882d106a105c0288597039614444e54cb181820a72657c67101d132b60a48354867b0cf42c34cab8f5a32ac3f18b7b8a722dea138c14f04e20d92655c65118a611ac234882d1066194452087c9061a32ac31086250bda31e2655c831095612cc63c8ad90bd6187a654c2551619329e35e8b0c994b1b045864ca3858e1f8a625c13b189610da650c38f006e141264fc4671121327625f8c5e969b126420b81431699326e165891898af1ba40288c569933052412e8051082e03ac34c86970e321ba4399859706aa18b426c4921860e248264bc03906e932562f485bc927b0b340ce85391916298415586171279324e1f88504992309740a48b3f15ce0c742ba857b1072199c6464c8f8aea3236325864299170b34644c5390b992d3626d8b4d0b31321e32585ce990b1c1c39a4c8384ba2c32640cc6706ad31fe3288c5298fb11a42294c7b832206941e84c799062159c2b68ad898ef138429248b191620d5a63ac2bf055531ce0d38193105531c6233845298df01441d44c6d826e0d4246ec8dd052d31ae0a48a4e98d31664633c7190dd5319645b860298c70d4449f8ab298c32f643fe4c5f88d2239262ec2cd18a1316e37d839498b303144b283570032265a62bc69701d531560088aab851a2aaa629c2c50b9d31460ca828505ee0a9a31bc899114618da38bc3550e2e1baa5f8c18117e1313e0818107025201ac33e86848d1b145c28a81af0d19313629b853910de29043fa468d8d1a0e52625cba30e4902fe02380bf01d53126145836e988f0e0c622c501188716dc229490d921a182a620c2cb0d3a068c18182af0b720a1c2818039105530fe18287c8987b1e4c2e185c50c9e20e42eb84970a6e20b402884170a5620d41cd857b0b7e24b425f8465047a16ec20f855f0ff61a7440880c90e3a28ea61dc9a9187324142c94c378d2e1cca619cc33106530d638c859898672c94618c53710592ee614189290552063c5dc4c2f85060b0418782a91252063c3434c2d8c0624142c84c2b8c0630a64628294984f0c3c4944c25887a2e241bc891a98472acc610c8c512b11c7638e80e6983f030c09d89f691a3108424888d10c0930762af8255146124b649684d298371f1c18487f898330aa415782870346069c3954c178fb2034c3a54c1585820a0c1554c1387fe10045d28b17074d3046383872097b30c3c5ec48f384ba23ca607cbfd0ee2302a606c41b028e25d2605c417027a25d2604c497180108f620b86010eea1ddc3bc87050e321cdc4e585990b22134c127825f0af608f2603c64f0b992f66160828312520aa401b8bd8980b0b1419d864f06c1300e40c8531104122e624b88b8980317740a4825d121a18125ffc0f308ed23463ba871f086909be13788d082672fac0994bfb86422fec1a8468781a62162140c28108461a1a5fec5dd11b52fee09182d497f31e2c3e6891a97ef16b42118aae97eb094c57b4133849a246c099832706a109361268325069d1bf638886fd07292fce3d4869d83461a725f8c68517df05e432c4bed916a22725f5c25b028a0d5a5f0cbe117d30c1418187c497cf01441d34be589422f8e2ae860097c30af414182a717bf069c0d181930e552f761ff840309a52f6e1b5836708692da65b4837c97b3063c3aa4bd783261ce25eac2930bda15b410c41bb8526138429683990a4206ec2c44713808e1c4a5e9c4e506e92f462728502979f070c0744bcd976a148a5e5c87d001e00340084bc982920d425e3c323178b09741a74ad190ea2b4256ec5ed0bd61ee40068adc978717ac2f68b008273012c09c80ea978317ac2f68b02977f095412e87fc977b1ecc3884bbb8506284a5dcc0d310552ede07f80dc95bb1ee42f585ed15b905060a084da976b06ac0ba81c69767050c1a84bb181a61d725d7c32315c52eb624584d4975700fc0744ba9860e) (ReplayFast.packedGroup 6 0x16c42dc84e905762e7412380570115291e3ea8a469a3b0a24270852b0a4a2ab429081b90bee151c2de8b3909fa00ec1b94d1b8a66174268cc5ef0bf22f2a4c7c56f131d25260c989489a2f003406d4d1594721802689c30f11a51a0e38886830bbe2362688c48909b5343e20b84d2934f15ec28b4673818219ca249c493134d343611684db09aa025c095865e9a1702ec14b470d86760d84386835e867b11e4552833d0c81024e04a809309b125ee213897a9a1317642ad86029a0f1ca42624d05916a228c24b8aba9a07031405b86589a030984429c55d10a533fe246849b0de933f661b80e899ef0a5c67b8604847b0b2c11e4cf982ea140266ac14918e7125c26a492b8c6624ac26a4c5788f21322619c0b9018e19625dcc8f916312d7629c85d0951312344d3c5db0c090f96302860307ca1234388482d8bae180448289928f9314ac2e8451184b6335211ec64f0b9d057e11e851110220b042e78b5d0a2220446398511102233e43f187ad00a2305449489a70ff609545448827060a1f24416815f106e105c24f8a2e95131eb467c87e3047a144440888b302be0d2418d80d71865269e2888811182a02cc3d68cf90fc60b041418bb90d3a1f24413813b04ba269a416c7ad19f21f8c2888811047a0b04459815f106e157c54487fb104e2ee40d185370f92305441688f3027602cc62b4cfb84aa28ba67cc23d0da123c6478829c99ef02cc244845099eb0a7414a80c50f6533ce342865f0cb233b63d980b7052d1446679882719ea0b1c3f187ad19da20cc11e8511105a32ce23689da8a2309740a483570dd21c1435d86eb1966144267acced106608f448c4cb3829232ca679cced106608f4678c2c5123132460a78a81192128be517860a99df0b1c6634ced8f5a057c41b8a5b892e032452d877b0eea1b6438f8a3294b703244cc860515f2169452d4ceb867633a622f864499cf15f42cb4ce58a7a337a670c55719c1338e1288853123633862ec860299bf11b42e84cd78afe15e448d4909921218123b8c7710c0932de016803703a5310629c819903a130f620b8992919f04f44674a8982be20dc2aa855f18821fea414c5330a4d1e4e31d8247068d1e163028b6f0ef108f63c2823d10651e165448827058a11a42e885391512209c3278839058a11a42e88793105a105c213815f106e175c3d687e300a214ac41a839b0af616fc4728b53097e11e4317844f0f0a0ddc38483a88f27209c36fc2c516510cb665b873084df14e4135819903ae09bc282803100bd08f60af88371512209c24b864f1072175c16287ad0f2620a441786050eee1de438c8737181a08f43f1832d143a20b420b84db09a604d42608a310aba155c48d857f0b2d0cb63d68a89104e0b140af8837092e193c41c85d70c0a08f43f187790e6e30343bb87190eea1c143b788f90f2620a44178b29105a105c60584db09a604d42608c3d19ae0ba436f832d0b222c642bc8abf12360de41d14cd78afe092c1168be10c6220440648a70987b057c41b85d70f2620a441785550aba155c2af8b110ff608b40cc8b19167220d211ec15f106e1de439b8c0d0eea1c143bd86c10eee125c32788390bae1e4c414882f187a1744235882d082e014426983a9047a0de42ab8511049e2c4255ac297156a0a72544ccd702be20dc3d681491512174458e82c710221f8c12e83570dce1ba437586ed113222d435d87050a2220b466f8833092e266457c4cdf884e0e0c22980b316dd144638c8510951305240af883708d611a44168833082e125c59289750fc61cc445188b50c1618142aa855f0b4a1fec21a8199151133763b8860a99b31b9c2d388990529335e3d681490a721f8c12e8cb399660d5a669c38f089d3326300877109a52ee61878bb899671bac38c86e90e0a1aec29c87e304ba32ca65cc6270ca532d62bd8c3a9957125c3054ca386062eea648c26706bd31e631185b109fd1d0620b84d8899f32ec5e4415f9956209c65a864b02be133c2e38839058e0b043f188110f5a326405980c9018220cc4c187c8899f32ac4138c7904ba1eb40a484cf0dd20d5a267ccab104e32d43258839099e1eb40a48325064e20b463c825d0f2620a44178741166e20d42bd83570dca1bac47c87190b2e16fc2bd841b082a1a342d184dd162218ba267ccab104e32d44168c7904ba192c41c8793105e1eb465686e50dd623e438c8b37106a15ec2df8b190c6a165c2d184c3099d31e6651815e9863242c26c482b832a2582391c46b07351c5e27083c90ace1ad659c85af999213f2219c66d0cf601a2217c35518ce16520d8c4610a49057e65a8c310b8632ac413864b1072057c65c81b1082e2d721cfc5df0e2d06c626c873b0dde06c42ba857b106a0e7c0db87230fc50e7e27085228363136439d87350e3219c42cb824904ba095c3f187fb0362011407487ac836306640eb415f996a30c42e18cab104e192c41c8793105220bc23584690f5a20b44198149082e334c66b815f06ee06c441a84e109fa14042aa8c790c1a164421584330b7a01440b287e3033e20aa0d8c37906ee20bc4148793196a192c41c8cab104e05246698cd7082e16fc64887e303621d343ac84330e7a1bbc1cf8cdb0a2a137458841b18b2e164412b8555152e1fea0afc82f10521e4c65a864b107230c4235882d08d220cc65588270f5a)) (q (ReplayFast.packedGroup 6 0x101c23683ad07660e1402e4de386e616f26f0c9290342063c38d4ddf86460d426eecc5f10e9376e19d8646897b102420684bc9bb3094c0be82049baf034c38d4dd1858e07426e7c4b30956003a6e6c4890962369443a4271859225320b8cdcf02e209c45bd884284e309c44c282c703660cfc6e84271859e194413841719b9e05c4146c4e51b9905c60b8828d0c2a1b42146c5ef06020d24310818d08120224205828d001606cc6eb81eb02e616dc1638465143a170c04f4dd783660b1c6e841719bae159c0b84dd7860217bc6e9c4b30ada188a0b8c985060217bc6e9828d0016003c07c84ab05d601ec0b888e901c13756206840b1102192c3204dcf9baa373c4244dd5851a0d2416381b305760d046e54dd385f237026e8c18d0a7209ca6e7c87d14ed09c61798271130235aa6e6c18d11fd372e3298c889b93125c4864dc78a622ae26e0c2cd1299237e02881cb11be039a473c5d711ce2f126ddc2c51af1261617e800b130a07ac6dd8dc09b8b12bc1fd4dc38bde244a6e0c1911b7208926dfc25d0fc127860c8857113c136f63d58819161a1f826dcc5691b7136ee005898500f201c400785f70ebd344e0c78d129b7315c40074db7963220826dac44f0222114a6d9c4fd1b6300ec1b74daf818204ec4b24dad859a331a681c64b0bd2046e30f83f70c41026e4f680e71a061a1203dc11b023e026c03d4dab913222d44cc82969b53032c3d94da7862a15bc2f68622930b0bf407c85f90fd226126d2c0c9086d368e05c8b089b43097c1278b108b17162c2bf84db09a6051c588477f866e1dfa19ac33505c5367e059897a9847125c6114d9d8346344a3b4c1f30ed1366e24b843c9b3301dc1134d15914622d468a4a35914628d26cbc16703511da62fb87689b2b07a410e4d938bf22aa607c82e68a9b15345544d91913e1ba45ad4d8f8936182a6c6c48d1235362e3778bc8868f0aec0b98241068d17ee5ce83d1079e17ea6c4c18102f219726a5c94d1a820042690c0f9023d121e07c848699cf16dc27e4ce3988613f2625c8a5094e1872303c5dd0c0d2fde0618c4a84df0c2413746fd88422fda19ec5f306790da61b486fc984b14cc6734b1384c2338a4c8cb1313210d2e1a58c2484df0b3c1374d0d970a34325fbc5a517ed249e2018926867b0f4c19e4c918612324266bc40519ad2bc61ff8af0920716fc4814b1188062c4237ec4030df9325e2db8c9694ef0b0c53b4c5585fa31525fcc7d317f127360df81e090c31e3443049bb93762732673c2c71a4114962978524810b0b0c042453b8a76352a5ffc24f19cd23462ed88d08bcf179c5ff4d87858e346a02cc53b00b1347e1638d1e88ef178423b4abf80862afa60dcbe918351a1e06b86868aa717c42a94aeb900e2baa56cc83115b134662fb8d189b0b0bf45d381209b070d3c1ab831f0296197a6bec881001a35f20dec1690379071607488df0389312e2518c4a8d7b1af414a4d818706114a6bfc8c50c1535f6440800f0e852dc65b88ab29af70b1c50e4215929a35043a1421180de00ec0178211041a085417380a707f6043407d4d79866635e2522ca450b2535e614482ba8dfb130437e49bb8a7626ea0ffc38f0a0607fc27184a7095a003263bc52f18ed35de62488e897ab18945ea86209aeb17f40f0833305ea0d824a9c5670c3d09a63288918810b254c0da8269010a00bc0e846b5827a3492110c1fb0441074e2708521155a0f242a386b4810b021402f8952813f027c02f81d2867f0a240da833f0575325e2278c9708a135ce0c881a50ea52ee618e8bb89ae30c3425986249adf19442854d6d8a7223aa6b5c35f06c209a44654d698336305401681d69a4334842e844198832052c26d4d6788d21eea6b2c5d70c5d25de02f89769ac717d41a086429ac317a43228641048e161c1e483d30a8e187430f8313096d357e18a87fc9abb062c0cd80109ab731344424d598b36180a66ec0d90eb929e624f814319b926c645188b514f1226e4d8838f1136138c25784a90019355620b8d549aaf05244ba8d050e61355609e849f19bb337426d427383a2027c1394345836a0d1415d41d583a200bc0ea4d5384da015c0cb81d693c70a2c4f1489b936203542db8454875f07dc44d405980b20e1c1d74d359a6a266a696c2791a5934de2af89a89a5b032424b8d2c8f2706dc2918793057529de1448333057606d453b8d36920b241430045838b7e0c942c186309aa315bc0fb4d4f8aaa16526a6c5550abe2a5c3d4432d828612641964d4b833a255a6a4ca611a8f062c0cd875c929b0a1c4a64d4181a635026a2cc2f1011350e06184a3133535060cd8a609a7f01140eb4d3d901a192c4074d3b908a095c4044d39860a252a69bc2f311960d7269ac5ad1a5934ce14587549a5b34b414d4d3183121d4a697c8450ca2221253ec64b0b990cb619684d4915b29f414d4853881a102c320460784c2040c30380f310a50d2e1b58367087508ae0a5834b05a6056411588ac8a3f147c1cd4d2d8dae227c4618775157534ae1458370813f074404f81d29a5303ec1754d27819a03043dd463b998e06dc31d4d25893e2422529c5d714a5347e29985d1133b34846638d1f133a06dc691c1b10c7716e427382bb0c761622690c1b708c220a2292c4e1033e06341b885249a3f14cc2e88461036e14cc54288290a4a) (ReplayFast.packedGroup 6 0x20c417f82268313052443a805910fa014c1e583c30b7616cc415881d072e20c417f86230312087c25b48519bee0d52416c82d058e014a416cc8900a51fbe02c887d16f6014a358c2cf191114ee02c887d110217a46ea44bd80b221f42f485ef11020c8c4184407829609841ab4141883605021fec01911a9083e05b80c50cc507e620b8497105901663dc8059103a10242058c5f14b621d202cc05300b2210c1678539097a067460388791102175c64481f916321e0445a86030aaa157c27f88070b721a720fcc05300b2210c16789bd0c4e17f418e89e305062eec1ad8d690bf5014e02987ee80b337d402987ef07fa0afc1e683cb0786016456c8c51100e157c12b840d08162adc65a8880839f095c2af8c3a80b317f41fe82d10f720a0c02987ef057e0674155840907960f3420383c3039e06cc6eb8a470e36016406c8869181e21d20e7c28300a61fbc15f819d05560a9c04483cd039e0c3c06981f90d621c6a0e7c28300a61fbc15f819d05560a9c1a4831b039e14e465b41cf8506014c3f782bf033a0aac15380870e36037427281730a76083c02f81ce87fb37d440e83fd00a61fbc204840b0da2317c43a88f50f711e6e2368c4687fb2144418888106460d8c1fe879a90a337741a485fd00a61fbc414c6530da11e6e52c878687fb22042eb80530fde1e6c1fe86890ede23e458c8879036e14bc542479b8bae014c3f78409081a26a43b788f9163221e40db882887fb2204428879b07fa157409b814b099a12346808cd713f20d3a549c55d1b1d29162ae860a894b1574252860a8d33157c30143b39b520a72099cd890f6602f414b4053876620740998053108619446f8887c80a71ee4204840b18be21d409983b3103a23d444080c900a60f2c206834904ba052464c8653072e21a40af846b060217bc5a985b7083e261c6e386950d3221e445187190af6373452248f58c96296c43e40cb8bde188a05dc14904ba245c3a0405387662074029887d026602ec421864f11020f0c1e583cd148e127c344877b0db21dbc39e85d70812102c25e88790af616fc62f8875019a2a4c46085ab02be145c0d58dba81770ecc40e83c307960f34523805310fa21443cd83fd04ba032c24f814306ae243437385570aba22d46d58493017611ce6c4871081970ecc40e825d07860f2c1e68df280a737d4099865110860f0c1e583cd148e050c12e83570dd61c6432588810812102c2bd877d0b26057c2aa85ef00a6201c17f862318be12da029c1330ca2210c1d9881d028609741ab86eb0e32192c440857b0b2e106c65f879b07fa05f457d89651b5e22c456280cb0cf2014a1d9c13307960f341e188f51086097423984bd10f20ecc43e83130c960bec52388811062050c497c323125e2cf21d9c47311ea210c1e583cd07860ecc17c82f7148e201c2af8b610dce22d424f860a9bb7064c0d38372876720c42ee88f5108606fc6ed8807183a105c434853707661ee460488749bb711cc47a884307960f341e1830f148e376c52a4ddd8816103455b4ddb8ef61bbc5b0c8f30f7111ce1608283125211cc15448f591ea0c0c6f048f58266193c440865110fa0f2c1e683c3100e09542af8b61060a291c24f860b0eee1c6425e88f510f12d861658929129611ce01b847291cf05d4458413391ce210c12e8133103a1024205840d18be21d4499846b10d21ee40288b3f02920c745738647110218b43a082c116c1239e3dc8c5308d60f0c1e583cd026620744738a470812102c4348a411bb92d865b0873a91cf0b2c1828d3901a611ce4a4871a82671ee46ed88e7063a11cc099884308120f2c1e6840b07860b1462f846b10ea21a406484171482014452384bd10f237e415d81ab11be092412a835f0612201a6fcc0c90b6a0a244188c2301ce21f434c830d0c3e1c646f2c5551325376e0998c531085239e099884318a610242058c5f10ea1ee4064847308d621a402884bd10f2039c2bd841710a21e6c349869911f21c1c38c863516320ea465f85df06f23682429c3e5016e3622239c1331bb6210a099c8510f360ff4205840d026622043238ab710a60c7441885d50bd209e443e8bc50dca1b9c36d8899116a0b5416988a9052e180c3028ce102b20604054855d08e62282099cdf5026609742bd8afb100e16fc473887d07861df40af8d191bf12bee49a8afb069d04ce6fa857b04ba0f2c1e683c30646057c099887d1a321ee46f285930aaa187c17f8301100e291c0be8dae9bcb0c74191815f026621f46f287b903b20f0c68c8327064a09743cd83fd0eb21b2c3608dfb1bfa011c6fc880702fa080c6ff8daf086537fe2b08dd89bfb012c3dc4dfb84ba07340be88071bf30bfc4a041339bea16fc2bd825d10a21e6c1fe8c3b0aba155c6fd85970eb237e437781329bf7106c12e8df50af630ec2ab855d0bae0c9c19285bf10a21e6c1fe891b1bf613043174dfb84ba1e1c3c086ef116a0d5c26886049bf3175c3a6874f11f222d431784710c0937de63385969beb12f443c4df3948e36bc3dc44bd8a5612f26f8c4090816377452d87b89bdf05f414e4d9985f60aa23b0c1a3149904ce09987b8843f065c6cc4189810e1c6c3b08189043d37b66c483e49bd7035c69c4de9825a03926f3c3071641376e440840b081a376a6f2c2890bde0f2c17282ed060203ea1d9c409010e)))) (q (q (q (ReplayFast.packedGroup 6 0x203c3fb82c502fa212c129814909792a3e16382c500b21fdc4258a8f19f20164452888d14b6221c0a4866f0a6e21c468ec25d1a2f01445244cf9951e01644528652997706943a14a8f80b21fdc547888d1976016467c884a9a2333446698c491a0313b42de4cf980b2296c4438cf908d2276c438839b11ca12fc05d4cf980b2296c4438469126132ee54786529923109c64f402b8056373a635c02b1b7126160158984937300ac4dc41ff805607fa5c1c02b1ad52dbe0158d1694ef00ac53b489b8056226a5b0c02b1921232e01588ca8d1f00ac34746cd80561b32006c02b00192a760158a9c801f00ac0074a8180562a024b8c02b12e11d7e015875e930300ac4c0408b8056022a5a2ca5b110d2a3e02c884b0fee28960fe80590b42052412e87b906ae1f743738315144a22642588af9110d0fe603c821d07f200dc0904a8588d236d24cec5711339296606a838b08ad26760d2838d0a091f8e0158a8f0fc5253e0158aa10fc700345ce45258a5e14922c4c3011b8510ae015894e80b310ac2df87e308d2220c064858900b222222c4c59f0b3625ba02cc5bf0fc610ac02c87f30b12170c3684589805616fc3f1842b08d2220c02c87f3058e168450a884702920e5c43e858902be202c24c82890bde1f644c2875f1aa62e723f1c99d0a660b1c3f1842b0c4e331c2358c25036e194c0428d22933b1f8c21580590b3e166c3fa84690fe225de064896f892e266a3f1c42b12de1f8a31dc1b7058e3094299833f0c7606c24b7c533058e2672292c4e10a4a26ec04f47e380b210ac23487f10fc61f94162852b14291f8e02c85a1029216241cb887d091212643f187df0f8617bc1808a0c90fb095c3eac96f15f11c7601c8035023d10ae02c85bf0856238a38bc59f1b4916262cf8da50e4a19c44f3442b8a5601646c387d50fe2032431385cb0ba20b143f2865302922b243f182890bde162427085bd08561fc42cf85a10e2e08642b687ef19cd162614483990e3a16dc2738465056e0ad44d1852705da090c2c447d592ee16fc02c84270c4e21f41ce87d50736317c23c8b528fab189c3ea8976948f2dbc36b82968fab109c29588eb0b960b14329860f0c2a138459c896d0faa16f2513c19106e125de2df805912ee1fcc4e5c2c71ad926f617f80ca92ef14ac02c897b084e113c01c80b30c4e23ac2e58053058a194c3f284e102922b243f18c4911ed21f643e87f310da23d61638ce490fb21f44758053010e1faa471c7f311030b1c5ae487d8a6614c43f546d38da60a52043c0870e3b0e6459146b58ca233c21e6c5a109fa13fc1bb81750752289c14a405980b20f342df86b5108e138429588eb16460e641e686b5107e014402c85bf108e1384295846911d62c8c1c98931084e189c3298ad50e1619c415980e70b7a02cc30788548d6b016421685bf0c4e166c38e82c51062109c23488eb16520e6c62f8b53097e120c23c86b50a76113c3ec80d509da35da38ec2c50e3a20c629588ea8e3b09a444440598b7e016443e8883058a0324594886d00a2290438e88430fb21224444830d0ca218942b7883102fa202a43ec62700b20b1458d852b0f9221e623081d290eb0b142e84059879a16fc3138059108d121e215848680b314ac27088450192167c2d08b37107e074c028839313961c2c38186d9114601623f7c3770fdd21a6064849714e1210e24b871c906316844718298905b37a44e642678056099a38ac13b0e2920ae6cf8296903b11a432985ca900f0e6468e47ef93d21c9436c8af88e3b014438e46bd8b421af40e647d5807631223dcc5a1018232ec479471d8b3e032438e8da48e3700e4624440b884e1a242448c9e879b05242df859b0b421ee40ba83cd08ce097420589c506ae15543738899052e02cc59c853a8817119c1e685bf0816220c29d84270166327c64c886c8817119c1e687b90b7e05f40ba852b09c22ce428083f3081615bc2b3880915d60e3c2f68d768817022420580b3193114ee4bd888288cf1ee42d08467038631aa233c14901922d121e6c7b90292167c2448467079a03246d287250e3e1bbc338873301d613540e1853a88cf1ee40a485a101821f521e6c7b902f2060412e814909121c6c3f785bf0b420d5c14b86e90dda02cc05b86970e6e0f345d58b8509b613543318417082a13042058467078214fc0c447ef8b362424302862b11791f56470829703861c6a3dcc14904ba12f238dc6d7113e1cdc37484d50a7718ac1aa44bd8b422e0c1ab446791062cdc435440d88da0e0c22b440b91122cdc4374409941a20221e6c7cd10ae217c1e5c46913050f0e44287db095e12a45e541898962129c2568a46811325ec442408789d216dc1cc846711ca2d4c23c8c9680b327a414c837719f1014e16385d0805710242058c5f10ea1fbc29d8053081a00ac61282c710f22874434857b0f72210c02c887d0ade021a015c053058e20b429d87ef108637d42bd805910fa014c50e8869082e1ee4204840b18be21d40a4853b010e00ac1248b950b2e21443ea8757097a0c5439b8d110c45021e20b814900b221f40298089079a201c12b8b9510a21f5418e84bd0646278c41881f705120c04172402b881610240298a1d0f72052462f88750a76189c1e5808703122d4c2e1802b12ee1c6a015c53b00b221f40298d69032e20740eb83970056) (ReplayFast.packedGroup 6 0xc402f80991aed25de20b8af70dd21bac3828719074614342cb4843882e166c6ac89c5185a1dd41248d3b0a1a1c140cc8d3f074d1fbe29981b709c229944dd828b10b11c560a485a1052e238444f80450dd2075c1248af68d7b144c04d83a500b2167c2cd8d6d12ee221a289c05908ce0f3404d85130c96193c6c388488a2701642d0888d160a052443e8d3d0a72167c2d0856f03321fbc2824467874a35b404dc6bd14b61c5432786bd0a260e9442185c312fe211441f884110761f943ca8051082e1f244238467084e05e467b86950e9e03a45ff8135013525fe2fe81490faa25fc29587eb0736317c21384bf19ee1cc43a0497f8bfa348c3ea48438e2a193c1d28843074a1af42fe88eb0fa925be1c78c48908723ac42247158d7a144c02c87f710e21c5442188868e2b01644388051074a1c542e1841710620e6c2138c5f16a633dc23c870319a224561bb83a88e2b0e9447546bd8a261af4325864f1a3a212235ec0590a261fdc4468871160a014445286bd144a34f2289c59f0b36144c064896f0a2610b438a864b0c9e1f54424471580b216843fb888d160a199c0a4887d144a203a289c3a50a2614dc2fe83a500b2337c4438c070faa2112289c059079a10e629b8cde879b221c3258884874b0b1c16283cd074a167c2d084390fca1fc40648af914ba1b5c44f848911861ba452d8b470fea1f0c5ea83151229119e2d082950dae1b543848a21074e144c0e4443988720b1438a83cd0b3e1684233897f108a032424b8a5c92ff1c54162843908ce17f41e687d488cf17241e683a5151e167c2d08467108a212442380c915f2297444a86d70daa12246d287091442257c56a80510ade144c5df81ca88cf0f341d28a8f08ce12f221cc7150b920f342cf85a109c210e43f88af90dae227c46186e90eea27a41bb84fd0aaa25fc6ac87f492ff0b143f2856f122b1f7c38bc25715ed10e627087150b92167c2d0871715f21b5c46189e906ee13f421c85a115f2227c3ba85551ab110e627085c90b3e168457c86d7118627a41bb84fd0aaa14040ba80c908721b543648a2113ba0b1423388490ade2efc3fe8b0d041600841be86f9168e2c3c34080688f73364457c4717879a0b144228c8f0e2d1af60be82530d791c5e1e683a5151e12f60a4825d0f7212f40be8d688e2b0b1438a87e50b420f34162884515f21b5c46189dd01920e9454789db1b4a27dc38b812d027a122424b89cd0f9621242fa897e8e2b0e941e68a8f0e2a24543f84d878b422be436b89dd13cd24562d08af9113e1ba436b873713b6052452d8351063a245238ac3cd0e2a323e2fe87d48e2b097464780510d7a05f402883cd074a2a3c38a8b251ad3221440487d70bd2325618a89408e2b168438a4c8f874a276c43785a1079a21ac57c889f0dd21b5438c8a8f0bd2032412e83a50b3e2974244861d0aaa323a1e6c2c708d20f346c78d87079a109c1d28a8f13b60e6c6d2846500a212fc64a8427082e33dc34a873101ce35a42694c95884e119426382c50566212464a84e309ca325c6d4c4ad16013696162883e9b1f0b143f24d87874a24c26bbc84f044135a60598c44879b0b1c23483a5079a276c498839b084e119425f8cf70e62348c3f581490e8133de2cd85a1113222d467b4b798daa227c38c86e90b2e2de41a74d2384ba166c2d08149138a2bdc25e85550dce1ba40ba8899116a1c1414b8cf7016602dc6b584571a460ddc51b4c31829230c41a84c8f8bd20d3c2c9831d191d2b362f48315122524563fa87eb0bd22b343a043cd874a2a3c02c85a1079a0a5c14a80b301820b1c0ba83a5151e24542e485371a3a17a46b484b10312159c6b584e3102e140c145838f0e8d35ae2db84410a0535a622b84f50c3924560ba83a5151e172c23689151a3b34743fa49158b9624546b484470312159c2824d698bd2187422a86ab871e13c46248c94879b052436b889f0d561cdc374835706a2097412b8251058e0c740a487f50fce1e343ef85e90ade2504322861d18960bfc18a84bf091212b40af87c309ae086419080c1020603cc29f8af0874b0b1c1e640e381c60e92622c48912f52abe39684c4879b2a3c327864b079a1f5449dc59f0b3621244bb88448fab1f543fa885394b61fc23eac59b0b4205243ea8a5b04ba21cc3ce8857138a2bdc25e85570dce226445a8853052d1f56442825d0fa90f362e285c7151e193c32585a1155e1f9442483cd052e0a546bb80b302ea1dd46238705107e014420b83a906ee31121e6ca8f0c9e192c424859b0b8a171c36b889f0e121dd430186050aaa1224673883f00a2105c1d483cd06ee24ea557ca8f1ad6052432587f50f1a1f9c3f685c50b8e01642cd85a11b0e0a5c14a8d691aee02cc06280c1016e05d413082510ede1dec3bc8c470db61bbc39b87eb06a2105c3a084db025611c46798685066205643508aae9b0f05243c687e70fda166c36b889f0e6e1ba43ba835706a2180c30285550aba12242468ce716261fac09587409aef168414a81750b3633dc30185b70aaa13fa6b5ca8f0b8a171c32585a11b220a5c14a80b302ea311c68e825d1ad3168414a81750b36271457b85550dce13fc45a85b719ed348e2cd88670f3221346c4825d138a2bdc2ab86e7116a0f9268ec1491a3a21ba67cc00f06e5339e1c18ce7193d2a3e1638059151e)) (q (ReplayFast.packedGroup 6 0x57c0598df29beb22f43444df3850a36626c6c2af129236326f8c4f70c3d37b614288f69bd315bc2d04cff930a1c9a5ebc1a717ad2fc667f8684868f2b3c5f841738366278c272834705b605ca1c8c00d0721297e52f851a9bc3063c2fd4ddd85fe1fe26ebc3510dca1b9c47c8899133e0a526eac25d0ef936a62538da89b9f05f44b18ae29a170bdc406413f827e0ece1d9827d1a1504fe126812f06a204fc1ab4dcd893e36aa6e3c2fb054d370e4608826975b13045d64db989321f726dac0b305551d8e1b987628b0718c42c18581162116862f785a0946722644518a329b4b094c1a786e50dce23e444c899f119908fe14482e5057606f611f81bc9a4b050c6924d8f84a60d5a6c6c1a70021361e39b8a048a270c54289413f84b62b12097c12f027e197a1d9cd89076535de1938c6c87670ecc14a422b84560d3a6bac13709a935365e3893f1151074e29581d29a7f15e459a4ac784a62b1a5d7c17d175d02ae2eb84970c0a1dec36c876f11f20a5414e80ab04f6033c32c865d0d0a2b142618a66975f22a449f8bae8c5705242cd8497117218ac4844d2381ae260a68ec14900b21f846df8b3f0c522b9a646c0d917390f0e2dc81b71a3a0f0a643c0cd065930162568af497df203418487da96f300e42804b2386162502039c07302412bd6006800f0eb92ade2f885f3001d2a562b48502935f125c4ac47b98be22a5237dc5f3098e192204cc38f034a140a02cc0990df601644d782c5191e1ee46294a318bd233aa4d7c2c5121d1bee04c80590c9e1bec6474879911a16fc44446fb8132193c162852b0f922ca447588788b8312a41c445a185fe187a2cec5e9191914662f882358be60e2204ccb2301321b4432580590f5e1efc29c8059058e166c2d088eb0f76125c302877b0db20a5c14a80cf017a166c16388eb0f76125c30287790e6e1ddc38c87750e3e1dbc36d87890f621edc2cf85a116521ed420b8af5086a134c1bb84bf1a9a1644517857504562adc3d64099964601642e087af135e01643d387bf00b21ef43c487b10f6e166c04c846908d61eec3da8497082e2bd4302813702961dec3bb86d90e322fbc28c409980b21ef412e87890f621edc2cd85a101320e6c3da8417146215742ab8d23052e02cc11a87bb092e2fbc3028af50eee04dc0a587190a332ffc3424235884e317c22984c7071e3124602409984ba01643c487b10f6e16742cd839d01321eec24b86050ede1dec39e86ef0db22f141ab840717de049437d8685072a08d42be85188133166c2d0842711220e0c04c49af8c962c5402c87a70f6a26bc23487bb0bd201642d0825d16f232f446687a5192a1ea24d7c0590c962c543da85e90c4e16846438b79052e233405987a90ade250418a87a51a4e109c62584530566225640b83888b8301643d7852b1646189c28385c1112a01643d387bf00b21e243d887b70b36168412e8b370f6a105c51885550aae157459c8d23135d225602c864b0bd222542e587a70f621e243da84690f762de45f7c5a1052e0a5401180bd17dd348e12e859b0daa227c38c86e90eea33dc5e2840706ae181411b81251b192de612e841716f108ae09b822a987330e43014cf784ba32fa591ccf71645347629789ba99ef016468f8c8e995f0c8c0af4b6b82862b22591c059191e2c8c498846916d52c8e5918059191e20c45b5c52b00b21e9c3db87b10f121f045b587ae991f1f042df87bc9647194c02c87c10b7e1ef43d787890f621edc3d385c516462dae3dd8c8f0f5e097459b8b6b0f69323e2d086eb0daa2f142038297052a2b1405e8d88964701643e085bf0f7a17142e3842709c22c8c6478d2b0b7a17ac2f6860d071225b2647ccd3071e18544b645298b0a139c2944c778ace140a523c0c1148d30161c48bd58be2205a1e1c1b71a5631da0c4c42d03120f0a5b0c04d01d12bd62cd8a8f8ee22812538cc4914cb16f4272836e929f03e44a74a5d86020b9a52cc4ab0c41293e2448a04944b12b42538d7c934b2904437497f86de14024bbc00d035125566708dec87130e3c1c4800f06dd24ee21383a49227003c434c00d0e95210e256856d12bd1fbe27285bc8fab12bc52c43a58bea0e9235ec00f0e4d0e9614485bc81371814657877a8133114c24480b31349017e028825d082e2bd457b40598d7a026c04c83a500be173c48c805912761ee619d8ceb0b6a17c415d845f0c8e09142c3405980b2223443488868d7b1af402f83a519111af63dc86bd00be016445283a519d6173a3dcc05f00b222942fe8099074a173c2d087e5123211ac422883f019229c402884890932293c31087cb025a0c044e646bd80be016404c83a50b9e212c48c846b10e21ee40df86bc8f73016444380c90b421fdc0288a71149e12240968d748e2b0cec602835f01461c342da82bb0476022a386c70d12a91a3e5b0868e8d7b017c1d2805919121fda289c8a5122502661d2805f1912026225ec6210ad6119e2558ad081330e9402f85cd0a6e119c48c85a10faa17f42898099164a12f2289c7eb0f7221aa233c3a500be016448c8d87110d026e1d2805f121d02666c387f080bf144c2fe809b074a1af4327805f1ada24ea02fc46701361af42898a5b074a1fbc50e886b1106193c29c88430aaa157c146880903321c5427f8505018216e427183770fae0d144bb824903ae) (ReplayFast.packedGroup 6 0x57c2f18ddf0dca23e41b18631110615d40f88c250fe107c60a48ddf0dca23e41b18883164e35320ecc02b001226144e88858801300ac3dd81490bfa202469d87170dda1cdc004831d06460c9c192815f051217bc17382e501f207643f88171058e0cfc0fb854d143a032c527886a83b3076438b86e70d8e03fc0a488730f3a05f45638dd91bfe080c06285550866032c04684b3127207c4568400980561eec40487170dca23e469d800902be178c3be86310aea0a464418c25175e1fc2004c2d100561eec14484770fe20b1c19f8939011a0b1c40487170dca23e469d814918b200244ec84cf036e07ce2d38b191105002640487170dce226437288f9029221cc42b879d016e0024148899f09860f62004c8f9101234ec43988570f3a0a540ba817b03e6197400488830af62c642d185e10d06158420a842e88ef202438b86e711321b1c69d887310ae1e740be8afb0af215fc57e8da519ea09ec2608df8872f094c0be8963069903d6210842301e90dae4e883d0805700ac0a4839702be0dac17f83010192386c0648a330932253c3e2436b88ee0c740158149072e057c064858d1c3617bc0648899114628cc57c89c306d62e242448499092a09dc2d385ab0b5a188c3c587d305ca27a42aa81d9004e1ecc2a287108b1b00ac0648e1b005603242c6894f96861c5a2c6c477063a00ac0a4839702be1634354878e8b1b00ac0a4839702be11dc18e88a306d6163420d86a9129d15162bc8544929f17bc064828914ba03e44a7814909b62e6c39d494f8912188c2a688058ada2baa2c6c149072e057c18e8325064e1634354c5ef1c4a2614144894f14b916360a4839702be17bc45180c90bfa2014332828905ca07642c686a90fbe05c4163833f03ee14fc50e8b350696200a354c0c919320604710458d91462e2444c8a350532122424a8b350b4e16ac3118cd70aaa151223bc02b087705240648b9e8457125420a84da83df335c1cf81ef1c0107ce1638533036e09ca0f7c251099610ba09fccdb06aa0e7c261858c81c32d0c65640358986335a015c0350646057c01582ff06021ea43d28d270286126456387a7058e28743da8a0500e728cc398402b8646057c14485ef063a1e243d887b705ce03b40158aa100e61e9469381430932040c35486a7113e1b9c398813f140a1e9c6bd87b480e717bc71280f915e900ae191815f0bde0a2418e82e701da1ea401587a51a4e050c24c81030d4e1b9c12b835680571ea418e832302be0a242f782e50bfa00ac3d382c7067e05c40fb85510b7a11745ae402b8bde0a2418e82e701f203fc07682e503b21e243d887b7051e08ac00980cf01c21d7456381f303de04b40158af500e6022a115c17d04ae08ac20386e50dce11dc3638899040a37fc14a8559177908ae0be8257064a0c9c56287b3119a1b5436482031bfe10ca01ac035087608ac3d646c59a4e2daa115c6c51a7e08ac46086cf11f225c2115c7890f621edc06780bd04561e1c4b8422b84f208aa4b8c5e312e1373e25984ab15e934fe0ba87a71baa15bc447cb390f791b162f188a91a9a1b3c3d388f912e110ee3c487b10f6e1b143d28d27028612645d986e50dce23e435388991146041c14e8297003e169c2d6827b04fa267c318843b0cc613042bc83e307811b1671180358f521b143d280350602223a01ac7a9006a223e44787ac92e32c6431889710f79223e5d787a70bc6095c447877d0dca1ef4597c8f90c6225c62ba8c248d8b349c0a184991b9e1e9c1638a1d1c161ed201ac0350f4a349c24c8bb303cf28cc37340358f52223c373889904ae1e243d887b7006a28cc14b829d04f609f449a81830cc634fa01ac7a90bfa02cc0f3817502fa1e9c29c8171006a12cc2558e0f15e901b627184fe806b17bc31182930ada2bd407c811f0eba00d403685010b7225c20f3c0cf0f121ec43db81e7026e052c1ecc257111e1b9c44c82950f662cbc49a41e78bde0b443c487b106a2375c37286e70dda130447c86c71132228c39b82950b4e16b413d87b30c621b141ec86230aaa095c2bc857f03ce08121ecc7b10f6e122425984ab09b610d457a83d90a7e1c42712c4b30ae715cc3114e23930a27443ae4a35913228d200cc0190192012c0288e2182f2264270fc6590cee015270eca331c371a544c34e198f660a521b5c36b06ce215c4f487b08d471a8c07b4bd38a6e141427f838717a5290e1c18a431bb6114a70bc5b90555385612b877c98ef138c63b4a6b89c6159c53546dd8a5e1402316c65312311476316851c84571bbc36c86dd0455384e50e88189c2328743e84e0f89c6159c27f4d75898635d2115c5e31bbe08ac4544e0d82960d5404b84da9c17095c661ccc3140938263d9817b0529315e4bd845307060e6c62b8c5e9c0f16ec5eb82aa8fab261417e85bb0b6610a41b982e50faa07b40064e0597661f1a701c537132937d60a1849f1be90cb624c814312561694196439f99ae0e7c3184e018c6a18cc2f08cd6961302f45844b4f84ba2d3a6fec57b04ba130c1aa88510dca105c20d84150e7a23e434685a30b0527e612e857b13f20d525c9c821172620626fdc313062a1fe24e8c5ef0602283425584b300ee06944e8800c8267175c24b86050ef61bbc12686d90cbe04cc0554df98d8a1c440f38dfe9bef06841564095812a136a196c5e3065a))) (q (q (ReplayFast.packedGroup 6 0xc74191815f051217bc52e82e501f20e5629b8b590c462f4c259816316061d4c2a88b2c86d736fc40c8dbd12d22812196c1bf1b7e052440d88150f2232b459f86e50dce1bb440c88f911461cdc5d684db09aa103c20a841b1bfa00d44108c030b4a11ac1cc8a7f08690bae01c80dc84170c441a782530f51078e18981e31a91006600487ab03b2006424c87a50626082c5d882c11291082e00487ab03b2006424c87a5062605720ecc31d0646057c14182c105760bec6cc82a702c200dc3ae401980121eac3c487b10f6e006405981d90f4e0b340f187a502860cb426084c3143a1ed4502872f0e761cc447c86ef11460d5466d843d04c20de41cf41e3862637045d841d9803206fc00487ab0bfa0764494831305f6054c0af81e11baa186c44741d98f121ec43db81a30546064c3d48bb10f4a050c1968e0b1bfa1ed458d87bc82bb0a0c16082a8803300243d58019127a1e9a00cc0090f5617f40df801906260c4417d81530f4a1ea40f081430c32382c055cb150f69006649481a703261d72004c0090f5e211400c804794b62122015c0c91712368c2394019808e02ac00488450f5e03240ae820b104e0ca419580190fca1ebc42280ff104e032455986cf0dae1b6c47c89dd11861cdc01581e28033209c13c88450f5e03243ca884103b21f2c6e1813d11c21b5c461801883b305d40be87fd0ade1ebc42280c903b212241d78c7709c60ddc27f843d0a6e1c8441f8707146d05763d7884501920574105c7cb027a12645198aa682bb082c0ae87e4841705f40ec87fd075e26141b541f38ffa15bc2d08dc2808f02ac18e8009108a1ebc0648047091212643e589c30d9e1b5c47c89dd03e61f94105802b858e209c2f185390da208e4423802b171908e627083c30f25082e180820a83e700243d7884513861b5c4ee804709321f2c24480ab0bfa0324416830103e5082e2fe8171019617bc14482e50a9a1aa4163833f03ed07ce149831d0bde08e2023c009015621143d780c9146a1cc43c089c30d9e1b5c36d88c3008e1f9420480ff03c6057441341e39b4610f421b879510762104308832b058e287441f841706f6136c0a3868506961a8432c81e30df9057618081f2808f1ebc06489c30dae230c21b85a9087a1b3c36d8a350f021cc435c86950e7e0c743ca8841161e2e2c3e5820b104e184419586650d0a1bfc37c86a10dfa039c0288047107e0df44c88395166e2cc40ae851d108d082e180820a83e714e42fe85ef02e21d54535819f075e07ca105c5ef0f5e10f41bb820b075e08e6311856d160203e414482e68417159c63b84e318f613f45df8537161a20fa055c00904161ebc42280ab091212643e581d90fca08e44138ab30d9e23e41ec42398fca02ac24c87cb091205d42fe85ef060205c40f9c2eb0c4507660be8d5f047102ae06487951076210451986950e621e040ec87250db22be42d3827b133e18c426181f30afe1f940c080aa86c714e42b78c78847305d42fe81bf02fa1ff4506856f0526369c2f78b01139a288c4ef8239014609d2175c5390ace15b458080f90eaa0bac2dc871d0a010bae2b3856d160203e42f78a0d05d60d8c1208a5c883f14e4707440997161f2a1d7c4b309562c02105c009108a082c3f287af0192270c36b87370d9e23e446181d909321f2c24483d9104e0c0406583af0bfa05c418082c705120cfc1b143d98bc607ca1d7c7af0192270c36b87370d9e23e446181d909321f2c18a84890bde2832105c7af0192270c36b87370d9e23e446181d909321f2c24a848917121b5436489dd0f2a20ec4208b0f006a16942f185df104e2cd418080cb0d0215545ba856f0ffa2efc10541d997121e5441d8841086e16943198631098615fc2bc81d915e220fc26d814706950d8e2f782930ada0ebc58041f38c622c642ba8c25108d00d631880350c65076621b841f0b4a18cc58c846b097e2a34423402b899a0392004c02b00121eec44285d710e6215c3ce865303b207cc148c25d03022bdc4e286e70aae226445a83e519da36220ecc5d710e6215c3ce81d904ba07ce36887f083b32bdc4e286e70aae226445a8cf507c904ce24c8e1c80df1a544f3402b801200ac193832500de03243298a5b10be1e8443d81330da21fd2099c14904ba2bdc4b28c590dce1ba40bc88990d2e02ae5878cf280df194c3db87b10f121efc24b86890ef61bbc36887a7080e02ac0c081328057002421d87bf0bae125c344876f0ef623e4377863116322f142ba87bd184a1e9a004c02b0f760524004806f02be178c1918ddf0dca23e4318857503b21b143eb41d98f7605246ef86e511f20d8c18a8291101101be0a482ff060220243eb8717018219a2004c02b00121f5c03786c502bd01be3eb81530f7605242f781d9063a0a2417380ed03e607f4555898d07b21fc41638a1d10b224e407d8a9d00ae01bc05383c708390f6606088f30dce1a9c0818489081107ce2f7828905ce03b417280c10292202438b8ac70dce1fc435382c702060cfc4f18489052607da0ecc7d7018205245d986e711320a740ec83d90fe21f5c5d986e711321b9447c8d1f03e60a5a1ecc87310ae1e74593888303e337f44fc41d98fae03040a488091a762b1c3f887d717661b9c44c8d1f052e220c2bd8934801300240ec831d06461aa40af41d9801200ac3dd814903b2) (ReplayFast.packedGroup 6 0x1dec35686ef0f6e1e240ba82d1050a0aac15380b305ee0be451d87a90f4a108c0a1886501ee041c352820105d20c941a940198c4e0d24216800900320dac1608627069210b400c800906d60a0c3138349085a006404d80950fea1efc030815f0bc60c8c5e486e50dd223e434b893910de0f6c24a86310aea18cc0a4885f0f4230944448b610b050f6e19185e317921b9447c86310aea052437687370c66217c3d084db083210442c18c25111101863138349085a006404d80950fea00241b587bf07b61f6c34d849900c10f6e17c8d4a80c3026c3138349085a006404a87f500120dac3df8149063a0cfc15d89e3099a054c3ed80c3130e1a5434b86a70dd21ccc083835709b60184124840f01161dcc00841c5861e0a9c2c082a8812b189c1a4842d0032026c3df800906d60f6c0af80950fb6071449c886f00a21b14406830f08e60a1c22d80108d8b052456b8ae288e70c3c15382a9006e37821edc627069210b400c800906d6026c3df81c502920a141ed84990fb60be415382a9006e02cc00889850d8a20321edc627069210b4004801906d6026c3df81c508e60f6a2c0c037172d0f6e3138349085a002400c836b050a026c3df81c502922eb426d88d7101a1a6c12987db195a0be446483da899b0a1417c8b8f054d07161918837050a0c7415d81ab0292189c1a4893910de01440e2825311762032104c2830556069c0c985fa8137125c2eb8627069210b4004801906d6160418e832302be0a1404d882d059a0aec44786050f4a1de40a181df943a1cdc50287b48137189c1a4842d0b02125c2eb800900320dac0a482c10efa136c04d80970dfd026e66a84970292136c5c28327064a175c04d86050ef61dd437786710d961c7c57b8bab17b6094c56286850cf2261c07480c3018e30cc02a8411124e13342ad81df0411026e0a4832302be125c04d893d0fbe28745028802927b0a1417b8c51054e0aa401b8935831e1ce204dc149092e175c3138349126a24e44018051013524e62358a4a926b0c8c0af88d7850a22ee17b81a3054d1bfe30288b715ed160624b85d70c4e0d24216800900320dac37f8789105a1edc16686050ede1dec3ba8779143a23e4377871f0e6e1ed43188e0d069e35dc2ba822f050630943de85811a8e36d41a543db8dd21a5c37388a30dca23e40a4825b07b520b6004801906d61efc3d38497105a0c74191815f05060b0415d86890ef61bbc44787a502860d5c12987a905ee1472447c2f902ba24a40b08bb0905b00643df849700120dac6fa87a5105a0b046fa87930f4920b63df830f0d121ea445a86e715c51e4e14182a702ba064c5d8436b8ca61b441b5477d892e175c3b8436b9046125c3d58149162a0daa390c0d300211c766828e1a8e0f1bbc5ad46ff8bae22e237ec19d12511b8e18e832302be1a0e14185ef05f61a0a28ec15d142224a20b8c13b0ce22b4a00cc1710032147418982fb02a6057c37180958932030c19180948dc7052417d815f06460d44374869717420c4c3718d1f1c2a1f62371c2c105f60c4c2fe87c303c203a430c80510d8f2b842e7469b8932030c04ac1490129147600c81710d36147204acbb3012a149a28ec1490a3a0d42362c25313ad149e37687370292149a34dc31d0646057c14285ef0d070b940ae8929006e058c5ce425b82922c3c12d89d48cd70d5428ec6e90d2e147407246698f861f7c4c2865981a61ce204ac6e90dda1a5c39b809501d518d6130841b0d35178606986e286cf2e8c39d401b86ce006c12e8cd706f201522d4c037173916366e08a61033606543954551898635d449587310a8b228c51c452789b62eb437286e70dd223e4451869707b72eac21e8a3907b60d9c01a451d81660572266c015086502fe1ab88bb020501ae33886ad017e01ac08044cb8506285a1cfc8d501d505c600c8009073e05c41b1832302be11de18082ff0f8e1fe4061894e86c71f840a483630f8e0f6421ac90b06a10d8e3f083011bf6057c2f182570e2e1df43728b2f104105c6004839f0fc20d8c18e832302be0b1c14485ef05ca0cfc4f182e7134605c407d89bf07a635440654363801200641cf87e106c61f1c1ec873b0dde38121ecc49908690d8e0048019073e1f840a4847709120f6439d86ef06aa095c1b187f887b300241cf87e107b21022243c7e10a7a05241b183b50ff2095c1aa86e511f218d42bd81bb10410f660048019073e1f8423b848902921d041dac4bf0fc214e40b8815f06c61fe412b877d10420b1c11c8cee86c706641b141718a7217f40b883b507b111de21a84739b161cea21ac149085f2814204c2c71c250f662f78b590c4612cc5818a6b0ea504fe1aa8261027d0ed62558486873f00640048149037e0e7c6df8357164a1b9437488f90d2e0e6418088d70f8d0e6640c815f0bc60c8c59e846b0c6236dc3198c030aea0e6455c84bf15d1093606186950d2e1a9c45186e9020e10f41ab8351049a2fac01083e304a6313a1cfc01900120e7c3e38149037e12641b58dbf018614dc235866b01ca011434a869711461ccc1da432d80120cb21cfc01900120e7c24483d9063a0c8c0af85ef01960a2452e80f916b10f660df8dbf0292206c40a8791195a2cfc37286e9103223e435d81f11042300c1cc81c70356149c2ba8851099618d21cfc009003205240df836b065a)) (q (ReplayFast.packedGroup 6 0x1ac09f815f0646040458d81cf0fa221bc23983631005073e03082c100a209d209fc06b00c20b0458d813f039e0be4494815d02ea034c505886f0e4e0d8c4c28802839f189c03080190b3604fc08082c10fb60d8c0ec410186920404626836a827f01ac160806116360974141831d057606ac0dc813f05f2057405980d311be1c9a09fc0610032166c03582c116360a0c18e82bb035604fc31487db039e076646b87c4827f097408080c311be21ba035c061003216fc2cd862710f2040409f40618032189c6478551003201643d582c10c4e01840ec854500d50186030801900b21eac16087bf0c4e0a0c647859b02be0c8c1a9836308e61ea2030c01900b21eac16087bf0c4e323c2cd842d05a214bc1a9831d0c5201822a8cd1f0f4d151612e85450f4a0c4c3c945458932050c66143538f4a347c1a987a68a5f0be43c9435384ba236c3bd86ef02860d4a0ecc1d90f5501ae6478b1b0f6901860af87bf0f56073c030806a878f0c0417f87c484230f1c1084173831a05ca293c14b0c69121e162871488ef15e42c54173851605ca11cc52f047111d64c28d84885f0c54712442389c21b72207c53719cd0ff627289e087b70c2c4c74271860e09c21ecc2871a250ed617d8ddc873302f41cac27d052d0d8e12b89c91a6d0d56063805501d10cb62b88569160503de27f8a7b0ae215a4006409f8a720b340ce809f01ee385c4dd4327859a1eaa192c00d0d7909d612e827485af068452640e78d2a039a00dc13b003509d612d86e9069d096e34b86bb16ad093659c8aff0a45082e1268c1e83ef2acc0af41f1806a1f7c3348a4c83df33fc40141e38a5613845e68b3880d70a243d582c100d60a9a0efc55d121906ee68c8aa9179505160a28beb0096265a0c5c1e904e90106021803f0082297c0e541878fbe0c3c01a82a7055e0a1c32c413f8fb204fc17c830f02be202c1918ae3116e34da09fc92902ba064c60b41139b1a2524033410191e622dc46d40bf84ba37542bd87ad017e30ea07bccb7013d03b62488604819737b41008df3006e0dca05fc8bb0abe1ea205cc55f1969026e0ce8bd6811b11d421180f680d70a140ae82bb006e223c06e406385f6342a030c7ad05ee1ea201ac035032a062c0cd872a806b1f7c0d089348037128c061878480330d24313842d001200d43d5814900c2208c00c817500c601ac3f0836317921bb439b842f0912006c2aa86230b6223fa00dc3490c4e10b400480350f56052403080191046018c03587e106c62f243768737085e122400d87c7011a106c1da84d8811b0d24313842d001200d43d5814900c20064411806300d61f841b18bc90dca1bb439b842f091208ac5d688f900361f1c40d88150f2207bc2618741090e206200dc7e10292206c40a8791018612641ec85510e62151400d406b8692189c2168009003200d4030882300c61eac0a4881b102a1e4403587c7011a37ec180817f02ee2f240af86e50dd21bb42f186db11f21a5c39b86310f062eb404d89f70731026e05c8c330cb60b5c11989f0811b00d43138349085a002403088230f5600640318149103620543c88b3f03e220644108c03065a12240dd406b81fe030c24c8e0504b6149a031c7ab0646204403184770fc20b1c191881105120c7415d81b7104215ec4f1833f0bde0c9c19287ab0292206c40a879105ca022c0468e13158a199420b86b300d607f412b81f70b2e14fc3ab8b351b0d01ae3f082c713c61d4c009818680c70c8c408814910361e4403183010f8e030c24c824d01c9018e1918811051217bc18e814905ce0b94076806304a601ac3e380f916b20e54065848907b501ae0a480c3093202fa031c31d064620442f7828905ce03b40df814910361e443fc86a915561f1c6df80c309323264031873b0e6219c435686c111462c3c080843d158a0f8c37b8b6880c7030c64c8499064e0c940a4881b0f2208ac26d841b158a1a1437b867d0ea601ac009872506fa10f200dc1490c6a149c66d866d0cea0d5449584c100c61cbc39d873111f219c4451863101d6006c21e4063829218d42938cdb140a08ac09f87870ce20ff40754035858200640ba8061013600d40318c1501662d0c5e440638f7e1e9c0f187a51766050c24c81df0dd900d620780630069019e39087da80c7026c030801902ea0d242168929182a02cc5e4825b0a4e12244e6811302a500d63d880610f7e1e24207815f0bc6026c00c8175050624a460a89610626082c05987a90f4a1b943738143093223e42f386a7020e018c0338034881f026c030801902ea0a1410082a70f7e0be434d87da86d7194c459409b8032018404d4201850a371a04dc32302be0b04142817505560a9c05982fb05ee0be43df880d02921f6c24c89870d2a1a5c35386e9020e08041ab406180c2189c1a4842d00120dac3d58019058e026c3f043db9032281420b8b4f0e6a15ec5c9436b8c4e0d24216800900c200643d5809b0fc217f431383491b95026e0a484970d121dec3778671179e2bda030c2c10bae00640ba806111720c8c0af828505560256059871c80c3125c2fe801902ea189c1a487890f621a243b787750ef224e447c871f0e6e1ed420c8c1501662e24030815f0646299c24b86890ede23e42eb832309821de439b84190eea1c7c21e83790069018624b86890ef21cdc6ba87750e3e) (ReplayFast.packedGroup 6 0x9360d1892883e334143988c72828b018433e81f10cd20934168814502ba0cc43c7878b130a178233ec24d18ba37043958d410f8919a60598661849a057232ec8b501da228c302860b13622f6c2ec83e10cc1196e2508a4481db176c07645e5930a179231dc8a70bae21ea0eec27f03ba268231ac28712d5179610f87528b5f04b44fb44cf8b5e13fa265c3230763033c0c1829c8647382432e416782ce1ea2043c0c3173d00662728c8c8013002400c86270646021c58d43238012109c00c846d0646189c29b8b15192219d462b8b1d095a129c25886150c1e32845b78d2b102d0eb62368537005d00261a484cb00110c8e3138323003101764c2874a805f0e0c1d883ad01420174017802d188d132e5c88018892314dc58e44238c2e18642074409927e363a191c3490ca62c5215bc24d0f8e0bf43fc424d85f20bdc3e242018bc603bc261899f05a9006612689cb0031078e20b8c308033078c126801900d60b34368819d0402057c03082b71106108c59c8abd0c2e00e415742b782920d2449784cb1a750936191801900d6189c12680610fe211a40a484090fc20164248867502be0e6c2f18ddf0a5613843e486e511f218c415b85e488130934030863b0fe10936191801900d6189c20484690cb6124433a815f0736093440c82790c6a133c3e880b3130509361268bc68cb7102431dc62708d20b0433a87c9073500260308008881301ac19186270c76018412e84170812052442883930af6074c4414009903e0164004463b80c221aa316c447135916362d985eb0bda0402266c17d11e10026313800886470064191815f0c4e1b8c0f18491884e11a414488f709c219a2004c009103d10860608ac683c7189c1a485a903c5082e246820a86a70a0c6ce420b8ac6156c1e041b18bee205a029c4910842266a00cc3530362014c31383490da20b1c3168239110a21e400c40538a72014c31d858c83630d4c03587f50362057c191886f00a22bb20d8c7f510de189c1a4858d0a5606c440e88848363138429581490f4221ec00c805910460b0458e81b1099a1f6c24c820a8b1b189c43c8019110a11a4334424d8dd21bac35d871904990d4e2c6865b0c4e0d2433a8353073519d62138c5f16a611e4335c48319a2334c5384669884e0a241cd8c5f16a611e42fc8cd119a6299232dc4690b1919662fc83888c6b04ec0608ac8849b0974270852b00a2320c0e5817503560932319c05102762922315c8f90c5332745c6458d8c4e0d242c685a980b200222c6c627069220a403586270b1a057c191806110d6207c3f8814906a21ba434b8a01041302cc16082088b1b1634435881f0fe20144160814911ae20241298a488b1b18ac00c458b99ea160e6c480b71569048606a81208b030304478455186da1b3a2a2c6e71791010e021803f074d14be1ff840106d511ce12988b08813097456a8a0719590dae26c8c85074d0d8e2278cd306dd0ace187858c8563334c06d4275855e0a9c143868683c7018440f41d99a02113a0eac5b30bee17e4080c389089d01ae03581d5020222043d341018f5607540ec87bf00b200643dd825d020212b425384b115ea1e942b384e302860d5c37486eb0d761c6470187b519ee15d42bd81e30f79040602c80190f7609741b187bd0f9224c415881430f4a09d45e38bc50f5a0c7414485ef02010ac649887c904ba0d5c13ac6eb0e321ba435d84e10a5609d42ba81e30a4618342b6856705620aca1b1c05900321eec12e857b1baa1eb414485ef04ea1d643778bc506ae0c740a187a502030c041498dd3020109d665f82750b250ace4748af483b307543d581d906c60aca043c531010d0d8e2fe862706920d4e3298930856717f4313834905661ed432989da8567016400c87bb0c4e0e741cd842711ca2d4c24182b30b7a11e42728c9684eb1ed42aa840e83b317f40ea86270692292a0eac7ab00b200646b3416785120bf455181019b262bd205fc0d50eb901ae160806b00c21eec6b687a680d7018403587bb0f7e02fc41887bc817f0a0c12e8469084e348c3d28143125e1eb41008df311ee17bc0b38c8c80d701ac3de85fd0c4e0d24080406b850602fa030c1d906a601ac03080190b7e208413a82c7036e10242998c25082e15d40a488510492095c6e881d51a621fe213ac06b003216fc410827500c10d4e657806b003201642df882106a60b1c31d8d1a86a7018400c805900d616fc41082759a3a2cdc40c41d980b200620e7c4891419032e15f82a7055225342d4406b819601ac03080190b3e16fc37181cf0626026c49441cf858205240e78b1b1a3e1fac3e18417168e12644a141cf82920b043f987d90996287424c880b1c1621b209fc00d001e2e72070cb7914f5032e030825d00d60064160859f0b7e032c0af832301c22c6c09f8149195a1b9c4518b470fa20c4c335413f80d60184065815f0646073a070cb3f165221b2065c2c104ba06fc17d8df3016603842708949019503862f7823f063a0382035c6270692006402c85bf00d6208409f87e10ca633ba09fc01900d616fc02c88211046097409f815f06460d3c1b186e70ff222d46ac85551ae62ce209fc06b0032016403081bf0c4e16fc41088071a3a2062035c62706920b0403581018ca6243a035c06b003216fc313834910521fca035c0190c4e0b04141859b00c2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x199c005842d02661f343c581491792032c37386e90dda0d0444c86970e6e19140c38399138603ac25f83c7030605ec0498741072e387a099c07500c2019c333800b01d2057c5aa8ab281d30c041a082890441032e0058c6302bd01d6033864b00ea07c204fc5950aea331203ac06700ea192c030800b02920d240a980670cce17f421688b306a21bb439b809f05f6322c3e181e1164a12243e884d50a6212fc6b0409f8c42046c24484b7140a11e43e885311ac101d6033864b05060c4c0308667124a187c08d84ab027e08242a486410b7a1164499406f897e078a033c00b00ce01bc21d882280df019c52d800b103620540a4849711720d442ec85db0dce1bb445a8d0513621cdc30580c707c2136c32b86f3082e0df2033c06f0fb60a0c16081c5101a019c005825302920d34374869701d20144455406780de0b043fa8a1d033a027c60a81b300cd01be147800b00de052424b88b906a21774373825d02be341448680b30abe0adc0ae406f80de1f0c166800b1c22052424b8435140901be005806f05f2057c2ee88b880df002c0ae80b31a0a1512031c8bd0c05006e1418a02801701840058063003622340658825019201d430b8667063a01bc44c8a3315662be441c82770a9a36e46c98dd31af9032e030800b0036223403180750c2a185c333831d085a0d2409980ff02a60a0c34180cb03c104ce03080630016006c44680750c2e199c18e87dd05060b04494815d057605842b14075803601840dd88250192002c4468667026601d4311413380c2002c0a4801b111a2094064817102661f720ddc06300360184005888d063a0d2414182c1057606ec30c89290bc205720ddc2c1111a1a0c333842d0c460c4c0a981e113c6225c3a18c15007214e4282406380360184005888d0cce018c41280c900de22645198ab30912126441c862106021f720b8c301062a20e4407825716d9018e030801b001622343338283126622cc22e85bd09d6006c030800b111a199c499846b10e2052430f861d062612243ee81710e76281200dc14900c6006c0dd815e8037018418e80630192006c33381490c960a241108645097e087c1e3849914661cc426a421f80360c7403086670c960a2411083010292191425f806301922b1c43e85ad190e1b443e140758912387200dc1490016018c064807516e2006a026c741009a090a03ac14900ea018c064827716e501d6005814900c603240dd883700ea0d543ed8695093228ca0ddc0c916e101d60a4800b063a0d5434a86971132228c3748af906ae1c5c2d6824904ba20344f487f505fa3154550875f06ee015c10f82e505ce06ec10b810900e90d5606480e48637106c26d4187830e1882174c5751561090e41e84c48443190c3108aa50413046c30f8547027d025e2a782430b0d018e03180970c9607c636887e1164a2d4204bc31d012d061e08d8aa5096d025e03086670c9619f2031c00b1046018c2d8800b063a0b040c382c113c635740088c1500ce00e4626850080c7002c411806305a20c741a482c1012e061e3fa8b25165221ba04bc28305820aec04b89e3068a1a6c008808b0fb60c6c6268d52812f05745c3892880c7002c00d806310220c7400588230c96191425f84c7012e0c041da87c70e2e242c47e40978c96340c30f8a991605018e0af82850016006c18e806305f6192c04b406380160c740a4818700c60be438b8b810fb5061e14282e502ba24a401b81630021051624c8102812f0b94322864302361884263854f001e1f8a00dc5e90bea20da005c01b0016018452d88248037296c005801b0bea175440d87911022052424b831f06422424302877b0ef21bbc338873709b605240308357012e0ba439480e501d2131406388d10742302446a401b94b6006a03ac075153a087c1f787728037002c24b81490f22006c2ee8c090c0a1dec3bc86ef0ce21cdc57b84071a1a281433c8355130d006e0af800b092e052440d831d00c2051425f812b0c92006c1ab86e7116a19740768d06828b125c0a48cd503e21cec39880c30dde22d43e38af70e2e182c1248dbf0ff20adc2aa85e4812b36ac37340338eea2c4a00dc00b063a006c14482571b7e1fe415b82c7143226345508586801705140af800b0baa00cc6048149092e18143bc8737140a2e443f54033833a025460a400b828a057c18f8321001601840af85dd0292125c30289090eea1de438f8737092e0b0443f87a30bfa0d2449c88710832199439684c504122e22009c5390fed002e0a2815f06420c7c18e8c0902be061c0fe82c1050610b41a480351252305418780b301ba05240a980130066002c3f687c31a0a355c607869508360e7a005c00b143a0d14045826d0ee610741f783c90441061e0af85dd0bfa10b41a48187063614720c3c2c10d36061c0a484971212095c2af8605097e1ddc324871916651a962358b1c8d370b0414189e3173a158c0cd8c148cfb191422f8932828b0c740a28403029219f43e980c303e119f6030887f0bea0a1417c82e50292100c0f880b3055a058c0d38b9c8cd3034c6fb456381a62e72250c4a10ac505160a481448cc3034c3a145e1806e05843a14207840e081400f8068828b05142f0855f1b91158e2b1860a8bc3095c0a2c1450037006c2d28bf6828b051411683570dce19840598d04828b19a40a2812b03e1) (ReplayFast.packedGroup 6 0x2b4a18cc8a3116a2aea18bc5f505ca025c32141d18292074216dc6870fad0ade4c287a88567129c6024273860e2eea136c2fd119607a419a42658506098615f8988848714e454b42418486090441f828f04c218740fa8da9096231dc3e5831702ea066409e87e500a223c2130c61b0ace15b45808429145109061c182410b6216cc2f58bc31b5215b422a810f0a050906147824304820c5c2588c90848315bc30e8da9046b138c70142338b1237a43e587fd018205f414e86d514420884659883e84431ff45df8b628437002410ac88700161f020fac0c90182211425887ca82cb0b6c12081f4825718c4095862e821f043c11a87e50362204c059817519660a7441f86d514420982087c2350fca06c440980b302ea0a7436a8a21021e098441f410f816605940d8881302ea0a7444f8775006e108c424840b1096043c08b80da821f00dc64f840f06e6086c06d81630632043c400420986520b4c119863082cb099441f853704da05940b184e504ca20fc4ca8555042a08242b3856d044108560d88813016605d4424829d113e1dd44d483d5042909b601b875484cb06c440980b302ea0a7436a8a21046a1f94130c03702ea1ebc3aa8b0d03222efa121c6210c3e046c2538567160108d601b818d0ea908864748b00842b212c3cb8826841316c42f585ed07122c04256856d0b1a13f42e18624836300dc0c98754832b0ddc04fc46919a1024e00486510ff900d601a8bba812311545ea82350b7901be213806e80eb0a0c5ce406f8506035c5ea84690369019e14182bd057500ce019809f0032002c3f8806706221f8417f815f04f2189c32585130f8604ec52340678c9617a4681861f0c4215ac253821880ab066420f40338032027c3258033009b0b1c48c40338c9617a4313800b10e61e7401987d7027601540af8067103e349c66088c116da21ac44f8251009a1ba456f40678c9617a41888dad1a06187c310856b01262b4202ac00b0bd2192c17f85a11a0618842b5806715a100ce18a842f097a187a00cc0550032057c0ca87f5013e00cc3e1849f00de1f8406081e280df127c234878d0fce1fb414182c103460aac59487c901661fac1cd8c5f012201ba019c19500aa05243fa8469084e00640af878d0fce1fb404f81fd06a61f841048321006602cc0da84530be225bc40b401f8512261417e8aa306c612bc3f14019832a1fd42fa814900aa109c1d2846905120b443c687e70fda189c04f8019036213943f082210f86030424f80751b561b9c3988af7003e08543bd812b0c16163c26b4221836a035439c4019850a00643b0421f895234820dac4530b821142036c56900d9065e0cc889b06ea25fa0cac9cb00a904a60fe82b280ab027c00587f1110a04a40598195103e349c00587f1058e027c0ca881f0fae01540af800b0fe20b1c42b879d013e07f40a48209063a278c42c819701160b1c1104197858e09940da8c4080ab0a241a0833f130a0bf46c9808b00aa21620cac1951829015603b819704da213c02a885d07e61d92094c00b110a027c00587f10252215c3ce887303fa052410f82c702be0d0419f89e301162164110c5391aa5087e1048321006504a6005881f18ba057c61781290fad024609d832101ca1a5434b86a7116a1ba404841298276002c16688570f3a21cc50e886b093e281439d87310dde1ab445a8adf0123181c1ab404d84f2052446088e10dae1cdc502848f0099007e11680c10db21ab414e8297128a219413d801f012204a4679421584a2098419840339182078c5b6889f09361234019420984f217741a886e50dce1b6c44c82d305aa230445481590152031432a41c58712140a04fc09f0412192c0e287c30fbe07c43fa41c593960712104c1c5013e246423482c70f861f7c09d82090fea17a412b87170dd61c644ed81d10fd508260e28919058e0b043f087df0f1a1f9c3f68170838b002c3f881c5013e002c3eb8809110a07c624f808683c7256446288c083a3105c5488cc4839f06340e840878abe021c38b418794ea1f4204fc00b030e07143f887df096217a4325861d0aaa002c3f888430ace086412b8429193e1fac0a48717082e027c37541c58c961b420c3c00b030e1f7c1638d6d1011061e0c387f50abe002c3f8878d0fce1fb438b86e7116a182c24481710fc20b0406b8e07038a146422a41c585820a0c06b82ab1c0e16f42798454830f272c0c341bb882e095c6348716830f002c442800b10ae1e744398349030e05c440f4187858e14e4141819d068a305413981b30d0d060e38885db07c905c62af82570e2e271437385a70bb6226445a8297018a05c204fc719013d05c668486030c16169c24d8711052e02dc191413389562c0a065c0d30e5502566358502812711e46b0406786822a9202bc9070879015602b81970079002e0338061001605241a886e700aa1fdc04988250192296c1cb80cb1466223440785ef05fe073a049c06700c201543fb8b25172221c202ac06100ce052400583510dd21a5c0df8093111a01543ee809513ce209202ac14900160d44376873704561ba434b86e711461a9c0618499020e03ac2938a05087a005402a86770de20df204ac2cd06260852049c06100ce0d242fe8a5b0ca6322c4124087916e182a03ac09506a1019e033813b0016021a033c0670c9601d4064806100ce)) (q (ReplayFast.packedGroup 6 0xcc42c818907aa1d8c23680db0e4e2b340288149099a1caa072c64b0bd203920c4c3d1016603040c48762812f141c04b405d874201721f9c3f300b90c5e28383168b5b141c57245a9943201722d0cd1b00b908e611c805c847f141c11f41d383a601721e1c3c300b9163e3dc805c8a5314a402e41bd8a0e06f2292c52500b916266d6805c8b0f2af402e45859a3e017219ec5070679160628387228aff2ab402e457992da01722b1cb1b00b9154e663805c8a9f1f2402e453b9672017229ac55300b914ce58f805c8a63298c02e452d8a5a0172295c93100b906e60dc805c8a47161402e44e989d201720dbc1b700b91486295805c89eb14cc02e44f18a6a0172273c53100b913862838586897b148c02e44b38a42017222ec4e700b91166270805c8737141c1cd443f921e017220ec28505de1db21a6c1a309c62a52100c5dd0d3105c60be8cb080bb01743de40e599d6314a02ec0e5108e05c402e84890402208443b885b0f3e002421f84f111161b9c3258899116a2224305858b0aba155c30285db0e2103961a6888302e2017424480e5016612f4444864f11161a243bc8737083a11b42138c56883b0174244839b10da327468740e5869a220c0b8805d091208044108651111236ac0f18695106a0b1419980e5027a1f6425782f314ee117411f434d82e20804410800b14b6211c328888883ab16e46c941cf86660a241724171869a01742448201104207544448a5b110605c43ec80c1027a073c6d582cf0d2a1fcc4fb84b282e301740ea88890402208452d8883069a12bc1628201104221dc42d879f108e05c4004843f09e2202c44586e708b2107441a44bd8402208406080c90a9d07560ea82c50699075602e82011042211c005888309621f6406081d5096732cc436434d897a0d343ec813d04022084060805d091228cc3988a050a750d3627a888900ba12c425584b311060d34489800b108e0c344a9454f910612c43ec453b93fe21b20e7c05d0912080441080c1039d13d6100882114b612f648c888288b3177444c88b5072a2554454405d80ba1ef422c88890402208452d853a88b31164328864b0979116602e853b040220843de80c90016211c27a883515661b5c4ee854f08d621b42b187f313fa11643ec456380161ac4423454f8f7a153c441800b18fe211a2a7c05d12f5153648b8a048a9309e437786d9178a0e6414a8321068d151618a88ec86ff0dfc01280270535149e190831f17e2256228ec25d13e9037e215835c80bb080402e88830f7a037c00588470a3a1164444451d80ba220c3de820114b62082084c10904d91466162868e80a7176c029443b8abe33ea145c4e504130a2c2de405d88d20804410805d106a09e4059843b108e0a5c36786d70db623e44ee8709041213ce3278c5284131ef42348201104209e402c888b0bc608243c188e3161e2afc56a8c9110d910ee05980091116080441087bd141210ea278cb5b087d1166186865108b218820eac847087e23cc4e98a0080bb0804410805d1016146444487bd10ee216c3cf8171108e075417984f283ab0754278874a83ab0b1419989e3047e11a40ea45198f7a017440580b30402208427a884702922b1c21f44f58bde0bd4328862080bb080402e84f381b613c601c809e839f08044108847087e36ac37388f280bb035402e41b38366073a276c8cb04da07a4085822289ab09e416c43478a220d1a250c2850efd1166312856d0699038615782a70b7203821a6c5ed0bd6244a195c0d9055d0aa624c8a2a812b10a4222809484030b041418201054e0aa401b89490e950806250888308b20bbc1828307060620d43ec888910160804440846b10da303c3de42018bba216c3cf87f3069a08f44458bfd04aa157c60e8c390afe1dbc2bc86db11f2179c578832b04010d363f9846b069a21b2250c2c109420c1c42380091116192c48c44a19396128225ec88b0012211a250c8890942211c18283030fb2202c3de82c10abe355421c886c89431fcc4448009111601bc3ec82c104ba127c0a18357121a1b9c2af88b51016295446b8834824301dc090448f8c9e191208ec2fd04da047222ec5f90bee244a22cc84700161ef2223c293071e26dc006443f801200cc445443b80661ef221ac5370f35107e6358bd0812b16dc04a8372883b261417e834105122a8c6c98868841718141058602883304f42c0440b870631c21cac0b707290fce27089ea82ff342425080ed0e2105de0bb817f1141076e24f833481df178c16a89a101de03c40ed43e58bd2262a1eac00f001a0dbc1b9844e876b002c0198887009a1fda119c627046506be2be81af0a3502461da864b012224cc40943b587aa14ac29b83b487ab25cc1ea83a107690f561ea85b709c636a464f43d5870626544ab8567021e36a422b43a188d2109c49884e10a5619d41d086530b7a34ac669838f0c2a13f21e3c5710ad22c020e3c17d038d0e861d0893113b60ed61cd86748743194c307858c873f192c1aa4241894618043bc80c3118610f2119c46906a9024632587af0bd21b443f2823304820e3c624809112e613b427a85bd0882257a048c64b0896111c21f809109e2257a063c0c715950e5e16387e486ab16a4425435385f21f2a1a8c5f70cb10d3620b8c1c868b097c127891a866b157c30543298186128c18c813d0d2a) (ReplayFast.packedGroup 6 0x21cc24b8bdd0e6222d453980bb00fe173205dc07d10e6015443d85130f6d020629b8a1b00ff02ec1b5407d88d21edc03e88810fd901f603e81c110ce01440e088670176206c02a887b080610041ff852f074e05242a98c9b108101f63db807d0a4202ec40d846911d6168416587ed076a210203ec59b0176206c02a887b077e0ef41db808100fe01f420185bf10fe11a4037823d17f23494420427188d22c720e0c4270176206c1c18537165231c406c82a3123a1c3a0cdc2c10ac5017623c8481089d01560e0805510360174211884104e21c3c0e080551036108c420830700ba066c5dd442380ba002443f85e10f6d01763f6805d0382100428d8423108219444ff87b710ce2b54380870511f21d440e080551036100c20283ff171a164443f85551369108e0e0851b080a0ffc004825d10fe165c58b84228a3701541b5c2c1103501760e085a30b3601743a287090e7e228c02a881b06d621fc16084238c9610041ff89ff10ce10465f387b686d716942ea81c100aa206c00485e3108220bc32882cb136637cc48c8489016610dc43941c18f6e02ec40d8411060e21041df807d010201fc1db83bd06262fe409d836b10fe17840e087ec88230dac43f85e90176206c1418423082221cc22c88ee88470dac43f85e90176206c4208b67057a1c321b5c42310ce02ec40d840308020ffc0048841060e194416585890fda1edc0288c1306d60924096836489eb2a041af44e78ca210fa211c4f510820024273887f12e61edc236842289eb02ec40d84e7141d0e8632783a085af193c16b44878c9e121a104c5fd04110a461fb8c928177015429080bb0f6e0a44420800b0cde21ca148c2c50a3502ee28d82c500b21edc295887b0a2621cc28d85c509ea1fb4201840507fe210412e8b5b01761bac43387191a9e0a422a9c403080a1c0438288f90e6635942c68b848a37015429080590f6e154c295887b0a26146a2a9c055087d13d602a84f50aa621ec10485ab0f6d082653e8a15041116ae0df82cf10820024019887e8aa70b1c02a80590f6e154c307851310e516360a4887f0c9e210228dc8eb10e5144e2fe800b092e21045ee864f0e5e21fc47c863a838309746408ba480ab1edc0e0884100aa00cc1dac25d16b6319c5d241c18f6e0704201840508020ffc02c858d0fda144c4338051074e1c0439e88f90a3635940d583b510fd144e0e085370b5621cc16285128b570b1466f4513880610141ff8059092e11ac2e9864f0a25163629c858d10e60b3c475458d859e100c20283ff00b2125c29c8c070a2721fc2eb892c838321ec0e088730a261fb43db800b16f62102289c58d1ade144a2c6c40107fe016443387b700a20e9c380870b0e7a1b6402e85ab15f1144e20888408383144c39a87190e661c14397873d10f614ac02c8469080a10041ff85cb0a36276c29c88670fda165c0e083a68a2721ec5c2852b0a261f4c09e87b68a57194432580548a27100c1ff84d309122e14289884102921eda289c97908e711a42c64423801621ca208c00b0f6d0ed632782c50676314c15d85b519d5017620084050a29015602e8055041214842fe881d04350e9613b82790b7a17e40af420980aa017410d820906ab11a4295420980ba002444680550436109c45282090012086c23484270a421d0c669838f0c2a15e2148c38308da380c67184e51942039202ac05d0012086c148887100aa0a3c32988a508da108c11a83550c2a15b464f842907a90d5611a83830a6e11b42078ce311da12b42538b6e852301741ce839b074a086a119c4110936136a0ddc17d08e5015602e800904361f04659887100aa22340a488630f4621fc20b81bb0466014412e88b115ee0a4437585ff186908ce02e8009076a1f020ddc1490a9a09744f740558012052445281bb0fba08cc407856f1896187424484ad0a9a35f412e80550fed08ce060814900122b1c1da41bb914a144c258880f0c3a15540dd405d8466194c1aa8cb30bce017232ec469012108ce1aa884b0466024218bc2f1062d0b5e2908b7e83db036416b41cf83da17dc0e74659956a36240678e188c630bc446582671b29183e27a88ea8c0f15541bb8242806b07f4181803489430b0c1ae431785120d0418b422583da15a41124337850631d216fc46103a508362828ca11b2d058e16585d50bba057c17782df066e12841af864302c6083453645a1859a1682225c44b0555179e1cd83a48bcb148458e45e1837e00ca158c2b108a105b60b682ba83bb0774077420989d208222ecc98105cd17062b3895e838f09540e34381870214dc27e42358ace08d22bfc2cf0aa5141e0be8def00a21b545108b0a899b0e6c62f401f8faa007a1f6ca05190a2b521d2c4690ce908ee1b0823b13710b860f589851a510b7e1428a12842311642908500821b0bf41f683f700ee043413383f9044e0b740f482e105be0844045438b871637121d0c5c30afd06263ae80e5801621640c4801106e60dbc00487430742039425880db18f90e86004874303120e84008418980121d0c005885903121d4c2fe83c506de0f3c03784bb013d0626005885908d200243a1800b10b20dcc1ba83c506de0f3c1e8845307aa02cc24481e303110e862f4807483130e9456c40e58bd20f141e783d101ca0a0c09f40e58bfa0f141e783d10ea6192c07287550016))) (q (q (ReplayFast.packedGroup 6 0x141a0abcb0d027322bc56a407b80f60fd408f40ef96b61eea020c04100971974422404190261ebc216839f162a20fc020856f0ffa2a6c28383968083003c020839f0c3a012c0fa87ae80970b1c3f28041073e012c007861f01de1f2c18a83010ffa2efc0af817d139e1b5451085cb039a14dc59d87ae81df01041cf804b108a0b1c3f280ef0dae27742e585370271012e0078041073e18742448845058e1f942e4804b075e1f2c0668a330d2a11ac09cc83f022b23ec3d740ef9bde07ca025c39f0792138c58a84ce8083003c04885c70b9218743168da8801f17f4452804b0012003c0ce8539076e0b1c104400f809617b42f58041034e064c00783c50431003e4528009009601040c98b49009601040c981570346069c00783b5114a17b42f585d50b6a19444ae82cb060e10fc31283c515d61c9c12a80dd0af6045465f836117721d32020c8a500120ed4020881f0fe221141b283b5001e17f445280091a5e21142f585ed15a235c43eb818310d616c427e83f115de1eec69385071011010602080ef00960694452800916c903be02580410322055c00785ed0bd61944077813902c208620abc00f009616c429b8db2827303bc020804b034a06440ba875d0bde057c13c80c905321b5c4ee80b10e4d03be007865117821f840c18d7110321f1c52087aa80832294004800f009617b42f585fd0382060c020893710261fe43f08d710f8e2dfc40c852104aa2e643d540418bd617b402581c103062294004800f0b6204e46d884fd00820e043f24041830614841da88a500120e7c2f7815f001e012c0ba85d50b6a35c414d82c500821ed43d4827904aa15ec65f87590db222b2020c27901920a6436786d70daa1b6c4ee8a210082200c3e881c7035606b40774041819209e414c86d514421b5c4ee8051039206ac0d6804102ad0a6e20087ea82730ed44528009073e17ac2f6804b0382060c00781390fca05863f58d71080104e602583b5114a00241cf85ef02be09e42f585ed0382060c007817502721ff46b887c5019a0a6c36b89dd02af1f14066880301621ea209cc04b02c2055c1da88a500120e7c2f7815f04f217ac2f681c10306003c0ba85b5070235c428987d1019a0a6c36786d70daa1b6c4ee8a210f6a0b14077c84d0f32095409c82bb0e2603ba289c00f076a2294004839f1ae2012c0b081570bde057c0ba85d50b6a0104027c2c509cd01064e786d5144209e402c86cf06da1b6c13c805904aa2c342bd8041039a1e940278049058a0aec077c31d01dd0e0645280090bde057c13c804b02ea2efc41f83910f5d060e00785b10701015602a81828417015410544ff80aa152227bc0550a4d0d1e02a834682ff01540bf434580aa0d12077c05501dd05de02a817689030154450402b80aa00aa097c055025d098e02a826288e701546c1443380aa333a211c05519e5106602a8432869701541a5441180aa1a32032c05500c9101602a891a8807015432b43ff80aa1bd21e0c05507810efe02a8664871b0154342408380aa020a1b7c0550cd90cc602a871083bb015432f41a980aa28f2030c0550661003e2f585ed114a012c27b856d001a003c1da8ad100c21d540d48a0f16b106a602585ed0bd615b4006800f114a0ed456880610eaa15bc306828f0d6206a2025c5ed0bd617bc2d8815f071a09e41df81dd009615b42b7800f001a0864575836f02fa095428085370e4e2b741c8c0c9194e0a6a025c3b5114a00241c6839f009617b42f585b10a0613fc312853707e20e421cfc651073d077602588a500120ed42f685eb0b6217f45688d2f1245012e1df838d114a00241da85b10c2613fc02583651089012e02a85b10c2613fc29b83bf0bde057c1c68279114a00242da83ff0f32213441f87eb061a0c2c3e88803019a05f412a87b505361b3c36a8a8b0db628840d581cd0e26012c16289fb03b90ffe1c683bf114a00241ff87e5061a10063e180730f4d0ffe1c685b10c26140c1bb85ef02be229400483ff08021ebc3e58637062a1ae41104401861a0c2c3d287c50c6e05f412a86b916190ffe1bb8279019a23740668ada877f2dec1df4073819a105c24c807305510efe45280090bda17ac2d883be871b229400485ed0bd616d42d885fd071a0edc49083bf960214e44f243b7926e1ac4409438d876e229400483b50bda17ac2d88929182a184c18383130a062c041c680dc876f229400483b50bda17ac2d885fd126e207c5ac8b0310261f846b8850309fe14dc29087c707e220644f9857b0ff209545ca87aa876b17b42f585b107120edc1da84ad08e50ed62f585ed07120efc00783b4877f17b42f585b3006e00342568454877b003c0068188876f140c2b6800f001a0ed60c486b50ea9036e07f80da86d7155461e436586ca17b42f585b115a21fc42b686510a6e35c443587d700a2349c283880913e60fc4281817508310d963dd85ed0bd60e24159809e8383003c4bb40bb84ce0d92040c07f0176034c0408754817701fc069800b0eba02060c78c2680ff1ea400587fc80fb15f4125859680ab01f4439805510f61014040886700fe02ec0e084970a722f743f6872f0e6a23e438c863b10fe193c67b884083830204433807d10e6015443d840107fe1b443f6849717ba1ccc38284108177166c02a887b00fa21cc24b877117b901fe02a887b00fa) (ReplayFast.packedGroup 6 0x1fa057c0af08490b26164881300122094190864b1046206429b87ab0016207c18d83ad19221224043807f0706109c6388dbf15ee1b9c45a860b0aaa14146508a268643276c40c42e7893e0b9a18dc53d0bc20c9c2e8430180161eaa04bc09705d90ba61a182e485cf050c48642c9903214dc43a401b803601fa15bc30b00fd0a4e14984da85431304666429388e21362139c3bf155d042612c89aa807700ec422830d0bfa34bc007820d1ba601ec23340df8666037a03dc5eb12a500ee01d830d0cb900ee01d84b100f5029e00788ed0962374c06b8109014e13ec46982870ec503f65608b0c814f12c42238293136e33e422a407b8ca2083201dc03b102612c410680a7012100ee25880d714ae035c48f803b09f623b201dc03b096216cc2f785ed01fa01ea136c49f145509161c280d908a5052e0a5831a8477376c156420d801e18820efc23b06bd016e0db84f100b507661f083dd075107462c188a8836b129424983b319c20cc20d4c4e5127505a629b846d086a290c1508cde8197162c67080550936077a049c5210a6501fe0658093101a1ea43ff878f03521ff403f865302d220243ef8b5b0dce226445a81b5093e126c3e2806f0ff2162c6708054836b06a43fe87a902d21f7c5ad86ed0e6e1b9c45a807f10120524049880d140a182c401855508da14dc7018383163a083467141a9858a06a44048439035220240e882c50196193c113839b08d2109c4758c5f09920f4c241805d150606d438d81d8844f0b1410fc52111d507460d48809058a024c40687a90f8a127c09e84391006105c5028d550e5e1ccc2aa88f90e0a07442c285210af21f7c1bb8c6e83a3024c40680cb0c9e203c2eb839b0c5106a6049880d0196193c40785d7058a125c30287790e6e06a40e88b2910050746049880d0f52302c5f041a9812620343d48a5b0ff1032e0e887fd058a032c4ff8802819707443fe80cb0d621f7a065c1d10ffa024c40687a9043e089c0658be905de303c3fd40cb83a21ff410f82cb048a089c21f837906f609b43d48417183225240d482a901961f120d4c093101a125c0e887fd0f521ffc3c7872f0e621cf44518d151b462e2421b85570352167c24081ad0a2e15ec243880e84db087c0e887fd05961ea411380b3051e030c60d8c18848b07443fe821f05960a3c3d48051082e024c40683a90e061c144518733044e0aa46cd8c1b0166306210fc7a9012620343fc821f14b62022113c809043f074467887fc83a31ea4004800b02d2203c40487df043e089c028825d029229d40e885550b6217c42f9838911ce140a10fc7a9001609b440440938bfa024c10f807f10120914136ccb3100509163d4821f0ffa05a43ef85fd01260024452880f177e0744113c7070eb1087e2fe80930d621f7c2fe8093043e1f143d482c516fe14dc40189191482202210fc00f061a187c31084ab043d089600783071be209ca10fc5671009084e20b8cbf05d2134a0f9c143140905be19d848f0c8e16d42f884e1048a0aea049c80d012634f20b4c0090bc2203a0b2c61b0bd6163c29185350c8205940b7853102d2118c294405b85862a04215805a839f175c69a418b8ca2173a0bfc3d1079e0f1425d83d4823b128c18c40a1916a07cc0bf400d85fa0e3c03b803d043e089400685710716288c4ef80a10315046612385ac817f1eb43d282b7017d043608682ef06a5043661f88268213036422340f981b20f12053c5c30b8e082201bc9490cc21d0c0d38a3e805b0bc40e782f1021a099c08c8109005a35f42fc80f9023a01c403b87e90bb100b64c280790e8600dc1fc802d044e07a41f780a701150466086898508ea09b40858cbb0c61043608683f70f9e35f2086c10d05e2099c164410d8666043417882e304260462086c0f9021a35f208cc2f104ce13b408c410d930a04343a14119930a046401b8742859326145d3822683ff068c007856f062207fc3118a25069a113431a874282e7148422c84bc806b03043e04027912e0afc3e080270016221c1738349066e03640b980e4804f212c01382c9006a2232164c84b0592379a01ac7dd109606fc1808035101d0c063e0855f1aaa287c43842c985920c1c173c94d112e0cac3a14027860a0b244a688970cc228fa012c027004a0a720f9c3990995028e1af80a306c1060e0f9884505820b9c3eb88b30a6e21ac0c188090f762c84183888505d7157c6aa42e7860a34e44a4868683e722cc29b886b0306202436887f104aa1eec02881f30dd21c5c3dd425b8dde2fd43dd41519326240459e40f38bc21eea078c0f101e61202051c0a302a109361908c6c8307060c2aa825b108a093418787d719161fc412e88b30a6e21ac31987ba84b7068c18182cb1426096c13a85b905d6140a12dcaf304b60aba0fac3111221060e0c188850582259c42c831103e9060e0c1884506060b2c579885903eb0684494418383ea060c41985dd0c061dec3778c2f0fae1eec2f088f30fe1060e0c1884506660bdc15e826706bd060e0fa85f5030629ba0fac009110d060e0c181f50537221c00488448307060c14282f7083a0ccc17385f9099107d66b1863f03e9096e0d0885883eb0bdc2fa828505ce060e242818301f507ce160825a83930c2428c41c78bba18220e0c0330f75060e4c282fd050a19a442c415782fa09540ab41618182)) (q (ReplayFast.packedGroup 6 0x33a2117c7a7060e0bd4185830d0f561eb403f87a502fa095448c81918f6a349c6758a690f821b542bd8719197d028e2e685370f6a003c10287a70322083403d81990236187c3dd8dcf15ea01fc2aa84eb0f4a11ec12a8b4d0b7a1ebc15c80a284170c4403f4205858e08143e0864b191108160048b7b0f5d080e203824d08e609440ee41ad8f8200243d7405b80b606b20f6c2c1087d07ae2aa855f17be140a0d7c96700fd068e506807e8323083403d82b282df00243e0401983221ebc24f87bb03461ed400c87a702de07cc20b82570e6229e403f86071361068e6bd80190f4d064600c89cb0f4d006624f87af028609740b787bb003211b40c8416f82860d5c37388b503b601fc24f860b0aaa26643768737114632f45fe88db140a04cc0af85a50f6a068c3b08537150e141200cc7af028609741ab86e7116a076c03f849f0c16155437687370dd61c6437486bb00121f042fe816f0f6a14dc1c1840f19c600640598dab026505be1ce8417197e135c2ba84bf11ca0e6c0b741918a9a1ed209bc599045e1642034c57b082e105439e88f9054201a431785a30bbe14541ff8c5a80d315ec20b841b082a130c20884dd16220da40d740618abe30aa01fc4291121005e0c8807e802b30844544007803201fa001c4e906e90006288817d04a6001c00088a9175e23140014007807e094c57b8511069e27d40be8231000e1ddc36a8d091bde0a5400b827d04f62664246849b0f621202003c03f02fa1b241018205002a0fa42ad80690cfe19ec34087b10f6630a420185db0415000601f825306ae04dc288834f13ea05f4030838d03ba1b243618001000e1ecc14a889f0eea002400140618a22094c1ab8137007e05f41a786d5115200240304003869e0d5c09b803f1a12000c0304007871a1b0c00383b9083225f2001c0591152177413c855109ed000601f80030002005c00a829d0daa227c364877512fa342427b4199801e250207cc19900fd00c61a480f90f5610b4167819d0a72287435887b501c20c0c1ad807f03ae157c0fc85870062084207cc42d0f5e07ac07c87a483d7125c2eb86050eee1c643ba871f085a349c167853916521ed420b81cf087a05d41bb85051bca084207cc6270f761ebc1678b2916ba1ed40e581f905bd01be0a482d6803303e418b81eb02be006403781ed0292122412287db11e61bb439b8a0510de0b862368490848b122460041ed862e305466e844305160ff455b412980661e9a00cc0f9025200643d34129862e03e40f5815f02fe12242f08129059a3394180412981ae04a20f5c28505ee29340f685f5191a07ac3b582e081f305fc3d78849062e0c6c07c847909521f2c19085551aaa20fc23682450a6e255c27283ce864314ec5e984cc81f305fc5ec8c1509760ff407c431b88520f1c6b54317831e06840bf827486031ebc3df87a50f6a17740a18a8e85af09742a642758eba03943aa417f86060b2c57982d702fe06841e283cf1bd612ea0bfc42d055e09d40bf42d786062bcc25c845b05ad05fe06c844902fd0b5e1e283cf096906b61e185a88357126c5f1413989be06b44d341338f5604e4412831b082e002440983010f8e06ac09987e1059e0b5c4118937061a15fc5c1831d02a2155430f8d7117810b5e09987e1027220940d585e306021f1c16b881f06360e740048813092e072c30088b502722094004881306360e7418087c702661f840e582cf0e9e30f4137c1b70a49072e2aa855f04de01fa099c139104a06ac2f182d7103e0c6c20b839d102a1e440288133092e0c841c981d30b7e15ec496832707520de41bd81cb0e621d3c6068c3d17fe0c5a0e5c497082e16fc2bd892d0982130c45188b51b4618042ab8345090206b40e54327892e178c38087030e0a23e445a87330c222f943008c0d062d0c8624b8ad507da1c0c3828135116a1ccc3a88be50c02343c2ab847709820d1465f413386021f1c09c88250012204c4118937061a01ec007820d023604ca0d5c1ab02bd0c5e2ab8b1083570c5c3f08139104a002440983010f8e0bcc16b881f063620543c882c5066635e43e781ab03be24dc0e5824904aa0d7403f832d09d9072e24b85d700a2072c35c86bf0d7622d439b875117ca180423b8cbe862f04e4412800910260c0453b87c686030b5c40f831b082e072216bc31b0272209420b839d0012204c234842705ae20442f182c50a9e0e6c2df857b18be12fc49684c9091219aa16bc4690272209418d839d0012204c16283331af20a24475854f16ba147c0de8c5f1346256c26442c98a8e12ca071c0e31b35072609e80c306ce0aa20b9c4970c0105be0b98bb50a7504e63d5813909e60b2209cc13908d6206209cc2c90c9e04e435887e104aa01fc0b781c90f8d05be16481390c9e1ac43f0825500fe0f6c411841704da1cc445a82d708d2207c5fe831702bd04e6164864f02721f840b7857e827304e43ab87370e9e22d416484170c9e11a440f8a311046125c26984bf067619142ea8604827304e42ba8cbe827301441908173060206ac1c9813903950c86164816f8c9e0b1422f816e8603116429084b28593204c18088130bc236fc3f082c9082e0c8429085330dd62d6a190c149059217843f08051073a002c40f839b18be12fc67e8740803f0d0400f430188d20c0440f431b903211ac16442f185e2) (ReplayFast.packedGroup 6 0x1bac3eb871914ea10e43e840cb805e04cc001855f01c61f0c12a818d0bae240c25f8b290fa20e6c0fc8c5f0fad00be01787cb00121f7414780ca805f1e940c6802f0c9e246452d87d6805f1f742eb81d3031a038c0ff87d7041614dc23681f3005d082e3ee857b00b20a3c3e8839b082e11a44728427097e0ac4244892c83ff296c3d241f5837a271a0f9c5810ba1074e3d28521031a296c0cfc8eb0fad0636162818d0582032e3d287cb00161f5c07187c304ba04cc3e6878b02922d6c3738899116a067c659864b01961f6a0cfc0e30f86052412e8d170fa106363ee8009058a1f2a071c18d01c62dec3ed40e3833e038c3eb419f831a0b3c6b6417788b2153c21f83a1059214ea071c18d059e14e460387dd069205dc0df878b085a125c3448a1d1c221dbc3ba87770ef21e9420b88f90e0a1c7c38c8737140a303409a819f03a608441c9837701c5067e20b85d70af607e458c85970abe08b4131418d8f9600243ee85e10f4905de0c6819f0e8d059600b8164816b02d40bb41ed853a23040be802d107107ae350838c839b112c28041c58d2a19ca0dcc27900b2177424b875a836302bc454400184a605f40d789990ef61bbc3608000815f177413c80590d9e227c36d86e90eea0934567851112b222740ee83bf093612341e084dd0a82236405782d8835f05f412982950daa227c51086e9000300040e641a18016028a0c7c497135e078c3bd80bd0dde1b641a388a881bb03046e640ab8f7e002c44240818f6a002c435401b84f2016436d88d90a861352001c00317be0c42003c8a50155000e06e801b0006001c0c1800b036901d600587a4803717f400180070306002c0f680810201001e16081ed0006006c10d8075031e0a6c1418c61000e0a9c5a081a10ea9063e141830e80eb000c00d821b0f5e0a0c5f9401b83da000c327864b003603740d787bb0f7e02045a087a50362057c0c785f5034201d20d8c497135e1de439b81f3165506be001800b110a1fc46a287d7093e01bc594886a81bb07b400187af108a318400389290342037200dc0030036094408085e1000e21120c7c28505720a9a0bfc83f0ca221ba080c7bf00321e92003c20b04a2212419487ca800707b40c78247000606bc41f846d0006063c12381af107e0364152820b0202001c0bf41af8006063c12380d90eaa0a9414f82510f961ebc1058849020235542aa84e5012a2f540dc81c4831f040400181af02ba11240c741af92f604040018469031f08f40d8892882ff0254448416d940a30dc4fb4101858205b4080820b035e09d406c81a1055d05b608082cb04d10406080818f055605b40bf81fe82db04040c781a100061d52080c101057224a2080c101050605b460a410180060a1c18d81eb1092194c3e5810119161f92080c4e5020107ae1238a128203127c3d78653027a32cc41f8051140a355420b873303d61c1448a40038692002400180270fee040444681f504a21f7424f87c10ca601bc659887083ff11a41b1416d81b217ea080c003001207fa001c28302da001c00181b9084e11a42de85f102010aae0d0818f06e507165ef81c483eb057406c8189031e24a20dcc5f311d105b610585e90c9607d41f28d03094e0c0409f4003858224642d880030c96001c0dc8c8d08d2027c160816d163a18f462f83ab073506e62db84510b8e2f7c15540038692000c0d0818f04e9000e1608283182a0364001818903720aec4778639123107f614387ee83db2f7c60a411987ca340c30f84b708f22a9421f81190c8101fe0f6807e82ff05fc03f401f803e01fa01dc1fd007500b6016807e83eb07d403f434d8ae601fa04cc09900fd0036006807e83ff07fc03f43458a8a01fa05dc0bb00fd0d0e54f807e812b025403f4121824201fa121c24300fd0cf61e3807e844307f41104197832e01fa036c06d00fd0cde6f4807e81ef03dc03f432d937a01fa195c42f00fd0c9e4c2807e8643267403f431b87b201fa18bcaab00fd0c561fe807e8623328c03f430f8d3a01fa185c6cd00fd0c260fe8bbe842f085c03f426784ce01fa181caa100fd01c6038807e860315ac03f42ff8ad201fa03bc07700fd0bf618a807e84d709ac03f42f7917e01fa111c22300fd01e603c807e85df15c403f42dd85ba01fa16fc56f00fd0b5e17f807e85730bdc03f418f831e01fa0d0c1a100fd06960d2807e85670c2403f427d85fa01fa128c30f00fd091e181807e848b0ccc6bc82ef03bd08be199823e843b091c27040ab8c9a26cc183833d015508162f68a588333066403f41ed801e2c8a0f4c1e900fd079e10e807e836b028c3df41ad88061d242b2416f8306207a0b2c41f00fd03a645a81b4815726cc08d84b6814702ac051804f0f5e02ac05180e903da1eaa074c0ab014608143d3816f0f7603a428e8d270932079a074c7a70156002445287c10f4a03a43d68165035a159c6e741ad8bfa0f940f08315025a01fc6c7893f139d059645287c10c3e187418a81651b9d05be05580a306a902ae32586510359028e05580a3058a1ebc00488a50f820b043d582050f4e09743c487b1056a16742ba8cf70eb21bbc36c89f50f4a03a464a87ad00fe13fc6f787bb01660f2a051c2050b9e17340078537014608bc3d7816f048a117c32042458b9e173429b82050f4e1ed4007857519ee1d643778bc5063a)))) (q (q (q (ReplayFast.packedGroup 6 0xd32026c34506560132006c1a50019019e15e81df00cd05ce061813d020d05be0d080ee82c7131c009414b84fa001a079c2f9000d03be3dd80f30fe209740778003103e002400988570f3a052405b8b5b110a0f340b186e70dda17a416f83371b5e030435387370c3a057c0c081790912052c449416380260f346b440ef8012004c0e0800902e60f340b7817d01de1ba435d816316f905ce07987f102e621ac053825b0eb105ce07987f110ae1e7429b87bb016e1a9440f40f3801203cc00941638012004c3dd8c830065050e0f482e882770d04181412f8682004a08cc0590bba09e41b6403b8182032401d800680830a3c0208208820737ac003406182fa0182078c4ab000d03b62548006815702ac42440e98f9e001a071c081107d02863df855f04ae1ec43c480a10dce1d3c1a78357024a038c3bd86d90d960ec41cc83230cfe0b9c20381dd046208dc10384150b29038e2af8caa8143226405040d981a20d5c2d38c6481af20fc053884881a3102446640cb81ae001a04dc09b1252031606287e5001204a400940c58596031459487ea818b000c18387f50abe0c140038d550f4d016e213840a809b0c041de402d8566001a013c0770079004e009884b042a016c009802d0fee194c0264013802600b43fb87c1018a21c420b805b111a009c41287a3110e125c064831900a61cc43a7826d12ea30342698007026a072c26281370195004e01687f7058623ac0168012818b016c446802d0fee1f041618027104a33945a2405b805a1fdc0138825006b0b1c29c8208805f0b0c017402d804e209443187a3006a001c01687c100b6031401388250f82002c44384b101a202cc0a48ac681a3009c412800b110e10344388051029206ea02dc00b110e009c412800710c61e8c02d80c5911a02de12e8af70dce226445a858b19c22a4c02a405b85fa003c25881a2806f22d402d402d909600d40038037111a009c41287c1058a00d400381bf14b6221c10f802d02be0bcc6dd8333045e06f42d98351150a0b8a016c035000e009c4128a5b110e00b443187a304f222743bd87770ef21b6433887190e6e0e540f688a903a202cc062817502f210d433188710df229d420b8051049e034406c8135046500b6013882514b6221c43187a30aaa157c2ae8557005a057c05b8489091a103c1988871082e01440e886d70e1206541d440d98ef61dd436c870501b102de013882504f2296c44388630f4625640f1877b0eea02cc06280b70db21c14454817502f210d433188710df2105c02880d986fe0ea2053c2550abe29d2041c49700cb105c21d403790960c3458288a50c3e046c10285671af900d60328035111a00dc4258b05056e1f0401388250a16058443840378106009c412888d0f82086c060813b016a038c0b680368107223410d84890a3a1b9c37488990d2e1f040138825018227f46f7803790e20b7c2074035893e009c41288630f46029c01b85570aba157c013882500ca218c3d1884b05e2057c13c85dd12b21dbc3bd80350db61b643568a69030205e407884d505aa040c0828231024a023c19780830dc1029e0328027104a218c3d1860b0ef61ddc37786d90e3200d4053884b03c637bc178815e814f09745e283570766164c11b812e806b009c01a882480cb019407f81bf01da03a4053884b058a087c06c815f091222340138825006a078a076c065111a009c412888714b61f02074c88d01fe06fc053884b058a087c06c815f093e009c4128d9f03c5029e0138825111a218c3d18037814e1b9c01b40a7913203a2032c027104a003c03280a7160a050c07181a308421f02071c027104a14743748697144a08d44388ccb0f81029e007862100f62892032c00f004e209443187a3110e0334053861f023618840cc807b0aaa09540be8d7d08de11fc05a884b058a139c50a818b138214dc0af8065032102d60a18ac6814f009c412821b073d00de47987c0804f1f0401b884b043602d400380d70006009c3fb825502d221c4053888d0abe2fd46338a74814f0c4c05340b5806e212c0a480270fee086c001825510c61e8c4fa86e90dd61bb434b86bb0e321cdc0718871082e01bc53a89fd19060a4c24e85590169038e29b81690706337c03a82a3123900de01b82cb01c60b2c00185cd0a6e21c407682eb111903b616582250b99038e32880e3111900de1658007060a00da071c0030abe3554594887081b30a2419981f51af103464f681dc81970efc3964005830a0014068409981320dca03ac0d901ca337202dc39901da196c6708659066100be02d826e800f00bc3ed80cb031a173400387dd00121f2c0b1857b01c61f0c29b807f0fa2095465f87590f4a1b041128b630265001e0c680cb0d8e0634065800712321f5a003c18d005e1f6c07181630bd2189c3e180cb085a01d43e5800700fe04cc12a817d02320bd40af827907221e920b1c18d087e032e01787db0ca2192c0f9402f831a032c290819f031a032c21f802f0c9e01d43e5402f8196063401781330006157c07187c304aa1f742eb821f0fae05cc3bb87191652061a065c7a501c61f0c0178133000609542af818d03a6032c2e685370fa229d43a788b50eb21bbc3ee8bf50f96058c48c81730fad07ce3ee80090f95074e07187c3005e04cc001855f04aa06343d280cb0fba193c3e58bf50016) (ReplayFast.packedGroup 6 0x2c04413805d08fe04bc04b8012800f00e44098007008220fa003c0450fca00e44098007006e1eba013c0c9114600ac51a4007885a00e44098027073e01143f28199000e033424c8a330d2a0452023c57500d5009e02287e50072204c424883b0f2a009c023883f0f5e01143f280510072204c06480e680af02c434988f90255011e01c88130083011c29b8040808f212452d87ae808b00e440987af008e14e4020c0390082204a01cc03901de011407980570b120b3411c405781de01145d488490006157c65587770e3200e43f2819b01ad011601c80ef0f5e10b40728329109201142c4819d0c2e0fca022c52110920bec459861903c100e65c88057000610b402280b901f603845a58c151266003c07a8bb7007231dc22f809d043a024a07dcb0501c3212406b855f092e34543a740b9808a1ebc06180e1017203d60078ba9041a046c03d80f1160102e641f8417000602e442440e180ae20fc0018b050106212205cc4970875011602b883f0f5e000c216883b0f2a1f9416085390da2067458280e1082e21242af8497065232ac517810d0eea1de4124824b04b21774382871f0e6e075c6168a05008a15dc09a83a9074e0e341a584310a121434619827f0d15015e05c87af107e14e4368819d04ca1bf405984171972185c5d4850509320aa41bb805681731f9400183090af620fc3d780b9172a02bc077cb4b125102e605c8848806f00dc0be895081d703fc25d40e581fe054a06cc0ff01f5001e17e800680e301c4003407780ee001a06ac111000d034e06a800681a3034c00340bf822e001a05ec14f000d02de2588006816b0bcc00340af8626001a056c30d000d02a6182800680f301e400340a5895e001a050c10b000d027e31384c880271924009409d8c82004a049c64500250206321801280d7191c00940698676004a031c64b00250186327801280bf17cc009405b8be2004a026c5f5002500f62df8068806f002c1104033893205ca011c52102ed007e2df8138803716ec11d4019857a091200ac2b717dd00360778d2e800b03bc42240018016007c3df801501de001412b855f0002057c13c85dd113a01843bb87a70e3223d453a87b480030034002800b003e1efc03580130a720002006c00b00d6004c002801f0f7e0034000c12904ae157c06c8001035e13442d38c1c801b002c0358013003e005407783490202226c0d48188800b0054077800b003e1efc1a48019020200141688327017e06240068539032d0016005801f0f7e1ec43c4815f04f2177400280230ede1dec36d86ef0db22fec2038203159e0a5c14a838d1b1205e436180a9015a0b6400d81e48047002c002801f0f7e057c2ee8279002a03bc3d88789113a18142aa8489004605d429d80af1055008e005801501de007c3df85dd0c0a122444e8555081e1ed420b825d04f21ec43c482950362024c36a40058016007c3df815f002a03bc1a4801902021e243d38539000a1dec44e8555051a065a002c27900161bbc36c8203052e0a5434886b30046001200ac00b003e1efc1a480190f621e240508497006600dc0af89af04f2177400a81e30ede1dec06780bd0db61bbc32a8bfb080e05640ad82d305b206e418f81eb01e900de005806b00260d040058349003e0404050832700661e9c29c875d0642059a019c00b003e1efc24b8349014210b4035801302021ec43c4825d004e1b9c398874f178a0d5c18e8125031e1eb42fa827d064e084c040875d0a6e0e1c0d2832100da14040ea8af4804f226401b401f8146002e0048013003e192c00f80090026002c0778027096200cc026825302fa05244b280b312be210c2e083bd08521aac4db40278012004c019801f009a001c06080b4803f009c02d801f001603bc1c78009002617c41e98c49084e2252013c05b003e0024009800b01de0e3c1c484290be60a2c1e7401f803e009c0a48009002600cc37286e902321a5c5d580b6804f00240098b5b0065007e00480130066057c01380c1000e052400f848900be2fd401e80d080bf002c07784a9095e0ef4004801304fa04ea01ec6e7116a266200fc01f001603bc22a8027001603bc00f805f0012004c0af87670bea0304003827d02860c9c0a4834908520dcc03b8121023e26e40aa809d014a00f40ba809f0aaa085c172831d17923364031409f85ba0fec1a183bc80bf052400480130066094c2af80d8804f057c0a48009002600cc563801f04ba2d6c4b286e70dd205d406e8697000e0c9c07580e5008a009a00fc009002600cc12e80b3001603bc00f846d02922bdc5638b6d0dce1ba40af80dd0d2e001c4fb80d503dd007e004800b01de02cc009803300be05f46c888c102be17d400f800711e60374373405f8012004c019825d016605244b2405b8012002c07780130066016c1bb838300be21ba02dc009002600cc04f848900b601bc437405b830a002c02d80ee830b027c00480130066097400580ef016611240c5886f0a6e17440a48b5b158e259437581750e3214142aa81850b2615d415a86fa83171224004801300de00ca04fc00b013e03ba0c3c5b7088a140a026c00b01de17a4026418585de0bfc1de404d814601342538009002600cc16f8345065a001c0c3815e809b0614026815f000e028c00480130066061e12e8b5e830b0b5c0c283bd001204ec0094185895a)) (q (ReplayFast.packedGroup 6 0x17200ec49914a6073c3ba81750e3e08441bb8d9a802f04cc00880911a4e221443587bb0fe2127c56140118122004400e8005002e022c04d80030156020c071401d8a4222cc58e82c108b202a4494894b1292069c02580a4802f2e44008c0a7012a14845bf82c50ba200bc099809108b2004400b80230f7e0174437817d04aa055c00e83930aaa0e841e484ce8047125c52d87b500ca1e9a00bc1330122221443587bb0fe2157c0be82550039004605380950a4200bc09980b100461efc02e886f0172005c0d280108173105c02880c904220ddc1d48b770e15008e01680b902be008c0ba8017034a34b43ae40b98a420b142e88b7f08b20ccc18184610741008e2908b7f00c2175c24b82110a760ddc2aa86010eea1c7c6cd80c90f6a105c01140b1812a029c048888510d6105c0118017034a2162011c521058a024422c82110a76008c07b83770aaa0e4c07483a302be2fb438140a78dbe0252052c3710741022e0db852d01150286053855f12090276007809c813f0bbc17f8bca812302441138094813b15b42b3813e8133024c4374097800602560038001800204ca049c17d19510246290827081170afc1374071950201c417b405f858600b4199805e8103099c111405b805a02f41338981011607a402d822280f30ccc185401580f2005203bc071150100260048006802b346400a406b9506019e04f846480bf0cfc012803e801b00340c1405d8fea0b14104405b81420b8a02ac0610055012e06883d0808f02d411f404583420012020c0c5006d00ae01682c5005500fe13584a08027314c22f8012807700ec2874039897e011a01bc06900cd00ae05d80bd04ce13d2012c0bd0115007620b80fc80170a0c0058132802b0054038807713020c5c008401380d2024a003c007000a00740208a51000e0014009801d021e084200ec025002600dc424804510260104003800508b20e3c1c48429074a00744a3802b0166155414b889f0eea26a444e805f104e1fa4474401d804a001c0028389002611640228813071e00dc424848908fa03b447487e9104e00740f140258026001c002845d004a0e3c01c84411a6616f201cc0130a42117400380050056151c25e88ef02d61d52015c013000e001429d810f12f5009602288130bee152c02d882704f200dc4248013008a204c0208007000a14ec0ba810f0da6122442a4013806e21240208007000a004c01580250b66175442a805b1b021224344839b0c561dba015c013008200dc4248007000a00e422b8453188612242148b01014a0fdc01584fd107e14e420b87e508760c5404c403980260104003800507060e241cd894708f2317a012c0130082001c002842708a6205c1c78d328027004c0208039107e220401240398082001c002802b01da00fa012c0b3000e0014012806b01a61d52012c39d0736001c0028013008200941bb805d18bd00960098007000a10a4022881309ca0e9405984170fca011440987af00a22c1c14b4013800e001408780b3002601144098037109220ec3ca80250a7e138c01c80d30f5e1d540258377070620fc20b80910fca01441d4870b0e061b6445a8ab500a9012e3d78045102600dc516850102ca1f9429b80d702fa0c2441f8ca50eb100e601284e3000e0014087804b071e00e2025c02b107e01144098503145a0cf43f281610f5d0096003800501662c041c48025005620fc025833d048601ae01b8849093e1f9456187ae80970094015806b107d00e602280da804b001c0028041014a3342009c0910025007606087ae80271f9420a80371092157402583e7008a204c517860b0eea1c143bd86d9004a1ddc38c89930ef21cdc41d8795052a22a414e827b104e007402680130f5d009620a8039004a001c0028175038610d41d4883e8097105401280371092157402583eb0eee182a025c039000e311400240398072011440980b3006e02443f2817d10920a7444f8775152500e60598091012a00e40228813118e00dc424855d0096182a01cc537107e104c01b88490aba011440982770b4e09e44138c2d0aea15ec0408039009a04bc2e2823f0576052c0de816301b20bb2040c5750af601340978080812b02cc04887e5000e0014087803710920f5c022881310761e540368a9316021dec3bb877908521b6438c8737052e230414e87af04f60e9441381810b62004e2ae849b082a264c5178591026e04bc12f85750026108c25f813509ad02460208880809700dc24d8848804b1ebc1f183df006e21242ae83bb008a204c41d8795009603040e380250ef60242012c0c10db21ab41ca8025052e041408387b302461a8a048c037148a2122025c3df006e21242ae8d7f06ee010400380050122012c05f8a50812301144098041000e001422b844f0166043c06985b7145a02546f787e480970ddc1eb8041000e00140768b0114a201144098007000a02cc06980d511821d543b48826808b01140258041000e001404880cb163a24cc60a8ddb09f1024641f800300d700dc424855f1aaa1eba025c007000a05a401580ca808b1794020c00708d2001201cc04d025e004a01bc007009500ae003800508da02441c185370056380c4ab810f08ae114c23d83f701d500ae003800508da0244424849f0a6e0e0c2d885b70b72138c2728c4313b6113c64680b3021e32e4409829103c6) (ReplayFast.packedGroup 5 0xae0fb8132805302d406f4027802204cc0078651015a187c310807b023615540788c3d0eb21b045bd80930431007e008857b0bae00f200ac0110066105c2bd8083026601641a4805d002a1ec43c487bf0f76175c027849703f200c449685570f4e130c2608da107fe0cc465f86af0e9a1d3c3ab88a3116a1cdc5848a5312ea01346c4814d00920dec067808f0051005602e8033082e020c00f888503920044099808300ba007c44280c90066217c3d082c5082e00b401580350fea00540af8027187a05443ac831d0ce216bc185402780a20324013849507c20764608843c804f00442aa80590af603242f18057005a105c01f816d125a04b4013853f06160ce41ac8070807f004413c80c900b2122424589cd035a04b401284dd15ce27dc114825f0d2a077444c82811b120a6200ac011005a01746dd80e9002a06f404f8080803f020c01982c50266105c0278047005a00d401f8051003e032424b8c2302da057c0968078803f004409980470bae0b142bd805910ae1e7402d815f04f230b42ab805f0e7a23e400f82a10c5e18441e0807f1621017e13c86cf0ede01ac14a405b805a0ccc07483030616016c568403f90a604ca01ac02d058a1b7c29c805f04d603e404281b300da00940fd803f00ee079a013c0110af63684013874f197d00ce04181330dbe0d243da884d0f3221ac0468a5b10de05fc01a87eb011605c436780330da9022e00786df015a022a046c0830dbe1ed4099886b00ba296c437405b85de016a045c62100f6046c07883248107004436f839b058a019a035c17900d501fe0a3820f11c101ae4608a8919c2083c1e0406798be109c23488eb00ce01ac2418d1080bb194403f404f8022175c0d5855d0eee1c6461e404d802215ec39e88f9003e0a84240404b8fea0264411404781ba1cc41364045802201a4026804680871c0c398874f0f0200442df857b0542105c61e80430b2e01f42b0855904b210cc2028b11024a1d0201ec55f185900ce38c802f802215ec01e82550b2d007606e81c4802f01842e640118122004400b8045000d005e02780118122005c0558011000a128c04b83350ef61bbc003825713e9005e00e8521002e0b2c2e680610122000c0088023093200843df886f018604f420b8a050e621cd4451843d06ee08440ce809b04aa14ca010c4990006175c0ed855f0ede1dec3bc88f90d5a1cdc01087b50062028404d4021893205042eb80c3027a350c1208d550066233c11581450b3e00841be879909861bcc34f836f0c220232011c88510d60bac3dd401d802e0b2c59440178dbe14845bf8061005e04cc00880911a4e005c00e87bf134a))) (q (q (ReplayFast.packedGroup 4 0x1efc00e8011923231340c1400d802200540098283057a0c3c36f839b069219440bf87bf10be15ec20b804300ce228c006801d189a12645ca80c30552095421e873501360ddc38c819d06d6141200ec013057a02a408940158022004c15e86df0736019c00a85fd00260a0c15e830f0dbe008401140158022004c14182bd061e1b7c08180a9125205744a4855f034e0b6c0fc8726802700540308b7f058a007400f89190026003c6ad87be802700540308012803b0044099801f093e005403086b10dbe0b1448c8d27004a00743c487b50f76105c08e80530e621d3c0a0897509a62ffc0988272803b007c00e8132804b1e9c3f587f118160474398401f804a00a4013801f002a0184358813306920b14022891902be09e40da817d04aa0e44049803b110900a600a80610dbe022c4374027802a018435887f5001e02b4310807b023603c410c40258266007c00a80610d621b7c16280451232057c100877b0db2273c008855f04021ddc38c81090ef21cdc3ba871f0bba1e9c3f587f1082e125c6968cc900fa25d40638b0902f6049c430401f80aa00560198417002a007c0da80150066020c09986df004a01cc0b0802316f61fc2012c417003e1b7c01387a110be0b144428043113200ac012804b0fea1adc35d8751005d009619f80250051) (ReplayFast.packedGroup 3 0x540048063001e000460a88b30326069c2778de280330b840004017800e00440f8800280270004003819d059a2d7429c8261039a139403a4011800e002c2168001019600440b482610136004c00ac86f00de122404440138002032c0038003188a021a001c00300030004003c00d000d00260068008802302bc00780cb016e0ab4311801b09f61152006c00d00260af40308017006e0894054801500221efa00ac013001a018401b80a90da2010415e8283061e127c0328013001a018401b80a9093e00640af85dd0da2010415e806905060c3c36f87b5027a157c12a8909007230e2006c013057a00540068b7f044a)) (q (ReplayFast.packedGroup 2 0x2412b80050abe32ac3bb8719000229d4071400197220002004c0030002001c004801904ae1ed405187bf0abe29d43a788b503b6182c0658c448013001c00580010022004c04d801700320024059807509ca064c47986e90d2e2804437800f03fa23a404e81868013006400b80070002002c009809b085a) (ReplayFast.packedGroup 0 0x1a002400180010155000e003800902dd000600680070006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2461467 : (runProg 6 (evenMask 217) (s2461467,get4 s2461467 0) p2461467).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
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
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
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
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2611 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2612 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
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
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h44 h48 h50 h52 h56 h58 h60 h64 h75 h91 h107 h114 h122 h124
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u76 := (R u107 (R u91 (R u75 Z529 75) 91) 107)
  have u73 := (R u107 (R u91 (R u75 Z535 75) 91) 107)
  have u79 := (R u107 (R u91 (R u75 Z538 75) 91) 107)
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u112 := (R u48 Z2435 48)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u124 (R u121 (R u107 Z3028 107) 121) 124)
  have u5 := Z3893
  have u69 := Z3894
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have good : Claims4 f s2461467 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4004,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1088,(R u37 (R u7 Z1971 7) 37),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u7 Z316 7),Z4131,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u57 Z1254 57),(R u101 Z2313 101),Z3380⟩,⟨Z674,Z1536,(R (R u114 Z2591 114) u122 122),Z3652⟩,⟨Z878,(R u114 Z1750 114),Z2817,Z3882⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4029,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1125,(R u57 Z2070 57),(R Z3207 u122 122)⟩,⟨(R u71 Z367 71),Z1325,Z2346,Z3443⟩,⟨Z704,Z1556,(R Z2641 u123 123),Z3712⟩,⟨Z907,Z1831,(R u57 Z2922 57),Z3935⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4068,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1169 71),Z2148,(R Z3258 u123 123)⟩,⟨Z452,(R u124 (R u91 Z1424 91) 124),(R u48 Z2385 48),Z3515⟩,⟨(R u48 Z773 48),(R u91 Z1592 91),(R u37 Z2710 37),Z3787⟩,⟨Z976,(R u37 (R Z1888 u5 5) 37),(R (R (R Z3024 u27 27) u43 43) u60 60),(R Z3959 u76 76)⟩⟩,⟨⟨⟨Z247,Z4100,Z247,Z247⟩,(R u56 Z1202 56),(R u107 (R u75 Z2205 75) 107),Z3324⟩,⟨(R (R Z490 u73 73) u76 76),Z1493,(R u121 (R u114 Z2516 114) 121),Z3611⟩,⟨(R u65 Z840 65),Z1655,(R u56 Z2769 56),Z3839⟩,⟨Z1032,(R u37 Z1911 37),(R u57 Z3117 57),Z3981⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4008,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1101 u30 30),(R u101 (R u71 Z1997 71) 101),(R (R Z3183 u30 30) u58 58)⟩,⟨⟨(R u71 Z332 71),Z4160,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u121 (R u91 Z1274 91) 121),Z2329,Z3386⟩,⟨Z679,Z1540,Z2606,Z3658⟩,⟨Z891,(R u114 Z1755 114),(R Z2856 u120 120),(R Z3895 u76 76)⟩⟩,⟨⟨⟨Z61,Z4051,Z61,Z61⟩,Z1129,(R u121 Z2096 121),Z3229⟩,⟨(R u1 Z392 1),(R Z1337 u122 122),Z2362,Z3454⟩,⟨(R u7 Z719 7),Z1568,(R Z2646 u123 123),Z3754⟩,⟨Z911,(R (R Z1844 u44 44) u52 52),(R u57 Z2926 57),(R Z3941 u76 76)⟩⟩,⟨⟨⟨Z157,Z4077,Z157,Z157⟩,Z1182,Z2156,(R Z3263 u123 123)⟩,⟨Z456,Z1431,(R (R Z2432 u79 79) u112 112),Z3531⟩,⟨(R u48 Z777 48),Z1606,(R u101 Z2732 101),Z3810⟩,⟨(R (R Z994 u28 28) u52 52),(R u101 Z1892 101),(R u124 Z3098 124),Z3964⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4104,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1213,(R u124 (R u107 Z2252 107) 124),Z3333⟩,⟨(R (R (R Z571 u11 11) u28 28) u44 44),Z1497,(R u121 Z2529 121),Z3616⟩,⟨(R u65 Z849 65),(R u37 (R u1 Z1672 1) 37),(R u114 Z2786 114),Z3861⟩,⟨Z1051,(R u37 Z1915 37),(R u121 Z3132 121),Z3986⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),Z4018,(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73)⟩,Z1107,(R u48 Z2022 48),Z3188⟩,⟨(R u7 Z337 7),Z1296,Z2335,Z3415⟩,⟨Z685,Z1544,Z2613,Z3665⟩,⟨(R u114 Z897 114),Z1760,(R (R u56 (R Z2880 u52 52) 56) u64 64),Z3903⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4055,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u7 Z1143 7),Z2126,(R Z3233 u64 64)⟩,⟨(R Z410 u11 11),(R u91 Z1369 91),Z2374,Z3488⟩,⟨(R u48 Z762 48),(R Z1579 u27 27),(R u124 Z2681 124),Z3759⟩,⟨(R Z938 u27 27),Z1868,(R u121 Z2939 121),(R Z3946 u76 76)⟩⟩,⟨⟨⟨Z161,Z4082,Z161,Z161⟩,(R u56 Z1191 56),(R Z2166 u122 122),(R u124 Z3303 124)⟩,⟨Z462,Z1447,(R u48 Z2450 48),Z3564⟩,⟨(R (R (R Z806 u76 76) u79 79) u112 112),(R (R (R Z1629 u28 28) u30 30) u64 64),(R u101 Z2745 101),Z3828⟩,⟨Z1018,(R u101 Z1899 101),(R u124 (R (R Z3102 u122 122) u123 123) 124),Z3968⟩⟩,⟨⟨⟨Z287,Z4113,Z287,Z287⟩,Z1225,(R u37 Z2278 37),Z3339⟩,⟨Z605,Z1528,(R u114 Z2573 114),Z3620⟩,⟨(R u65 Z856 65),(R u101 (R u65 Z1698 65) 101),(R u114 Z2798 114),Z3874⟩,⟨Z1064,(R u101 Z1936 101),(R u121 Z3142 121),Z3990⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4022,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1115,(R u48 Z2029 48),Z3200⟩,⟨(R u71 Z361 71),(R (R Z1312 u28 28) u58 58),(R u48 Z2342 48),Z3436⟩,⟨Z699,Z1548,(R Z2617 u52 52),Z3701⟩,⟨(R u114 Z903 114),(R u107 Z1799 107),(R (R u56 (R Z2885 u52 52) 56) u64 64),Z3915⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4064,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u71 Z1158 71),(R (R Z2141 u44 44) u58 58),Z3241⟩,⟨Z444,(R u91 (R u75 Z1379 75) 91),(R Z2378 u112 112),Z3509⟩,⟨Z769,(R u91 Z1584 91),(R u124 (R u114 Z2688 114) 124),Z3763⟩,⟨(R u91 Z958 91),(R u37 Z1874 37),(R u121 Z2943 121),(R Z3950 u76 76)⟩⟩,⟨⟨⟨Z183,Z4086,Z183,Z183⟩,(R u56 Z1198 56),(R u107 Z2197 107),Z3319⟩,⟨Z486,(R Z1472 u30 30),(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3570⟩,⟨(R u1 Z817 1),Z1641,(R u56 Z2757 56),Z3832⟩,⟨Z1023,(R u37 Z1906 37),(R u57 Z3110 57),Z3975⟩⟩,⟨⟨⟨Z293,Z4123,Z293,Z293⟩,(R u57 Z1242 57),(R u101 Z2304 101),Z3353⟩,⟨Z635,Z1532,(R u114 Z2583 114),Z3641⟩,⟨Z866,Z1723,(R u56 Z2808 56),Z3878⟩,⟨(R Z1073 u69 69),(R u101 Z1940 101),(R u121 Z3150 121),Z3999⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4005,(R u1 Z7 1),(R u1 Z7 1)⟩,(R Z1097 u30 30),(R u37 (R u7 Z1973 7) 37),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4135,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u121 (R u91 Z1265 91) 121),(R u101 Z2316 101),Z3382⟩,⟨(R Z675 u30 30),Z1537,(R (R u114 Z2592 114) u122 122),Z3653⟩,⟨Z881,(R u114 Z1752 114),Z2824,Z3884⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4032,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1126,(R u57 Z2074 57),(R Z3209 u122 122)⟩,⟨(R u71 Z368 71),Z1328,Z2348,Z3445⟩,⟨(R u7 Z707 7),Z1557,(R Z2642 u123 123),Z3713⟩,⟨(R u114 Z908 114),(R (R Z1839 u44 44) u52 52),(R u57 Z2923 57),Z3937⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4069,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1171 71),Z2150,(R Z3259 u123 123)⟩,⟨Z453,(R u91 Z1425 91),(R u48 Z2392 48),Z3519⟩,⟨(R u48 Z774 48),Z1594,(R u37 Z2719 37),Z3789⟩,⟨Z982,(R u101 Z1889 101),(R u124 Z3095 124),Z3960⟩⟩,⟨⟨⟨Z261,Z4101,Z261,Z261⟩,Z1203,(R u107 Z2207 107),Z3327⟩,⟨Z557,Z1494,(R u121 (R u114 Z2519 114) 121),Z3613⟩,⟨(R u65 Z843 65),Z1657,Z2773,Z3841⟩,⟨Z1041,(R u37 Z1912 37),(R u57 Z3118 57),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4012,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1102 u30 30),(R u101 (R u71 Z1999 71) 101),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),Z4161,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79)⟩,(R u121 (R u91 Z1276 91) 121),(R u48 Z2330 48),Z3388⟩,⟨Z680,Z1541,Z2607,Z3660⟩,⟨Z892,Z1756,(R u56 Z2862 56),Z3897⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4052,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u7 Z1132 7),(R u121 (R u107 Z2102 107) 121),Z3230⟩,⟨(R u1 Z395 1),(R Z1338 u122 122),Z2365,Z3456⟩,⟨(R u7 Z725 7),Z1569,(R u124 (R u114 Z2675 114) 124),Z3756⟩,⟨Z917,Z1847,(R u57 Z2927 57),(R Z3942 u76 76)⟩⟩,⟨⟨⟨Z158,Z4078,Z158,Z158⟩,(R u56 Z1186 56),Z2158,(R u124 Z3291 124)⟩,⟨Z457,(R u124 Z1433 124),(R u48 Z2437 48),Z3534⟩,⟨(R u48 Z778 48),Z1614,(R u101 Z2734 101),Z3823⟩,⟨(R (R Z995 u28 28) u52 52),(R u101 Z1895 101),(R u124 (R (R Z3099 u122 122) u123 123) 124),Z3965⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4105,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1219,(R u124 (R u107 Z2257 107) 124),Z3335⟩,⟨(R (R Z572 u28 28) u44 44),Z1498,(R u114 Z2568 114),Z3617⟩,⟨(R u65 Z851 65),(R u37 (R u1 Z1677 1) 37),Z2788,Z3866⟩,⟨Z1054,Z1931,(R u121 Z3136 121),Z3987⟩⟩⟩,⟨⟨⟨⟨Z35,Z4019,Z35,Z35⟩,Z1108,(R u56 Z2023 56),Z3193⟩,⟨(R u7 Z339 7),(R (R Z1309 u28 28) u30 30),Z2339,Z3432⟩,⟨Z690,Z1545,Z2614,Z3666⟩,⟨(R u114 Z899 114),Z1765,(R (R u56 (R Z2881 u52 52) 56) u64 64),Z3907⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4056,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u7 Z1145 7),Z2135,(R Z3234 u64 64)⟩,⟨Z440,(R u91 (R u75 Z1370 75) 91),Z2375,Z3491⟩,⟨Z764,(R u91 Z1580 91),(R u124 Z2682 124),Z3760⟩,⟨(R u91 Z945 91),Z1869,(R u121 Z2940 121),(R Z3947 u76 76)⟩⟩,⟨⟨⟨Z163,Z4083,Z163,Z163⟩,Z1193,(R Z2167 u122 122),(R (R Z3314 u112 112) u120 120)⟩,⟨Z483,(R Z1469 u30 30),(R (R u48 (R Z2456 u44 44) 48) u64 64),Z3566⟩,⟨(R (R (R Z807 u76 76) u79 79) u112 112),(R (R Z1630 u30 30) u64 64),Z2748,Z3829⟩,⟨Z1020,(R u101 Z1901 101),(R u124 (R Z3103 u123 123) 124),Z3969⟩⟩,⟨⟨⟨Z288,Z4114,Z288,Z288⟩,(R Z1232 u120 120),(R u37 Z2285 37),Z3341⟩,⟨Z609,Z1529,(R u114 Z2577 114),Z3632⟩,⟨Z859,(R u101 (R u65 Z1703 65) 101),Z2799,Z3875⟩,⟨Z1067,(R u101 Z1937 101),(R u121 Z3143 121),Z3994⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4023,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1120,(R u56 (R u48 Z2031 48) 56),Z3204⟩,⟨(R u71 Z362 71),(R (R Z1313 u30 30) u58 58),(R u48 Z2343 48),Z3437⟩,⟨Z701,Z1550,(R Z2619 u52 52),Z3703⟩,⟨Z904,(R Z1814 u67 67),(R u57 Z2919 57),Z3918⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4065,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u71 Z1161 71),(R Z2142 u58 58),Z3246⟩,⟨Z446,(R (R u91 Z1389 91) u123 123),(R Z2379 u112 112),Z3510⟩,⟨Z770,(R u91 Z1586 91),(R u114 Z2689 114),Z3764⟩,⟨(R u91 Z961 91),(R u37 Z1875 37),(R u121 Z2944 121),(R Z3951 u76 76)⟩⟩,⟨⟨⟨Z186,Z4093,Z186,Z186⟩,Z1199,(R u107 Z2198 107),Z3321⟩,⟨(R (R Z487 u73 73) u76 76),Z1475,(R (R u48 (R Z2461 u44 44) 48) u64 64),Z3589⟩,⟨(R u1 Z821 1),Z1647,Z2762,Z3833⟩,⟨Z1025,(R u37 Z1907 37),(R u57 Z3111 57),Z3978⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4128,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u57 Z1244 57),(R u101 Z2307 101),Z3372⟩,⟨(R (R (R Z647 u69 69) u73 73) u79 79),Z1533,(R u114 Z2586 114),Z3644⟩,⟨Z869,Z1727,(R u56 Z2811 56),Z3879⟩,⟨(R Z1075 u69 69),Z1957,Z3155,Z4001⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4006,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z1098 u30 30),(R u37 (R u7 Z1974 7) 37),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨(R u71 Z321 71),Z4138,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u121 Z1268 121),(R u101 Z2317 101),Z3384⟩,⟨(R Z677 u30 30),Z1538,(R (R u114 Z2593 114) u122 122),Z3654⟩,⟨(R Z887 u50 50),Z1753,Z2843,Z3885⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4033,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1127,(R Z2086 u43 43),(R Z3210 u122 122)⟩,⟨(R u71 Z369 71),Z1331,Z2349,Z3446⟩,⟨(R u7 Z713 7),Z1562,(R Z2644 u123 123),Z3715⟩,⟨(R u114 Z909 114),(R Z1840 u44 44),(R u57 Z2924 57),(R Z3939 u76 76)⟩⟩,⟨⟨⟨Z141,Z4070,Z141,Z141⟩,(R u71 Z1174 71),Z2152,(R Z3260 u123 123)⟩,⟨Z454,(R u124 (R u91 Z1427 91) 124),(R Z2408 u43 43),Z3521⟩,⟨Z775,(R u91 Z1597 91),Z2722,Z3791⟩,⟨(R Z991 u28 28),(R u101 Z1890 101),(R u124 Z3096 124),Z3961⟩⟩,⟨⟨⟨Z264,Z4102,Z264,Z264⟩,Z1209,(R (R u107 Z2217 107) u123 123),Z3328⟩,⟨(R (R (R Z569 u11 11) u28 28) u44 44),Z1495,(R u121 (R u114 Z2523 114) 121),Z3614⟩,⟨(R u65 Z845 65),Z1658,(R Z2778 u50 50),Z3852⟩,⟨(R Z1046 u5 5),(R u37 Z1913 37),(R u57 Z3123 57),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4015,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1103,(R u101 (R u71 Z2000 71) 101),Z3186⟩,⟨⟨Z334,Z4167,Z334,Z334⟩,(R u121 Z1279 121),(R u48 Z2332 48),Z3390⟩,⟨Z682,Z1542,Z2611,Z3661⟩,⟨(R u114 Z894 114),(R u114 Z1757 114),(R u56 Z2869 56),Z3899⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4053,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u7 Z1137 7),Z2117,Z3231⟩,⟨(R u1 Z396 1),(R Z1339 u122 122),Z2372,Z3458⟩,⟨Z758,(R Z1574 u27 27),(R u114 Z2676 114),Z3757⟩,⟨Z921,Z1865,(R u57 Z2928 57),(R Z3944 u76 76)⟩⟩,⟨⟨⟨Z159,Z4079,Z159,Z159⟩,Z1187,Z2161,Z3294⟩,⟨Z459,(R u124 Z1435 124),(R u48 Z2439 48),Z3545⟩,⟨Z779,(R (R Z1627 u28 28) u30 30),(R u101 Z2736 101),Z3826⟩,⟨(R (R Z996 u28 28) u52 52),(R u101 Z1896 101),(R u124 (R (R Z3100 u122 122) u123 123) 124),Z3966⟩⟩,⟨⟨⟨Z284,Z4109,Z284,Z284⟩,Z1220,(R u124 Z2263 124),Z3336⟩,⟨Z599,Z1499,(R u114 Z2570 114),Z3618⟩,⟨(R u65 Z853 65),(R u37 (R u1 Z1678 1) 37),(R u114 Z2796 114),Z3868⟩,⟨Z1058,(R u101 Z1933 101),(R u121 Z3137 121),Z3988⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4020,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1109,(R u56 (R u48 Z2025 48) 56),Z3198⟩,⟨(R u7 Z341 7),(R (R (R Z1310 u28 28) u30 30) u58 58),(R u48 Z2340 48),Z3433⟩,⟨Z691,Z1546,(R Z2615 u52 52),Z3670⟩,⟨Z901,(R Z1787 u43 43),(R (R u56 Z2883 56) u64 64),Z3909⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4060,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u7 Z1146 7),(R (R Z2138 u44 44) u58 58),(R Z3235 u64 64)⟩,⟨Z441,(R u91 (R u75 Z1373 75) 91),(R Z2376 u112 112),Z3501⟩,⟨(R u48 Z765 48),Z1581,Z2683,Z3761⟩,⟨(R u91 Z948 91),Z1870,(R u121 Z2941 121),(R Z3948 u76 76)⟩⟩,⟨⟨⟨Z164,Z4084,Z164,Z164⟩,(R u56 Z1195 56),(R Z2168 u122 122),Z3317⟩,⟨Z484,(R Z1470 u30 30),(R (R u48 (R Z2458 u44 44) 48) u64 64),Z3568⟩,⟨(R (R (R Z809 u76 76) u79 79) u112 112),(R (R Z1631 u28 28) u64 64),Z2753,Z3830⟩,⟨Z1021,(R u101 (R Z1904 u69 69) 101),Z3105,Z3970⟩⟩,⟨⟨⟨Z289,Z4115,Z289,Z289⟩,(R Z1233 u120 120),(R u37 Z2294 37),Z3351⟩,⟨(R Z621 u5 5),Z1530,(R u114 Z2579 114),Z3633⟩,⟨Z864,(R u101 (R u65 Z1704 65) 101),Z2806,Z3876⟩,⟨(R Z1070 u69 69),(R u101 Z1938 101),(R u121 Z3144 121),Z3997⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4024,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1123,(R (R Z2058 u112 112) u120 120),(R Z3205 u122 122)⟩,⟨(R u71 Z365 71),(R (R (R Z1314 u28 28) u30 30) u58 58),(R u48 Z2344 48),Z3439⟩,⟨Z702,Z1553,Z2620,Z3708⟩,⟨(R u114 Z905 114),Z1818,(R u57 Z2920 57),Z3921⟩⟩,⟨⟨⟨Z87,Z4066,Z87,Z87⟩,(R u71 Z1165 71),(R (R Z2143 u44 44) u58 58),Z3247⟩,⟨Z450,(R u91 Z1421 91),(R Z2381 u112 112),Z3512⟩,⟨(R u48 Z771 48),Z1588,(R u124 Z2693 124),Z3784⟩,⟨(R Z966 u67 67),(R u37 Z1879 37),(R (R (R u121 Z2945 121) u122 122) u123 123),(R Z3955 u76 76)⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u76 76),Z4094,(R (R Z188 u67 67) u76 76),(R (R Z188 u67 67) u76 76)⟩,(R u56 Z1200 56),(R u107 (R u75 Z2200 75) 107),Z3322⟩,⟨(R (R Z488 u73 73) u76 76),Z1487,(R u57 Z2499 57),Z3596⟩,⟨(R u1 Z823 1),Z1653,(R u56 Z2767 56),Z3835⟩,⟨Z1028,(R u37 Z1908 37),(R u57 Z3112 57),Z3979⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4129,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u57 Z1245 57),(R u101 Z2310 101),Z3373⟩,⟨(R (R (R Z651 u69 69) u73 73) u79 79),Z1534,(R (R u114 Z2588 114) u122 122),Z3645⟩,⟨Z875,(R Z1735 u50 50),(R u56 Z2813 56),Z3880⟩,⟨Z1076,Z1958,Z3158,Z4002⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4007,(R u1 Z17 1),(R u1 Z17 1)⟩,(R Z1100 u30 30),(R u101 (R u71 Z1988 71) 101),(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R u71 Z322 71),Z4139,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u121 Z1270 121),Z2325,Z3385⟩,⟨(R Z678 u30 30),Z1539,Z2594,Z3656⟩,⟨(R Z890 u50 50),(R u114 Z1754 114),(R Z2855 u120 120),Z3886⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4050,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1128,(R u121 (R u107 Z2093 107) 121),Z3211⟩,⟨Z386,(R Z1336 u122 122),Z2361,Z3452⟩,⟨(R u7 Z714 7),Z1563,(R Z2645 u123 123),Z3733⟩,⟨(R u114 Z910 114),(R (R Z1843 u44 44) u52 52),(R u57 Z2925 57),(R Z3940 u76 76)⟩⟩,⟨⟨⟨Z155,Z4074,Z155,Z155⟩,(R u71 Z1175 71),Z2154,(R Z3262 u123 123)⟩,⟨Z455,(R u124 (R u91 Z1429 91) 124),(R u107 Z2420 107),Z3528⟩,⟨(R u48 Z776 48),(R Z1603 u79 79),(R u101 Z2729 101),Z3803⟩,⟨(R (R Z992 u28 28) u52 52),(R u101 Z1891 101),(R u124 Z3097 124),Z3962⟩⟩,⟨⟨⟨Z267,Z4103,Z267,Z267⟩,Z1210,(R u107 Z2251 107),Z3331⟩,⟨(R (R (R Z570 u11 11) u28 28) u44 44),Z1496,(R u121 Z2525 121),Z3615⟩,⟨(R u65 Z847 65),(R u37 (R u1 Z1666 1) 37),(R u114 Z2784 114),Z3854⟩,⟨(R Z1049 u5 5),(R u37 Z1914 37),(R u57 Z3124 57),Z3985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4016,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1104,Z2011,Z3187⟩,⟨(R u7 Z336 7),Z1288,(R u48 Z2333 48),Z3408⟩,⟨Z684,Z1543,Z2612,Z3663⟩,⟨Z895,(R u114 Z1758 114),(R u56 Z2875 56),Z3901⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4054,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u7 Z1139 7),Z2124,(R Z3232 u64 64)⟩,⟨(R u1 Z405 1),(R Z1340 u122 122),Z2373,Z3470⟩,⟨Z761,(R Z1578 u27 27),(R u114 Z2677 114),Z3758⟩,⟨Z924,Z1867,(R (R u57 Z2929 57) u58 58),(R Z3945 u76 76)⟩⟩,⟨⟨⟨Z160,Z4080,Z160,Z160⟩,(R u56 Z1189 56),(R Z2164 u122 122),(R u124 Z3297 124)⟩,⟨Z460,(R u124 Z1438 124),(R u48 Z2444 48),Z3563⟩,⟨Z798,(R (R (R Z1628 u28 28) u30 30) u64 64),(R u101 Z2742 101),Z3827⟩,⟨Z1017,(R u101 Z1898 101),(R u124 (R (R Z3101 u122 122) u123 123) 124),Z3967⟩⟩,⟨⟨⟨Z285,Z4112,Z285,Z285⟩,Z1222,Z2276,Z3337⟩,⟨Z602,Z1527,(R u114 Z2571 114),Z3619⟩,⟨(R u65 Z854 65),(R u101 (R u65 Z1692 65) 101),(R u114 Z2797 114),Z3873⟩,⟨Z1060,(R u101 Z1934 101),(R u121 Z3138 121),Z3989⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4021,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1112,(R u56 (R u48 Z2028 48) 56),Z3199⟩,⟨(R u7 Z344 7),(R (R (R Z1311 u28 28) u30 30) u58 58),(R u48 Z2341 48),Z3434⟩,⟨Z697,Z1547,(R Z2616 u52 52),Z3675⟩,⟨Z902,(R Z1791 u43 43),(R (R u56 (R Z2884 u52 52) 56) u64 64),Z3912⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4063,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u7 Z1149 7),(R (R Z2140 u44 44) u58 58),(R Z3236 u64 64)⟩,⟨Z443,(R u91 (R u75 Z1375 75) 91),(R Z2377 u112 112),Z3508⟩,⟨(R u48 Z768 48),Z1583,(R u124 (R u114 Z2687 114) 124),Z3762⟩,⟨(R u91 Z952 91),(R u37 Z1873 37),(R u121 Z2942 121),(R Z3949 u76 76)⟩⟩,⟨⟨⟨Z179,Z4085,Z179,Z179⟩,(R u56 Z1197 56),(R Z2169 u122 122),Z3318⟩,⟨Z485,(R Z1471 u30 30),(R (R u48 Z2459 48) u64 64),Z3569⟩,⟨Z811,(R (R (R Z1632 u28 28) u30 30) u64 64),(R u56 Z2755 56),Z3831⟩,⟨Z1022,Z1905,(R u57 Z3106 57),Z3971⟩⟩,⟨⟨⟨Z290,Z4122,Z290,Z290⟩,Z1235,Z2299,Z3352⟩,⟨(R Z625 u5 5),Z1531,(R u114 Z2580 114),Z3635⟩,⟨Z865,Z1712,(R u56 Z2807 56),Z3877⟩,⟨(R Z1072 u69 69),(R u101 Z1939 101),(R u121 Z3149 121),Z3998⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4025,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1124,Z2064,(R Z3206 u122 122)⟩,⟨(R u71 Z366 71),Z1320,(R u48 Z2345 48),Z3441⟩,⟨Z703,Z1555,Z2630,Z3710⟩,⟨(R u114 Z906 114),Z1822,(R u57 Z2921 57),Z3929⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4067,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1167 71),Z2145,Z3257⟩,⟨Z451,(R u91 Z1422 91),Z2382,Z3514⟩,⟨Z772,(R u91 Z1590 91),Z2700,Z3786⟩,⟨Z970,(R u37 Z1880 37),(R u57 Z3010 57),(R Z3958 u76 76)⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),Z4099,(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,(R u56 Z1201 56),(R u107 (R u75 Z2203 75) 107),Z3323⟩,⟨(R (R Z489 u73 73) u76 76),Z1490,(R u57 Z2503 57),Z3610⟩,⟨(R u1 Z825 1),Z1654,(R u56 Z2768 56),Z3837⟩,⟨Z1030,(R u37 Z1910 37),(R u57 Z3116 57),Z3980⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4130,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u57 Z1253 57),(R u101 Z2311 101),Z3375⟩,⟨Z652,Z1535,(R (R u114 Z2589 114) u122 122),Z3651⟩,⟨Z876,(R Z1737 u50 50),(R u56 Z2815 56),Z3881⟩,⟨Z1077,(R u37 (R u7 Z1962 7) 37),Z3166,Z4003⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2461467 ok2461467)
