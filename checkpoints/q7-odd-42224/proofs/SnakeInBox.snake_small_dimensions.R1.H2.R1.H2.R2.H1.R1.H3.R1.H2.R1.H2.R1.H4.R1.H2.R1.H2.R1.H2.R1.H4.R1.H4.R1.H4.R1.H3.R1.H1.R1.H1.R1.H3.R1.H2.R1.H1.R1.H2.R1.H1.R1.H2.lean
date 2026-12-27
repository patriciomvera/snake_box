import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2458822 : Store4 := (node (node (node (node (node (lf 286739) (lf 1107986125593821334) (lf 62129856946281) (lf 14362001487)) (node (lf 12147925139) (lf 1581121) (lf 1720444884831944766) (lf 12147925139)) (node (lf 123705863954589) (lf 12470404365078690807826) (lf 3375425) (lf 123705863954589)) (node (lf 7449485359) (lf 1062977070778040516) (lf 10469212184) (lf 7449485359))) (node (node (lf 10000343173) (lf 103916399665325) (lf 2023651) (lf 16913301628)) (node (lf 2214797335) (lf 1614019) (lf 3252619) (lf 2214797335)) (node (lf 29140078338083) (lf 1108003719927611542) (lf 3244383) (lf 29140078338083)) (node (lf 35737416605713) (lf 16175145189) (lf 100066027552796) (lf 35737416605713))) (node (node (lf 95118293082253) (lf 9298023808193998979228) (lf 1144050110474928310) (lf 95118293082253)) (node (lf 103914654638229) (lf 15637995717) (lf 3522841) (lf 103914654638229)) (node (lf 125905692565637) (lf 12839366271999406604316) (lf 3375481) (lf 125905692565637)) (node (lf 132504104607889) (lf 68727060930605) (lf 126455917625396) (lf 132504104607889))) (node (node (lf 14027071633) (lf 106115691405487) (lf 17114816699) (lf 14027071633)) (node (lf 12819112095) (lf 6241755149) (lf 3440941) (lf 12819112095)) (node (lf 10994736881380318601250) (lf 140752589668560) (lf 3539327) (lf 10994736881380318601250)) (node (lf 169328347856932) (lf 139104127590605) (lf 13893107776) (lf 169328347856932)))) (node (node (node (lf 1335429) (lf 11585104751532957909018) (lf 13577312605488510992432) (lf 16913129596)) (node (lf 810733704834072708) (lf 175926222913568) (lf 9445881521099733975230) (lf 810733704834072708)) (node (lf 123708011454621) (lf 14698602707) (lf 3522881) (lf 123708011454621)) (node (lf 7449468967) (lf 1062977070777794724) (lf 12482723864) (lf 7449468967))) (node (node (lf 13221798021) (lf 139100906021021) (lf 2056403) (lf 13221798021)) (node (lf 10404368998033204142098) (lf 1679557) (lf 3416479) (lf 10404368998033204142098)) (node (lf 12148056227) (lf 1794139) (lf 3342691) (lf 12148056227)) (node (lf 11216124826914795126800) (lf 1925227) (lf 100067101294636) (lf 11216124826914795126800))) (node (node (lf 1433745) (lf 35738356244511) (lf 8389615723) (lf 1433745)) (node (lf 846764701413179532) (lf 745549) (lf 3326235) (lf 846764701413179532)) (node (lf 12282290339) (lf 105784551419033653416149022) (lf 3473785) (lf 12282290339)) (node (lf 3557187603) (lf 132507057873125) (lf 123157516910646) (lf 3557187603))) (node (node (lf 1812127763) (lf 106115691372703) (lf 208915598884972) (lf 1812127763)) (node (lf 12819095703) (lf 647239) (lf 3391797) (lf 12819095703)) (node (lf 1053937981860438178) (lf 1153045214564843680) (lf 12080021511) (lf 1053937981860438178)) (node (lf 103366241173668) (lf 9298240007368016167116) (lf 126456722931776) (lf 103366241173668)))) (node (node (node (lf 1335443) (lf 9224227824150620029098) (lf 132507057660081) (lf 126458199326806)) (node (lf 84023517546408279781031942) (lf 1153027620231151792) (lf 141304358904033) (lf 84023517546408279781031942)) (node (lf 2885984291) (lf 1720468) (lf 3244363) (lf 2885984291)) (node (lf 12819226795) (lf 13208337187768711561254) (lf 647192) (lf 12819226795))) (node (node (lf 581639) (lf 106115557073053) (lf 1728691) (lf 581639)) (node (lf 120409073885339) (lf 15369609413) (lf 3162383) (lf 120409073885339)) (node (lf 12148121765) (lf 6376087579) (lf 3211631) (lf 12148121765)) (node (lf 132504104607919) (lf 15906726115) (lf 15302230060) (lf 132504104607919))) (node (node (lf 3288473613) (lf 69823350956087) (lf 8523833435) (lf 3288473613)) (node (lf 4228128799) (lf 1679555) (lf 3178789) (lf 4228128799)) (node (lf 8486322024707295297670) (lf 140202833862871) (lf 3375485) (lf 8486322024707295297670)) (node (lf 12148170915) (lf 130307900350637) (lf 138550679928886) (lf 12148170915))) (node (node (lf 14161191059) (lf 105015911309487) (lf 141304224653501) (lf 14161191059)) (node (lf 35736342749209) (lf 1695943) (lf 3408183) (lf 35736342749209)) (node (lf 11068532859376786243596) (lf 15504023779) (lf 1695879) (lf 11068532859376786243596)) (node (lf 103366241058964) (lf 62129856929895) (lf 14362001475) (lf 103366241058964)))) (node (node (node (lf 1089541) (lf 9224227823600260169882) (lf 1007667) (lf 15302656096)) (node (lf 963857191810515078) (lf 1153027620096835744) (lf 141303419248833) (lf 963857191810515078)) (node (lf 11208532131) (lf 1761367) (lf 3227987) (lf 11208532131)) (node (lf 16040583343) (lf 7584161895) (lf 15435874328) (lf 16040583343))) (node (node (lf 1630343) (lf 139100905971869) (lf 17114783927) (lf 1630343)) (node (lf 10477894764999764770828) (lf 12027664488512300269574) (lf 3326223) (lf 10477894764999764770828)) (node (lf 15369412773) (lf 1126021967331868826) (lf 3482023) (lf 15369412773)) (node (lf 106114751766673) (lf 68727060930667) (lf 12080144436) (lf 106114751766673))) (node (node (lf 5436219409) (lf 69823216705591) (lf 16980599003) (lf 5436219409)) (node (lf 6375596059) (lf 1053962173398220994) (lf 3309863) (lf 6375596059)) (node (lf 127555161342088) (lf 6510338141) (lf 3539325) (lf 127555161342088)) (node (lf 12282388627) (lf 132507057823917) (lf 126456320278586) (lf 12282388627))) (node (node (lf 29138736029715) (lf 140200551833775) (lf 140754468831420) (lf 29138736029715)) (node (lf 35736342700049) (lf 132506252353741) (lf 3391803) (lf 35736342700049)) (node (lf 8707709976289488437388) (lf 15504007331) (lf 1867911) (lf 8707709976289488437388)) (node (lf 1396146124410372118) (lf 132507192058031) (lf 16107044931) (lf 1396146124410372118))))) (node (node (node (node (lf 9518817198302440767492) (lf 1107989974220062870) (lf 62129856946225) (lf 1867855)) (node (lf 10537312389) (lf 35738356162593) (lf 1720444884026638398) (lf 10537312389)) (node (lf 123708011454623) (lf 1761491) (lf 3408193) (lf 123708011454623)) (node (lf 3154468903) (lf 1062977070778040484) (lf 11543085080) (lf 3154468903))) (node (node (lf 11074084997) (lf 139100906021045) (lf 2023635) (lf 17047519358)) (node (lf 2214797333) (lf 1630403) (lf 3285391) (lf 2214797333)) (node (lf 29140078338053) (lf 794711) (lf 3277151) (lf 29140078338053)) (node (lf 62126769446957) (lf 16175145189) (lf 117658213859356) (lf 62126769446957))) (node (node (lf 95118293049477) (lf 1564735) (lf 3080296) (lf 95118293049477)) (node (lf 846764701413228692) (lf 13356277897) (lf 3195163) (lf 846764701413228692)) (node (lf 8412526040113556504708) (lf 1826911) (lf 3408249) (lf 8412526040113556504708)) (node (lf 3691421747) (lf 62129722466349) (lf 131953475846196) (lf 3691421747))) (node (node (lf 7674638256168252833928) (lf 106115691405471) (lf 16846250171) (lf 7674638256168252833928)) (node (lf 14966595743) (lf 7315496973) (lf 3522861) (lf 14966595743)) (node (lf 102816082665643) (lf 123709957996704) (lf 196615) (lf 102816082665643)) (node (lf 169328347856916) (lf 139104127590573) (lf 117660629778496) (lf 169328347856916)))) (node (node (node (lf 1597573) (lf 11585104749883086422042) (lf 13577312605488510795824) (lf 17047347326)) (node (lf 1237015) (lf 106115691421857) (lf 9408965512754617893054) (lf 1237015)) (node (lf 123708011454609) (lf 14430134419) (lf 3547567) (lf 123708011454609)) (node (lf 7449600047) (lf 1892455) (lf 12885426200) (lf 7449600047))) (node (node (lf 73735) (lf 106115557138605) (lf 2056371) (lf 73735)) (node (lf 10404369013426501148690) (lf 15369609413) (lf 3449251) (lf 10404369013426501148690)) (node (lf 15369281699) (lf 6376104027) (lf 3359079) (lf 15369281699)) (node (lf 11879702701) (lf 7449976939) (lf 102266124582956) (lf 11879702701))) (node (node (lf 1433759) (lf 69823350956091) (lf 8389615707) (lf 1433759)) (node (lf 1302559) (lf 745539) (lf 3391773) (lf 1302559)) (node (lf 15503515811) (lf 123710025195735) (lf 3539321) (lf 15503515811)) (node (lf 3959873587) (lf 139104396091627) (lf 15302311990) (lf 3959873587))) (node (node (lf 10134659219) (lf 140200686117047) (lf 208915598884956) (lf 10134659219)) (node (lf 14966579351) (lf 778319) (lf 3424565) (lf 14966579351)) (node (lf 1417261) (lf 140752589553824) (lf 12214255623) (lf 1417261)) (node (lf 103366241173652) (lf 8855504637150434525356) (lf 131954281152576) (lf 103366241173652)))) (node (node (node (lf 1597587) (lf 9224227824150620029082) (lf 8892402629997261095088) (lf 131955757547606)) (node (lf 118209782145171) (lf 1153027620231151776) (lf 141304358772929) (lf 118209782145171)) (node (lf 6644080675) (lf 14094467220) (lf 3260747) (lf 6644080675)) (node (lf 16040452267) (lf 9076870068535266394310) (lf 14362001432) (lf 16040452267))) (node (node (lf 1122439) (lf 139101174472861) (lf 1126035161941164210) (lf 1122439)) (node (lf 981871590655615122) (lf 13758931077) (lf 3211535) (lf 981871590655615122)) (node (lf 11611185285) (lf 14967070931) (lf 3285391) (lf 11611185285)) (node (lf 12953460909) (lf 16040943787) (lf 138550008840236) (lf 12953460909))) (node (node (lf 3288473609) (lf 69823350956079) (lf 8523833403) (lf 3288473609)) (node (lf 6375612447) (lf 1794253) (lf 3227941) (lf 6375612447)) (node (lf 96768164659336) (lf 123710025162911) (lf 3391869) (lf 96768164659336)) (node (lf 12148170899) (lf 139104127639725) (lf 105565599039546) (lf 12148170899))) (node (node (lf 10403111059) (lf 105015911309471) (lf 140754468946156) (lf 10403111059)) (node (lf 53330676293663) (lf 1827023) (lf 3424567) (lf 53330676293663)) (node (lf 103915728511147) (lf 15772459235) (lf 14362001415) (lf 103915728511147)) (node (lf 1499191) (lf 69826572574823) (lf 14362894422) (lf 1499191)))) (node (node (node (lf 2483101701) (lf 106115557187765) (lf 811059) (lf 139653010145376)) (node (lf 963870386419851398) (lf 581699) (lf 3162371) (lf 963870386419851398)) (node (lf 15235113123) (lf 6376054807) (lf 3178845) (lf 15235113123)) (node (lf 1450033) (lf 15638257893) (lf 16107044888) (lf 1450033))) (node (node (lf 1122313) (lf 139100905906333) (lf 16577781975) (lf 1122313)) (node (lf 10478164982626875818004) (lf 15503909063) (lf 3211543) (lf 10478164982626875818004)) (node (lf 15369281669) (lf 68725987057755) (lf 3539313) (lf 15369281669)) (node (lf 12953460881) (lf 62129722712109) (lf 12080242740) (lf 12953460881))) (node (node (lf 10805715085) (lf 69823216705583) (lf 16980598971) (lf 10805715085)) (node (lf 6375858207) (lf 6241787981) (lf 3195179) (lf 6375858207)) (node (lf 127555161325704) (lf 6510321697) (lf 3359103) (lf 127555161325704)) (node (lf 12550824099) (lf 139104396091597) (lf 131953878499386) (lf 12550824099))) (node (node (lf 29139004497941) (lf 140200551833759) (lf 2089087) (lf 29139004497941)) (node (lf 53330676293649) (lf 16175079633) (lf 3440955) (lf 53330676293649)) (node (lf 3288719403) (lf 15772442787) (lf 16107044871) (lf 3288719403)) (node (lf 855784546461073558) (lf 140203907735727) (lf 16107724912) (lf 855784546461073558))))) (node (node (node (node (lf 1106053) (lf 9076653868811560468630) (lf 62129722695729) (lf 1867983)) (node (lf 12147990677) (lf 175926223028272) (lf 9445881521099734106334) (lf 12147990677)) (node (lf 106113677893777) (lf 1794259) (lf 3440961) (lf 106113677893777)) (node (lf 4228243499) (lf 1044961022799544484) (lf 12080021528) (lf 4228243499))) (node (node (lf 11074183301) (lf 103916399599773) (lf 2023603) (lf 138554572243056)) (node (lf 10330320810210796666888) (lf 1728707) (lf 3293443) (lf 10330320810210796666888)) (node (lf 1315075282931302404) (lf 712729) (lf 3293535) (lf 1315075282931302404)) (node (lf 62126769446929) (lf 1908965) (lf 15302098972) (lf 62126769446929))) (node (node (lf 112711552966797) (lf 35738356244535) (lf 2056315) (lf 112711552966797)) (node (lf 846764701413228684) (lf 127557309087940) (lf 3244315) (lf 846764701413228684)) (node (lf 1368103) (lf 69825364451415) (lf 3424633) (lf 1368103)) (node (lf 3959857203) (lf 68726792233005) (lf 138550545711156) (lf 3959857203))) (node (node (lf 1543675923) (lf 140200686117051) (lf 16846119099) (lf 1543675923)) (node (lf 10671579287) (lf 15906513101) (lf 3178801) (lf 10671579287)) (node (lf 102815948431523) (lf 140752589668512) (lf 1105944) (lf 102815948431523)) (node (lf 169328347742228) (lf 130307497500845) (lf 123158187999296) (lf 169328347742228)))) (node (node (node (lf 1204359) (lf 138001528610971) (lf 13577312605488242360368) (lf 123159664394326)) (node (lf 30238650343447) (lf 141300197744829) (lf 141304359002337) (lf 30238650343447)) (node (lf 864779649745649808) (lf 14698569875) (lf 3227975) (lf 864779649745649808)) (node (lf 11879702695) (lf 61029942616103) (lf 548888) (lf 11879702695))) (node (node (lf 188423) (lf 106115557138589) (lf 1859795) (lf 188423)) (node (lf 102815008792731) (lf 1876165) (lf 3547567) (lf 102815008792731)) (node (lf 99517413499043) (lf 6241869907) (lf 3178861) (lf 99517413499043)) (node (lf 12953460911) (lf 7315742763) (lf 13087637548) (lf 12953460911))) (node (node (lf 927837191354318982) (lf 35738356211759) (lf 8389615675) (lf 927837191354318982)) (node (lf 2214846491) (lf 876635) (lf 3522845) (lf 2214846491)) (node (lf 12282355879) (lf 140202833862875) (lf 3187075) (lf 12282355879)) (node (lf 12282405043) (lf 132507057873069) (lf 126456051843126) (lf 12282405043))) (node (node (lf 10403094675) (lf 140200686117039) (lf 1711436586065690716) (lf 10403094675)) (node (lf 1318945) (lf 909391) (lf 3522869) (lf 1318945)) (node (lf 59926672416811) (lf 7181492323) (lf 12886007872) (lf 59926672416811)) (node (lf 99517749035156) (lf 9298226494919463764140) (lf 138551351017536) (lf 99517749035156)))) (node (node (node (lf 1597603) (lf 9224227824150619963546) (lf 9445818464106941382832) (lf 138552827412566)) (node (lf 118209782210711) (lf 9445602264933595480224) (lf 141304224686305) (lf 118209782210711)) (node (lf 2886000675) (lf 14094467220) (lf 3293515) (lf 2886000675)) (node (lf 12819226791) (lf 9076843046387410583718) (lf 15033171992) (lf 12819226791))) (node (node (lf 1237127) (lf 103915996946589) (lf 17114783975) (lf 1237127)) (node (lf 1286173) (lf 15369543813) (lf 3244303) (lf 1286173)) (node (lf 15369347237) (lf 16846151899) (lf 3441009) (lf 15369347237)) (node (lf 11879686289) (lf 9224444023324234498218) (lf 100067638165556) (lf 11879686289))) (node (node (lf 3288604689) (lf 69823350956063) (lf 17114833147) (lf 3288604689)) (node (lf 2080595991) (lf 1794243) (lf 3211559) (lf 2080595991)) (node (lf 127555161342116) (lf 140202833862815) (lf 3416479) (lf 127555161342116)) (node (lf 12550856883) (lf 139104396091621) (lf 117660227125306) (lf 12550856883))) (node (node (lf 12013723795) (lf 140200551866543) (lf 140754468946108) (lf 12013723795)) (node (lf 35736342732825) (lf 1958095) (lf 3522871) (lf 35736342732825)) (node (lf 130303739076749) (lf 15369789603) (lf 14362402902) (lf 130303739076749)) (node (lf 1396149973036711974) (lf 110620845065368920025317422) (lf 1867843) (lf 1396149973036711974)))) (node (node (node (lf 2483134469) (lf 106115557187757) (lf 1666398938913718322) (lf 15436906598)) (node (lf 18143619768341) (lf 680003) (lf 3195139) (lf 18143619768341)) (node (lf 8338730055520019054755) (lf 1108007568553951430) (lf 3277149) (lf 8338730055520019054755)) (node (lf 35737416622125) (lf 16175145191) (lf 16912449560) (lf 35737416622125))) (node (node (lf 1188959098322862084) (lf 7084401006900703232156) (lf 16577781943) (lf 1188959098322862084)) (node (lf 10478164982626875768844) (lf 8486466157489704943750) (lf 3277079) (lf 10478164982626875768844)) (node (lf 99517413499013) (lf 68725718605853) (lf 3359091) (lf 99517413499013)) (node (lf 16174817457) (lf 68726792478765) (lf 117659824472116) (lf 16174817457))) (node (node (lf 11879456905) (lf 69823216705567) (lf 17114816747) (lf 11879456905)) (node (lf 10805829787) (lf 7315529805) (lf 3309867) (lf 10805829787)) (node (lf 32438747504683) (lf 53332555735073) (lf 3383707) (lf 32438747504683)) (node (lf 12550824083) (lf 139104396091565) (lf 138550948364346) (lf 12550824083))) (node (node (lf 29138736029701) (lf 7084410014100092207262) (lf 1720444884832075870) (lf 29138736029701)) (node (lf 87046200935750735069642768) (lf 15101206673) (lf 3522875) (lf 87046200935750735069642768)) (node (lf 3288719399) (lf 8634112179769926238370) (lf 16107233392) (lf 3288719399)) (node (lf 1107989974220161190) (lf 9372022478413690945710) (lf 16913031292) (lf 1107989974220161190))))) (node (node (node (node (lf 1204357) (lf 11585104751532957909034) (lf 13577312605488510992464) (lf 16107044943)) (node (lf 12147925125) (lf 175926223028256) (lf 9445881521099734106302) (lf 12147925125)) (node (lf 123705863938193) (lf 1728659) (lf 3473729) (lf 123705863938193)) (node (lf 7449468971) (lf 1062975421309026468) (lf 12214255640) (lf 7449468971))) (node (node (lf 13221666949) (lf 139100906021037) (lf 2056419) (lf 13221666949)) (node (lf 1269787) (lf 1859779) (lf 3350935) (lf 1269787)) (node (lf 11611185315) (lf 794649) (lf 3318163) (lf 11611185315)) (node (lf 11215908654132681342992) (lf 1974505) (lf 98967589650476) (lf 11215908654132681342992))) (node (node (lf 9961593105864873607174) (lf 35738356244527) (lf 8523849851) (lf 9961593105864873607174)) (node (lf 846763051944411276) (lf 127557309071496) (lf 3277083) (lf 846763051944411276)) (node (lf 10847144907794593103878) (lf 69825364418591) (lf 3449251) (lf 10847144907794593103878)) (node (lf 3557187619) (lf 13429734148749316948012) (lf 117659958689846) (lf 3557187619))) (node (node (lf 1812111379) (lf 106115691372719) (lf 2072701) (lf 1812111379)) (node (lf 12819095707) (lf 15906480325) (lf 3375413) (lf 12819095707)) (node (lf 129205167038635) (lf 1153045214564843680) (lf 11543830572) (lf 129205167038635)) (node (lf 103915996881045) (lf 139104127393965) (lf 15302393920) (lf 103915996881045)))) (node (node (node (lf 1335431) (lf 7010609527555859234970) (lf 13577312604388730732592) (lf 15302574166)) (node (lf 47832447000599) (lf 869299194305052832) (lf 141304359002305) (lf 47832447000599)) (node (lf 2617548835) (lf 1720516) (lf 3195211) (lf 2617548835)) (node (lf 12819243183) (lf 13208364209916567371846) (lf 1597464) (lf 12819243183))) (node (node (lf 319495) (lf 139101174472885) (lf 1859763) (lf 319495)) (node (lf 102814874558611) (lf 1613957) (lf 3178761) (lf 102814874558611)) (node (lf 125905692565667) (lf 6241869851) (lf 3309933) (lf 125905692565667)) (node (lf 16174686383) (lf 16040960235) (lf 117659287601196) (lf 16174686383))) (node (node (lf 1187857) (lf 35738356211743) (lf 8523833451) (lf 1187857)) (node (lf 2214846487) (lf 12175328519692063703106) (lf 3178785) (lf 2214846487)) (node (lf 15503646887) (lf 123710025195679) (lf 3219847) (lf 15503646887)) (node (lf 12550840499) (lf 139104127639781) (lf 131953610063926) (lf 12550840499))) (node (node (lf 12013707411) (lf 140200686117023) (lf 208915598770268) (lf 12013707411)) (node (lf 35736342749213) (lf 1712335) (lf 3359031) (lf 35736342749213)) (node (lf 11068532859376786292748) (lf 13060772241828601151522) (lf 1597575) (lf 11068532859376786292748)) (node (lf 846776247694688404) (lf 1957999) (lf 139650862661696) (lf 846776247694688404)))) (node (node (node (lf 873787397950718084) (lf 9224218816401005428890) (lf 9445818463007429755056) (lf 139652339056726)) (node (lf 819742003734659206) (lf 1153027620231053472) (lf 141304224555201) (lf 819742003734659206)) (node (lf 6644129827) (lf 1605780) (lf 3342667) (lf 6644129827)) (node (lf 16040452263) (lf 1908841) (lf 1867800) (lf 16040452263))) (node (node (lf 1368199) (lf 139100905971885) (lf 17114783959) (lf 1368199)) (node (lf 18143888236565) (lf 1630279) (lf 3260687) (lf 18143888236565)) (node (lf 12148056197) (lf 14967070875) (lf 3457393) (lf 12148056197)) (node (lf 16174686381) (lf 1941613) (lf 105565196386356) (lf 16174686381))) (node (node (lf 5436088337) (lf 34638576148511) (lf 16980599019) (lf 5436088337)) (node (lf 4228112411) (lf 1925339) (lf 3227943) (lf 4228112411)) (node (lf 127554490237064) (lf 9371950412022486253726) (lf 3441021) (lf 127554490237064)) (node (lf 12282388643) (lf 132507057823949) (lf 15302344762) (lf 12282388643))) (node (node (lf 1220629) (lf 140200551866527) (lf 139105000063164) (lf 1220629)) (node (lf 35736342732817) (lf 1712209) (lf 3359035) (lf 35736342732817)) (node (lf 6936768500368374268044) (lf 15772475619) (lf 1867783) (lf 6936768500368374268044)) (node (lf 1396149973036711958) (lf 132507192090855) (lf 1867971) (lf 1396149973036711958)))) (node (node (node (lf 2483200005) (lf 139101174472891) (lf 2056439) (lf 16107995248)) (node (lf 1677910037) (lf 811075) (lf 3227907) (lf 1677910037)) (node (lf 1351717) (lf 1108007568553951382) (lf 3211615) (lf 1351717)) (node (lf 62126769446959) (lf 1908967) (lf 17046683672) (lf 62126769446959))) (node (node (lf 1187977) (lf 9298010295745849426076) (lf 16577650871) (lf 1187977)) (node (lf 103914654638235) (lf 14027382981) (lf 3424537) (lf 103914654638235)) (node (lf 125906229502117) (lf 68725718491165) (lf 3252619) (lf 125906229502117)) (node (lf 16174686353) (lf 68727060930637) (lf 15302295604) (lf 16174686353))) (node (node (lf 11879587985) (lf 106115691405495) (lf 17114816731) (lf 11879587985)) (node (lf 10805829783) (lf 7315628109) (lf 3326251) (lf 10805829783)) (node (lf 10994736874783114616866) (lf 141302345490593) (lf 3441023) (lf 10994736874783114616866)) (node (lf 1482805) (lf 132507057627309) (lf 13087801408) (lf 1482805))) (node (node (lf 10537312403) (lf 9371810785588483047582) (lf 1720444884832075838) (lf 10537312403)) (node (lf 106113677910173) (lf 132506252353681) (lf 3350935) (lf 106113677910173)) (node (lf 4228259887) (lf 125909316706469) (lf 16912539772) (lf 4228259887)) (node (lf 1107989974220161174) (lf 1974385) (lf 17047249022) (lf 1107989974220161174))))))
set_option maxRecDepth 524288 in
private def p2458822 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x13fa2fbc3d508e517ce26e83db0bd517860e282088bbf07340f5448f891e125c30d45ad8cda17ba153c2a5054e10ca2cac3e308ed163e1f9847c8aff115c1e784768afb19cc0f04239847211d226ec5e109b915c6324824b0ae112a625486488ae319cc143456f84a60954176456d88a615522b3c1cd03d114f6229824b050a14f42aac3f308fd137600a80130016138a096c1d1025a07a2001c00309ba057a2a7c225008205da2a6c19f07721992147c1b3051d14c60b28531002914fe27c832509bd14e62e483270b0d14de191860d064a1652294c1c30a1a078c31884f08a4f0dcc219452583ba076c16a41c7838e0724250431585ce0c5228cc4250cf914560ed82168a1b070c0fb450b838607d2139c22504e5005e2be801689ff15fc28544f98aca13fa271c56d09f1137e2ba84e289af15e426f42e98ace135a16cc57105b10a8e01c82a2857b0bc415e403185d20a6c01842d98ade0b6200ac01505b1002e00582d88027004c16c40178bf6005a285c5fd002d13fe2c7801689f3177c00b44e38be6005a26fc5f7002d135e2d6801685ab0b5400b42a38546005a152c2a5002d0b46168801685430a8400b42a7854e005a269c4ff09bd132627f84c8859f149c16740038a4e000a25ac5270a490a7629f829c896314fc26b44a58a7e134a24ec53f0a190ff62a7869a87eb153c24e40478a9a011a1d9c50b09c50df62aa84f886df14e429b43498a520d2214ec51905390b3e28a82ce808f12c402342ed896a011a001c4a5000509ce0ea8272807b0bb41fa402b805600f2180c1cb0d3d051e0178146853b0a741804349853e0dba15cc2eb069100c601882b8812300b40484099806a026204bc035012d026e01a809a82a300dc0a84357854e0df2179c2f306ad0af615182bc85eb0bd41fe419383260eca32bc0350cad1b5617e804c8abb0d441b2439388760aec1c94215842a011a2adc3ef0915127624e800288031574200855a89fb142c27e467989ce13de2ae84f680bf017c33c4695836a1a5224dc003024a126c2a684d08a670d4417d8360883b157420e453188c60842287c1b50099127e0548003093e13121fac2cf07ea143c2a78530868f19642a041ff887e02540ff4345868e0d1433244cf808e12c42a684ce86d30bcc1778368896f111c23542158a6612da107c2150856083a369c14d03f919561f7865484cf09a4133804c8ceb06ec33a427984f209ec02646d18782187a367c08b0d9b0d0c18f43b3876605a2365c12702ca05da364c44709011b1e21a83790865145e28b82ce8d8b070c0fc46c380f6078a331c313086207ba20fc41f03f913960e181e0811f023c0fb44c18292198a0d3c1a709ca011a256c4ad098112ce2598046897f10a418844ab897e12ac28285fe8d2304e40f4460b827e07ba288c511059d17fe07a8286838311542ff860b03821a4228ec14903f9144e28e84a3859e128c2894391828a0e420e0c42903811b0621384728d7f0dc421d82bb07360e5235ec1a307821af2346c44d04b21a3423446bd889a091423486bb8c8e0a1235cc63303c11ade158830e8d6b08bc23a46b386e20ab41cd83848d6304ec357c2b50709169635785a50b451abe19285808d5b094414246ab860a0c3a354c2ad0589169635385a4835f06bc02646a7860618b21e4c3c906e60e020e0c2a9061d06c60e081b100991a960e281e08d47111c23446a187f606bc20a469f84b207da13bc41908d509ce13b804d015a09cc109427782c609da34ec2ad07011a6e28782ce84ef09c4108427584ea09dc026469986a210dc244469782ca085a131c3030621098613082628d13084c10b80e10d111a560d5804c8d2710b4188469188ae116416c468f846611d2346c4810cb21542345c26d04de013208cc1590232056a344c1910099132e2aa84ca8d0f0edc209468586c20dac071810c8d070b9c23944e988aa11ca254c4a909d11a0621f831e8cbf0aec21d8320895312a432f467f89d60a2233ec41f042519ee156838484c7098c0264677829a19dc1338203884a080a33cc18f01c2013233bc26703f5133625684cc8ceb06b4026464f825207a22a3c3050621142621b831e89d71424327844289770aec1ca40ab815612ec261c54f09851386275854709c119ce318850289b7153c26d4671826216c2337c399088519b624685e48cd706f420a455b8ab611fa334c37b0865199e12c84808ccb011c16784b30a9e143a331c1fd040203a404c46618c8e0a2232fc5030511197618183208cb7074c04081ea8a7b14f42ad44f5895a13d232cc55d0ab515162a385448caf039403980968cab0d0c23e465386060c7a2afc55f09e7151c279453d8aba1402276c4ad09d912e6181831c883b14f420e44af839609140fb403d808e00f4258854d095d129e02384a70971194627484a90a86110a327c4ad0a951936103846902da0a12325c63b0aad19260e281e28c8f140c2a9c5550aa5191609c81ec8a57157429546438a0213be2ae84ee8c83000c023849d0a9e12ca250c003093f128424f463f8386078a31ec4ad0a1118ee25584ea8c731134234463788d2110c31ac5530aaa150a319c5430c63155427441a9808e06a4272c4b10a9a1392317c10702020132191c323064e164a2e6c5cd0732173a316c2ad061d18ae30e86298732187a313c1a30509) (ReplayFast.packedGroup 6 0x1c1238cc08301911bbe34f86ee8e2f0c44187869f00fe0a82302c45b0c090a9e22d82a68e2b0ac41874713862210c40f546bf810e020427c44bd81aa01a425e45d98bb21afc2eb47078396114c383851481a70a1c142805501a50e0e0ce83828abf09642af402182760082388c23b042d06ee11281ba8e1f08bc32741c98392078a386c1a501ef03dc144470b8356013235dc1a30d76039226ac4050d45051e1fe84d5028d1a1e07886868e130edc35140d381a603f2304c0f10c111c1e10386c1822a051a0ddc1bb08c6004a1eac3a7035e080c0a6815484070e9c0d7820300990e460a48154856f12541d183d50d820e0214fc2b707210a6e14d829f071d0ba60988129026e0ba2343c0f9096512f601684bc8c6b0fbc343450f87de104a1c1c6eb0a1d0a760e3829d0839027e04f863e85670dcc1c1421787ce11da108c01f0a1a019414282870a1601540be8634841f068c29e41638356058a0b3c4ef0cb2083c28640e780be08942188429060a0c1c15282110566059c00540b38422085c07380b28abf114c28a855f090106ee0ee80af0376004a382c273050d06260c481f48b2b11340e285948e070fbc24140678a9613b432480670d491c0615683a1058909c6138868885d70bac2c746f7850e0a1402a819d01f91b66094813709c5019e00f81c50496114c2a0854b09ee18f4104864700ce0a1201bc0370dee07ea2cac6d90d490a9e113859481e7020404382a680cf019c07946ff8016005437f42b587a20e1a0a0c2b502820e1a37fc01309f11bf6126819f0509156e0058013002a135a293c55b081503ee29382b081e703cc07d41818756060237dc0a303c51be619385e48def053402646db8dba0ac615a82b10daf0b64367c013002a0a82365c37508651b0e03580888d73075421945f3855e020c18b40398bd60f2c2f94035806a00e419043698c5e0da201bc035006e07ea354c1c108e90bbe121869880670bbc019467585de19d20cac2ef0329017e177805e82b70bbc0ad41af85de06ba005c2ef0015004e1778012802b0bbc00a426785de099a13cc2ef04f109d617782748d170bbc34541b185de06c2344c2ef0d1109861778260809b0bbc026462f85de18ba159c08305660c5a34fc30f004e0c4234bc335086515f62be82888d2b0ab418b46738c1e0f8c2d7464784960a1a302c22708ed0bc6122828485df181417882ef074a1aa2320c4f70c7a154c1048285019a11ac19783928c6b043c32045ad877e153e19f846e8a9b0f04234407383fa01cc0fd4531860e0a9208ec421023905e609981788a2b072c2a6450f8342199225dc1c304a207d21dac6ad0c8e1a8a13fc545088509ce339863e841f1b3c24041758886070c35c40ad8c6a110a02fc165001e0024298822500be12ec1078045015a003c34a86ca80bf003c0ba854f00be063c13980e70a1d09ce11280c4832b0f442d6417582ca003c0048531044a076c0228041002a098413a837b0a2a118c073827304fe06540cc81750769153e0b2800f001214c411281db024e1b2c2a78045002a0dec28a819501ce01322d6c3e50029153612c81f484ef18c42a9827703c514c611280b108ca149434b4179808605e228ac4630a29058e0b18176897b085425e8090899f188c12885ca81fb133c07e44c1801e13021c9c1a50a990d1621d839285d70bac1a2436986d21a7a260c0110dad12ee0ed8530891f003c26043f7838a1b0a186c39d07ed0af624785ac84e3118c18641ff80720af20ddc167042d06b60dd8202831b097c0ea81fc80e710fc0394033873e10f40a782bb00660e540dd81ad031900ce0a7839f097610bc210814f073e00ca0c6c42f02b7099c0ff804c82a307540a6827103f9008600480210db6009c0ad8385031a0dc40a844c18022130237ac225015e031a074c20101d207f2379c30702b210c40f64159825204dc152402382aa008c0ac44c183ae130228ec1d70a39195609084a081cb0f04351407380e60392019c03303fa056401f826687270aec1c9865506390b9e17384168c9f074432746f18bc6068c2d746ef86220c3c04082a0806700cc01b8158890f0fec24345fb876e105a101c03f02b503ee07d8283040e04440bd864081cb039404c405d82aa01740ab41fb840607ea186c45b08ca17ea0cac191032a0472036c30d00da0ce2331c2af0cc51b9e19e86e68c6b18d435144b189620bb2376c14f087a07f21fbc3f706ee0e4a35fc6bf0ba91bae22483bd08d11ba6042831086770cec373c44b08d51b960f281e100fa071a1fac4b305da0fd40e3807903c51b8e15686b3062e047c03b81e48dc3094c12a86648dbf0ee436f454d833e153433286df889211a236dc021004a055a075c321063a03ac0358096889f113c36d46dd86060c3a36dc4510cc91b6620e84e68daf074426041bf88620c420d7c1bf035d088609881cf044207a236ac0df012d194632881e28d3f0d941b583550da91a6e0eb81d9054119f6156864b070919b61a884b88c9710b418944c988d2192c0f0430b840e08241d680a90992145a049c0930616197a12bc1cd03d903361248287019a08220c0c181007902360e5808d04ad14be12c847e859f0f1c167852e8c3703e4144460d8c3e186424886228a27144c1a0460981f20bb22fec375070d095e12b81f68bf7182400a800b0026)) (q (ReplayFast.packedGroup 6 0x3bc1c94071839a191201cc3270b1500960ae807701f616dc08f802509c6162c038806b007205840a1816f02da17aa0b7c2ad056e1be201cc0fb007201fc1208161826a179a093c25b040e061c23f40398bce049c07d85b7004a01dc08f81610256138c038858b03ca18ec2ab85eb064e179401c85ed032617bc0b7837f061d064e299809c82df1a8c1db869c82c3049c1d185ea824f03ec2db8025023e058409384e300d601c42c5807702d9058607d85b7004a01dc08f81610256138c03580710b1605b60f286310a86110c1cc83250bd2197c2f1416182c203ec0128143002202220b0c02500fe138c0aec12b0bcd0516221863303c9048616982d707d5046e16982d707d900e62f5849508f211d422c803881f7020436c409d864a178a04bc2e90acd023606f809880eb113422185410a9619042a14023889a15042a5854309ee18f42a98207019a0a140118468806b113422186370a82152c27b863d040e0334142802382f605b40d44017811a005c2d480230b6a0c9c2e484910b9e068c1e083250b8e10dc33682bb0b9a110c31b854b083218f427686fb0511008e2d48539092209c42e784370606068c33686e90b4203d41448505057615142e68442802f005c0478017011a14dc24882710139005e00b86a70b61005e046815d060610dc18c849106a219b42848657006a005c04f85c303461704142839909d5005e18183510a12195c01a84370cda090c122824d049e005c01180f9014601d41e080970a96150c27683b30aa618fc2b485bb0b7212cc26d863d02c1025e0768245086e19b41a8831908860e641b182f7012e05bc29d84ed0c7e170204bc46108be117436d85d680eb048431882bb0d4e150c315844280470c0c1a885090cae022c21b83190512140428185050a0e13bc31885530a8a0dbc221839700460f041cc8469083211140fc848b028a0fbc2ec840b05ee0d8c06f8097002201d40c982188047170c272863f0c3e047c03b867c802f093c126808b0606066c0d181a10b8604840e184e70c620aec277854303f2110c0a283970c56008c0aa812b055a005c0358312806b0c0c374803501ea169201ac30306a214240458437006a19b408d85010a06141427785530a8a110c07d84af050503ee1818437006a0f04234844506721bbc36e81d10d8e03ec31542838bb6073c38f861a82370a1c1448243048a068c2ed8461039e122c21982190236064a0b7c2430506149a090c57b0bf2181c09085c2811b02340b78536813f027c05080a30a5105be046815d864e0c0c3168618811b02342d985d102de17140ae830306a214cc2848625011611b412182450bba1a620b7c08d050213840aec3250c290236170808d011e0bbc2ae809d82ba0c9407c80f1050215cc30986f10c0217c42de83f5013a1124126816e82bb0a040ae8443064a184c37885bd07320a2430786110a0618c437142ef85de1572139c27302461b92177c2ef01ea0c942ba83690b450bbe19285750b7a0bec1d383690b4601ec382863f049a093c31d85050aae0a24375819b034217ec243408d85c2023404782718aba0bbc19281cf0c261af42ea415d8a9618f414481a3064a184a046c08d011f0c942d7408d870202342ae81cb048a0df405081f6811b1574226828103960914143837d0a02140c047808d09ee154c3008575040e0824375846b08d2057419783c504e20bec1b4804f0d09169e126819d0509157619285c685df0c942ba82ee890f11a4237844b090e0c942d14487864a0cfc37a4381864a15d42ea81cf05df1c7c30742e1850214cc27082e10b52169c1778243048a1a6423085aa85df0d44181850901160bbc24342e1850213841a883030a12022c32182ef05c2113423483c10b9e0e042e142ef81da1572170c28109c20d441818509011610dc01a82ef078211a4222855d05c21a6424281990c5d0bbe2e785db0b860bbc24346438ab218f41a883030a12157407680df050e025c121806b097e1a62270c3030dd20b861a883030a1215741b080df05c1112635e86fd0c4e0a24343824f01f2136c09084e102c10fd62ac863d09da0a24051863e85df118417742e98cb60ba2159c3d105650e06122848686d30e9c17d836880bb0174385815485630ac41c042e180c20432139c1c704e50b6e16d851284e7078c03c8722813f0a1c24385030c62027a0b8c10f093505be2818631024102762368627013a09ca0b0c6eb078211bc234844905c205bc0b8811102c10486272812107e90df622684f109de0df42a985010c990fd6272812307e911b6236862686d31a841b44487850e11b6321850c80b7031c02d80c285e70ccc17942e3809a09d4243427d817a0b8c23640e181c209f2299c4910a65186e15d862a8bbb115423085dc8953069425444498896112430d46f58c0209c230dc6650726186a098c13103dd09c62f885730cc9011606380c3008a010413841bb8dea01140dd4635888e15642b086a30c6a11fa287c50f08f91c8e25081c702420782390c12b054917062e082bb0b791c7e15683a502720e1433e8421084e0dd4079471d80f618fa36bc69f061e0aa436b471b885a0de437747158852115c22c871483031a8c25b82df065606021ebc6a3096e1bac16f8512871f0f141de851687030f5c1c0436d86da0e3a2b8c0f500f615c2382c0f500f6) (q (ReplayFast.packedGroup 6 0x13dc31e84ed040e0a1414386a50c92031c0bd8111092e007c25042c5874e0b12068c4430a9618f406882848523041c026426584360994148433184ce042c00242938396114c205820909b20cc425a82b885230a44149810304e109ee13d835509110eb612281cb089a1404281850509ee154c2a282070dce11ac33783ad05be0b3a258c10302160132257c34b06c1129e128809e806b072c22182450a9618f4178828700aa00d220bc3a7082d119621b83510911110616f83ab059d0e5622382118422155202dc4650162016a0d8c39b0216040c0d8430d86060df415d831d06e20c3216dc34304830df4181844083170e5412040d1851203441e085430a92154c1b7840905b6062c07b437989420bb20b2c37902c902861bc80a085ef0de417b411586f2045216dc37905b500d61bc803480470de401140f786f203da07dc37901f501d61bc8074871f0de41c743d786f20f5a251c379097912761bc86e089330de4343449786f21822069c37901a506a61bc81a8892b0de437b444f86f2113a033c37900cd03f61bc80fc834f0de40d3430b86f20c2a249c3790add0b3e1bc82ce89230de4289448d86f2128a1fec37907f9122e1bc8516890f0de4253421586f20852023c379008d11e61bc851085db0de4176402b86f200aa237c0b501110cce199869688db0d4418e415d827219c2018c3790a42147c24e83fd00620572231c2fd02160d9a224c1cd0252052428e80e904ce09c401f8152858b0bec162437986f2180a186c2fb06960aec18682a905890de63538378868f0d1c221444185760c72030c36500c20d82177c2ef0dad10f617d8360882f0bec20b43798c020c942c8414b86f2052c102438184fe11d20d8c04d03620e0420a440b84b21c1a093c453024d036622980d885630b4c158436386c6102a1b3c36708150d961b2840a86c30d84205436b86d6102a085c10b08150406080840a8207040c205434b8696102a17fc2ff08150bf617e840a85f70bec205435386a6102a1afc35f08150d561aa840a869f0d3c205434d869a102a1a8c35108150be617c840a885312442054107820e102a1cdc49908150dde24a840a86db123420543218926102a084c10908150a7e24b840a84ff10a422b84590dad08161be82bb06d906d613f853481cf017c07383f082db0c8c181816c80d710fc035806f040a0a7c19040098022002404441ab836a06ac02642038092080a0bac37d057603aa02dc05b0736030a0b2c1c3088605d432885410a9613bc31e816503ed02860508442831b0ddc0c64375874a0dd433d4435874a1aba1d1c3a306210dce21a826283270dcc0c9403d888e1b2423f86eb096e1a8c19582df007910ee2168386886b01dc328440f86f20ddc0eb8432881718643538536880b0c143164403879e13a21fcc39d09110a761f9825d04230d1c3374165853a0842059c01102ca017c059414786060df42194005800a051a0dcc0050371064e0028192808b00140224241800a0902154c00505510b8e00282e280bb001402e43f5800a1c7a1f8c0050e2d0e5600283948407001410143d5800a1bba1d9c00507a9039e00280e68747001437940f3800a03ca019c00500650566002815882b700140ad439f800a1a6a0d7c005035d0a8600282a085ab001416a42a5800a0a92168c00505a1099e002826684f3001413c4275800a09d21cec0050d1506c600281b0873700143444261800a0982026c005009909c6002867483930014138419383260722120c24103910e5638d81c887271bb40e44033806607221a2c34503910c3618681c88127024c0e4438b8d6607221c1c65f0391052e0a581c885770aec0e4438187f207221bcc3790391053e0a781c886ff10d40e4437d887607221bdc39f03910dde21e81c886e70e6c0e44371873a07221b6c39503910d5e1c5835686d30ddc0e4435d86e207220ffc38b03fd0bd61c582f486b70e2c22042b583660a5214ec0cf050d04fe089829c801f04fc1b982b4801b070c32840058af2003c002800d0d4e14fa187c3990c6d0a66226854c84d308ec23b41b985320a4c0dc8260839307242cc41f588a6199a0c1c08703e1051e14c829304d219d208ac44d08860bdc2ac846908d60b7c12281cb03ea028428084f70412081c1978183022a0eb40a340a1848a072c0fa81f7089a11a423582df05e20a1c0be840500aa0284067835b035203f4373838285ef09140e5863d09ea13f4178828703ea081c066817d00aa12c436042f380861c620e4c1c90c390bbe22b83cb08e50b6e221854906de150c2a983c10dbe18dc237840f08960d7416d4195832a17f20e4c3250d4e1842063c0790391011605880c7008a010c2924187830e166207bc6df0dce16b4332839301ed0ba603586d485530abc15486ce828b05141e783e105050516156869d070e0e5c08f814485c310b41bd86d685b30c9430742b7888618cc324428385b20054005801304e30a84152830e84bb114c297425b88c610ca0c3c565073e061a0c0c4470a82152c2a186590c7a154c364847f050a1a8c2018180848310ec181843303a21bba0fcc311062e0c0c18382af0a7d064e1b886b30c5a1ac40958530830f05b421683070b2e1acc358872082df038c179416d8c5a165a0b0c7150bed036612e820901b212020aec3f106d903ee3738285050e) (ReplayFast.packedGroup 6 0x1c74382863b049e0934282840c8053017c0eb80e707e208f40418043058a0c5c1488029025d0bb611f828283d707ac2d242eb8c46167c19284a085cb028417f41098212169213dc29f08e509e6351844708fe1b24195844081a30e6406840fd81fa064613982ec831f0db4239406780ce05ee229824b081502060408087039103460d180d082ef10e413d4013802605ea0b5c1d3010209e209ec087027a198a097c191031e05da02dc05b0375023e097808e824305ac090400782d6001a10bc217011d05060a0808e837706ec04740b38166023a134c269011d06ae0d5808e825b04b404742b5856a023a162c2f3011d06e60dc808e823705ac08d4045808a023a00bc16b002d04c6098808e82c7058c047405d80ba023a159c2b3011d05e60bc808e854f1814047428f8e22023a02fc05f011d09e6305808e848b0a3c04740418082023a0b9c173011d08fe1e9808e84770f44047423782d60fb2021c043011d08d611d808e836706cc047416982d605a2118c3e5011d08ae1f3808e844f05ac11f4225879a023a110c3df011d083e1ee808e840f0f8c04741ff844e023a099c133011d04f609e808e836f06dc04741eb8462023a0ebc225011d070611a808e836b08ac04741b180ee098a0cac6d10d45061e110808e82ef05dc04740e781ce023a0bdc195011d05b6353861482b3187c310860f06ee047e181827881c3084c30740b7846e023a038c5970626015e07080b7023e161c0388056823f038405b8187045e162c1118589048a047a038c42507ea165a02bc0e1016e07340bd816d0382015c239815908660ec403883eb0d060c5436e84c10d7d01c60ac807103ae1afa08fc0570b3605ec04780e1016e061c117858b03460a142828545023d061e070816d0d5105ee070816d038202dc11b847482db009c2c580e1016e08bc38786b508561afc0f540e186da0a7c2cf80cd804e162a05bc585016e033410f858900ae166c070811f8cde061a070c1c50a9613b435281e3023e165a066c2eb0b2d02de05b858b004e167c2018596816f162c01381c108e611d42c580270382167c05b834d0dfe0f842cb40b78b16009c2cf836506c2018417286ff01c2108c19c80dd017e0432050c2fb06e206c2011c1cb048a1134034828705e2015401180a1040e03340bd81a8814313ec27b84f30aa20282033c0b700cd015e1bb81610b2d003e007808e804f165c0c380270b360ab436e81ff06460b12013c02700ae061c2ce85630b1a05b4035c399015a110c1ca83bf077215042a5854304a6095432c863d0aa603dc2c784b706561242013c1870732009c2c4824b068e15b2013c597054e023c0d1818707320fcc0358027036a1022035c45b08ee15fc1f084050505015e0c3839907e6111422384530b3a1624221854906de165c153808f034610241db8477004f0c4c38a83b708e60ddc2cd8187004e16041348229011e083c2c44027830e0e64013808f046e089c2c28589016e110a013c0b5030e0e642b1858d07760f0c0d1853d0b12088c2c280570886164c2a0854b04c61b74181852b0cb218f427680770012009c20b86ad03c607241218587083601aa20bc39907e6158c2c6847f09061144246852300ae034c07782b887b30f64047440d8aae03da151c08300fe135a097c05f05e6135c03f81ba802b0f042644013825e023a005c0150016004c15143ad8642117c1a683ac826b04d4047438f850a06843758495090e1b9c1c7854f0915101e17d842906c10fe61fb858484f30bec25782ee81d71b74131827f06060c7432e80eb069601cc13c86d70cd20fc2109c6dd086e0d441b684b9057e0d820dfc303070605d432b84bf037e084a1fbc3250b7a1a9c2df421d843a023a1d6c46307f10e761fb85d686eb0dd4239429182020a42012c39d0e2a0094239439d879e0f8420284dc804b11c42f382ad0d2a18b4012843a86eb115c22c828286d704ac1ba43138d4e0c8a185c3270b2d07de22d87150bad06261a8846508c60e720b3c2af010e0c4a08ac30306fa059a06ac2fb08520d441b04075849a0622034c2450396140427781f70a0a1514281855309ee113408a820908d211ac06a8069075a0cbc16f830a806b113412281cb006a18dc1df8074806300c415c42eb8e2a11d20d3c39b082d0166204840702fe01640d341d783ae1b2a16ec29f08e9000e0638002854b0bec209425b86061b5a047c5830b621a9c047415986060c1c21181cd02b207b424780f282970dec0a541fb8496034a0a1c36904b502361cd84b1052d01ce34f86c3062100460398518800f07ec14b808d01be001c00881430765034e275828680cf071412584530a82152c27b86590c7a019c240812701a502de2a584ed0c7a150427b8647054a02dc32442a588a6092c2f04057888615241b7854b0c7a150432c83f30c4e068c1298255081a19fc20482dd00ae0eec22782ea82af0524094815684f3009c1cf411f80ee047c1b542758b36187c1928434847b0c1c152419982d608f2070c485091209e413a819901c112d60d0819d05d910d6353861286d70e9433e413b827610d20c0c5410cb213bc2238251097611fc0c0838d02c90b46040808705a106360a7818c85ff0bec1b5410785fe041c1b544b3874a19ea0adc43f04ce1b4c0ad44a18d4e185a101c2030219102e0e285410a96)))) (q (q (ReplayFast.packedGroup 6 0xb3c209847d07520bd41a1804b021a0d8a037c07b09da12b426680c7014a02f405c8091067a02aa036c2870c7a18d2014c01b03be01c418283110d3e00a4044806d0696183a014c02907e201bc15b85d680e309d400d802700ce16942f980fb00de0b8415b804480cf15c431085f50aee183c2e585d7088e0c0c21f81d500d6050c36b40458c1e172c2eb8303087e1ae200dc40500ea028200ac325008a028419286210bea15dc307830300aa035413a8629002a019c187401586060d44284808b00aa09d43148015013e0ee41df81b10a96150c27684ad003501160228075076e01c203ac23104760a0a038c3250c42183c181835100aa101c314863700cf10641b9404585a60b5c202834d080e0fa2013c07100ce009c1938325042619ca013c071064e0bac013807100ce083c13a8207060a119c03a85470546027411a80450bad027617584530496084416c840f02e901d6103830503be129c19280730b9619cc1a5868080cf09a4153809c804f019c03a8027050608ac038809d8b4a0c9c0c7809d05d5009e03a80670b4a02a41758027013b15c404e40a9847e063c193807080eb07fc10b8283047e0a9a033c269051e0bb2022c05f008a01fc04182d480b7077402d402f85f20b9a016c02d005e1b142b540658caa12d200dc01b04ed01561bf82bb08d9011e1de83c5088e140428186590c62154c364827308d60cac23c402b888e18dc22185430aa611ac16f854b09da015412a8493008e00ac139851b0a5a19fc03380f50681015622384430a86154c235854b09da18f42a0865901a609e42ff80f101f900f62238251003e15642b086a308d611fc36482df04f20eac195803d06b203bc248403d888e094423f81c30a1601d41c6803c803f094431e84ed09ea1ab4143863f09ca1434285805500ca007c067817d021e0de2047c251088e1ab41da84010a0101e6193802680cf0b2416683c6805706440d4400b880a0ab417d83a10e020f2400582b1085a1ada00cc5f5064a1a9c2f84015800600542d2844b0652006423483b707820e9409a838905560acc14140198aae1514221866f072e0d7400c401d86a20baa00cc67b0be604ac07d4015867a1b9c07a807b0ab20c9431e84ed095a133414485ff0e1a18fc0f280bb017a067c25180d7003a00ac0524003864e0b2c19483ff0aee000c2eb8015072e18a400c85a501ce172c192814f0c1e081418183690dad006600185d7002a15dc22582cb06520ffc00c81a30da211a42ac85570c7a13b42a28627051209cc04f80f909260baa00cc5f300de0a8c0dd84d6802b112c19484430c6e150c1db83c10aa60cec37385a500be075c151808f0376040406f84d68007006400180148033042c03382eb0ae21692001c24b05d6000c2ab854501d9000e12582eb00f2091c16681c5089a15dc2fa846b0dce0cec197832d0b4a006404f85410a9613dc20e84ed0416044c001409f8cde038a00ac2cd038a1134352801509ce18ec31884f70aae150c235832f065a082c1048595030a045c0af866f09a60d22000c067016a17d400086a5015218ec2ab86de800302d422685770bea092c1758079003200042a080ec803307141ff801900fa194403780fa80f315dc2fa832701a2038a000c2470492000424d812500f213442528047092e12a2000c4f7048e09240e280010222027c10540a9889a1a94193863b0aae11ac31c82df0921027e24f80a9098a131c2618215093206942be8325027d019e1408067013e172a033c3ff0aee17d408582eb00ce0e5422182d900de024c2f981c8821711342bb85f5081603b6337832701c70b641a88240813f027c2f340df835605e206ec42b083d032606485a481b3155c38440c185b6183a05fc4ed01f902b612c83010a2a0364093825d03ea0c6c1c682928063077c01880ad05d500c619283270cde15042a1852b0cb2154c01840ad87f20c9c0568437017e0eb422e825a815b0c9405685d50cde150c2a98299036a183c09e816b002614fa056c32706420992018c399088e08441f980ad0b1e12dc14d83bf0656036c018401b864e124423c80f500f61b9432880a50036071a05fc3210311028631686a7002610b4183814109bd027619285d70d4e1752037c2750732052c16c403783261882004c37702de058422c80610d6a04cc16e868f060a0b5c17d811f05fe1a7c1b0854700e6040c085828b01420024044835700de0ccc01b835a80c3038c1fc805702660bac04e837700c2058425385ca813b0ddc0b085e680c301841bb816f02660bac07180df08b20b5c1698057060a0dd423a86ab0a8e1a7c10782fb05fe0e7c1b080ed01820d0c1a7833703320024086804902d20864121809d050e034c28083970cb21c0c20a406180c205bc1a5845906120ce41bb8365017e11d2030c16f06961164184833906ee0d9406e80610219038e1bb816f08b211d411c82fb05fe0d842a3834f03ce080a06fc37702de116406f847308220d9c1a781ae81bf0ddc0b78459035e038c1b0841108e5026e06f82e904c6026a0b7c13306ee0bec17f82ef06c2047c0b74163864a015a099c455031e0f6c0998377087a0d34141413388aa0f2c0c7412f8266058a042c0850b49004e1568405002503be27884ef0aa614042d382870bfe03bc1c740fb847a0fc207bc6fd0b5a03dc12780fa81cf) (ReplayFast.packedGroup 6 0x87c2eb81c50b2e01ec32883250c52183c1318303006605d200cc01d05b1005e15d8042802b00542f380190c4208bc00b40198b2e00542f3802f064e005c1cd828d0c3e008c2e58031003100fe019860e804700542f380230bae086c00b4023805e00542f383270736014401f81b502ba008a01fc61f089a096410886d1064a0304346402f802a179c00b821b0bae01340e58327089a06d4017861f0da200ec14c83250c6e154430784ef09ee196415d80ad008500be193802f002a0b942f3402f802a179c0de8327002e06d405083a7004e00bc1d78119025200fc0aa8197011a017c025402f802a179c0de846701420e9c01383af0236156c01782d1062d013600a85e70b960c94307843f060611241ea403b8c3e1b44187403580de0132011c65b03e207a404381d109ad005e32d864f0076060c26b40158b2e005419283270c1e098c04e8043003a1b7404082c105860afc0ab809b06c500562cb82d9064e0c0c13183d500ee04a418c802300f200d407a80530c3e17d417d83a7002a172c12885ff088e1404281863d0cb2132c2a980170dd61b9c1fe851f0c6a1b240d780cb0571005600a83b2806b00d404281ed025202140fc403b826e04a426b402382ba008c03f808503de00d605785968047057405884670aee061c2eb8023006a073412b80770102165c0a480f500ba054c01d806904021474045824309560292034c1fb006d01760cd867e8047061c2eb80b10bea15dc1cb805d0046172a02ec15d039a025c12b80810292028c02e8173023a03a2011c44d004601a407b839905ee1562058c0b10c4202dc09680808163188405b8597026202be218809f03a607440b381c8806b18842fa80350b9502ae0238051052d00460ea814d0022054203cc07907f20a0400080cc80f3188403c800904ea09fc0558223016e175c0d1853d0316058c30740ab8e2602a63278080814704a41c8404f84a20592021c01d008612e2025c04f00960132050c3a705f60e6c335405b806e011c02d409f80020fda04ec043003a194a044c04101110256033807109c5018e01f82fd0082018a041c2bb02ea0c741af808281270e9c17d804d035e00fc01782c6812302d41134089818a1692041c0c30b4901fe0e085a480e703fc2d2404180821692038c0830b4901be08285a480db08cc2d2406b845a1692033c07f0b49019605885a480c302bc2d2405f88f60bd202dc48905d501561aa82ea80a30c84175404f84de0baa025c26d05d5011e13582ea808b0fec1754043886e0baa01bc43905d500ae23082ea8053076c0594027837a069a00dc21d037100660e68392802f0cfc13e4003869a0baa000c001064e0c9400582750036005c00180190d4e15cc0688192802f10143168695085a01dc0a2400380020c940b64001864e00a42d280270bae0004140803707fe0184310800305d618342308043002d000e0018001008a06740d0819b050200dc030862107fe17d42bb80290926111c0158273072e139c31d86590aae0f5c35184b706560edc23e83ef0549000e0008045033a06840cd8281006e018431085f50aee00a4023828701e203f431884ed0a86000a023c04503360a0401b80610c420004282863d0a8a000e2218003072e0bac17d8634808b0a0401b80610c4217d42bb8001008a0a14281855300060bac02386a2808b0a0401b80610c42009c2eb85f50aee000401485a5009e011413984e70c7618c432c85570a86012a027c281006e018431085f5000200a428085030a0a19642a985450097110c1928003072e183c17584cf05f60c0c1eb86a3096e111c00a832b076e06bc287404587fe15dc14480f9092e124c2d382eb0c1a172c230804382ee041c21c82e2806f0c94000861f004e17d42bb80290b4a183c01b86210086014417540438d760394029825304aa156407c80be806f183c18185d703ee08a41f884770362076c09082e1008a051c314800c804f17d42bb800103be0c9c192860f00060bac0bd824b094e110c2e5843f004e187c31486bb006e0aec075402780020c9c192860f0606000c17584a70b9600541ff81af004e056200ac43f012a0d4c18f4003864a183c193806f00a21882000c3270002019400a4001864e00a42d280030c42000430f81b70086009e2fa857705d605ec1258443072e0bec31a806d09da028c324400384fe009a000c0290b4a000c00080438bae075c02f82a300b6135c02182c5025e0a42014c07b0aee17d402a807105d615c425385d7064e0c94027860f0c42111c02583ff00d6019c01483350481012e2bb85f505d615c42eb804f0c42111c30783030b9610fc07a807b016a077c30f82fb074e0c340db804b0512140428186590aa609dc35186e7088201cc366847c80e3015403283270029019622a802680ab019402a82eb00df0c9c19280e080ab019423385f50aee03d403d80b503be0c9c2538055064a172c2a581590c1e1b74131866f055e024c04440658bea15dc07a807b0c420c9c192860f00a20bac02a85590d461bac37384b705be11e4139863b0a0a0a1c14481a10939015631e84ed050e0a240f280c704aa048c032405381ca068c3304051860617d42bb80d500aa034430f404f88b6009a025c2eb01ea01b412a8571088e02d4140817f0352013c028805300de15642b086a30dce12dc1db82df0882)) (q (ReplayFast.packedGroup 5 0x1a9c00140218042000a01fc691000500ee3588002806f0f3c0014035870a000a019c12b000500c61188002805f0f84001402b870e000a014c3890005008e1ec8002803f04e4001401d8556000a00dc2ad000500661d28002802f01c403384f8802b019c03884fe802301cc01a400d810a0e8a004c1b3021207ac14a40078152177a002c0570b39000e18580090c4200540018447000a00bc00681d5031a097c008803b037a0e6c050808d032e01240ad8006801b00bc2cb80090c42000c00a85bf00320e74006863b01b2009a008c25f043a091400884b0801b006400a85bf000a00bc2cb807b0bae07143288629007d001600180090c4200542df80190b96001400685970e3a18ec2ab80290d460edc013400d8006172c00280150b7e070c0048621088e00642cb807b0e3a0034273863b064a13bc27b86590aae183c05686a30bae0edc10e80270c52045412181be800b002431080150b7e17d42bb85e70302110c00f8023011e156426a40038032002400a80030036179c0288017015600140d9827101220154015805a802f011c0288037020612c40a6867703fa03740ec805b003a0262001c0090b96006c2f380510006005c01380a105f60ebc02282370962024c02a8366802f005c2e540038036179c0288017004e02841128221008a156c2588002802f00542df8031038619443148597002e0b62018c019002a16fc03d859680330c2c00c401b802a00c200cc02f021200f4019802f0b2e00243108019088e006c01d803f864a00fa017c015005e16fa019c30b0032172c00a85bf0036165c00085e7021200cc01ec39b05fd00ce00a85bf0012188422380290aa215642ab865909da151431f807705b2110c01d8303072e1a4c1a240298012065431040198b2e0c9c2cb80150b7e00042f3810900a200641b24023807a013a00dc30b002a16fc01185e703d6042412280090c42006c2f38051088e0e6c08481eb002a16fc12180290bae071402085cb0066099a020c5970c3e07cc14e83250c1e0c0c1be83830cae020a014c1eb04c200a41068088803700542df80230bce07ac08482b50bce07ac00d83310b95006e2f3810900360bfc30f401b802a16fc00486210bce042400d85d70082090c22681c50bea15dc1088597064a183c08a836509ce0d0c32481e1018e157c03e81708083090c0048621002a16fc22681c503d6012c019c041011203240538077041219e40f1401b8bce042400d402980820224064806500c201c401484d68037006c2f34031804616fa004c0150b7e0024017c5e7004700042cb400380060d92004c00906160a7a004c30b002a16fc004838100da) (q (ReplayFast.packedGroup 4 0x73c021400b82ba006c02a8013001e0204325800a802f0054003801d0036015400784dc8013001c00482bd004a0e0200ac015002d007e00385eb0006003600380388013002400a800d000e033404f8017800e015c04a8044800f0044003829f005e09fc02a803304f5001e0048007002b013c022842d060e01342374009803e015c0048421084e10bc07981ec802301041914009803e014a003c0070012011402b80148013005c1fc802100220024010c02b021200f413a8399078218dc20c865100ee0112004c02b004209d433785410a9213bc32c836f005600b4084802104ea0e641408009088e0fcc1ca847d01b600641db80588033016c00c801b005100860118026800f01ac003806b0032007c010803f085e00d2008c1eb003206cc02d8155035a053413380110489007602d80190062007200bc057064e0c8c00b8262805f09fc0178472804301ac010400980a206cc00480630095008601f87130c9e074c01082a0803b00740144033806e0a0a015c04700920dec01d8033047a013a005c2a9050600c401540038016000a02ec0750005004e009800280b704d4001400f801e000a02bc36b00050096012800280ab101400140538966000a027c62d0005013609d800280930d7400140478716000a022c6950005010e1fa80028083) (ReplayFast.packedGroup 2 0x5600040038011001216342b180050006002c068859a8013001c0578043000300040088007013e0012000c02b0022003400383f9000216342b180d10011003602a805d003100260018274800f00ac0038017002a003400f80090bda0f04187844d0ba6)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458822 : (runProg 5 (evenMask 217) (s2458822,get4 s2458822 0) p2458822).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h28 h30 h44 h50 h58 h59 h60 h64 h76 h84 h92 h100 h106 h110 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458822 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z1391 u92 92),Z2860,Z4116⟩,⟨(R u106 Z476 106),Z1606,(R (R Z3234 u59 59) u64 64),(R u106 Z476 106)⟩,⟨Z788,(R Z2086 u42 42),Z3614,Z788⟩,⟨(R u7 Z1139 7),(R Z2588 u122 122),(R Z3939 u76 76),(R u7 Z1139 7)⟩⟩,⟨⟨(R u65 Z63 65),Z1531,(R u121 Z2936 121),(R Z4156 u50 50)⟩,⟨(R u44 Z553 44),(R u101 (R u65 Z1692 65) 101),Z3322,(R u44 Z553 44)⟩,⟨Z869,(R Z2220 u108 108),Z3753,Z869⟩,⟨Z1196,(R u100 Z2685 100),Z3963,Z1196⟩⟩,⟨⟨Z287,Z1552,(R Z3050 u124 124),Z287⟩,⟨Z690,(R u100 Z1847 100),Z3439,Z690⟩,⟨Z909,(R Z2351 u42 42),Z3858,Z909⟩,⟨Z1228,Z2768,Z4029,Z1228⟩⟩,⟨⟨(R u71 Z369 71),Z1581,(R u121 Z3144 121),(R u71 Z369 71)⟩,⟨(R u71 Z739 71),(R u37 Z1914 37),Z3530,(R u71 Z739 71)⟩,⟨(R Z1049 u5 5),(R (R Z2482 u108 108) u110 110),Z3886,(R Z1049 u5 5)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z2796,Z4069,(R (R (R Z1310 u28 28) u30 30) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z1470 u30 30),(R Z2881 u64 64),Z4129⟩,⟨(R Z487 u76 76),(R (R (R Z1632 u28 28) u30 30) u64 64),Z3260,(R Z487 u76 76)⟩,⟨Z800,(R u121 Z2102 121),Z3619,Z800⟩,⟨(R u7 Z1148 7),(R Z2593 u122 122),(R Z3944 u76 76),(R u7 Z1148 7)⟩⟩,⟨⟨(R u65 Z71 65),Z1536,(R u121 Z2940 121),(R u65 Z71 65)⟩,⟨(R Z621 u5 5),(R u106 (R u100 Z1749 100) 106),Z3331,(R Z621 u5 5)⟩,⟨(R u84 Z892 84),Z2276,Z3774,(R u84 Z892 84)⟩,⟨(R Z1205 u20 20),Z2700,Z4000,(R Z1205 u20 20)⟩⟩,⟨⟨(R u71 Z321 71),Z1556,(R u57 Z3110 57),(R u71 Z321 71)⟩,⟨(R Z704 u110 110),(R u37 Z1875 37),Z3449,(R Z704 u110 110)⟩,⟨(R u84 Z945 84),Z2404,Z3862,(R u84 Z945 84)⟩,⟨(R u57 Z1245 57),Z2780,Z4043,(R u57 Z1245 57)⟩⟩,⟨⟨(R u1 Z398 1),Z1585,(R (R (R Z3180 u30 30) u58 58) u64 64),(R u1 Z398 1)⟩,⟨(R u71 Z748 71),(R u37 (R u7 Z1971 7) 37),Z3564,(R u71 Z748 71)⟩,⟨(R Z1072 u69 69),(R Z2486 u108 108),Z3903,(R Z1072 u69 69)⟩,⟨(R (R Z1336 u92 92) u122 122),Z2800,Z4074,(R (R Z1336 u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1495,Z2901,Z4142⟩,⟨Z519,(R Z1654 u92 92),Z3298,Z519⟩,⟨(R u1 Z817 1),(R (R (R (R u106 Z2166 106) u108 108) u110 110) u122 122),Z3665,(R u1 Z817 1)⟩,⟨(R u71 Z1169 71),(R Z2618 u59 59),(R Z3949 u76 76),(R u71 Z1169 71)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1540,(R u121 Z2944 121),(R u7 (R u1 Z101 1) 7)⟩,⟨Z635,(R u106 Z1755 106),Z3382,Z635⟩,⟨(R u84 Z901 84),(R u37 Z2291 37),Z3820,(R u84 Z901 84)⟩,⟨Z1217,(R u101 Z2732 101),(R Z4011 u50 50),Z1217⟩⟩,⟨⟨(R u7 Z337 7),Z1560,(R u57 Z3117 57),(R u7 Z337 7)⟩,⟨(R u7 Z713 7),(R u101 Z1890 101),Z3488,(R u7 Z713 7)⟩,⟨Z969,Z2414,Z3873,Z969⟩,⟨(R u121 Z1270 121),Z2786,Z4048,(R u121 Z1270 121)⟩⟩,⟨⟨(R u65 Z422 65),Z1590,Z3199,(R u65 Z422 65)⟩,⟨Z764,(R u101 (R u71 Z1997 71) 101),Z3574,Z764⟩,⟨(R Z1102 u30 30),(R u121 Z2516 121),Z3920,(R Z1102 u30 30)⟩,⟨(R (R Z1340 u92 92) u122 122),Z2807,Z4087,(R (R Z1340 u92 92) u122 122)⟩⟩⟩,⟨⟨⟨Z35,Z1499,(R u57 Z2925 57),(R Z4147 u50 50)⟩,⟨(R Z541 u76 76),(R Z1658 u92 92),Z3310,(R Z541 u76 76)⟩,⟨(R u65 Z840 65),Z2170,Z3701,(R u65 Z840 65)⟩,⟨(R u71 Z1175 71),(R u60 Z2652 60),(R Z3955 u76 76),(R u71 Z1175 71)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1545,(R u121 Z3038 121),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z673 u30 30),(R Z1787 u36 36),Z3390,(R Z673 u30 30)⟩,⟨(R u84 Z905 84),(R Z2325 u110 110),Z3830,(R u84 Z905 84)⟩,⟨Z1222,Z2755,Z4020,Z1222⟩⟩,⟨⟨(R u7 Z344 7),Z1566,(R u121 Z3137 121),(R u7 Z344 7)⟩,⟨(R u7 Z720 7),(R u101 (R Z1904 u69 69) 101),Z3505,(R u7 Z720 7)⟩,⟨(R (R u84 Z1021 84) u92 92),(R u44 Z2436 44),Z3879,(R (R u84 Z1021 84) u92 92)⟩,⟨(R u121 Z1277 121),Z2792,Z4060,(R u121 Z1277 121)⟩⟩,⟨⟨Z443,Z1597,(R (R Z3210 u110 110) u122 122),Z443⟩,⟨Z775,Z2051,Z3591,Z775⟩,⟨Z1128,(R u121 Z2529 121),(R Z3928 u50 50),Z1128⟩,⟨(R (R Z1365 u28 28) u59 59),Z2839,Z4095,(R (R Z1365 u28 28) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z1392 u92 92),Z2863,(R Z4120 u50 50)⟩,⟨(R u106 Z484 106),Z1614,(R (R Z3236 u59 59) u64 64),(R u106 Z484 106)⟩,⟨Z794,(R u121 (R u106 Z2093 106) 121),Z3615,Z794⟩,⟨(R u7 Z1141 7),(R Z2589 u122 122),(R Z3941 u76 76),(R u7 Z1141 7)⟩⟩,⟨⟨(R u65 Z64 65),Z1533,(R u121 Z2937 121),(R Z4157 u50 50)⟩,⟨(R u44 Z559 44),(R u101 (R u65 Z1698 65) 101),Z3324,(R u44 Z559 44)⟩,⟨Z881,(R u60 (R u44 Z2229 44) 60),Z3754,Z881⟩,⟨Z1197,(R u84 Z2686 84),Z3972,Z1197⟩⟩,⟨⟨Z290,Z1553,(R (R u60 (R (R (R Z3074 u28 28) u58 58) u59 59) 60) u64 64),Z290⟩,⟨(R Z701 u110 110),(R u100 Z1848 100),Z3443,(R Z701 u110 110)⟩,⟨Z915,Z2382,Z3859,Z915⟩,⟨(R u57 Z1239 57),Z2769,Z4030,(R u57 Z1239 57)⟩⟩,⟨⟨Z386,Z1582,(R u121 Z3149 121),Z386⟩,⟨(R u71 Z740 71),(R u37 Z1915 37),Z3534,(R u71 Z740 71)⟩,⟨Z1051,(R (R Z2483 u108 108) u110 110),(R Z3895 u76 76),Z1051⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z2797,Z4071,(R (R (R Z1311 u28 28) u30 30) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z1472 u30 30),(R Z2883 u64 64),Z4131⟩,⟨Z493,Z1635,Z3263,Z493⟩,⟨Z804,(R u121 Z2106 121),Z3620,Z804⟩,⟨(R u7 Z1149 7),Z2594,(R Z3945 u76 76),(R u7 Z1149 7)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1537,(R u121 Z2941 121),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z625 u5 5),(R u100 Z1750 100),Z3333,(R Z625 u5 5)⟩,⟨(R u84 Z894 84),(R u37 Z2278 37),Z3784,(R u84 Z894 84)⟩,⟨(R u84 Z1209 84),(R u37 Z2703 37),Z4001,(R u84 Z1209 84)⟩⟩,⟨⟨(R u71 Z330 71),Z1557,(R u57 Z3111 57),(R u71 Z330 71)⟩,⟨Z705,(R u37 Z1882 37),Z3452,Z705⟩,⟨(R u84 Z947 84),Z2409,Z3864,(R u84 Z947 84)⟩,⟨(R u57 Z1248 57),Z2781,(R Z4044 u50 50),(R u57 Z1248 57)⟩⟩,⟨⟨(R u65 Z415 65),Z1586,(R (R (R Z3181 u30 30) u58 58) u64 64),(R u65 Z415 65)⟩,⟨(R u71 Z749 71),(R u37 (R u7 Z1973 7) 37),Z3566,(R u71 Z749 71)⟩,⟨Z1076,(R (R Z2487 u108 108) u110 110),Z3905,Z1076⟩,⟨(R (R Z1337 u92 92) u122 122),Z2802,Z4075,(R (R Z1337 u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1496,Z2908,Z4143⟩,⟨Z535,(R Z1655 u92 92),Z3300,Z535⟩,⟨(R u1 Z821 1),(R (R (R u106 Z2167 106) u108 108) u122 122),Z3666,(R u1 Z821 1)⟩,⟨(R u71 Z1171 71),Z2641,(R Z3952 u76 76),(R u71 Z1171 71)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1542,(R (R u121 Z2945 121) u122 122),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z647 u69 69),(R u106 Z1756 106),Z3384,(R Z647 u69 69)⟩,⟨(R u84 Z902 84),(R u101 Z2313 101),Z3823,(R u84 Z902 84)⟩,⟨(R u84 Z1219 84),(R u101 Z2742 101),Z4015,(R u84 Z1219 84)⟩⟩,⟨⟨(R u7 Z340 7),Z1562,(R u57 Z3118 57),(R u7 Z340 7)⟩,⟨(R u7 Z714 7),(R u101 Z1891 101),Z3491,(R u7 Z714 7)⟩,⟨(R (R u84 Z1017 84) u92 92),Z2415,Z3874,(R (R u84 Z1017 84) u92 92)⟩,⟨(R u121 Z1271 121),Z2788,Z4050,(R u121 Z1271 121)⟩⟩,⟨⟨(R u65 Z424 65),Z1591,(R (R Z3205 u110 110) u122 122),(R u65 Z424 65)⟩,⟨Z768,(R u101 (R u71 Z1999 71) 101),Z3575,Z768⟩,⟨Z1104,(R u121 Z2519 121),Z3923,Z1104⟩,⟨Z1341,Z2811,Z4088,Z1341⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1527,(R u57 Z2927 57),Z4152⟩,⟨(R Z544 u76 76),(R u37 (R u1 Z1672 1) 37),Z3317,(R Z544 u76 76)⟩,⟨(R u65 Z856 65),(R u44 Z2177 44),Z3742,(R u65 Z856 65)⟩,⟨Z1182,(R u100 Z2676 100),(R Z3956 u76 76),Z1182⟩⟩,⟨⟨Z141,Z1546,(R u121 Z3039 121),Z141⟩,⟨(R Z675 u30 30),(R u100 Z1799 100),Z3424,(R Z675 u30 30)⟩,⟨(R u84 Z906 84),Z2332,Z3832,(R u84 Z906 84)⟩,⟨(R u84 Z1225 84),Z2757,Z4023,(R u84 Z1225 84)⟩⟩,⟨⟨(R u71 Z362 71),Z1568,(R u121 Z3138 121),(R u71 Z362 71)⟩,⟨(R u7 Z725 7),(R u37 Z1907 37),Z3519,(R u7 Z725 7)⟩,⟨(R (R u84 Z1022 84) u92 92),(R u44 Z2448 44),Z3880,(R (R u84 Z1022 84) u92 92)⟩,⟨(R u121 Z1279 121),Z2793,Z4061,(R u121 Z1279 121)⟩⟩,⟨⟨Z452,Z1598,Z3211,Z452⟩,⟨Z778,(R u100 Z2054 100),Z3593,Z778⟩,⟨(R u7 Z1132 7),(R u121 Z2532 121),Z3931,(R u7 Z1132 7)⟩,⟨(R Z1388 u92 92),Z2841,Z4096,(R Z1388 u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1393,Z2872,(R Z4121 u50 50)⟩,⟨(R u106 Z485 106),(R (R (R Z1628 u28 28) u30 30) u64 64),Z3258,(R u106 Z485 106)⟩,⟨Z798,(R u121 (R u106 Z2096 106) 121),Z3616,Z798⟩,⟨(R u7 Z1143 7),(R Z2591 u122 122),(R Z3942 u76 76),(R u7 Z1143 7)⟩⟩,⟨⟨(R u65 Z69 65),Z1534,(R u121 Z2938 121),Z4163⟩,⟨(R Z567 u28 28),(R u101 (R u65 Z1703 65) 101),Z3325,(R Z567 u28 28)⟩,⟨(R (R Z887 u20 20) u50 50),(R u60 (R u44 Z2233 44) 60),Z3755,(R (R Z887 u20 20) u50 50)⟩,⟨Z1202,(R u100 (R u84 Z2689 84) 100),(R Z3974 u50 50),Z1202⟩⟩,⟨⟨Z293,Z1554,Z3105,Z293⟩,⟨(R Z702 u110 110),(R (R u100 Z1865 100) u108 108),Z3445,(R Z702 u110 110)⟩,⟨Z917,Z2394,Z3860,Z917⟩,⟨(R u57 Z1242 57),Z2773,Z4032,(R u57 Z1242 57)⟩⟩,⟨⟨(R u1 Z389 1),Z1583,(R u121 Z3150 121),(R u1 Z389 1)⟩,⟨(R u71 Z742 71),(R u101 Z1934 101),Z3545,(R u71 Z742 71)⟩,⟨Z1054,(R (R Z2484 u108 108) u110 110),(R Z3896 u76 76),Z1054⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z2798,Z4072,(R (R (R Z1314 u28 28) u30 30) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1489,(R Z2884 u64 64),Z4140⟩,⟨Z499,Z1636,Z3293,Z499⟩,⟨(R Z805 u76 76),(R u121 Z2109 121),Z3645,(R Z805 u76 76)⟩,⟨(R u71 Z1161 71),Z2601,(R Z3946 u76 76),(R u71 Z1161 71)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1538,(R u121 Z2942 121),(R u7 (R u1 Z99 1) 7)⟩,⟨Z628,(R u106 (R u100 Z1752 100) 106),Z3339,Z628⟩,⟨Z895,(R u37 Z2281 37),Z3810,Z895⟩,⟨(R u84 Z1213 84),(R u37 Z2710 37),Z4004,(R u84 Z1213 84)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1558,(R u57 Z3112 57),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u7 Z707 7),(R u37 Z1885 37),Z3458,(R u7 Z707 7)⟩,⟨(R u84 Z948 84),Z2411,Z3866,(R u84 Z948 84)⟩,⟨(R u121 Z1265 121),Z2783,Z4045,(R u121 Z1265 121)⟩⟩,⟨⟨(R u65 Z418 65),Z1588,(R (R Z3183 u30 30) u58 58),(R u65 Z418 65)⟩,⟨Z758,(R u37 (R u7 Z1974 7) 37),Z3570,Z758⟩,⟨Z1080,(R u57 Z2499 57),Z3910,Z1080⟩,⟨(R (R Z1338 u92 92) u122 122),Z2804,Z4077,(R (R Z1338 u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1497,Z2910,Z4145⟩,⟨Z538,Z1656,Z3304,Z538⟩,⟨(R u1 Z823 1),(R (R (R u106 Z2168 106) u110 110) u122 122),Z3668,(R u1 Z823 1)⟩,⟨(R u71 Z1172 71),Z2644,(R Z3953 u76 76),(R u71 Z1172 71)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1543,(R u121 Z3036 121),(R u71 (R u65 Z125 65) 71)⟩,⟨Z652,(R u106 Z1758 106),Z3385,Z652⟩,⟨(R u84 Z903 84),(R u101 Z2316 101),Z3828,(R u84 Z903 84)⟩,⟨(R u84 Z1220 84),Z2748,Z4017,(R u84 Z1220 84)⟩⟩,⟨⟨(R u7 Z342 7),Z1563,(R u121 Z3132 121),(R u7 Z342 7)⟩,⟨(R u7 Z716 7),(R u101 Z1898 101),Z3500,(R u7 Z716 7)⟩,⟨(R (R u84 Z1018 84) u92 92),Z2418,Z3875,(R (R u84 Z1018 84) u92 92)⟩,⟨(R u121 Z1274 121),Z2790,Z4057,(R u121 Z1274 121)⟩⟩,⟨⟨(R u65 Z427 65),Z1594,(R (R Z3207 u110 110) u122 122),(R u65 Z427 65)⟩,⟨Z770,(R u101 (R u71 Z2000 71) 101),Z3579,Z770⟩,⟨Z1121,(R u121 Z2523 121),Z3924,Z1121⟩,⟨(R (R Z1363 u28 28) u59 59),Z2829,(R Z4091 u50 50),(R (R Z1363 u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1528,(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z4153 u50 50)⟩,⟨Z547,(R u37 (R u1 Z1677 1) 37),Z3319,Z547⟩,⟨Z859,(R Z2217 u108 108),Z3746,Z859⟩,⟨Z1184,(R u100 Z2679 100),(R Z3958 u76 76),Z1184⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),Z1547,(R u121 Z3040 121),(R (R Z164 u20 20) u36 36)⟩,⟨(R Z678 u30 30),Z1817,Z3427,(R Z678 u30 30)⟩,⟨Z907,Z2339,Z3833,Z907⟩,⟨(R u84 Z1226 84),Z2762,Z4026,(R u84 Z1226 84)⟩⟩,⟨⟨(R u71 Z366 71),Z1569,(R u121 Z3142 121),(R u71 Z366 71)⟩,⟨(R u71 Z733 71),(R u37 Z1908 37),Z3524,(R u71 Z733 71)⟩,⟨Z1025,Z2450,Z3881,Z1025⟩,⟨(R u121 Z1280 121),Z2794,Z4063,(R u121 Z1280 121)⟩⟩,⟨⟨Z454,Z1600,(R (R Z3232 u59 59) u64 64),Z454⟩,⟨Z780,(R u100 Z2055 100),Z3596,Z780⟩,⟨(R u7 Z1135 7),Z2537,Z3932,(R u7 Z1135 7)⟩,⟨(R Z1389 u92 92),Z2858,Z4100,(R Z1389 u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z1469 u30 30),(R Z2880 u64 64),Z4124⟩,⟨(R u106 Z486 106),(R (R (R Z1629 u28 28) u30 30) u64 64),Z3259,(R u106 Z486 106)⟩,⟨Z799,(R u121 (R u106 Z2100 106) 121),Z3617,Z799⟩,⟨(R u7 Z1145 7),(R Z2592 u122 122),(R Z3943 u76 76),(R u7 Z1145 7)⟩⟩,⟨⟨(R u65 Z70 65),Z1535,(R u121 Z2939 121),(R u65 Z70 65)⟩,⟨Z599,(R u101 (R u65 Z1704 65) 101),Z3328,Z599⟩,⟨(R u84 Z891 84),(R u60 (R u44 Z2242 44) 60),Z3756,(R u84 Z891 84)⟩,⟨(R Z1203 u20 20),(R u100 (R u84 Z2692 84) 100),Z3999,(R Z1203 u20 20)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1555,(R u57 Z3106 57),(R u7 (R Z317 u5 5) 7)⟩,⟨(R Z703 u110 110),(R (R u100 Z1870 100) u108 108),Z3446,(R Z703 u110 110)⟩,⟨(R Z940 u20 20),Z2401,Z3861,(R Z940 u20 20)⟩,⟨(R u57 Z1244 57),(R Z2776 u50 50),Z4042,(R u57 Z1244 57)⟩⟩,⟨⟨(R u1 Z392 1),Z1584,Z3158,(R u1 Z392 1)⟩,⟨(R u71 Z745 71),(R u101 Z1937 101),Z3563,(R u71 Z745 71)⟩,⟨Z1058,(R Z2485 u110 110),Z3902,Z1058⟩,⟨Z1331,Z2799,(R Z4073 u50 50),Z1331⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1494,(R Z2885 u64 64),(R Z4141 u50 50)⟩,⟨Z503,(R Z1653 u92 92),Z3294,Z503⟩,⟨(R u1 Z814 1),(R (R (R (R u106 Z2164 106) u108 108) u110 110) u122 122),Z3663,(R u1 Z814 1)⟩,⟨(R u71 Z1163 71),(R Z2615 u59 59),(R Z3947 u76 76),(R u71 Z1163 71)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1539,(R u121 Z2943 121),(R u7 (R u1 Z100 1) 7)⟩,⟨Z631,(R u106 (R u100 Z1753 100) 106),Z3351,Z631⟩,⟨Z897,(R u37 Z2285 37),Z3816,Z897⟩,⟨(R u84 Z1215 84),(R u101 Z2729 101),Z4009,(R u84 Z1215 84)⟩⟩,⟨⟨Z334,Z1559,(R u57 Z3116 57),Z334⟩,⟨(R u7 Z710 7),(R u37 (R Z1888 u5 5) 37),Z3469,(R u7 Z710 7)⟩,⟨(R u84 Z952 84),Z2412,Z3868,(R u84 Z952 84)⟩,⟨(R u121 Z1268 121),Z2784,Z4046,(R u121 Z1268 121)⟩⟩,⟨⟨(R u65 Z421 65),Z1589,(R (R (R Z3184 u30 30) u58 58) u64 64),(R u65 Z421 65)⟩,⟨Z761,(R u101 (R u71 Z1988 71) 101),Z3572,Z761⟩,⟨(R Z1100 u30 30),(R Z2511 u50 50),Z3914,(R Z1100 u30 30)⟩,⟨(R Z1339 u122 122),Z2806,Z4078,(R Z1339 u122 122)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1498,Z2911,Z4146⟩,⟨(R Z540 u76 76),(R Z1657 u92 92),Z3306,(R Z540 u76 76)⟩,⟨(R u1 Z830 1),(R (R (R (R u106 Z2169 106) u108 108) u110 110) u122 122),Z3670,(R u1 Z830 1)⟩,⟨(R u71 Z1174 71),Z2647,(R (R Z3954 u50 50) u76 76),(R u71 Z1174 71)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1544,(R u121 Z3037 121),(R u71 (R u65 Z126 65) 71)⟩,⟨Z653,Z1765,Z3386,Z653⟩,⟨(R u84 Z904 84),(R u101 Z2317 101),Z3829,(R u84 Z904 84)⟩,⟨(R u84 Z1221 84),Z2753,Z4019,(R u84 Z1221 84)⟩⟩,⟨⟨(R u7 Z343 7),Z1565,(R u121 Z3136 121),(R u7 Z343 7)⟩,⟨(R u7 Z719 7),(R u101 Z1901 101),Z3501,(R u7 Z719 7)⟩,⟨(R (R u84 Z1020 84) u92 92),Z2434,Z3876,(R (R u84 Z1020 84) u92 92)⟩,⟨(R u121 Z1276 121),Z2791,(R Z4059 u50 50),(R u121 Z1276 121)⟩⟩,⟨⟨Z440,Z1595,(R (R Z3209 u110 110) u122 122),Z440⟩,⟨Z772,Z2011,Z3589,Z772⟩,⟨Z1123,(R u121 Z2525 121),(R Z3927 u50 50),Z1123⟩,⟨(R (R Z1364 u28 28) u59 59),Z2833,(R Z4092 u50 50),(R (R Z1364 u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1530,(R u121 Z2935 121),(R Z4154 u50 50)⟩,⟨(R u44 Z550 44),(R u37 (R u1 Z1678 1) 37),Z3321,(R u44 Z550 44)⟩,⟨Z864,(R Z2219 u108 108),Z3752,Z864⟩,⟨Z1191,(R u100 (R u84 Z2683 84) 100),(R Z3959 u76 76),Z1191⟩⟩,⟨⟨(R u100 (R u84 Z186 84) 100),Z1551,(R u121 Z3041 121),(R u100 (R u84 Z186 84) 100)⟩,⟨Z681,(R u100 Z1845 100),Z3434,Z681⟩,⟨Z908,Z2349,Z3854,Z908⟩,⟨(R u84 Z1227 84),Z2767,(R Z4028 u50 50),(R u84 Z1227 84)⟩⟩,⟨⟨(R u71 Z368 71),Z1580,(R u121 Z3143 121),(R u71 Z368 71)⟩,⟨(R u71 Z736 71),(R u37 Z1913 37),Z3525,(R u71 Z736 71)⟩,⟨(R Z1046 u5 5),Z2471,Z3883,(R Z1046 u5 5)⟩,⟨Z1288,Z2795,Z4066,Z1288⟩⟩,⟨⟨(R u106 Z473 106),Z1604,(R (R Z3233 u59 59) u64 64),(R u106 Z473 106)⟩,⟨Z787,Z2057,Z3613,Z787⟩,⟨(R u7 Z1137 7),Z2577,Z3936,(R u7 Z1137 7)⟩,⟨(R Z1390 u92 92),Z2859,Z4102,(R Z1390 u92 92)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2458822 ok2458822)
