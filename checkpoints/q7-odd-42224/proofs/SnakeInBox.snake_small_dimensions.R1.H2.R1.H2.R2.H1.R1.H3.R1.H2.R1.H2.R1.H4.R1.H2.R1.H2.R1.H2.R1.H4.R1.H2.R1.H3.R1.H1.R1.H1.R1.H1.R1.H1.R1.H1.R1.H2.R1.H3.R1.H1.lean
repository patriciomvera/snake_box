import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2478461 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 102266124582956) (lf 286725) (lf 286725)) (lf 4228243495) (lf 1540282755446259734) (lf 141304359002337)) (node (node (lf 2214731789) (lf 15033172035) (lf 2214731789) (lf 2214731789)) (lf 16711688377) (lf 53332690001951) (lf 3260715)) (node (lf 120409073901723) (lf 35738356260897) (lf 827465) (lf 3490145)) (node (lf 15369347237) (lf 1925325) (lf 2056419) (lf 15033491552))) (node (node (node (lf 1351813) (lf 12214362166) (lf 1351813) (lf 1351813)) (lf 35737416605737) (lf 136903762043033) (lf 3285391)) (node (node (lf 1812127763) (lf 123158724870216) (lf 1812127763) (lf 1812127763)) (lf 1126004372998078618) (lf 53332690051153) (lf 3277117)) (node (lf 4228112407) (lf 811075) (lf 15906726059) (lf 3375481)) (node (lf 22542605918217) (lf 15906513101) (lf 8523849851) (lf 10201096216))) (node (node (node (lf 40133852274697) (lf 109963645616186) (lf 40133852274697) (lf 40133852274697)) (lf 3959840787) (lf 14832853147) (lf 3211535)) (node (node (lf 1745029) (lf 17046683727) (lf 1745029) (lf 1745029)) (lf 35738356211743) (lf 15504023779) (lf 3260743)) (node (lf 53330676293663) (lf 125908377247941) (lf 139104127639725) (lf 3359103)) (node (lf 58827831894059) (lf 53331750363153) (lf 16846250171) (lf 12886179904))) (node (node (node (lf 112711552966797) (lf 116561118134336) (lf 112711552966797) (lf 112711552966797)) (lf 101717107859607) (lf 139103053766813) (lf 3522841)) (node (node (lf 1253401) (lf 138553498501216) (lf 1253401) (lf 1253401)) (lf 106115691372703) (lf 131407143526599) (lf 3424599)) (node (lf 8265006124671490523280) (lf 4899512329) (lf 1144045712696787118) (lf 12214919222)) (node (lf 130304007577771) (lf 14698569875) (lf 2089087) (lf 102265856147496)))) (node (node (node (node (lf 1204357) (lf 11543371820) (lf 1204357) (lf 1204357)) (lf 12819243183) (lf 119311441649815) (lf 141304358772929)) (node (node (lf 5435957257) (lf 15435874371) (lf 5435957257) (lf 5435957257)) (lf 106115288604825) (lf 105785658228184424664121374) (lf 3440941)) (node (lf 10805813403) (lf 1441187619047702560) (lf 6778593321) (lf 3424613)) (node (lf 30239321546787) (lf 1925339) (lf 1859763) (lf 16643981319))) (node (node (node (lf 73735) (lf 13893025846) (lf 73735) (lf 73735)) (lf 4362477609) (lf 136904298930377) (lf 3449251)) (node (node (lf 1728659) (lf 138551887888456) (lf 1728659) (lf 1728659)) (lf 68723839311931) (lf 12986944728738600452128) (lf 3350935)) (node (lf 10805829783) (lf 1859779) (lf 9224444023324234498218) (lf 3473785)) (node (lf 10920688686960707141640) (lf 15906480269) (lf 8523833451) (lf 116558433779736))) (node (node (node (lf 110512261111941) (lf 117660227125306) (lf 110512261111941) (lf 110512261111941)) (lf 12550856883) (lf 9224371956933029675162) (lf 3326223)) (node (node (lf 47830433718291) (lf 136353669906516) (lf 47830433718291) (lf 47830433718291)) (lf 34638576148511) (lf 6778560549) (lf 3195211)) (node (lf 53330676293649) (lf 1630279) (lf 139104127393965) (lf 3473791)) (node (lf 102816082665643) (lf 941365585509941392) (lf 68726792364093) (lf 1278031))) (node (node (node (lf 9961593105864873607174) (lf 126456722931776) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 855785096552431766) (lf 139103053717661) (lf 3326235)) (node (node (lf 153933305790472) (lf 139653278580836) (lf 153933305790472) (lf 153933305790472)) (lf 105015911309471) (lf 127008761233574) (lf 3490139)) (node (lf 1351717) (lf 972891882211819716) (lf 7449747505) (lf 1597447)) (node (lf 1062946280693907620) (lf 186923151433810) (lf 1720444884026638398) (lf 109962437656616)))) (node (node (node (node (lf 106662426886276) (lf 123156845821996) (lf 106662426886276) (lf 106662426886276)) (lf 16040452267) (lf 999917878962077846) (lf 141303956119745)) (node (node (lf 82209907429036952849055752) (lf 16912449603) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1531963) (lf 140202833862875) (lf 3424567)) (node (lf 990879889489084556) (lf 141300197695649) (lf 7449976939) (lf 3408241)) (node (lf 100617059377319) (lf 6241787981) (lf 3080313) (lf 17046683655))) (node (node (node (lf 1122439) (lf 125356540198966) (lf 1122439) (lf 1122439)) (lf 106114751766697) (lf 9150593986187843240088) (lf 3178761)) (node (node (lf 1253523) (lf 14362001487) (lf 1253523) (lf 1253523)) (lf 1423205656064114732) (lf 123709890961569) (lf 3473729)) (node (lf 12819095707) (lf 46734143692805) (lf 68726792478765) (lf 3219847)) (node (lf 828755251310133384) (lf 909391) (lf 8255135803) (lf 126454038577176))) (node (node (node (lf 7379382255801213173892) (lf 136351925076026) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1515685) (lf 68725718605909) (lf 3227927)) (node (node (lf 47832447049751) (lf 125358687682646) (lf 47832447049751) (lf 47832447049751)) (lf 69823216672815) (lf 125909249589412) (lf 3178833)) (node (lf 123705863954589) (lf 127008023060679) (lf 8523735147) (lf 10201653272)) (node (lf 1417261) (lf 6107603027) (lf 1711436585126035516) (lf 15033663584))) (node (node (node (lf 1695889) (lf 13422362691) (lf 1695889) (lf 1695889)) (lf 12416639129) (lf 9298167940976811344028) (lf 3326241)) (node (node (lf 10805780617) (lf 138555109113976) (lf 10805780617) (lf 10805780617)) (lf 140200551833775) (lf 8121016421) (lf 3211615)) (node (lf 10773348921001831055364) (lf 972891882211803272) (lf 1657385143260282928) (lf 13422878792)) (node (lf 1433647) (lf 119311307530437) (lf 141304358887615) (lf 117659019165736)))) (node (node (node (node (lf 2483134469) (lf 138550008840236) (lf 2483134469) (lf 2483134469)) (lf 1450033) (lf 136904298930391) (lf 3187075)) (node (node (lf 14026940553) (lf 13422420040) (lf 14026940553) (lf 14026940553)) (lf 94905178124557991190806554) (lf 8265145767599913156766) (lf 3359035)) (node (lf 4228128799) (lf 1597507) (lf 7181459499) (lf 3391859)) (node (lf 819750800968704134) (lf 5167947789) (lf 140754200232120) (lf 94568200896536))) (node (node (node (lf 1122313) (lf 139650191573046) (lf 1122313) (lf 1122313)) (lf 864788446912512144) (lf 6376087579) (lf 3195149)) (node (node (lf 1253509) (lf 15301640271) (lf 1253509) (lf 1253509)) (lf 35738356244527) (lf 9445746396616225063072) (lf 3178821)) (node (lf 14966841503) (lf 117111747322053) (lf 8389500973) (lf 3441021)) (node (lf 58827026571307) (lf 1958095) (lf 16980598971) (lf 11275567144))) (node (node (node (lf 95117487743109) (lf 13087801408) (lf 95117487743109) (lf 95117487743109)) (lf 1396149973036711974) (lf 68725718556749) (lf 3408153)) (node (node (lf 100615985504407) (lf 139652339056726) (lf 100615985504407) (lf 100615985504407)) (lf 106115691405487) (lf 7449927751) (lf 3391829)) (node (lf 123708011454621) (lf 44535120453701) (lf 69826438324327) (lf 11275395112)) (node (lf 90673421184014633310388236) (lf 14430150867) (lf 140754468946156) (lf 16912711804))) (node (node (node (lf 1695903) (lf 14227767363) (lf 1695903) (lf 1695903)) (lf 101717107875993) (lf 1826911) (lf 3309863)) (node (lf 1270064574955216914) (lf 9371810785588483047582) (lf 843817) (lf 3342687)) (node (lf 11342749829) (lf 12175328519692063703106) (lf 811091) (lf 14228185172)) (node (lf 7449485359) (lf 47834326425623) (lf 1153061709118423230) (lf 136350717116456))))) (node (node (node (node (node (lf 286739) (lf 11543273516) (lf 286739) (lf 286739)) (lf 7449468967) (lf 122610110882003) (lf 141304359002305)) (node (node (lf 5435957261) (lf 15033983072) (lf 5435957261) (lf 5435957261)) (lf 12416524441) (lf 69825498701855) (lf 3309867)) (node (lf 120409073868947) (lf 35738356162593) (lf 827433) (lf 3514795)) (node (lf 15369281669) (lf 1794255) (lf 2056403) (lf 15301640199))) (node (node (node (lf 1613957) (lf 13087719478) (lf 1613957) (lf 1613957)) (lf 35737416605713) (lf 136904298930389) (lf 3326211)) (node (node (lf 10109185075051814371347) (lf 125357748158536) (lf 10109185075051814371347) (lf 10109185075051814371347)) (lf 1126004372998013082) (lf 53332690051105) (lf 3326269)) (node (lf 6375596055) (lf 1614019) (lf 16040943843) (lf 3408249)) (node (lf 3288670247) (lf 14027432077) (lf 8389615723) (lf 13087473688))) (node (node (node (lf 40134926082057) (lf 12482895930) (lf 40134926082057) (lf 40134926082057)) (lf 1499315) (lf 14967070931) (lf 3244303)) (node (node (lf 954848893111255172) (lf 17047347326) (lf 954848893111255172) (lf 954848893111255172)) (lf 69823350956087) (lf 15772459235) (lf 3342663)) (node (lf 35736342700049) (lf 125908377182341) (lf 139104127590605) (lf 3383707)) (node (lf 58827831861283) (lf 6510223377) (lf 16846119099) (lf 1278019))) (node (node (node (lf 918828891648401540) (lf 117660629778496) (lf 918828891648401540) (lf 918828891648401540)) (lf 855785096552530086) (lf 139103322218701) (lf 3195163)) (node (node (lf 18143619768329) (lf 139653010145376) (lf 18143619768329) (lf 18143619768329)) (lf 140200686117047) (lf 131407143526567) (lf 3490135)) (node (lf 2617548835) (lf 12101424440460528091144) (lf 909421) (lf 12483354682)) (node (lf 130303739125901) (lf 8043744303020015894674) (lf 1720444884832075870) (lf 105564391079976)))) (node (node (node (node (lf 1597573) (lf 13892943916) (lf 1597573) (lf 1597573)) (lf 16040468655) (lf 999917878962176198) (lf 141304224751841)) (node (node (lf 3288604689) (lf 15436636262) (lf 3288604689) (lf 3288604689)) (lf 136902151184553) (lf 105785658228184424395685918) (lf 3522861)) (node (lf 10537361549) (lf 1441187619047604256) (lf 991305) (lf 3359083)) (node (lf 30239724216359) (lf 1053962173398220994) (lf 1728691) (lf 16644104312))) (node (node (node (lf 188423) (lf 116560447045686) (lf 188423) (lf 188423)) (lf 4362477585) (lf 136904298930329) (lf 3482023)) (node (node (lf 10403111059) (lf 139651399532616) (lf 10403111059) (lf 10403111059)) (lf 68723570860077) (lf 1585320401457250336) (lf 3375425)) (node (lf 12819112095) (lf 1613893) (lf 1941613) (lf 3506553)) (node (lf 6789194545579406164104) (lf 663631) (lf 8523833435) (lf 117657945423896))) (node (node (node (lf 92919001391241) (lf 123157785346106) (lf 92919001391241) (lf 92919001391241)) (lf 12282388627) (lf 1810525) (lf 3457297)) (node (node (lf 30238650343447) (lf 138552693194836) (lf 30238650343447) (lf 30238650343447)) (lf 69823216705591) (lf 13134568224772871192612) (lf 3244363)) (node (lf 10625612834976808763408) (lf 98530627489893313900199942) (lf 1067481769849749676) (lf 3506559)) (node (lf 129205167038635) (lf 1008921229322190992) (lf 1711436586065690716) (lf 1695900))) (node (node (node (lf 1187975) (lf 136352327729216) (lf 1187975) (lf 1187975)) (lf 855784546461073558) (lf 139103053652125) (lf 3522847)) (node (node (lf 1261025489527685128) (lf 136354877866086) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 140200551866551) (lf 130857387475110) (lf 3178845)) (node (lf 24741763391523) (lf 7969930299079227113608) (lf 892977) (lf 1105987)) (node (lf 1062946280693907596) (lf 186922681647172) (lf 141304358985967) (lf 11274936360)))) (node (node (node (node (lf 1089541) (lf 125355869110316) (lf 1089541) (lf 1089541)) (lf 12819226791) (lf 999917328870719638) (lf 1157564759124213952)) (node (node (lf 10805715085) (lf 16913031292) (lf 10805715085) (lf 10805715085)) (lf 94905178124558541550665770) (lf 140202833862871) (lf 3473719)) (node (lf 1302559) (lf 1153027620231119024) (lf 7315742763) (lf 3457393)) (node (lf 127005338443943) (lf 5436448781) (lf 141303956054201) (lf 17046757502))) (node (node (node (lf 1237127) (lf 126456051843126) (lf 1237127) (lf 1237127)) (lf 106114751766673) (lf 9150593986187708924056) (lf 3211529)) (node (node (lf 1286291) (lf 14362992726) (lf 1286291) (lf 1286291)) (lf 1423205656265465900) (lf 8302034753247350751392) (lf 3506497)) (node (lf 14966579355) (lf 55531042086981) (lf 8389501029) (lf 3375485)) (node (lf 828759099802173576) (lf 1712335) (lf 17114833147) (lf 136349643374616))) (node (node (node (lf 7379454317793297612932) (lf 138550948364346) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 12349489316) (lf 53332555767885) (lf 3277079)) (node (node (lf 84022336846697872777953286) (lf 126458199326806) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 69823216672799) (lf 1062975421309026468) (lf 3211601)) (node (lf 123708011454623) (lf 7896134315035445444742) (lf 7449960495) (lf 1277959)) (node (lf 59926672416811) (lf 5704933395) (lf 141304224768237) (lf 15302099044))) (node (node (node (lf 1302663) (lf 13423370312) (lf 1302663) (lf 1302663)) (lf 16711622839) (lf 9298167940976811278492) (lf 3227941)) (node (node (lf 7969822190145161576584) (lf 139654620758136) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 140200551833759) (lf 6913040425) (lf 3244383)) (node (lf 11611218085) (lf 745549) (lf 1007715) (lf 1105999)) (node (lf 3288719403) (lf 14832836821) (lf 141304358756543) (lf 123156577386536)))) (node (node (node (node (lf 1122437) (lf 139649520484396) (lf 1122437) (lf 1122437)) (lf 35737416622125) (lf 123709622509721) (lf 3195139)) (node (node (lf 11879587985) (lf 13893173320) (lf 11879587985) (lf 11879587985)) (lf 105015911211163) (lf 9371954918371161129118) (lf 3391803)) (node (lf 6375612447) (lf 565315) (lf 109412288176133265261609002) (lf 3424627)) (node (lf 1035923583082487942) (lf 7315628109) (lf 16711876792) (lf 100065759117336))) (node (node (node (lf 22541666164741) (lf 105565599039546) (lf 22541666164741) (lf 22541666164741)) (lf 3959873587) (lf 104576584825608357357961242) (lf 3244301)) (node (node (lf 1745049) (lf 16643981391) (lf 1745049) (lf 1745049)) (lf 35738356244511) (lf 1859683) (lf 3227973)) (node (lf 1318945) (lf 125907840344261) (lf 68726792233005) (lf 3473789)) (node (lf 32438613270563) (lf 1712209) (lf 17114816747) (lf 11544002604))) (node (node (node (lf 95118293082253) (lf 109964048269376) (lf 95118293082253) (lf 95118293082253)) (lf 1396149973036711958) (lf 12839492374438441861196) (lf 3424537)) (node (node (lf 118209782145171) (lf 125359358771296) (lf 118209782145171) (lf 118209782145171)) (lf 106115691405471) (lf 7449927719) (lf 3424597)) (node (lf 123708011454617) (lf 4899528773) (lf 140203773485287) (lf 11543085063)) (node (lf 90673421238059478307651596) (lf 14295916691) (lf 140754468946140) (lf 17046929534))) (node (node (node (lf 927837191354318982) (lf 14228676692) (lf 927837191354318982) (lf 927837191354318982)) (lf 136901614297257) (lf 53332690034775) (lf 3326247)) (node (lf 102815008792731) (lf 9371806279240076607646) (lf 8121016393) (lf 3375457)) (node (lf 15369314469) (lf 1695949) (lf 811059) (lf 14362001415)) (node (lf 3154468903) (lf 1540282755446358086) (lf 1153061708313116862) (lf 138549740404776))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 13087637548) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 7449600047) (lf 119311441748167) (lf 141304358969569)) (node (node (lf 2214731785) (lf 15301640259) (lf 2214731785) (lf 2214731785)) (lf 16711622825) (lf 69825364418591) (lf 3375405)) (node (lf 981871590655615122) (lf 11806208975238779502624) (lf 8121000009) (lf 3539297)) (node (lf 1026915284316102788) (lf 1794243) (lf 2056371) (lf 15301927012))) (node (node (node (lf 13221798021) (lf 109963377180726) (lf 13221798021) (lf 13221798021)) (lf 4362477613) (lf 136903762026697) (lf 3350935)) (node (node (lf 1237139) (lf 126457259802696) (lf 1237139) (lf 1237139)) (lf 1126002723126591642) (lf 1585320401457348688) (lf 3277119)) (node (lf 6375858207) (lf 1630403) (lf 16846282987) (lf 3424633)) (node (lf 2751782921) (lf 15906480325) (lf 8389615707) (lf 109961363914776))) (node (node (node (lf 79791760605864921497911300) (lf 13893058618) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1532083) (lf 14967070875) (lf 3260687)) (node (node (lf 1237015) (lf 117661971955796) (lf 1237015) (lf 1237015)) (lf 69823350956079) (lf 15772475619) (lf 3490121)) (node (lf 53328528744465) (lf 7822338331541218279556) (lf 139104127590573) (lf 3408255)) (node (lf 10994520702001000833058) (lf 101553310987325458780586000) (lf 9372081034554964132026) (lf 1597596))) (node (node (node (lf 253969) (lf 123158187999296) (lf 253969) (lf 253969)) (lf 855785096552530070) (lf 123709890863261) (lf 3244315)) (node (node (lf 1261025489527685128) (lf 136354743648356) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 140200686117039) (lf 130857387704518) (lf 3539287)) (node (lf 2885984291) (lf 114912455614661) (lf 909393) (lf 12885426183)) (node (lf 130304007577765) (lf 1744981) (lf 1720444884832075838) (lf 11274838056)))) (node (node (node (node (lf 1204359) (lf 116559775957036) (lf 1204359) (lf 1204359)) (lf 11745452199) (lf 999917878962176150) (lf 141304224751809)) (node (node (lf 5436088337) (lf 16643981379) (lf 5436088337) (lf 5436088337)) (lf 136901614182553) (lf 105785658223678075989245982) (lf 3359031)) (node (lf 14832345243) (lf 1441187618913386528) (lf 991273) (lf 3391851)) (node (lf 56628540153895) (lf 1679437) (lf 137454121795762) (lf 16912449543))) (node (node (node (lf 319495) (lf 117659958689846) (lf 319495) (lf 319495)) (lf 106114751783085) (lf 136903761928345) (lf 3547567)) (node (node (lf 14161207443) (lf 14227767375) (lf 14161207443) (lf 14161207443)) (lf 68723839311917) (lf 1585320401323032608) (lf 3408193)) (node (lf 14966595743) (lf 46734412161093) (lf 8389501035) (lf 3539321)) (node (lf 828759099802173604) (lf 647239) (lf 8523833403) (lf 123155503644696))) (node (node (node (lf 110512261177481) (lf 125356808634426) (lf 110512261177481) (lf 110512261177481)) (lf 12550824083) (lf 53332555817045) (lf 3358995)) (node (node (lf 47830836387863) (lf 139652204838996) (lf 47830836387863) (lf 47830836387863)) (lf 69823216705583) (lf 129757741859012) (lf 3260747)) (node (lf 10625756967207516225552) (lf 98531217785703672605851654) (lf 1135037413930401964) (lf 3539327)) (node (lf 128654538801323) (lf 1728595) (lf 1711436586065690684) (lf 14228357204))) (node (node (node (lf 1302673) (lf 138551351017536) (lf 1302673) (lf 1302673)) (lf 12953526455) (lf 9298167940976811344076) (lf 3178785)) (node (node (lf 153933775577096) (lf 138553901154406) (lf 153933775577096) (lf 153933775577096)) (lf 140200551866543) (lf 1071983720075411622) (lf 3277149)) (node (lf 24741763391493) (lf 972888033719779464) (lf 7315529777) (lf 1597575)) (node (lf 1062944631225090188) (lf 1531274456545771588) (lf 141304358985919) (lf 13892911144)))) (node (node (node (node (lf 872488965) (lf 126455380754476) (lf 872488965) (lf 872488965)) (lf 16040452263) (lf 136903762043093) (lf 1157564758855778496)) (node (node (lf 10805715081) (lf 17046683715) (lf 10805715081) (lf 10805715081)) (lf 94905178124558541550665754) (lf 140202833862815) (lf 3506487)) (node (lf 2214846491) (lf 1153027620231119008) (lf 7449960547) (lf 3482023)) (node (lf 127005875314855) (lf 6241755205) (lf 17181909208) (lf 10470227992))) (node (node (node (lf 1368199) (lf 136351656640566) (lf 1368199) (lf 1368199)) (lf 106114751733905) (lf 6376104027) (lf 3227913)) (node (node (lf 1745043) (lf 15033172047) (lf 1745043) (lf 1745043)) (lf 1564735) (lf 9445746397716005191840) (lf 3522881)) (node (lf 12819095703) (lf 55531042021381) (lf 7315693613) (lf 3391869)) (node (lf 828759099802157192) (lf 1695943) (lf 16980599019) (lf 138548666662936))) (node (node (node (lf 1155085) (lf 139650460008506) (lf 1155085) (lf 1155085)) (lf 1499191) (lf 68725987057749) (lf 3326231)) (node (node (lf 84023517438318590189256710) (lf 136353804124246) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 96114251522628260181950494) (lf 129757741613220) (lf 3342673)) (node (lf 106113677893777) (lf 8486466157489704943750) (lf 8523735143) (lf 1278087)) (node (lf 33538393350181) (lf 6107619411) (lf 139105067180253) (lf 15436316774))) (node (node (node (lf 1433735) (lf 1597519) (lf 1433735) (lf 1433735)) (lf 106115288719529) (lf 9298154428528259072156) (lf 3227943)) (node (node (lf 1269787) (lf 139654889193596) (lf 1269787) (lf 1269787)) (lf 7084410014100092207262) (lf 991335) (lf 3277151)) (node (lf 95119098552453) (lf 876623) (lf 1007699) (lf 1695879)) (node (lf 3288719399) (lf 990910679573217476) (lf 1153061709118554334) (lf 125355600674856)))) (node (node (node (node (lf 13221568645) (lf 102266795671606) (lf 13221568645) (lf 13221568645)) (lf 35737416622121) (lf 136903762043081) (lf 3227907)) (node (node (lf 7674638256168252833928) (lf 116561655005256) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 855786745484361882) (lf 9371950412022486253726) (lf 3522875)) (node (lf 2080595991) (lf 581699) (lf 16040960235) (lf 3539315)) (node (lf 1035927981531652230) (lf 14027432133) (lf 140754200232120) (lf 102264782405656))) (node (node (node (lf 40133852209157) (lf 12482797626) (lf 40133852209157) (lf 40133852209157)) (lf 3691405347) (lf 14967087323) (lf 3326221)) (node (node (lf 1286277) (lf 16644694136) (lf 1286277) (lf 1286277)) (lf 69823350956091) (lf 6913040483) (lf 3211591)) (node (lf 35736342749209) (lf 125908377215173) (lf 139104127639781) (lf 3506557)) (node (lf 58826892337187) (lf 6510223437) (lf 17114816731) (lf 12215091254))) (node (node (node (lf 95118293049477) (lf 12885549120) (lf 95118293049477) (lf 95118293049477)) (lf 1396146124410372118) (lf 139103322218715) (lf 3473689)) (node (node (lf 6715326495144419672198) (lf 126458870415456) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 140200686117051) (lf 61029808365639) (lf 3359063)) (node (lf 123708011454609) (lf 5436416071) (lf 140203773452463) (lf 11543830572)) (node (lf 90673421238057828838834188) (lf 14698602707) (lf 139105000063196) (lf 94569274638376))) (node (node (node (lf 1187857) (lf 14362001475) (lf 1187857) (lf 1187857)) (lf 12953526441) (lf 69825498701915) (lf 3424553)) (node (lf 102814874558611) (lf 1581121) (lf 6912811049) (lf 3408225)) (node (lf 125905424130181) (lf 1679555) (lf 679987) (lf 14362402902)) (node (lf 4228243499) (lf 1540282755446358038) (lf 1148555359906676926) (lf 139649252048936))))) (node (node (node (node (node (lf 1106053) (lf 109962706092076) (lf 1106053) (lf 1106053)) (lf 11879702695) (lf 122610110881943) (lf 141304358969537)) (node (node (lf 3288473609) (lf 15302418532) (lf 3288473609) (lf 3288473609)) (lf 16711622809) (lf 105784551419033653416149022) (lf 3391789)) (node (lf 981886983952621714) (lf 1441187619047702576) (lf 8120999977) (lf 3391845)) (node (lf 1368103) (lf 1925315) (lf 1859795) (lf 15436144742))) (node (node (node (lf 1105927) (lf 12214460470) (lf 1105927) (lf 1105927)) (lf 35737416572945) (lf 136903762026649) (lf 3416479)) (node (node (lf 1269907) (lf 136352864600136) (lf 1269907) (lf 1269907)) (lf 35738222026797) (lf 1585320401457348640) (lf 3326271)) (node (lf 86441664369572614550798358) (lf 1728707) (lf 16040943787) (lf 3449251)) (node (lf 26940786647049) (lf 15906611405) (lf 8389615675) (lf 13892780056))) (node (node (node (lf 92918464454789) (lf 116560715481146) (lf 92918464454789) (lf 92918464454789)) (lf 1466515) (lf 14698569883) (lf 3293455)) (node (node (lf 30238247673875) (lf 123159530176596) (lf 30238247673875) (lf 30238247673875)) (lf 69823350956063) (lf 7315693637) (lf 3162443)) (node (lf 53330676293657) (lf 8412670172895966150788) (lf 130307497500845) (lf 3441023)) (node (lf 10994736874783114616866) (lf 1008921229322191048) (lf 2072701) (lf 13423050824))) (node (node (node (lf 385041) (lf 125357211287616) (lf 385041) (lf 385041)) (lf 828762948696850582) (lf 139103322218653) (lf 3277083)) (node (node (lf 153933775577110) (lf 138553766936676) (lf 153933775577110) (lf 153933775577110)) (lf 140200686117023) (lf 130857387704486) (lf 3359067)) (node (lf 2886000675) (lf 119310502125765) (lf 909361) (lf 12886007872)) (node (lf 792728653582860428) (lf 1531274456545771588) (lf 1720444884831944766) (lf 13087604776)))) (node (node (node (node (lf 1597587) (lf 117659287601196) (lf 1597587) (lf 1597587)) (lf 12819226795) (lf 972895731106496662) (lf 141304224555201)) (node (node (lf 5436219409) (lf 16644595832) (lf 5436219409) (lf 5436219409)) (lf 9150449853405433495704) (lf 123710025195735) (lf 3408183)) (node (lf 14832378013) (lf 141300197744801) (lf 598057) (lf 3285391)) (node (lf 88859811084653856798556166) (lf 5436448837) (lf 2039929) (lf 16912539772))) (node (node (node (lf 581639) (lf 123157516910646) (lf 581639) (lf 581639)) (lf 106114751783081) (lf 8265118743802991411352) (lf 3383707)) (node (node (lf 14161240211) (lf 14228774996) (lf 14161240211) (lf 14161240211)) (lf 1423172670715281452) (lf 141302345490641) (lf 3440961)) (node (lf 10671579287) (lf 55531042054213) (lf 68726792478821) (lf 3187075)) (node (lf 792726454291169416) (lf 778319) (lf 8255266875) (lf 125354526933016))) (node (node (node (lf 6198790635083801870468) (lf 126456320278586) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1466533) (lf 68725987057755) (lf 3211543)) (node (node (lf 47832447000599) (lf 123159664394326) (lf 47832447000599) (lf 47832447000599)) (lf 69823216705567) (lf 129757741858980) (lf 3342667)) (node (lf 106113677910173) (lf 98531217821735768159698950) (lf 1957999) (lf 10200743943)) (node (lf 128655344124075) (lf 5839167571) (lf 1711436586065559612) (lf 14362574934))) (node (node (node (lf 1433745) (lf 139650862661696) (lf 1433745) (lf 1433745)) (lf 12416639145) (lf 8265136760400524181660) (lf 3244321)) (node (node (lf 119307280507017) (lf 139653412798566) (lf 119307280507017) (lf 119307280507017)) (lf 140200551866527) (lf 843877) (lf 3162463)) (node (lf 55528357437477) (lf 972891882211819656) (lf 663601) (lf 13422362631)) (node (lf 1062946280693858444) (lf 186923151433796) (lf 141304358887647) (lf 116559507521576)))) (node (node (node (node (lf 4630585349) (lf 136350985551916) (lf 4630585349) (lf 4630585349)) (lf 16040583343) (lf 123709622509769) (lf 1157563659344150720)) (node (node (lf 11879456905) (lf 17047249022) (lf 11879456905) (lf 11879456905)) (lf 94905178124558541550600218) (lf 140202699612375) (lf 3522871)) (node (lf 2214846487) (lf 1153027619828400288) (lf 7449960491) (lf 3359091)) (node (lf 127005875364007) (lf 7315497029) (lf 17181909176) (lf 92369177608216))) (node (node (node (lf 1630343) (lf 138550679928886) (lf 1630343) (lf 1630343)) (lf 797232803100295312) (lf 6241869851) (lf 3178765)) (node (node (lf 1286297) (lf 15034081376) (lf 1286297) (lf 1286297)) (lf 35738356244535) (lf 9445746397716005126304) (lf 3547567)) (node (lf 14966579351) (lf 97926681079912863791333380) (lf 8389501005) (lf 3416479)) (node (lf 1400875) (lf 1827023) (lf 16980599003) (lf 139648178307096))) (node (node (node (lf 1207006482650996740) (lf 12885450816) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 34638307680279) (lf 68725987057741) (lf 3375385)) (node (node (lf 84023517546408279781031942) (lf 138552827412566) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 106115691405495) (lf 1892455) (lf 3375445)) (node (lf 123705863938193) (lf 1646665) (lf 8523735087) (lf 11274616839)) (node (lf 90673421238059478307651620) (lf 5839151123) (lf 1153060609606910172) (lf 16644276344))) (node (node (node (lf 1433759) (lf 1695939) (lf 1433759) (lf 1433759)) (lf 106115288719513) (lf 9298167940976408625308) (lf 3260711)) (node (lf 1270046982769172498) (lf 9371810785588751483038) (lf 843849) (lf 3318163)) (node (lf 125905692598437) (lf 876635) (lf 1007667) (lf 14227767303)) (node (lf 4228259887) (lf 1761367) (lf 1153061709118554302) (lf 126455112319016)))) (node (node (node (node (lf 11074117765) (lf 105565330604086) (lf 11074117765) (lf 11074117765)) (lf 4362477615) (lf 119311441666201) (lf 3252619)) (node (node (lf 1204243) (lf 117661166649416) (lf 1204243) (lf 1204243)) (lf 1126004372998078634) (lf 1843297) (lf 3195197)) (node (lf 6375596059) (lf 680003) (lf 15906726115) (lf 3252619)) (node (lf 1384489) (lf 14832771277) (lf 2056315) (lf 105563317338136))) (node (node (node (lf 22541666230281) (lf 13087752250) (lf 22541666230281) (lf 22541666230281)) (lf 3691405331) (lf 16846135515) (lf 3162383)) (node (node (lf 1745053) (lf 16912449615) (lf 1745053) (lf 1745053)) (lf 35738356211759) (lf 7181459491) (lf 3227975)) (node (lf 53328528793625) (lf 125907571875973) (lf 130307900350637) (lf 3539325)) (node (lf 58827831877675) (lf 6510223433) (lf 17114816699) (lf 12483526714))) (node (node (node (lf 112711552835717) (lf 13893107776) (lf 112711552835717) (lf 112711552835717)) (lf 1396149973036613654) (lf 123709890977949) (lf 3490073)) (node (node (lf 7895918115861830975622) (lf 136354475212896) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 106115691372719) (lf 61029808136231) (lf 3408215)) (node (lf 8265006124671624773784) (lf 5436416069) (lf 1076488969238724782) (lf 12214255623)) (node (lf 90673421238059478307602444) (lf 14430134419) (lf 140754468831452) (lf 100066832859176))) (node (node (node (lf 1140957193) (lf 14362894422) (lf 1140957193) (lf 1140957193)) (lf 12953526425) (lf 69825498701911) (lf 3457321)) (node (lf 120409073885339) (lf 35738356260913) (lf 991333) (lf 3440993)) (node (lf 11611185285) (lf 1794253) (lf 1666398938913718322) (lf 15033171975)) (node (lf 7449468971) (lf 1540278906820018198) (lf 141304359002361) (lf 100067101294636))))))
set_option maxRecDepth 524288 in
private def p2478461 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x28543fe87db09020a6c2ef8543145d0a6e2d985850cfe1f6c2dc885511fe21bc51088f304a609cc41c82b704760a1c3db8a150ffa287c45585d30d1a24fc31486ab11b218bc067829a93f301840f6493f8b0a19fc12985b311fe21bc44b88c3135216e442a868d13f119fe33f85b3142a1ff444b8793016624fc517c50311d119fe2d987da8c5718ac33f4a218b6628543fe8a1f1156225c46189a90b02141c51088e8942b16cc44b87930b0a28bc50a88f2945f16cc44b88c3135228bc518c4ff11d128be2a1817b140128b63908590944b065413148ff8b6628943fe858504fa225c3c988fe945718342cb4a258b66289447485b30a0e23cc514c60d144f0a042cb439f87420e7c2ef4a258b66287c4558897118626a4511c5811443150c4fd4a1f8b66225c46189a90a0223a42a18a0102f6143c3fe467d8e4e19f250ec585143705ec13e8252943325342564a178c16238a50ac28511fd284e1df84ac9263036c13348ff91fe1f6a365c6cb06f1197633f87150cb91b6649886d893fb16d42d9858113f92846216859a8947128c0734a0f828e039a506c4210b35282e197898094130cbc1f74a0786560fba502c4290b29280e02180ec9403160426749ff81ea04ec08849fd89d2139410a856093f70cec26649f388f212da4f8c543099d1a3644b85b51186120412880b70bbe1edc4f8886f0c1a1a324f8c8970b6a230c24085df028e238c305868d8d1a23ca366c2a7060d18861bc86210d991a362c084ff13e118a644b85b5118612042ef85b910aa26a42c189f311e609cc1408593107221bc11d82b713f21aac357862f0c521a3432d89eb01ce23bc062899293e716044f949f986120c2c1538219103627de03081ee93eb08340e749f38a0e27c626788e8920f039c395865f8e06197a2ebc5810986241c2eb49ef867e1342487c90f0cb527660e581ec803b27640be81b1099e13441d2801d068927b6260835109d127ae0c6825893d3089429c89e6934f169c16589a70b99279e2d382b70b9a2796491830693c700ac016825c8dbb1d0c36e49e1814e110408249df848a094a352c06905aa191438786a493bb05f40d849db825a026c03d498d898226324ecc17d06861342247c48f07ba102a4ebc0d900f502ee05d87cc93ab0b0c18346c78136082c03d46198c321b1c1bc49d3854211142fe49d18b4217324e7c51d0ac2085c108829e82c30d444c9858709d1057e0af806d02c1273604380850615272e0998445093527261e783fc938f16b414949c58aee179a4e1c7390db71c9c36d49c18596096a4dfc5770b9d0ba607d82e90541263e13e898e87db0f4422883ec92a7180c4a949bd86a2104a4ddc7a9017e1e52364c6c906f126e62ff85da936f0a9c4294991932216424dac2ed05de01ea4d9c6011363124c2fc49af859621ba312c65506f2189436742db85b20b6a4d6c47f0bcd26ae175826491ff094c05988fe935316d42db838a895310e421b84a8934f179c4a48732934b0b94173807a9347115425642d785ae09924d0c5ff0b29267e26084cc933b06044cdc545099d266626084d0932f06540d8499582f6094a1b7c98306da0dbc19d83ca8d831c3c360499386a2103a4c8c91106190d1e2ba85ce86730ce41a3498f846205cc0da498d867a134219cc36f06da0ce41e5498b85c617da4c4c011130f0c8c192836c85b70b6c03d4985841204ac03d498387660ed41b74707845e01ea1cec7370e0d0d1e1b7836d073a0d1a4c0c3cf07d525fe32786638e62198a343c7370d0d252e4a586d892fb08c40b9827d035525ee2a285d892f305dc0d749778676134a4bac173102521ee43d801092e7182c2ce49718c1a16724b7c779115e01ea4b6c8730ee223fa384c7270e1120fe41f876300211a06333870f0d0125ae13f82830fc525a646388cd0c0a23224b3c28705061fe220fc42d083e235233bc70f0ced2596139859892c7252437d49618b1213424afc1330209257616585e692b71a343a1865692b301a41bc86410e621b224abc26304ce04d406f49558b0e0fc4268446988d2176a4a9c5b30bb12546491830c929f129c4a6c6b30e031c0c3804427884e166a39ac4a70e6a252e39b86fc92670f64207474192661d0234bc62d0d2d25263a18740928f090c13249458b721632392c7270e49250e26084e6928304bc05580dc927f060c008493d8e8e1a4639386909277090c0ca826309d213ac26282170ac124e605987c6926f09cc2cd46e18e8e1c9c3704935828e0c2a499c7430d5524c639b86588e2f1c5c2bf463180d2011431f872f0c6124be06780e6925b05cc02d81ee8c9301a431286489257060426749298842227a493c147061124960a383090b9e248e35689218e6e1cd248fc27d06252476139859692370a142cb49198d56245e3a1868c922b0294133491386122446392890f8e4e1aba486c00500d2186c39886408c3f001430ec61f0c39242e1ee84128d6b18b435a49098e6e1b62483c45d08c60e2a482c06d00de0bd2481c00506f2187438f86ca88eb0e2423a46278e6a189c39185909203169c2e64623800a1894311429b8d1a096a0f5c17304a5055e14d81ea82a3055c0a8807a91ff05e40084387870e0042240c46108d60e2a068c0d109020b0447ec3fd0afa096a47dc4f5106523e627f883091ef0a9c15b8225060d) (ReplayFast.packedGroup 6 0x279c30585ff14431f443ed814704520c2c35589170cfe27ac4e082590f9e1f54062818702c221ea4f3c5db0bbe16d42db8549139f003c38a488b86a203b40738039018a0db44c9832b10b30f341f542378f721eec3de88590f2a222c11b87d6911f062c44748938a1e229a11bc7d9112608dc3e0498790760bec4294237850208da445c7d710eb088443f8875085210743df87d10f9e051c1824875844221fc3df823b056e0c1c35589170cfe1f3c20c87d10c3b051c43a41bb847616b44e382950bce06ec21c861c90b321644454971801e1c9a44bc60d0c162192449c60d0f81223e0c489ce91171f5c3e089710fb1221e14085989107190451048598f7a216443fc7bb054e1efa42cc87f0f761efc3eb87950f721f64110823b056e0c1c35589170cfe27ac3e787d50b2a17fc42c87da90ff1ee443dc50f0f8d21de26884cf074a0d1243ac875056e2004420822100860c3448780ec90eb0c2435586af122e190407380ed0076010c01f887111322104402823b139e062412c48738c16165217dc2810c1a08de2ed8315062e16cc10482fb00da08da42cc9c104b2208e062818702c1201611d818b04b11f9e2ad84e48f8b1fac3f2890c8f47087c3bcc52d12b11dd632486f88edb170c2244769898616323aac5c30542040c1c24743801e1cda1b7c00f0e390ce61b7833880231e0400847318f1e1cc2397c7510e5d1c9e3c587268e3f1d8438f471d8ece1c7239bc77910f51c6e3be871a8e331e1c38c47158eaa1c52389c7850e251c363c9870c8e171d6438547038eba1c0a37bc7710ded0e2e3ba838a8dd31dcc37446a9804e1aa2192c03706490c663b5831886ab0ed41aa4353876a0d4a377c7750ddd0d3e1d6834e869b0eb41a6434b875a0d2a1a7c31d069d0d3618e834c86970c741a5438b8eda0e2a005c00b0715003e007838a8023220c008473191260042397c7a300211c9e44780108e3f208c008471d90b2004238dc87f00211c6644580108e2b1f140084713910e0042386c89700211c2e3f380108e07201400846f790e60042377c87700211ba643a80108d531da40084385870a0042192c32500210c6618c8010864f0c9c008437d86fa0042191c32300210ca619480108d4f1aa435346a38d521a8a33dc6a90cf519c635486708cd31aa433446558d52195231ec6a90c7901a637b80688ceb1c7c33a46738e3e19ca328c71f0ca11afe38f86be8d931cc436440058e62001234fc7310d3d18e639886388c7f1cbc31f46b78e5e1bba093c6b7024d1a2e35b868a8cd71c9c335464d8e6e1932325c7370c951a6e39b869a8c8f1c0c32346e38e061b8a362c7030d89024638a80908dcf1c54389451b8e86146a21dc7430875028e3a180a28aff1c742bf466b8e3615fa326c7190afd146e385851a8c971c3428d443b8dce10ea323c6e90875049e33581268147193405140918c960242034c64700d118fe31f80688c87190c0344339930e0ce249dc26f1275273e01589e6803b002c00e43b98772273a4e9c5c313a527a615689e88c6300a431845d78652175a0b0c41d02c127662a089d8938308ec4e040d38056034a0c7c02d031d0cde18d8336891b0ebc2464487875e121a244c3af091101160148044869f00bc1a7434d805e0d321a5c02f06950f161d583c489170ebc24540d78056035a06ac02b01a9186e175861a8d8f0ee436349db876e276a1a2c3230689013e018804e80a300c402843c987660f221e5c3b307950f1e1d983c681bf00cc06f40dd806603720cdc0350335157e1dc855e833300d40cc419d806a067224dc3b709350f8e19383e28ac30ee42b0449d876e127224cc3b709310d56192835486a70c941a940538062014a521c211148503c601880f093c304344f049cb876e272a4a0c033128122ce20988b294db0d442724a6b879e033c1fe42a3854601a230dc5bf0bf9001630d8004930b1154535469d8d6e1a7234cc7430d31026e04d898494d7189c2e547178e861c5a332c5c1053d187607c80050c3a1992534c0f90006071a533c5850bf110fe21f843d0bf12996019803504d5298e24985fc91ff23fc2e74a45908a2912530c2490b82072c14f4359894a0d641fd4a5f898213b2336c54f09d9052e034814b0c7e1cbc336470f8b42173a322c35108210a8e3878644853b0a8c2c2829c94bb10fc22082a094b7212c42a847f109129661e783e894af0ee41da84ea94ab153c2f24a5385c20b7c03d4707846a1c1a2fdc5fb0bf20ee42c2852504c606542af4a5185e20bcc03d4a4f8dba1c82526c6270ba111d61c084749497173c4eec57507cd11de1e783fe88e31304272437f88ee0dfc238404980922772524c5a1148f189c2e74a458ec601ea521c527039911ee02681b287ab0f5423d83fa948316842f346bb8e3e1aea31ac71f0c6928fe207841107ba126a367c231062503c604a801b01e201421bcc6cf06f128f6142859a9477184c2cc4a3984e6251a4b8c28112e128de50f89c30b9d28d615489009467161c2764a218dfe12b250fc45507d10c1615b823b060a246648c867e942b15d41f449e78196031c48649a98552279a49fc479082523fe4e183e88d1b10642cc467f819e096a330c233045a01ea32dc5330b991906393865a8c5b18b4330462f8c8201a2314c8cd090302fc3ed429b8b66225c46189a90b6a)) (q (ReplayFast.packedGroup 6 0x12d634887470bce11e425a84291371215e14d85da86df0ed41b747a790c6165420e885a86df176c1b7829a8ecb003c005871c876b183444b85ff10de0dbe11d85ad13ce1a443a385e70bca11fc2a7855510c621a4287850310b6219c1a8847085670794159860d0bfe26ba159c1d103ca1834159886083cb177c2ed858506de0a0418b81e504a50dbe2ed85b70bbe15242a0885f00e20dba159c60d112e17fc43782b311a208ec2d687a710ba215c3b289e70b5a08ec34786950d2225fc34d865f0e8e199c14a85e7023e10e41da48d1847616b43d3885d0eca04fc0a282a300d2199c34189e70b5a1a3c348869b0e8e0a544e385e70bca10e428b8a68856708ec30685ff10de16b43d3889710ba1d9446882b3047616b43d3885d10ae1d94350897f13cf19fc4f589c104b2218c43480c5030e05844dcc50f10b525fe34a86910e021d1c2f385e5090611f42a882a30c420f0c22984ac91a304fc0a282b30d3e18ba3d3c18b0aae096449e85e482cb09543cf860d05f61e9c0b2405580aa22ce3eb8845817a201605987268d03211440241c781f21a040e3405580aa208a349c411081e17bc3494875883a1652411c7d9017a02423aec9eb11da19fc46b89c104b203140c381610a1e22a206ac49f0c250246059873080ab015404880d5108a1e743ae880580e229c23aec60b0bfe212c42a8147058608a418586ab0d5e245c4a4864109f2280c4278841104615dc4e285e508f2296c2a7841d150d1a4e2c384e481ab0354315c0bd01661cba30ec50f0f4905960388a7281ab035405e860b056e05941c1814704520c2c35589170706051c15b8229061608ec33f86af0c82280c1db841d01661c6a1dbc0b30ded0e0e0598010844302cc39b41658bfe182c0e88221056e1a3c3498695122e1a4434d89090c561b8c35587470706059453f88e282cb0adc2d685e50bce29fc0b243b581f2031c0734165876216b415b877f0452155c2aa8551061604f40a1863f00d20a8c32486b90d061bd43618165090e0f3c06783ff0767143c1a6416584760dcc21a84390532071c000818902ca06a40218503066e0fba1c1ca7f118d08862ff8221053617742a28a2e84430adc11d89eb0cfe182c2d689c104b203140c3822114fe08ec15b8259030e270406289eb0cfe233c46e81610a1e2282110c6ab129217942f3854f08f208842ee85810b06103427388d284431514110837b8a06234211bc3bd12b10886208840d006e2a0a0ddc50f113903562ed85df0b0616d42db829b0a9215140dd807101a906ee15b823b076e0ecc1da84b7045222dc0a3830b0d56245c4e0867f018a22ca06ac00f0a061c4a048c7bf0f2a02442ff860b056e08ec510409180aa1f2c4f380718bb6177c2da85b70a92002a02ac055017a1efc02a801301221e543dd85ff0fb60adc11d860b150a1aac48b89490d3201c2048c7950f7621d42ca407190fe27044f180c701961f0c0dd4055846e01541bd807100f20e0c03181110166041a02ac61d00aa20043ce80910586215414d89b881230884048860b0bfe212c42a814706161aac35789171292190427c8a03109e210420e882314b62712048c2210bb6177c2cf85b30b6a16dc14d8a6f07420ea408880b3020e04cc25b884b028e143c18588410d5610744a48a5b0bcd015611d82b700aa1e643d0874f0d9a1aac48b89490122182c2ff80d50f59024615b86cd0d56252434c8917054e08ec2ed85df0b3e0a6c2958a7d13822a04050811d02da06ea02ac61d056e08ec3ae860b0bfe2a1435586af0d62245c4a486410cfe20140488055100e2044439c1471405201646c88e3083a051c50188aa80ab0adc402823b0cfe16b44e089e30bca179c06380cb00a91d7615b85db0bbe167c2da85b705361d7448b86910d561d1c36685e708f21d8c1d084b715091d8e00787028ebb0adc11d867f1382278c12c80c70196062c3ae880f083220440a3841d150a201c357864114051d7636686ab0d6225242f280550bcd1876439861d006600d43ae876304420a9c11d82b7060e1aac48b867f13d61df43c381610a1e1dc2439c7990f3a0884153823b056e0c1c3558917129221cc3d685950bfe03563db85ad1382179c53e812308fe11f405080f912fe035230ec5950c1617fc30e880110962154110814705860c2c35586af122e252432084f9109e280c42088230aee27142f2847914b6153c543c35109ca222e2c3840a904719fc12c825b1046212230ec23b056e2a1435586ad0d5e1ac448b89491212190433f89eb0c3a024446688d911c623bc0a3888a81230adc11d89eb0cfe16b44e089e304b217942f380c5018e032c0c3818b00aa203c0b0881480ab0ec42d6822114fa03d421c811101f20154333866305461bc401f814301220f0c243461d856e2a1435589170c3a143c4554a858d9a204453fc14704520c2a30ec2b70476270433f80c514fe203c30e88ce94ff29fc541c3df064d2a0611082a714fa0c1c07a86ad02221a1c02a81de94ff103c059832494fb08841538307052a29ee34d86ac8c3b0a9c30e46cd84421b3211bc255046d29e62ed85df0b6a16dc2a4897094ef0b2c11d89c1111e096253ac41d1151279e3eb89e70f2929ce2ed85df0b6a16dc2a4800f0e5d279e4f387be94e3176c2ef85b50b6e1524537c00f107d279e11d82b70fb2) (q (ReplayFast.packedGroup 6 0x18bc35c800507a60fa41f58395066d12e608c811b0bcd12761d883af0bc50ea618f83210e2d0b3e2d68483059d0e7e2d682cd03cb155c2f2401f803e1f843f787fb0ff2261c3ef84bd03ca215c3ef84bd0f2e17841cf85df0bb616d42db866d0a921f741538666873f051c3f987b90bbe176c2da85b70cda0e7c1d484b9096e044420c8133093919b63f688c683cb1f843f789870fbe12f40f287e2897b1e5c306860b0bfe1f8c3f987fd028e199c4e382a70b261f7433687f50f2e1ee433b866b0fe2031425e85010fd11b5e2a784e6897b12f41e6899309de1fda336c1810a8a28042ee466b9382256c50744bd8b5a0adc11d866d0fee12f402a866b0e8d19b61a889cf06560fac36b891712921c5c12c85e50976061c33649cf86da0da404c80bd009d271e3dc8667054e21063ee8841048e239e05e870a9083094c0bf88e68cef033c23f88408ccf16b415b823b06121aac48b86991292270412c89c7052a01542f385e5018e032c1018167087203e40c786770ccd261e3dc89710042239e059870a918f002c007870a80ab0af44d7401f80aa007c47888c7106d10161148147080a0c32469c4290b3502460bf8090918f140c47387d912e2060c048401f803e22ca45bc4ab0ad217a2423c0c501cd20a61e8844d07d10b3e16785e6837716d429e85dc803f015400f81bb10551d0e00587428377211c3d4891d04e6183430585ff10c2231c4668147057a08a418586ab129220a4462875d0375217e18b831505c219823b2c85f0ec9225e00589ce90df00ac01480e8909b0d242a784e485f70b141638642813f19644848a08803f007c02a809f123a207c0f2c1e505f5027e04f891d1039027e48e809e905316b415e89ac826b098c13381350d9b029406f4261828e1f4204fc09f105a177c2ed859f0b6a16dc14d8079057a15241cf87ff0d9a1aac4a485d30bce27cc417409f8bbe176c2da85b700f2150c41888750a02209203cc8290016003c38f40638452051c202830a803f183402a809f003e207441d822900f2140c426806304c121061e78a0f07fa0dbe36e865680c7182c139859b085e183441d860b1096051c4b880630302060c32f883f0d6602cc43f830c80f31834305807884c313e442740799076212c0a3827304521d74420840506160ad451c897101b6008441f401f8c1a015403c881f06de16b444b836f0c1a0984431801f135a0ad451c89710042029438e401f86de225c23f824304e617fc306874b0dc62724062826504ce084c17b81310f8204444b8801f0e8302cc38e42618c1a09cc3ae89b880f3027c437826100f217fc3a082bd09f223ba3a0c2290bfe182c4c386ab09f2252446e88d311de174e2d689ac86f713042674079845209842ff807906f60af4517437b845217fc30589870d5625241bd8a2f0b5a26b428188da80f3090c2ff860b09821d0403c82b5057a28e414d87930b1a02b41938367830627ba03cc9870d5e1904031c2730c16166c260824312e2018c0c188b706ce0042031c2730bfe18342cd84c1048625c40c08183141e03141328267042600d417b807900da04c403180c306cf02a42c685d313fa0d9c2664063816604441be80628e8310bc49b426184c209cc287875d0e8126be2d681648e8308a42ff88a5115615542d682bd0bca1d044c344058d5e1904439426184c2143c20247a7818a283a202c7a70809261e305830b12ff051c44dc7d1070702f41c147a784e61d72202c503114509862ff82610a1e101219fc16912e10986260875d083a0d444f684e5006a09840cb89930ac20f7c1c3851d067e1332202c4c111361dc413982430f4e166c202858d0ba61334011893992721bda4b8c27311a3090c12948938302094a437c2290bfe182c4178839028e16b415e830b0d561abc4a4864102ca280c419882510de26b4416486f8f5a140c418486b89ca13a410a85608f5b0d4426089ed0d83139410a8198877711342298378876716b415e83070e82059204fc79b04e6027c2cb40d3877612da04fc79b048609cc3ce860d0c1617fc3cf87ad0f6e16b415e886b0f560f3c23f85e70e9a1d2c34e86e313920fec062826504ce084c17b8113013e135c0cd409f857a16b43cd8243013e034c32986c10765027e04f824101421cbc14a82a704a605fc3cc486b84e61d7430e47a7898217fc12189fd09d213942c681970ac20f7c193851d0306133a3aec41d0b3505962aa85e480ab01540b287b510a623c43ae87a690a3190c35f834c8f4f289c436475d91e221b4140823b0c0e23d416585ad0c2223843ae86910e8e179c23f88d70a1e29d42cd416580aa09540b2883b10a21834340898682cb01540b2886b0f4e0b2c479829b10cf180c2ed47a790ce215c3d987a711be16b445e823b0bb6177c2da85b710d20e8425b84b908f2224c2f384170e8e2354348867e90d3002c4b84071917a01c453c48678f6621ac30788df0c061e9c479486588fa120c4ac485d807e051407647a7847616b428188e50f4e1d3434b867f13d6096446a88eb030e27b444947a78bce179423f854f0aaa235447584c10ec7143c2728351114d0ace28188e482cb0154159816481470f4c06380a2896b002c3b143b587a60fa2159c2b30596215c1b7c60d0bfe21ba159c2b304aa0bec1da885706de21941da823b0b5a12d433f850f0f4d) (ReplayFast.packedGroup 6 0x2d86315879496bf112c2ed4b5582f22d525aec20f03992d6e51b871a96b317fc2cb4a7994f218bc24185e689ab151426a4b578e3602cc3e74b558e6e02cc3e64b53817e1f025a8c04d036906b611b85690a3504be09780de812f06b404b81b094af165c0ca8a569263092c4984a578b12131413185f10ac1265e0ca84eb09ce10242c48266922b13040be832509d103be2cd8597032a295c121826704c62454077840909d617c449d40ef832a090c13380330b36255c59280ef06a6265c27481790b02288248ac243032a245255cc2450541225e3e58896951b22f429e854310d12a262c887231242242422a8a1f155215d45468ab8921716f45444289870a1c6c1928033121503761c5800f064e0c9438d84930826102c20d80dc845f0a2411a822f14a601ec06c8268969f15dc2e6499784f2265a33ac6750c8529ce28687e08d8f29cc43f412985c60c5418981290d8d2d362d185310b992d2e20c8b38921b006c02843479242242422a8347143d06260c5818912192d2609b80dc8cd30cbc3344b478502094a41fc247107d2d16414848c9687051c5a0c455094d2cfe56f862e967b15f41ff4b3b8bce258c2534b398c0a165259bc45112b1039601f80e494e305cc5384a67860e0c3457b82bf02922562096c4c10d8104a6094812d14cd220e44180ec966b14b459a47a3843e1e8c4ac8b358b461732599c4250b352cc62ab855112b11cd639a85ce965f006c01081b0839f05d402e81ef03ce14840e74b2d879a0fa2595c4150b352ca6215859a946f0f3c22a8a36964f08a41864b25850e2842533ca6704c92c8e4848a1e9643103c2058137014a037258fc569046e16a42f24b1d929a12aa583c37b160e133231fc63f0c6e015a58dc3bf09552c6635a822506152c562a28b1495e70c2c5798570962316a45884b17879e0fea58ac17706f52c4e162821f06150f661ec83f490cb15540b285e90b522192588c5ab12b12c3e317869f05612c36581879c846f0f0c11b4b0b8af2132a584c57d111d2c1e0128344960b10942ca46818d02200236cc3e90db2039a581c0b9016220fa580c4230b312bfe1fe836f01cd2bf62ff85f695f717fc2cc4af9898213a257bc2c102820c2257ac2a915b12bce37386b093d727ac3e04af1850a2b9a577c213042a17da346c6050d192bb610681cc95d71cc4574c24d01fa0a82568c67f15a229aa573c17313bd2b9601080c285af092416b49d7842a157a13bc27714a6098c132819713ad2b8e121827104cd2b86125832295bf08f411f800492a325442e84add8502048a56dc6410dfd2b6653987be915f22bc4b84ad788fe178a426c6dd12920fec42685e295ab1ce436d8ac88d831b042744ad388321652334c3eb0db203a2050c29501420a4c14a851301f219a41bc4ad18dc61a52567c18112c2224a55bc7d5017a2ada38fc7bd017a1c7a566c0bd0ded2b2e3028a049583115456085ca93470f0c0a289a28b6318242d84ac588aa2b12564c3cf143d24f6165823b0ba624f433f4ac78c0e165a4f5c97100421d02492c455124926be11d82cb13d624f44d74ac58b4e0aa40a3822912a2173a1f0c3e1048e1632561c9210b9d2b0639c86db07dd2afe2c887231212260255ec8a106a2233a55dc5a7157311545234ab78faa02cc38c4ab58e4a1642091c315062e08cc4d24117822e048c2534115857604541844ab384a207ba110c0bd0441045608a8294859308ec06582c8956302cc05e86e8955f24243168a8a955b115452441e58d9229e40f28958955712e406580e6955328542e54485828e0c321a5c6cb0d7e2564242834a954f010c19b4a7184a6091c5384aa585961792551c2271543050c1864a9f823a0a5254ec4590a6e172a54dc26d04862a661298a978306060454ac70301661eea549c2470e3d2a4618f831b07cd2a3e1e883e8951b14ac2e48a0709a52a2e43789e712b1251e404875b100625623c1c8b9110a1e0c4ac401f803e2a143f087ef0f2e1fec4a384ff0fea29f62ed85df037616dc2a1866c922316444888306928f1fec53e87e30c06183c3f9850b09fe13d42c887e90fea1fdc39086dd12921ff42d681bb15161fc44d6847f13920ad416580c50fbe09b44a34a8b898227b41a887ad09ca065c2b04a7d8ff613fc3fa82fd0eae1fac2c78a8b0bc216b415e85910c2a1c843968723093e252435a8909073e179c2f28567061629f40a186ea95171ff414d86010fe6051c2ee85450fba0894153899095130f742c64a878b6e19b2542c50d003d241e4838590911f0964447825a9507050c32145b1892612da2d7c5750b5e16c41ca8378950324442c84a7d857604f418542c98592096a457c17f04411d0e457874294f30b4c168862e94eb090c136825294e702cc538c0bd107d29be01f814301d9116e1ca845a8aa7001430f862f0aa61b2a1d4c3a904762082534c44d094d296e015802901d5197e32f872b0b2128be1c8838f07dd288619383290b1928061d583af09551bb6364839587d20e541f5445b8c421bb422d46eb886a18fc15186eb0dea121c1e7898107d20e5422d49fd8142035c327866301f127ce21a848693cf0c7c18d83ea939f197c07649c7827a0aec18448c7843a0ae418347ed8a8a177238bc22702860c2a35cc13d0246039a21ac3d1086a0fa221dc3d1089a11f421d44bd8c7e)))) (q (q (ReplayFast.packedGroup 6 0x25161228944981f022c6074c2195be096260fc1830e15307616182bd1039306e11289909833176c2ec866517c50bde019803500e601d45eb8bc905ed305e5e183448a53130c2944c1589ee1f1a609c2290765304612485b905e228821f1c44707c504e609c82a0981f023c2554a6988fa29a2604c47f181130360bc801093932724527ca4f0b2102ee05b80ba981702dc3ec4c0986b211545208301094d0c7e18e831f10fa11fc1fd4c07805600bc2004c05841a066a601c0b101721c7255dc2a9157521461d68850980300ac01784770ef52ffe30a85da828305042534bfd816202e43934bfb8b7217625fcc0b717ef02c405c871497eb1ad41834a9f82f21c9a050ca9f01412fc65f88252849702d40608a20803b16240ca801d04952fce01184d0845f06541174bf180421c9a5f7c5bd092e17f25f6c5bf15d1266e5f187d682ef05dc4cd4beb8a8e14fc4344bd1857e087c1834afd97862ef438940dd978603724dac7b917a21f722f7c8110a822f6a205c5870bde102a0cbc5b315f9036617889b504c609940cb80d900f52fa624c85fc97cf16cc30085f497cb1184235807897c71184235886897c314f42694bdf85d6092413548a38a1613fc451424b832a2be4125832497bb2f0c5de871a97b72ef45e1801086830d0c1a0838b177a0c8a4d5c24913552f662df82490b19262e0198037081d04a6094898a97af00cc01a826888d30a6c2344bd591c6119c3ed4bd3887a17d25e8c4610a8219b25a4c4c102ee134250bcb49142e23d25a4c5ff0c0a238258ec0ab0541294e112848494a3051c58e83088e0f2d2420546ef8dde1c1a117c6ef045d037637780dc82471bbc09149fb8dde27ea13bc6ef04ed217e377885e8cc31bbc3304a3f8dde294a04dc6ef013526d63778a50934b1bbc4da493b8dde269248ac6ef147d175e37785d685b71bbc16d41518dde24ea03dc6ef00f5003e377815080171bbc52e800f00160e2c51040518982245400e8050938713040dd886a8623270c50f430f86220c3c132476d88be0f743b64b878b6a2e1a5e7c8f111c2106446b4bcd8b7217721c8c4a7072212aa5e5c41d0c892f261248266941b0a345064bc7851628aa3e5c2b7060d1bbe37787ca8ad715ac1834bc58a6e17425e1c0bd112d2f0611483068cab14e42e642d985b20a821ddc65507752efe29581d8977b02cc44b49c39386172a5c8c13b003d222e44584ec831b063412f417582ea2e425cbc23b172d2eee1378ae69773088c4ac4bb7828e244e4898590976b1b2410d82230c5d2ece4ea892313a128261228b469297252c5044bb18c16119c2ed4b2b96562ccc04b4baf8852106404b4bad855a11544a84bab8242039a5d1cba30fd12ea62d0868f122e1a4449086ab0e8e172c18585e508a212e4542420b841615825d3c8e50a6623c25d2c2290fe52e8e5d085010fe92e86281850f11451086210842d012d2e7e2ff85b3173b17641d385da9737205c302881a97331e44302877e972f0b2c12c4ab38b7206ec2ee854300f1215e2338856821702f45498252813b042c5594053813a006c0294b95841e079a5c9c45507dd2e4602e81ee828b179c10285e281cb05140724aa9921224845544b8f8b8603fc15046658a4219925c6c08901d92e2e1618b648ca70a8c32980d6970723a416188308b8b28841c383850b892cc615a82b70bf22c7e2df8ad892b703ac4ad825e8daf061c36b476d81fe1db2584c3ab163d0d2e18e834a801300340044add806a00dc275435988aa16842e7873312922b5c36e83cf08fe0fec39c86db07ce1cf43808359135a08144e48121076200ac25384a5011a190c35f855506991e8e11587a2897b279c25e41e5893a07920d6c3ab03591bae1d786ea86970ebc1a545538762154a542c3b1166108de1d58236831300b40c44983863e2c2219cc983067127ee3038adc8f8b067c54247638eae1f12024c50d0ec50076024801c932f09ec4cb40a3847e028a004c5c3001122f613d859a81df09ec077443b8b5610ea405c4c113f5088605f82208c5702dc31547e7898a1f9a25ac80b096921a645e8868907f091441f4355806e0d52461c8c300162e0a32ec0eb0cba06a259fc0e914de00ec59f457f8cfe1a5c2bf4b8983960a925c3c5410bb12e1648780e69707230c007870c835b15b40d646d9879e033c36c4b5d8d5e0c2a3aac0b3093702f438644438a82177a09cc1390886126a16cc2d9039a0a92081c47f15a10026081824d00120e243aa8b5d05492d46046808b0ae12c1e0ca8af892af08d45a843818a7a17621a9c2f112ad06c626084e510d60e0428e8b06812f00dc1a94051812e01440d84047846a011c0da420780362cbc01181b509a2081c260819c921b025c4864997932e166a1e0c3c1029212b2486c90d03612e062d085e296ff1f4c05e8b6696fb030438a4acd8f8e02cc56646ef816602f43774b7b8b6617e42fa82170abe14742ec4137826e1b32224c45f0891292e484892114950bc6019803504cd06460c882f104c52de6052826487970654133412f8a722742055c0ab025d0e861d083ca96ef277c57a4b7582f21c325b9c0bf0e292dc611087cc96df02cc5b6c0bd0e352dae52185fc915f22bc3e64b698a9e15c2406c7cd115e20325abc02116ad2d9e38980b30fa52ae62dc8ab896cb1ef45b1c0b30e3d) (ReplayFast.packedGroup 6 0x15543208701095611e423f831b01da039c42e8041018a1b1c3fb87df0fe21fa420e888a8ad3314c0388087089a114c2b4864b8b5a192c35586ad0d5e2524484864118820b3c2f2839f12b71544545464b8b5a051c18582190452192c1ce828516ca00b44448bb90e9a18b434b80ed172e00e40c381ab11cf00840b98a9491131f0c05980bd0631192e32589868ad3112c56c85b90bba14ac1228147063615bc18586ab0d5e25243208a5b01ce15a40628c41089a114c0a3806311ce19dc06584f90942222443e88710273107409c48e7848a1ef43b0888381661d8e05e8a208adf2b6412282290ad30e741428af10ade094a1cec7b90166239a18dc27312e2192c0108a970636140c5b3431b8f7202cc6084087828e021c18d89cd1336311218dc6af0d6619043808c2501d907e611583c314320c2a043c0870ea602cc05e86a8810f021c56c8147073a0c2c2d68b3b090611f41d785690df61c1437e89490c5a24242f280ed07de07e432186350636005c1148a85065a01122b4c08715b2051c2d68b3b08fe11e425685690c962d9433580c5077e1b1e1428c49017a02cc19289390e361074208464b92e2193c2b7c021152915a60a3808715b20e742e3856f028e0c2c49385ad167611f41d78229077a1f7c3f28b090cd61d343a280c70c5a24242b480ed002e0fba2b7c147073a0c2c11489868ad312b418585ad1676120c23e83af043e08a41de85690ada19243b187e516120de425f87450386192a1cec6b30e02088a043c147073a1b1c4ad856f011e021c441499b95b603b24adc75b15e208a43ab46c78906050459d86fd121228522b7c39d028e15bc37d87050dfa252435a862d1212310449380ed07de285418d80171676179423e86c703f23154318456f828e15bc25646c78522171c10e8b0e844712b453486ab0d5a1abc4a489090c82088a016c02b005200b44ad46a384521f7a1cec14706161aac35686af0d66252448486410e0212b45c684ad14d2088a1b1cc411869088e52d83ef142a28bc18d8bb883bb2b7c447407180e20af416182b518a6051c32f8363073a1a8c229844b058a0b1c15e82b5028e1644396872b0c5a1a2c3808a010d8e0bfc11180ed002a2b642dc8245053e17740db852b03b91b1e2c8872d0d1618b422581d1057a0ad40a38991133603b403f88850d8d266e0a385910e561c04500872d0d1618b4229844b058a0b1c15e82b501da00544428ad8802b005431f48858b72091414f85dd036e2efa1cecc5300e20af416182b5073a1a8e41a8ad9048616e43eb861518310e760a3865f0b221cb4395862d0e0212b45c6839c8997091414f436380e20af4265844b0c2a1a021a7c36309f60d3a340c5db0b721a02265cc53028e197c03882bd05860ad42e384cb106a2b6440b8a610b72266c5ff464f848609bc0f544cb828e16443958701094e11fc256872312120ed4396862d058e0af4161839d0112023c075899101ae0ac434f864e873b051c2c8872b0e02129c23f8a010e4624241da872d0c5a0b1c16181df85f61944442407180e21f5c0388c53028e171c2c8865f0e421cb439589490d6a1c0418586a314d2310422987c3116d01c66298615073a22343c48071102e08940a3830b0d561ab435786b312921a1c320870114d20ef4265844b0bb6313c2ef859f15b214ac5dc82a703bd132e0a386b30e020ef453486ad12121aac4a484ad078628545dc407180e22e1c5f1439d8c2a051c2c8865f0e421cb4391872b12921ad41ce8701061629a462d844b08a6177c112852b188222dc190880315ee132a62dc1470b221cb435a830b0b8e1a8e112838f8b221cac3808147095a1c8c484872d0d6a0c2c39089491882244c1c785690bc90e3e5488575071e1a8a442c0d7141d077e0ef807f01d9132e18d84cb110931664e680ec9613050458485e50d4716b42d485ab05621a8c1bc465f8f12197c52d494d929a0c2262bc2c70586051c2c8872d0e561c0439189090c5a129c25683b508fe0f0c17d865101ae039a45bc30b045622da62ac32d1869314e5fc8b6098a3150c2ee4c4f8b72176a5dcc5e5189e179a25ecb4d1771000e25e800301ae11fc4c08391066d30ce01d80ec87a70f441e980f894bb176c5ce8a5c93b316e43c08bdb01fa276402e838694bb29742374b1386660fba1dec453077a12b2250ca85186a128461948658aaa21942f484a1843e128457948b796260c2c61a8483116d313e2418a84989b130c2674c3f88d615242ee46338c6601125dacb090bc9188e31186f895ef151461f4a6795ee2ed45334c4b8d7a0d325f0c4c317c12c2e48987d68e131c2436d8b0b07cd2a7e0588a9e955b0ab45564c498f8e1d743e74c47816e1c520a0c48302812c2618584ad03f22c22622c1490616023c2564c4381621c52620c3b1075e17a261fc6150bbd30f608587bc98630a7c61882a4987712d40dd8812987320641548800831308fc0c44c378316214261aca8516221792619c5e90bce16ac5424c3182620412617c75d10f52e261438598849b025c09640fd849a03f45c48bbc985b14343eb4c2b8a0e1f4a614c44b17fd272e0c187269117252448b83510c8a031412f825b030e15dc4e285e508f2153c44541398c8a264c4e5858b0271309e05b87bc984b0224256499d89822672611c02b005a097a1c7c38f07cd)) (q (ReplayFast.packedGroup 6 0xb0c62981470cbe000c0d385b9071e09bc413835310690e3e2dc81470cbe178417e87f90fd60d4e6148c5685f703fc33641a7906e09bc3fd40038bc201c401582b501ee314c0a3865f034e000c55c85b905fa1f5c0868bfe8007051c2c880030e561c0450041a7828e197c45f88f10007051c2c8872d0c5a30cc39587010e46242416382c505860af45018a0f10ba03b417d862f034e1aec328869f1322000c0b782b085ff05a404488d118390be62c8872d046f18b450740f785860af42f08ad9011209cc41b82b505fa261a015c4550b4203dc6298147046e197c1c780f718a608dc161802b05ef0e741378b6480570d4c16382c5058611542d087210e5a1c8c39589490c5a24243808c0910ba283c1da849d005508de22a828504e62e2c1dd42239116069c530893483bf2ac43e440f78b4201c40b48c5301ee2ddc49240f7857a277c56c408982d2277a038c5e105fa01c404488228123024412940eb84a602cc01085c481af0084398402b8056194a047c2ad15ea094c1ce802105ed022662985e105fa08dc11182bd15b20b1c16182b508aa1684038814701ee035c5a184ad08fe03ac04780890782077c17f82f90875077e17e81df08760ab42e78923154510ee407845b100d077e12282530042060411380ed0cb2242455484c707dd03ae5a1847f08aa051c50082c70586168407582ad0b9e1cfc39c862d0db6296c1da81de81d72d0c23f8147057a2b6416182b508aa03ac17f880f0eba284c40342ff848a2b9c12987f10fbe008413280db0e1503ae5a1847f028e0af456c824505860ad422a85a10bc20bf421d880f0ffe099413180c5030e116c403804301d6197432c82ff1585116e20e8a3a8877178415e8ad9048a094c01081810a06089e15a8b8316f21c4a06bc24508aa168437d87050dfa252431689091242127454883b50e1e172c156825300422a5c4148a59141e0fbc5b380d7072e14bc31240f78586115414282730fbe089c37d87050dfa18b44848921076a217416184550b42172c41388210ebe0b1c16282bd0c5e198c07b843b153a1de2113c2c304e6051c22a8b43095a11fc113882c85f30ab42e789230909089e16185e105fa0efc30982268447314c22a85a1124a0be41548ad9048a088c129802105ee0eee1ce888b14c229fa17bcae71529088e2f082fd046e0a141ce81470bc20bf40388237050a0bdc016845504461bf410e89091521088e22a822285ef09cc3ef8613028e168422a8b3b08fe20b4031822790ea2092111c147045207e4111830a820711fc0818a6b0dc2271210ec1470df61c1448b89490d6a18b449a8c33044e087450c42cf95ca25c211bcbf900e20b3c17b82b5058608dc1dd845b08aa0ab4387873f0d6a294a22dc8f1106e1644396862d04de090c3d38264846f0af41618b61028e197c4118237102e2b645dd883485ef0bdc1dd814705f223c41e1c59116321cb21ddc7b5155a1eca17bcb61028e197c17b85a108aa0e3e0a083538b2222ca0a0cb3b08fa1c8439687230e56252435a89090e022a440a042f7828e197c44888bf11e20e3c2c88453089a1c8439682f70e550b3e5fc8071059e2d841ce81470cbe0d4c459823788aa16840a382c5058e16444c287230e5624243808a9114d212b4296823686a7143447842cf97f201c41678b6085f316841568924859f051c32f82cf0ff61fe43f287eb0b4211542c8898516761c84396872b0a6e11f417bc9490d6a1c0445b42cf828e197c2868229111a23c449a85a108aa1aac3568b3b03f22524490847d153a2ee20a0c14117690a5e2358c5084cf2e1418542418eea121a104c5750b5216ac22d8a14819b050c375407180e2226a043c0b306a501c60388c53010e266c0664131814e15a2066c147019a2b642d682a706121aac35686af0d661a644a489090c821c0462082cf0ba629a4098825501ce27f414a82970afa09040df888907d20eec06b4131828e0a9c18486b30e0229a435786410b5a1aac4a485e5059e31043568909073e0ef44ad888b0cce2d92066c0cd0cee095412285b9028e089418586ad0d5e1a1c32080ed01ce00e40628a2f03f20f0c445804100fe112c44285dd0a562bcc0ec8555036e0a9409882f90426082413382850365099e3f887e902721fda066c2450b7207440a3822506161ab435786870c8203b407380c5019a07e41e1888b00fe112c2ee852b15e607642aa81b7054a029c1338285156e1c7c0ca8bc884cf0bdc3ef40cd828e1abc32080e7018a1acc38083bd14d2296c3558949188209142dc8a610896177429580cd050a22245b2886504ce12860ca8ab6819b16e422585dd0a560314620814705ee20843ef84f90942018c41980cd104a04e441642f7848a16e4139897105ee00840c28a210a7a150c0048bbc94c31acc3808147044528be0a386af0c82039c06586b30e020ef453486ab129231043568909005a16e4111844b0bba14ac4f384a09433310444781dd0aee29e2043c071010e266e15a82c3057a2b644c3c2450b722ae4053871f0ad309cc4b882f706370084510408780e2314c04385690d8e0c6a445c14710ba089c3208b5c8d8f16b40a3822b06161aac35789490c82174c02a85e708f203b4073885d0082031436387e90fee2f2c3f8431b95b2112c2dc85dd0a56051c11583c306162bcc35586af0d66) (q (ReplayFast.packedGroup 6 0x1ecc41a826f153e234226ac56b0d5625242b185e4898f17942f385570dd5116e1ce850d07670154459434b8a1a0cfe02a87b300aa2ff20c5c05d0e4d054660587b480ab05440c5805500060a141f285e10a5e2ada0a8c18b00060cfc0c58003098e000c0c5805509ee054426a845b0766062c02a817b050a000c2a2834b11a622a21a5c0cf079e16845bb81650e9a1d143a586b50d2e2484371830917a2308c54e870f166a29ac1ff814308a20d2a2a2c8d310490ece0a882c30766209226ac2851652234c3d2415182a22b32263c4191479118e142817b1219116e46b877b116221f4416828502f616841618b7702ca1d343a286b51242116a221c17b12e10156001805503160cfe305891a83d707ac407425183d61ffa0a8c4291179022609e808880ab0cfc0c5800308862dfc56c82bd0b5a062c142858f0006127c2f0805508c623b40a8859b106e2ebc5e7823b079e094433f446395b20af42d68af508c611ae399873f12921ad42f28567060d015656c85ad00aa1d14490882308c714cc57a85cc88872dfc14284ef11a6208c1228af1050a067c2f08533011e14044528151100e20941128bb2867f062c19f8002876710a451e433f850a234c142859b08561e9428087ae83170cfc263818b00060f943058a050c16110c56c85e10a8a11ac1d987f6888716e453e85d9173a117429e866c87670ecc11284d50fb90cfe26380030316182c2a48ad9067e0a9c3dc87dd08ce2ec42318443150d0cfe001818b0c16131c2a48ad9067e0f942c585690fbe03842e387b90cce119c5c8458b88522e8a2a4c5b9068a162c2ec85db173a11742a4433f898e0cfa2c5c5b917f6118c2a085db08ba19b2263c18b0006182c50284c68ad309cc4b945498a96148412282a5014e30c2263c00303162e841f284c70a8b182c26a83ed15b221fc1538467176206ec2ef85b70a8612d2263c3e50bc2182c23583ed15b2131c2338bb10376177c2db8543177a2f0c11483b30e3113562a2818108c625ec2eb84d30b6a16dc60b43ed8b720d141f644c798261f52259c3450fa50ec643f84630966176c1d885d8896716d42db889688c7118c2a485de88d713542ca43b18a820ec21f6c5d90bb62e7429e83b188ba225a1b2cad304990d162338c4e84a315fc34884bb0e8e29542724241827a2a0a0c5c82303160e72113c167031d062e2d0846b0452062c1d583b1093a1d143a4850312421b9c45c812f0ae21304404852b1255062e629846b000617841f28227098e0ab42b4856f0a5e062c295825106f5062e1f285e1000613042d08229093e143c2e9830b027604f40a1818b03020dec26885470a7e0cac011834510d610a43d68365006e09042e5844b096611e45208745121226042e242418b421ccc39c89490db6179452083ed1302155c3bd82408317050c09e850f045216843ff88030eb6201c3d6880f019e184c32b8733153a2ea42c5867f03162cfa309c7ff100e1eb440780cf0eb6135c48b86dd0b1630dc23b45d3898216841f286ab0d5a245c4a489090bca153c56e84e7030e162c0c0837b09a2151c29f832b004626041a287ad0b8b1f3c5ee80b30709162e3ff880704be1eb4067880e8adf140c5bf4569800609cc4b888d30042143c49c422788d60b0c5b280030a060af456c85e107ca089c139852f8b36234c26acbaf0361089e12487d304e602f4113433f8f2e000c2c78287067d131e11485a1060e1aac3568949124217942b189d0890f309c3cd446b87820e7222fc3c50ae1116e2d08a9d058627545e883090b9e2cd4115813d166d113622883d111fd03f622f846501fa17045de443b848a224a1e0c4f9156d0eee5fe87b281ef02c407b438f91a61bda1a9c17f0e4d0cfe59487f885ff277c0588102825f0ab4097422388b21b220a8c8bd175e054210ec4510b9d07564a289df0152008419341a18f3a1ed455c8021014e1cba0a0c7b902f21c52081c17b183d03de07b817302f21c0a07bc7dd02fe1c2a044c1430c5d01c648b8949172e1b5c2f2402b92421952001c0031135004e4b88a390042029400840038006004c62981470cbe01c42c887210e4625244848c4113ce00aa038c013116500ae0a3872b0e0229a439686b50e4225240158453116d00ae3918909142a0502009c013050a0e74629801300562b642d6814704e6000c038808914fe1aac35789170c822e5c0d080ec8113222c3af8821045224d43558a61129211342298bb8805700ac629800300e2222c0448a2f0522249c49a81d50add022662980130006222c01585b9028e09cc142876101121abc530864116be280c07687bd0b26209401c80b3017a2622044c6a3126900ae01588228027000c038816917f2022456c85ad16c2051c12989710b16091c61e81030cd6031400980bd064a1c6c209875d08f21bdc2f389631635004e5fc802b0006022456c801316c201c40b4882312e230f40818253048e051c1f28c490186008c33382a710fe13545bf80f70d8e1134229864a81ef252c509402d8c82283a009c08918a603dc56c800300e205a4129858b048e1c7c444866b0cee031400980bd064a1c6c207841d00c61bda009c147005a0874500888b005601c417e8bf907ca057c06187c50026112c53b8223139e1a5207bc33f00e10226044807080070af456c82fd0bc201c401580f705fe) (ReplayFast.packedGroup 6 0x2d3410e85cd0d9218642ba86d30c6e0b1c34486870db61c4416a83ea858f076c0eb801900ad05c60fe82050a721ccc39f873b0e7a1a2c37381db03ae15c400c839300ae18ec31b86390ce61adc369848b00ce12f4280861902e2168c25f851a814700541818147028604f415a82bf014609040808b4d043a0c743728aaf0dbd09061fb82bf028e050c09e80030e661b745358c0105461bd4244837306ee0afc0a187330e7e1ce436e862d0db60b1c53540a380060e3c0a38143027a177c12080a301110e3e2df82238eaa1f6a051c5df0a72091435382a1053e03d40db80a3044604045a6821d0d91088e00085390e7e1ce434586db03b618fc22c839907dd028e0518101169a088c2e840a38e661cfc051868b0c3e076c00c81d686bf149c576406780ce081422f42d580ce08142b8835f078900561c7800301c21b8c370830d0d561ab436e8687124204045a682d50a722eb42e6859f002a0fdc18e8065848a0a4415a82a1053e02ac0db871903b6075c1bc801900c90c7600182c114d6033c24484770de20c74364401580060052353c88d11021b1c44a4015861a1ab43438245056a0a7c0db81db03ae0064150829105fa005400981310e920de4032c63d0d4e019402b4749911a2d2c43e4015861a1ab434382b50d5e190415f82c100291d1e46f8a6311a90056122829f036e076c00a80ec85ab116429d895080cb019c03282d48e33223451c8820826320e409888f28027237c009882e8df714ec2e846e393221b86112838e8ca719ac1ce438f856a194c0fb82bf061a1ab43578641132219ac1ce88b3068e280c3708273147225c400980a500420e3a370c6e30ffd1a464cf8ab68ca7194c335839d0d22048437046e38dae06042b746e181ce19043578b268daf25c45b246c790fa1a8e30289b0897b169422884bc8d23194c335869107391a56226839512b11a4632e8229061a1ab43578909124219040808677966a0874545466b91662bc4333ca95017a1eea329c6530242241a32eca6f121e2a8a329c9910b221cb4391862d1212248452d89e70ca3040410e87a28bbf1e243c8877f1732177c3bd43979242040448485cf0ba2292c54885a3072e18822efc5bf1361087622c8bc48203169410e405f8b82177a02cc00700b2017c03d8101112d192e05380c28c8f30e415689b6891f123c03c4645850602c405b81418f7e05044ef4369801a001c39742e9909e15ac3f04213845208943fc864f102d021e1218086809f109402740df89f2237204cc2e901bd013e19e836d06d20264060804e80ef09cc121813500ee084c312c6cd1471184e1df8a508bcf0fcc2ed45df8a420a922ebc5d309f222922e9c4fd0fa9171602a8003119202fc3eb45578aae232a02ac2fb00a9116e06789170dba116a02ac05516e1155e05f87d888b72cf433f43b3848a023c142839c85f702fc15ec0b516f900960128322834305e439840038766068400182bd15b106861d982fb000706842c8872312121cb4316886f13ce06842c8872d0d6a0b14390894918821c8c484862d0006127c07b85c70412116a17dc55701ee09141d98003056a0b0c17d856b0f7a119c5c7858b956623e22b5c26f14490f2e13783ca8ad3105c3224557876613d455b431b84de15441298bd701b60c6a134c5b9048a0a7c55c826f04d2094c5eb8021014e0e1a17dc24505f51546137826484d3193c1378aed04d1152628088a687c709bc3eb80b317e102be05783e287732f0c510434b97e621da19fc063104906860d086af0e4a164419f41a1877602dc07b81a106960ee402a83bb0a921ecc3cb879909ea13fc3d88b150f5d15261128307054e02dc3ce43bb97ee1e521dcc3bb016e0ee22a2cb150fa50eee5fb83b981ee1e54001846706961e5c2f08055077616e412285dd077213d427f850b0f621ebc3d284c102f629b426887ab06562afa08ec949122e047c08e89c504b512f61e88646843708a45fa41f9843612f20a4c27b14ad00a60a481f8802b00a400a44bd855a12f2104c5a1041104c6121813080ff10b451e401580fe0052103c17d040d14be1d389b4805f00bc42842e984920ba2243c5b905410836106819885ff090c54941a18586121c0d082bd16190686297833f01ee0ad415e82ff034114be15e8b0d067e0ad407b800304920bea263cc3b052e204a24ec7d30fda1eea17dc5b90a1a13fc3dc87f508ce0a8414b81bb05f511ae286875685ff092413c8a25033e0bfc05c80b10e2613c438c41a184de171c0d089de88b7179c35c84c685ef2b7c12d40f781ee208a097c50b115103de2d080f7025e0ecc2c887210e5a1c8c4a486b50c5a2424490849d1482179454e85510aae0b14163c6b9086a2a2a162c14304560c2a097c45b057a11ac2c88723124204bc1628c1d0f7e20041378a70858b116c07b846b05860b145b28245033e09bc04742c58b4216443918921153a04bc3908949093a0b1c16282c3033e2924228852f05ee2b9a297c5910e46248459a875b1006251c3d184d582862642235c2c3057a0ad402a8ad9106a09141378a2511d613bc4ca88e481ef168422d80f716c214bc2a2846b09a915161548b028a5f1514156852e8a8b0a0c05b8ae70f7514be11289e5025d135626a85cc81ef116c161852f0b221c8c490812f090e067c5b0827901ee2342297c2c300aa))))) (q (q (q (ReplayFast.packedGroup 6 0x4ce0078ad8821316443918921043a1644391892102022cd43d184d512b1041600782b515b20adc08280030fb604c441c4105801e2b6415b82b5116604140844013958a004a082c8b314722b6408285a7055204cc0098971014a00845ad4131816604c2099ca3907ca038406d82cf1472036c098c2430351042e51c85f9080e2592084c2b5056e04142d382a9105e051c22a85cf0e7e1ad41868225158a1ffc3ef87bd050a05cc085410581c21a8c30285f9092a1894064c6051236028e3ef850f1596209204fc8bb0f12223429b852d0cba11344ac40678b4e0aa42e687390db61cfc3458143011218e403281db01920b1a032c5a7037e1a52007c1df001d016645a814714022ad437f4019949e2c5a00ac44512bd003e001838f056a000c0328245056a0054150800f093e0ab418085c707ca0bf407080190f76016403680670fad01b636b817f0c95016612282b5002a006400782a1014e0ad424f83010b8e0bf402c858f00cf164439587011682015e23c805680b30ab43dd8245056a0a7c0e481cb05421c5402c817f0cd6194c3eb802300362ddc0338105088a111c4e98b310b1a164c2af850f09c20db43e340678fae127c17e806d02662cc42c982390a1e07bc3e383a106e1006615a81d7002a0ad4007849f06020bf400c858f0b221cac3808b4108f2019a04ec0bd14b21c6a033c5c700af185c2fc4019848a0ad400a82a104aa0b0415f829f003207240e58ae9171e003c15683010cd60834329866b01c209544a08455048a222405e88450d522884035838b071a015c03386d90e35019e05e806716ce027437b809f10e502760b0855e80cf0bf421d85470472027202bc4550bfa11e45a187050dfa18b44848aa914de20a43bc4019856a005457482ad0605003e00a82ad056a000c00c85bf00ce1e4c471881b0fb6003c0e481090539006615a800300ca091415a8015053e0a84156800307ca0bf4070801903ae1eec3de87d1039607240518057015602bc4d58bdf04de30141ae80a70639015e12282408033005400c82b5048a0384150825512820ab43dd87d1053e072c0e481310f9e033c180805682631a8c24985fd0fae157c2b4850b0f8d006644d82b5002a0c0400c80cf00af241c06783cf11661814598847915fd006612282a115d2038412a89410006015c44d8b6d092602f41928411082e142c37b4015856a000c00a813b028e04c40338065048a0ad400180150276051c0988067054200640a1813d052203840b783770d4a07c416a83f7015607f43de89ab04de08021aec4e317b10c7630d89d312bd0c0e05e870285ab04ec0a3800300ce091414f81fd04c21eec3de87cf03960906249861b0abe15ac100c50d0f7107f603381d7848a2ba40d4c71f02e329943b1416f8032005415f816b8b221c8c490810112121cb43168143027a19da098c0190262167c015c59100561c8a098c019002a0c0c0a38143027a0a4415a800302d60fdc2c887210e461b744908c0102022d3404c831d0d4a07c40fe85910e46248404c8b4d02021cb4345814302de1f0c098416f848a2ba414f81d102de29940e680bd070d05be2c88723124202645a681010e5a1a2c410813082d7006400a83030286091415a8003053e06dc0b5889502dd05ae12282b5053e06dc00c80150606051c0a1816b0f8605ba0b5c2b515d22db412282b5053e06dc0b5888102df164439687230d1624840808b4d013204c20b5c245053e07442498b6a82630de431e8539058d038e43e877b12b1026622c86fa803300540a3813b048a0ad400182fd01c2006403382a101460264053871e8133000c15a80150276051c00c806700ca00540a3889b0006005409d81470032019c15a824507ca015c1fb809911660a84057858d04820afc0a1813d0c0a2cc42fb847914d61b9434b8245053e07240e580e30abe14cc2608b7e81c704042e685d10aee168c22c89e31112256204cc24510222e6c04c40a3848a0a8412a8013026222cc35180ab1471019e2df85c10b86238c40d87db118611940308111014e126a02bc05700cb1f6c574849a80af22cc02b87cf15d22db202bc6a31135006600a8303028e050c09e80030032028c0338539056a03841fb824505aa0a840558719052207440b886a503fa08041e7805702022d342e884590d921b2c03286f10d761a1434484890dba19f436d83fd07f6038c4c081a909920d6c0b6833680af0f3c39f87390c5a1a2c36d81db03ae05bc0b6816b00ae032622c839907cd015e02b863b0d76187c0648981154e03a20b8c24502e1019e15a82d50522177c03386a485ab16fc41c87db11e602cc102c97100421c32033c1fd040a0ad4353853905aa04045a6821d0d920de4369863d058e1a1c388850f00cd0b5639d86e70e7e1a2c0ed85710a1e0e4c1e282c70c7a1b520b8c7890f222e6404cc5bf0bee290c14f4019802a0c0c0a38143027a0a4415a800301c20e3c051853902e20fdc1e7845f0d4a00640808b4d043a0b543e188210e322ba404c42d583fa08141bc86190c4218f436886f5058e122434286870dba1c441fd857106ba019a00cc1fd040a14e439f87390e761a2c36d86e703b6075c2b880190726015c31c86d305aa260222fc38f06ef0914013875306e72ba43b14171856a0e3c29c82450522177c35386a5054207f407a81710202) (ReplayFast.packedGroup 6 0x336001829b0199038e3de82b70f7d035e15a80030536038c07083f701ae22ca09bc5db0bb214745f140e381c604962ff88b281c7000c14d82b50bf217dc0718ad9056e0332071c24515720a7c2228b9d0a4e034e1c580e2819b1ef4048c5db0bb214745f2402d8016003c15a802d019a095412185910e4600ac09b89c90fb2034c0a3809081a706b423c800f0f1a0ad40e280d3024a17f20e2c00f057205c20d6c143045626420b8c9090dd504960928852812314344c881a7044a024440c41378486095406282650a1a069a066c00f106e033c16082bf0f1a04dc24f85910e5a1c8c4e4862d121203340734137801e20dc06782f911c100b609b800f0fb2003c4788273056a090c0018a39018a05c40488819005a294a0b8ca17123904de0078837001e0adc42980d3056a1f64022c0bd15d5002e00582b7056a0414022882d0f9e0384001829b01ae2354121812f119e051c28689910fe2089413781ea825f180442b40d78bfe28e409b85f8808b041400582b500060a6c4d982b7008a2d9412180d7028e0c6c0d440d7856a2d9406b850d18361f7427a84ff0fee26743fa410b89ea13fc3fb87f5052e14f4260890b01c72ef41dc40d7848615440628906808b000c14d80d7008a1f5c001829b008a26cc46f8213090a1abc32080e30ff2101445381470d5a24244238045048609ac0858389092e2fbc1ee89bd13ad042e3fc82b3052e2a3443485dd0986112c2c683df1396281c5f040e384860f8a06bc003053620d42ff81970bf2125c5cf85d90a3a01e2022c5ff021500b601686ae8017002c56c400180d21a0c15186f50c8618d40768829026612340e28b1b00020112005c00f056a0384097800b11ae2ae4055826914721fc428688d48017038c00780d301ae0ad4122800b0bfe0c6c0b8850d048a1ee45c784f50a1613fc3fb87e90fea0d4414b87e70cd905c600780d30fae0ad41228bed02e106a628687f281af003c15a8245053e06a451c897101b6035a0d4c2fd11e2185c28685f70ff6149c108856b0abd04be071800f01a60ad4097814704c22fb40b7c78102c309143b1412f820a0ad400780d3048a002c2ff8ab905fa0384097828f13be029c010870b0a1a1c9a097c105056a003c0698245001617fc07188b3056a091400585ff053e06dc55c812f02c21ef45c780fb13c2162a0b0c19f00060afc16080eb00b226442c8822b0e421cb4391872b0c5a2424380813385461bd441480ed13ce12342558b1b0c62005c1f585750af206b2097c2450fa226445f68b8f044a30344088c3f13b10416007882281c7003c06982b501c61a8c4d88493020a18042fe88f1024b091414f85270422157c2b5812081c7091446b8601173a17642ed829f0a42038a082c2b5001e034c4d886010926038412282a1128217f414f85270422157c2b486a3020a23c2090c50d0ff50416007812e80170a7c2fb8b9d0bb6149c005405980b222ea075c77f028e197a071c45d17b9034e2d985bf10a5032612480e104f62c74132405787ee30041b7886e809304645d5402b824204944e440139162038a007c003001e015c2c2801310aa0ae415d82b7107200ac0d488f2805709cc00187930b8e03ac3ed401380260ad4015804905520ae415d81fd0b22143404fc46b0fd61f940b7404980ae161415a802b0026003c0b0402b8026015c2dd85bd0b0204cc15b84ff00f220c401587ff0302151c2674013801e2b6415b82bb0572015c2cf82b5020a012400982a900061fcc3f58757028e115439a85cf0e721cf436d870113460a8c37a809f146e1fc204fc3f716890126064804900cf181448e4049801e015c56c82b90576041402482a90b7616f42cf888d0f1222ec43488d50ff20f3c114809f0b9a13e439f85030a1e23ac35a88e5114e0c34405806717d6205a024c00f15b20aa415c82bb00ae03240c881050ff216f42dd88690b3e1f5c23282290926027c2e6873f0e761ad4373830d027613e4024854f0bd6034c2b8404991d61604024419184e61a32082c0570b0a0ad4064800f15b20aa41378265018a041444d83470cb2283a082c2b50192015c2c2826f04ca0414137819101c222cc13786050bf612543664105969622ca064c00f15b20adc41a80c9105e041456287de820b015c2cf82a9056e032441784550b9e1cfc35a8585050a294c12840c9856e032202bc00f0006041402b885505720aec0d4c59100062154154889511821e440b74057820a015c0d482b90576169c154824303e2050c27f85910e5a1c8c3168909124204042e68b35043a1e0c29c89470a1a076a0fec4f503ad07c615489910b4e0aa412185910e5a1c8c3168909124204042e785cd08b208ac286822509fe14b43c1894703b70604129826f0fd62a2a0ebc243037f15ac55b41a9801e015c15a81050486058628684f505d1015e082816100ae0adc55d882e80af0584082858f001e171c15a82fd10961644395870100ae2d0a0b0c10502c2164439086dd180206a415485a705720aec15b83a9104e05ba0d4c10502c2164439086dd18021cb4316800f108620f440e8849057e0b04067816f0602039a0b0c105056a124c2fe8133056e13fc418802b0ffe14340b087de82df1cb439186b51242040459a821d12b21e8c550416191f6142c2ad8b49104a0cec20b8351091d00ae2d382a90055)) (q (ReplayFast.packedGroup 6 0x2c2c887210e5a1c8c48b86b50c5a24244908309060e04042e885cd027a050c10c84590aee168c1128259030e07d454589470ee6143428584ff134a0e7444c8b7f009a25e2007c02b0016003c009878f0fb223c44d285910e5a1ad4183821900b5004e00980ab0016024441a40ab80b2226c022c00b00060112009c00b00261ef43eb87c30ea61f242c88b0b0e5a04f435a8bd10211004e0098b628133089448840138be60bbc00588b30b221cb439186b512420c241838101027a050c10c822517a2087459a8229013e004c4a381730eda27dc0f481cb01b9003e0078b6481232edc417400f9166002c2c887210e5a1c8c48b86b51242308c1848307027a003c3ec87c30f921942007c00b1166164439686b5060e0864007878f134a016e1128229103224b41ce400f801622cc2c8872d0d6a0c240a3889b00161cb435a830704320c2409e813b0e42245c611872312420bbc04888b110fa1df44d2800f101e02f402d871b02ae03f408840918e462484080800b0e5a1ad418382190612050c09e84930bea1db4112821d17a22cd4114809f128e05cc4fb81e90a4e0372022c14708aa249418485770b4a1aac35686b3122e0e5c380825b0dea2d0c065848c805700ac00587d90fae1f242c88b0b0e5a1ad4183821f02d500ae0158ae90e3d00ae12282a101f62ba45c7829f001600ac02280bd03961aa418c86e90e4e1644069872d0e460e3435a892106120c1c080813d0f4500ae005802b06120c1c09e80910b221c8439189171242308c1128819100620243284091844a205a015c00b00061aac35686af0d66245c34389210e4a1c042c888f11176223440b809902022d3436483790de218f40158455168626fc246811704b500ae3c581b70e8e0844112853900f601f4163400f813204040fc400b80560fdc001800f00161f6c47a829b056a02ac47a829b0f260ad41f28839056e21545748ab9015e251405e8328805700ac001800f001623d404888d901b6182c001800f001623d414d82b50fb602ac001800f001623d414d82b501c220e415b8855157209145748b8f0cca2504461829711d2038c3fe850f09e622ac09c88ee81c70a145ba89de81b7000c00587db0006003c00588f50122236414d82b501b6090c18d87fd0016000c28688f281b7002c00188f3001e23d414d82b510720adc42a8245171e19944618297146102ae12a81308123002c00188d9056a02ac0488a3901b60812055c02b05fa002c05580cd893e1852055c00b0006003c47a829b17aa1772048c00b0006003c47a82b510720adc42a8ab9179a04343ed402b8006002c0158091123a23ca048c00300160ad400788f5053600ac12188d90a1a0c6c3fe402b8006002c41c82b710aa003c47a829b056a0f9404882451572297407f8b9d00561762048c003001620e415b8855001e23d41a287da80571994461401596360104015400b8016091412180e30016090c122810500060a6c0b082b515b20adc04888348017041400a80030536002c15a80d7032e1f5c0558291054e0334120887e81570ad418087d70b221cb431683f701c21efc55c80ab03fa09a410041ad8c020ec20cbc00b020a005400182b5032e05840d682a709ea075c10941ad856a0a6c1fb812f02de2b620b0c00b020a058415382b702ee1ffa0b7cab901f605ba0b0c003020a04bc0b08ad882df2e3c0b741978006041415a829b1166035e2ff81a8802b035c00a82450486038a00ac0d70f9e005408280d7032e0ad4082800305360c6c1004197856a000c14d81970351005606b8015019b0adc3de401581ae1efc06b87cf020a000c15a80cd01ae06b415a800305362ae414f84f50a1613fc11c821303e2072c0e480a7002a17f42a2855e83e3201c40a81f1102508e60e887d50f8e1f4c0f8c35113da13041af84e4835b000c14d83e515b229740cbc5ff0fad035e005810501ae0a9c15b81ad048e090c38f40918bfe02440cb41ad80060a6c15a81ad03e208e440782418c9e084a11cc003035a0a6c18d821389ea143427f87f70fea26743ee41f1842607ae2ff8844835b000c14d87ff042617fc41a817791f6143447c84c102ee1f7a0b7c1f117d1042e27a850d09fe1fdc08587f502060dea06bcad900060ad408280cd053609145f682130bfe035c0b0c105056a000c14d800b06022fb40b78245053e2e3c0f585910e561c04122829f171e2fb42fe8479094e112c2ee866501a630fc0e680750ec5035e001878b05360582066c29b0c0226cc42b87ce805b06044bb402b8eea1232005c00b005a0ad406b80cd005606b4130850d132207de11281c58f76193c3dc41ad8486000c14d8601035317dc2ed843f02e32e740b885d88057033415a800301ae0a6c1fb812f0b2200ac390872d0e461b743168c01035a06a44e484790bfa07c450781c5109506a60d685910e561c0439189090e5a18b435a802b0486000c14d82b5018a099413781a9028e294c2428a010a1a1f740fb80ed14b2260400b86310896282c3f687f4842717dc2ed8b9d0bb211840b8c51d01a5033606b80cd0c02084c5b181ad07ee164439086dd18021cb431687230056003c15f80cf14d6283c0b842138b221cb4316826103fb24bc3de41f1848a0a7c5c781eb8a4e08440e68c3f01a5033606b800305360ad42fc85f708f203340edc0cf1391) (q (ReplayFast.packedGroup 6 0x246c43a87b90f9e30cc00940658056002c0328bb711350196007802b00ca07ac12180030536176c2ec8b9d0352112c23082f301a605c42a0851f0bea163423c84990806259446f8817028e253c529406580560194092800e80cf04ac17a4065801e000c14d85db0bb22e74230807700ce246c281844b00060a6c3f9866d0a5e051c28e806514a5019e001829b0bb611842258b9d0bb2002c48d807911b62bf40a3851d00cd01e6001829b0bb611845ce85d912f614f45f280d317b612d45e18bbd0cda20fc0a38225080a0c1437b887517b901de001829b0bb6112c00588df026e051c033c30900cb1acc38084a708f217d2015c003001e180442b802b0fae016e001860110ae016c3dc850f140a1f1a030c7b915960d942eb405b8c02246a015c003001e180442b800b0b221cb435a802b0a1a07dc183402b8006003c30088570f921d4c3e1829b0b8e1ef4030802b0bb61f3c3df845d092609140b88be6808b002c1334013819e19fc068825f01ca0622007c823001e002c009804500ce1f441308090808b002c033803f15b2169c492889a807f09cc12182f10b7e0bac1b9403b80ee066a009c04500b6002c01d80790026226a01dc04500b6067c00780a30c0a002c0328a0509ae002c04c887111321dbc5e080870d5600ec01f891708b6077462540998086021e067800b17821abc32080e880cb033c55b818d122e1aac5e04045801e01143e487bd0f9e2d2c04c404580b6003c03280450016021c03cc82f045201e41834087833e002c0438ba501be0c1c35589170a1e228455e841d10ea1a4c062825f030e13a420584ea808b22c44168045119d021e005804507560ebc528406580ca2dba02dc00f0016021c3dc805b013e0fdc05087d1124a167c2d38ad905d60322050c2850c0a165a04fc28500161f3c62481910fa2098422a894d1425016e043800f0f72002c00187bd013e004c05087bb15e22b642d3805a813f021c3de87c90f9e019404cc0450fa1021e00780e1013e02641fb827312e202cc0438103017a1c4c385819509de2ada04cc00b16de064404c889a813f003c055809e80b70f3c067823b04b62b442bf868f075e0c8402d40ab81560e0c0098b628157181448d839c8143089429c83070d561ab448b8921169e19fa04fcb6f001601941c18099828e02461848079868e1ab2032cb4b001f003c03287d911e20954121850d034e1fec05981a104a5019600788b30a1a002c2c8872d0d6a0c240a1813d060e1c8c4908101044a2cd410e821f128e193c04f402d84361cfa007c00f005a1e34478883700c3033c005859113921c843968723122e1ad4484825f06120c1c0fa813d0286051c375405b8d36242414a82930872047c28c84890dda1bc2016c00f07ee002c00188b30b221c8439687230dba1ad44908c0106120c1c080813d0286051c0168821104e1942016c3f70dba300448b80cf08b629ac12f83ad091207d43ba40138016051c49283090aee2462007c00f005a003c0098b650b4e002c11d85910e421cb439189170d320ea435a89211846096c12c82c9052a0a4c01583070202173406381fb02ce0dd403240138016003c2d38925002622ec44687890fae20d446a88df0476124c4f4881700b601e434c8295052603d40db80610bda17c4055886901221ab449085cd0a5614a45d34091836e205c183821904521fe40b980b30316079a030c00f106a08ec00585a7117622343c4892500f21a6414a80f50fae237c4f4881700b6235424980a10bfa02ac030886880f3002c3558733060e271c328406193d2205c3eb878b0b4e1474293852300c217345d38181016607b4269805d0645018611d800b0e661cfc48b86b505920c1c162809080b7169c232806100b617342958ba7030227dc4fc8219036e0c1c53d82928027003c009802d8f1a22fc44888f1106e00ae11d800b0b221c843968723122e1a6435a890904b609641648309060e031c0fa81430112192433185af052a03e41e9843707d1004e007800b0b4e2494015882f11be220445a8012805700ac2dd85bd0b02002c1f280a1106a1ef403c84ff013220c43ff80bd0302151c01640a1801e08ec2d3800b014208ec2dd85bd0b02169c1f287d710d227a42328817017a018402d85cd0a562e9c0c0802d805a21da02dc7330e7e1a6435a829513fe0c22015c00f0522002c17e802b00b620b441a88210ebe209c24985f5042e0bd408985910e5a1c8c35a89210ca20c1a055c3dd0891016e11d85a70016016c050c5910e421cb439189170d321ad449082c904b6096414a8293060e04042e680c703ea059c289806583a6071a02dc29105fa235424985f5042e0bd408987d70f12223445d823b0b4e0a44005805b0286028410c80ab0a56173439987390d321b6c14a829303e618bc33183d300ca205c11487f9039e2012050c23b0b4e0c1c4d486ab0d5a245c34c8921052604042e7851308b2256405081fb04bd02ae3c4888d1176002c328809184321f5c3c4888d1176169c39987390d321b6c14a8293036e07cc317866307a6019440b81e901660d4a02dc5a700160c2435586ad0d5e1a644908641020217342e7839b0142039a015c5a7001626c4458887d11aa20b4009c59104761c8439189170d32248412d81010b9a173c1cd80a0801f2c7c56c802b001e14ac4118b651166) (ReplayFast.packedGroup 6 0x6015800f000200e4014803f048202f454a4001800600ac097897f000600ac09780390052002c28680570b221cb435a830b0432016400087f302e602cc02e801080b300a401c802b000604bc02c800180ae164439587011402002c39686b5061618b452d82c50e462424001850d13ce000403481768003003c01f800110390166001802b053600a401c800f025e015c61f800b007e1434425882f0fe608ec2c881730e421cb405989170d6a19fc18588cf0432004402d817517de17ba02bc00b001e00fc28680030ffe20443ad8803101220042c8872d0d6a0c2c1628068807f0a9c56c4039800600ac14d803904920bac0d4860112fe00ac001829b00720bac1248a650052002c01f850d0786071201fc2eb049206a43008ae900c20c6c0854039805600a401c803f04c218041f6805389fe1f4a01fc029001600fc01482910072014c00583c300ae1ef4000c22b043e14342c7800301d601642c887210e5a1c8c395862d12121c0407380cb019e000202bc0390fa2014e01580290c020fb427f84b28073000c0158039028e0a6c097878100a500e6001802b001e04bc14885c70052002c01c81d1017a0ac435080b315622d8c44d86a90b221cb435a862d058a0c2c507821f01960a8a01cc003005604bc14885c70052002c01c803f95020c2a01cc00f044a087c11588110eb6202415887ff0d421644151872d019608da015c823005616fc02f402b801e00ac01c87d905521efa01cc02b0fb200a400782ad0f7600e45dd8200807300a400785910e561c0439686b50e460ab43dd800b00ae00e4130803f0fa1015e2c782fd01c20a3c3dc843b185500e600787bd0072050c09e80290b221c8c49089090e5a18b439089170f921d4c3e1800b00ae097c12d80e90aee15ec2be823f047a2a741f483eb08a2172400b890305ee154c04481fb0a35015e01480c5019e1f3c24980568073003c15687bb02e600a42c8872d0d6a002c18582190e46242431680ed01ce273406280cb019e1f3c249821f007200f400b87c700c60faa01cc7530f9218bc01c85910e42245c3e18adf04b2061c0d7405789ea142c3ea85690f8d00ae03280290242003c01580570c9e191a032c00f055200ac56c4057805600a4005800300be22fc4488853106e08ec03288e10b22051c39686b50c5a0c2c043806d0ff630cc02b406d90a61e3445f88e11122067c034c5910e561c041de823b0e42245c12c81f5059201a433c867f0e462424396862d105204cc4ac81c300d9021e0a3800b18b10196015805f10a620dc11d80290016164439089170cfe096c46b80c5092613d4285806511d901b6390891704b213d40c7405d80ba2e540e74063879a105c206405f95ea003a02dc05d039e08440f3405780161644390872d122e1ad438b888e807f0c2c22a84ad0ada2aa2015c02b0052091405e80b30b22288400883250e621c8c3958033028e1154484870107d202745a083cd127d00ae122803f005602f40598a2100520e742c782fd01c200cc01a8bdf051e10ec2838784807f00ac24f82450052002c001864f02e602f40598b650d520c6439887630b221c843968723122e18b4484805b16de027406780570cfe260422880e90d7200fa02dc033017a02cc19284930eda104c2088587079a105c1f5877106560cbc5bf84d30a8e14fc1c5402b801e00ac029c245110500fe11f823d002e188c244402b801a001c3c782ad0e0500a6015805f000600a414d800f116617fc01f887f12f61ee4022c5030fa500ae02f800300520a6c459824501ae0bac015805315961f4402f803f0f721ef43e782290089014e2ff88748057000c014829b1166091406b805f007e0f9417e80e10056014c21789a080a700a402d88b280570bb412285ff0bb2176c5cf83f71696057c2378389087a1104152802b134a07340f181e1078e014a02fc0291166000c14d800f0bfe176c2308bb10bb2112c5cf803f0016017c56c82a70a5e17bc0a3822906161acc38084a708f217d40b8851d16f6091c25a8bc30a062674389405f805222cc2ff80030536176c23085d9173e0914069810d00bd018612182eb02dd00fe01488b30bfe246a014c823001e0f9407082ad05522b642df8245116600a412a803f05d61eec03682a08053018400782a915b222cc122808f073a2d94005889b028e11541148029126a1aac35686af0d66245c48486410e0230cc5008983143d018600782a915b222cc565808700c6181403040638016018a030c00f048a023c5b2839d01321f3c3e38061079e033c021809081332d941ce80bd01662dbc37b83cf019e13f40218ab7049a02463348b7e810f002c5a580638122226c0318087067d018e00580630f8d021e05e808681230ecc007408f833e0a140474087810e0eda022c0cf028e0112043c455028e002c4458a030cae1964320891712121bfc50f83ef14020cc44c1400f8006003c111405780ae033c1e7800b07fa2bfc56886e50dbe050c11f823d0c5a1a5c48480e904be26044f38017000a0d840d2863280f3248c2e84077813602540d940658ad222a2015c00d000e0a241c5401388a62c4a007c00f001600ac032826112261f5c2ff800b04c2244c3eb891d0016098448987d7001e1ef418486ab0d5e1acc48b86dd0c821c0400187d104c21f243e1829b0016176c2258a130f8e)))) (q (q (ReplayFast.packedGroup 6 0x1043858099008619a4389404182620034003801708561cbc035807500e6108c4b7800100821c7200bc131002e18444434017800e003409880170e3a171459c870c8263005c3c5403b89ae00ea015c02b156d04be26b85d280e301c455b412d87962ada092ca25156d04865838ab6823f2c5455b411b93322ada08bc99d156d04560d88ab6822704b455b4111845e2ada06cc0d9156d04364a18ab6803b007455b410b93862ada028c051156d04260a48ab6820f265c55b40ef81de2ada082ca6d156d03fe4358ab681fb213455b40fb8d822ada07ac277156d03ce4058ab681db0dec55b40eb8f5a2ada074c98d156d039e4f68ab681cb064c55b40e386a22ada06fc55d156d03762ad8ab681b7135c0ce40d789da2ada068c4eb156d031e2738ab6818b13a455b40ab89ca2ada051c4e3156d023e2628ab6810b130455b403589ae0d52019c08f010a0d5c07080170f1600d423180330eb102660648255006e067c27e812d0f0d009e00b878b00d600dc0188007001a0ce42128026811f14043c240418c22005c48d878a807b000406e4033806e00d427e85090f0e2be43c240278e6e10b40008368802f01ac03a80730146034401b803307ca005c3be802700021d4420d8411092603143c940278ece001c006871501a205642c887231212005c3be807300d600dc01980270e1a124c047841101ae0a2420b83e9020e112c08880db0b61009e3b38007001a1c5406480d1002e1df406f83690b221cac362872312121cb4316872112921a6448b849f00ea01cc035876b0ee6082404c8a4501c602ac15a878f14822aac068877d006e00cc23c8411082e1dc42c887231212127c3b9876b04121c844a480c90bca1cb43168917004e27cc37886f50df219c4020814d054603b4101803d1841010637986bf0de203443be8037006611e420884170ee2153c3918909086a1cac362872d0c5a1dac3b9804101da02341a7832d0d92156456e87868133034424f87730ed60824064877d006e009c019823b059227045cb8099059601b44f980c708f210d410186f30de21bd420886bf0cc60a8c20b80f90ee20a64020851701da1b24046832d069d038e06885e1000e005c3be807500e601ac01b80350066291441f80e30822105c3b884fb0f0e104c2c3858309da0a7c293856081c71644391890901a2127c3b9876b0412001c006871502b2005c3be8721129211e42f1854f01c61dc420b80e5062a09f43ac83c1006e00d40198a331325039620b8037006200cc257836b0aaa0cac3c383eb079a264a071c5910e422524391890901a2127c3b9876b0412178c2a78037006a15543c38a5f0a0a1e1206fc0310066106c0ad827f01e5005e0068007002e1c74000804881b70e8c1e44085800e0034024c62b0e29005e003800d0e2a02dc1b480c90b221c8436e83cf019e0ffc068872312121cb431682fd093e01241f5839501ce03a41ad8085002e053433786bb09fe0cda06bc03700660f341e784130ef90346003800d0e2a02dc0688007001a163c38a80d7017e10ca06bc0d70efa00d427f84f50f0a27b43c340d781a2001c006858f07ee2dcc21840d181ae03442c887231212036c3be80c904aa00dc0038033001a24cc5908b2d0e6d036e003800d14b2037206bc0d106d21644003800d0022036c06b877c81b7112c003800d0022037c39b800108aa1d9c3c780db1315037e01b80331265035e396862d0e421b740648007001a035c06ec2210e29036e03980370066160c433891481af29ac06784a281a300340038c4681931d8403a807300d600d40038033001a0bfc57182f106d209b438e800116e625ba062c007001a000c39b40ab8c1e0d12051c96f014302fc003800d0e2902462d38090813f0c5c18a823305b5027616d807b01f6121a01cc2ad089600e204cc5ad12b9024615586548093032c396862d0e421b7448b80e70092046c47e408f85ba16fc30489b08117094c2c4834a8113091450d40878b4e0aa439682b704761ad434b869d0f960c2412c8293022a07d404581a30cea089a03cc38b17862ef4191832707e901b62d68aa480d302f43a0406588fe0f3c5358b230dbd018e2e0858c80c311fc200403b84e6090c01d813480bf171446680010f6d0176166829303fe179202dc415012d016620a83d880af060c193403f89e21c4a015c98d03060c92014c30102950056121826d04c5002e2f080010052002c2ff80150fde11a43dc4015805200ac005400f8a7e3132005c00b0002088415e400b8002232c3f78029001600042f0828502e62bc45bb8ad9001e22bc415400f80020adc11d800f118a19fc48b86ab0612051c4b48596801f08ec15b85a7000221e43bb88ad07ee1d7444e859712d2051c1df861306121aac35786b30d3219043808295052603b435c84ad0952123422b80150de20704364400b80161ee400780290057002c00087cd0bfe16cc14285e715f5003e00580290056003a01cc53900f2294a015c0010f9a1f643dd82ad0a72089452986b1050a1b9c59987c7077e14042b887d309ee153c59584710fa9003e00087cd001e1f42014c00b0fad003e14286051601002e11080018002000c3ed800100061d52000c00f007200040158029035a0984007887f03a2002c00187bf0f861d4c3e485910fa21cb428686b5038a0c2c16280690f79) (q (ReplayFast.packedGroup 6 0xe9c0d48139019200f417280a902ba01dc06d858d031a028c5e9401b8c06032c2d9812901e2013412780f5008e2cbc00d803d15de06d401b85f881eb091c0d38953074e01cc2a540f182f6286c2c48247040e0672026c60301961b3c4c780f1009a00f2068c0530fae020c02980d10fb2169c3eb82bd0fa614cc14587cd08aa14042e58ad5189103465e387d6819b055c2cc40cb862a0c5c173813680e316b403840bb827e0b4c05d40c78b4a113c52340bb819604742418126813b065c07640438942010a047c4ef0249018e04780628107057c48d4081879e11fc07e401589420054021c27505c2010c09b847a80df150c29e8bbc80d3025c06b404b848604b201fc0b100d2012c53a819f00de040c01f406f82f229d2034c06f010201a453a80b112d9020613c8a1080f301cc03a8049032201e2037ca75009613bc0bd88e480d313dc0254061883e24a4453404b84f2128408880690356012c0304069894201840378243037e02c40bc82e300e601ec2b080c680c3090c07a4019830e153c26d810c800b11fc03081db013a0064002815080c302742ab80bb1376033c2c880050e421b74030402f80d21f02002c47f0b221c844a48b8101061b740f683f7063e1cac380872312421cb434589170b42142c16882cb058600bc046808103c6115c227800507f219340f58515069a1afc0d64005980e0ff412e83d709be0d3435e86c30d3e070433d85170a22173415781d902c6063c0b68004805f0b4416984d9005d027628680d101060b2c161809d02d22c344ef896b0f3e09f43cb409d81a213d404182d105a60b0c23f83f70b221c8439587290dba252438086e7063e301c04e8ad70aea16ac2d483fb019a0234285834d0d7a07041c8839b16a103360a581c2813b11fc04185910e421b7460383f7063e1cac38080d109ea0b4416982c30a16027401783d503dd027604182cb15b21644395870108fe020c2b2808100fa129422585630ace13fc15a80cd013905f60be89ee819b06dc2dc84ca813b16e4041872d0d160b2c15a85e10b1e076424e8681019a09142dc829f171e02740e484c6811b023425341ef950a052e0a5839081a311fc06785910e421b742008349122e020c0f6825d030e13d44a483fd0aea2b5c2a780d083db15f412b83fc83d715cc26e8ad683d3064c5b04083945a11fc48b86dd129226b42f489c50aea153c12c83fb030e0d2426f80d08103020404184aa811b023425241e388fe303a074c17b01d1075631381d483c3059c2cd41df804a0e020eec08502f62fca0ebc15902250756155890083a7051c2ce41cd85ce00f409b815d062d054e13e8313062a054c09b4181830203b204dc15302ba026c01e8312825707bc0f48093025607320e7c50d0fdd0736107803282b3051c0ac80968397090c2c64055851e01543f141a78b66219a0d0c1671711066e0a385948217187c0d34025834205ec0cd858f053617140128a290fc50096012819b0b1e0a6c2e289b91452066a012c10b034216dc2da8581144613345de8024838f14343f1408783be021a014c1df005107160ef8a668387077c588414b83be052a0e0c1df0d9106ce0ef83788363077c32441af83be18ba0d6c1df0d95069e0ef8642834b01c439041218242128449880968347142c3f4419b834205ec08585b70b6a16042668025177a0cec05987c70a16143c3fc410b8b6616dc2da85430baa2ef45e183250216066c27a8a8c833716dc2da8543177a0a6c0cd874300062f0c514871c834316044f885b70b6a16045de8bc3033b0264268419b833616d42db83410b66160426684d10a8617540108bbd0cda0c9427c810a802f1d945de8bc3002d066e2da85b7068216040bd84d30a862ef45e18017143a1c7205bc069016e02cc05e80010e5d065e0bd8974832b115429c8aa882330a040ac859881ff181c07f405d8b5a0172014c1190051064e0cf86448323127c239418d893e11ba0c5c49f08d9062624f837e82ef12dc44d415d82ba226a0a9c153113505d622e889a82e712c444d41718922226a0b7c493113505ae233889a82cf10ac44d41618c02226a0afc6111135056e304889a82b3106444d41578846226a0a6c60511350526307889a81e7150c07940e381c603120a3c4291135016e582805b0b29050e05580ff0a3a1a42038c2cb00e104f6118891e80af0f6c02b8954805702d4015409f833e002a003c007013d0276003809c80af001c02b4025800e009203bc00700ed04ee00381d48223001c0884129800e04a209cc007049504de00386ee8267001c5704123800e048a098c00713f503d600380f48193001c51040a1800e217a04dc0070cc10266003832280f7001c1944075800e0e12039c007070d01ae00383268093001c1be4043800e28fa020c007013500f6003893a806f001c4ed4033800e01ea018c4551499009e24184b9094d005e01e804880231c543978001017e1cda006c707081d001e0508007001a010400880330ded0046035807500e625bc003800d002e004409880c9004e1c74303860d0e1a1cc4018841d085a1c6c032872e8063005c03580370062001c19c4027802e009a020c00d000e0124006800700d601d4039896f00021c7409882810b2e04c200bc131019201d4039806b000e003400b8419084610a4215871b12de1bdc39780cf079e) (ReplayFast.packedGroup 6 0x10a024c00d0fb200ac3eb85910e4624842d38047006a00f4295853300f61f4a023c00d0fb200ac3eb85910e46248404887bf007f0eec00087c1007300ac3eb84ff0a1a1f4c04487b8803716440ca8722801b011400682910f7200e400680350f821ee42dc8291048a09f408e81410152029c0318122801b00343e0801b0f7d007601580530fad006e00d8035008e1ef402287b904ea00fc068801d00a1011e01587d70fb600d4286802b0fae16b43dc80d10b2202140d2401b80561f5c28687b904fa006a022c02b185900e600081e8806b00ac27a87d6805700d40158596806b00d43ec858f0c1a17fc02240358056011c01c87d3009202142cd8597006a01343e680571656044c05a81ca809b00ac2cb80350c0e1f0402387b900021e54592887a806b00e43e980490056166c2cb804d010a001c29c80470f72171c3ed80d50b4200d43e6803d0e66020461787ce806b165c2cd8b2b006a044a026c14d028e055c0ac81148093011c27c87b8808b04ac3ed4039808e140c3dc403580ee0132015c28704e6011c3dc8045006a1e54023802b00721f3400080488073021402d80fa805700d402f8795008e1ee430387c100021f34089802b10f500d602f8795008e1ee400382810f8200043e6806b0fb213cc3e9807f160a013c19e814d006a00e402c407f808e03343dc406b808e1ee42ff8b050199017e2c787db0b8a012614087c0808f163c023828d05161e543e0809f0091011e02387d30b1e017c3e085c50fb6027c3ca850100fe1f1a032c14d0341017e02387d300be057c0e9806a80bf011c02f87c70a021f4a02fc05f013603bc59987bd0f9a1d745638a110fb601943ca409b808e13bc3e9405f94561f62023c09b0106011c5e387d8808f026c0bd80470f9a02dc02f8a090f7d011e04d828b02f62cac0238b331829011e042859701fe011c07640b781360a2c56387db02f611541ac870f18921ce436d84f7023602961958b928137163c3e085c50fb6027c3ca8a0d051a0784508842716b21f1c04b87cd0fb20efc22a8007006f0ab411285390ba21cec27b86e716d200da046c0f90cc606ba014c4550b4211fc1ac89ad094e02340a2802880bf0aac00340238f6a00044654007800e289c00fc2fb16e202dc3e082fb16e202dc17d8b71001b00041dd400785f6001c143828100460bec5b8800705020004065400785f6163c00680c10242017c00389eb0185001e17d800d000e20344154007801a2d9430682fb000e0304090809b048629d40638a9901b604c439880a505ae0c3c00f413182622dfc28085030fd104c65bf84550a661d7409886db0e72140c2e585a10ff904c622a8a590a061fc2090c0c1001a0bec30380c313d6008c17d80011019030e40f882b00021e6a060c00d01720bfc0588a9902661c4a011c1310f510036011800d0c56310c5b04023801a02f405c8794801b030c00680db13be2b6409080010186003405e87c10046026c09080c3001a02f4303860d02721f3c3ae882308aa169c299850101822b0455488710ede22ac1e883330dfa1d1416589a3004e0e7c1b14139879e208c060c5a70181008e061800d16fe036c129802301b62582090c2fb0186003405e87cc81870bec05987cd0186091c54c8b7e8187026c05980c302720484303875d0fb6019603287ce8273000405987c10233183441140c3816601ae28087c6801b038412a82fb0136030c1108099064a01ac05b86070c1a1c3439880650e36003420e81190dee140438941338a022c9437b412f977a2f0c00840cd825e1f1a05ac5eb0155026e05a814d01362dc40ab85948137033404d80010f82026c05b40cd819a0a1c04d8131816e1e52066c0b5029a16640b380cd013604b65b880b70f2a048600087c0813702d40a682810136048205ac0b5025a165a05ac58f050e02d4140813110c20a04065413185022d4a096c58f025a1714314858f02be04b42e280b70fb504b60af8c030b1e032c5a9805f10c104ae2e287c0800f001c333409b8136199a094c12b0ccd049e09e8666822f045c333400f801e199a08fc11f0ccd049621d86668247074416c400983a20022090c1310ccd0476573866682332b3c333411192fa199a087c1d10a9903f6118866681eb07440c240f18a8e199a06dc17f0ccd035e0f38666819702dc3e0404382b6010a063c64f0ccd010e0e68152803b010c00e40bf8b2e09cc05f40c188aa14cc18840bf83ae165205ac05f0b8a1202050c4210b3501ee0c0866680f32f0c5de832480d3227422a88a8809317143ed400b80161e5a003c00702be012405a83e5044201a2003c281000e01e4087818902e6166203cc28107e61662003c281000e02fc06680b500d303041f98078800f001c024c189016602f402480750315001e14080a1018e2dc418b8231045a066418a82b5000e2b6409181d102322d94034884101661d5405e807b00e60c944d7820b01ad01a623a820b15b208ec3dc87cf0fb21f6c1e785a70afe26bc03440c78c5606243158281018e1e52034c19b097601a2063c1670b39007600e812481470ab401885910a7614c439680c70d6a0712028c1210942014203bc3f1010a0d0c07f80ab026614943b4404d810a050a023c51d015500f622a85ca806f0214055402d805a174200dc01b04a605e430180cb034e043c2d9812912a6))) (q (ReplayFast.packedGroup 6 0x7e0428027008e010c0028033003e025c0428027008e0e94018808d021d00c604b8085004e011c1d2800f014e01941f0803700e9007e04b8085004e011c1d2809b04fa007c02a89570062043a019c0330a1a0e72019c027010a011c02982fb16e203dc01740318066018a00dc2fb010a0e3c03f80a100ae0834049400591660bec002806105f6001400d8031017e2dc4042806d0002164439686b511ee2fe4147813b0f3901b6002801b038e00c617d803100c3309c061403185f6021401380470656025c0248029017600945b885910e5a1c8c35a89090a1600c400088f703261e7442c8944806302143b2885b07c2017438e401b85f600145b8802f0036018441b82ad0a7200c2030c01b000a00bc17d8bf916e2000401187a10e9e028a00dc005017a2fe400d4043816202d404c401b85f62dc4042806100450016002801b00da031c021805081030c9407d401b818e2d94028808500ba032c2c887210dba020400d80fb012a1cc41a488d708ee02c406787b4810316443918909010a02f403d80470a560cac411845513ba2612029c27d0096091c02980988087029401280b70bb6010c03c80c4803b020404e400585f60074002806b96e2000c0e3400585f62dc404b8021000a000c431806b0a16216a00ec0c7019a143400e40cd818e025402840cb85f6073a063c27d0096009c12380530132023a04bc027012d01ae042806a81830094060401d803a1f7a04ec0e50139031604280fa818300a402480d280a314340d1404d84de0142006c04d0019015602a800c808b011400640bf822e003205eca97001902ee08f800c80a30144006405f80be003202ec05d001901be037800c816f077c00640b583ba0032012c025001901ee03d800c815305f400640a581e6003204ec10d00190216042800c8117022c006409781da003204ac0eb0019024e073800c811f046c006400f801e0032043c4430019020e1a5800c80d3040c006406195120032029c2070019013e0dd800c8097286c00640498a7a0032023c4d1001901060c1800c807b03c400640298a860032013c17b001b003400380b5116500561e4817680271714017400d816a2dfc2818047001a171401780b301060bec5bf8501001a01042d085c70166011c2e2802f050200545bf8535113a01a401e87330e72252436d8013104a090c0478ac9056a0b7c44f81650b36012c250810708120424062401396fe14d400680410b4200f439e87010e721b6c3998949002a21c43b780470b8a00bc140859b004e00a43d289a3076a012456c8a0902d21c2450f8013151e0cd454281e5009e15e428d404f837206f4085404996fe14d400685a1007a1cf438089a30e66252434c82ab00a500a6070802900c1010600680b3008e1714020802e808f021c00ac00d0b8a00bc00a80491165005617d8b7f0a0622cc006804f16fe1714017853505022fe4059875d16c2011c00a8b650126231449e8ad916aa2822049c5a10b8a115401e87330e7e1ce439e86dd0db61c0460083b513462b2404982ab12921a642d080bb00a7269c165823b08fa014a049c02f15b22d5c504406b820a025c07182150149013e5bf800d0b8a00bc28180b31166010608c891a807f09f41ce401f91ce03f413e8127062e01fc0198041012602540278521007d00362b780b5003e02cc006806b1165011e2778b7e801b09f40068235026e00cc0238314801b0c4c18b800d0065023601a80a8802300d4008406380c6023404e40b589fe2dfa059c0190ff1004601b8010815f0a6c02c8088814301fc14f40978a3e147408240898056176a043c8a30a92239202ac08501da043c04680630156025c02a80a0806702240438032815300dc03940a7825e1d9202bc0570b1900360aa800c814b17842b040a18bea088a04fc5f9044502762fb82228137056c1114091829a088a046c0dd044502261738222810f0b94111408181be088a03fc2dd044501f62f8822280ef17ac111406d8c06088a035c607044501962de822280c716ec111405197f2014202fc91b017d013e473804e80bb02141b34041808204a2005c2850015016e0b8822280b305841114057815e0a8202ac16f0445014e02e808d0529013e07e80d6809b02140e5404982be066a023c14f0019011605284d080871184006403f822203f44fa80d68047008c43640398fc600043f7402b82d60032010c81f000620aa00cc019050e002a00cc2fb0fde163c00c87e3000200ac3cb80390ff6008459287e8807300643f1858f0b8a2d6411140198072006401a8102803300e400c800680732d1c123870b006f02f4006403581660032005c58f04e60a0402a87e30016088a015c7f90b8a000411180650f2d00863fc85010fea0efc22a800700021e5c01b89670141007600287f08033008407a400d806a00ac3eb850d0f7200343e6802b0fae13fc28587d301d21f1a006c02b0fae014c006801d01ee1f0401f87bf00561f5c2c880470e42252448b8a9b0f7a01b400c8b96803b1f6c01c87c100021e5400e8283008a1ee200ec04700861efc092801c808700e43e080010f2a011c01587d70b221c8c490872d0d6a00343ec80350f861d4c2d382a9146a021c54e8101166a196c29587bd03661f4c04e8271048603643dc807d1782231c15d81b0807300ac3eb80390f7e012428687b904fa) (q (ReplayFast.packedGroup 4 0x24740048013000202e421080ab00ee01f400680c9015a0992000c2fb000e00245b88003005e0004005858f000a18740594009800624740428971006a0104004400b80062c94007801a800f000c2c7800700be02440af8012800f2fe400182fb000e00540178b710002187400c800b004e022a00ac00305f60214140808b006a009c0208080800f000c17d80070b1e021402e800f005e004c5b8802301860ab422a8539002a02cc04a802d13d20ad456c883f071e015a00ac003000e0ab429c84550ba21ce436d8085004e0112007c00300ba02145138035001301cc19280fe8007000c459400597f20022001cbf905f6000c004800f0a1a0012007ca75006a1434034400984861284026826f012604d2002c0390f2d000e4598005001e02bc002800f003e000c17d806a80070014007801f004a02140138097011e00a4024800300b200740048017013201745e1817500b6027c48280670029005e01283e100dd00261228c4f02ea0302001c005001e007c17d802116e2000c04285910e420024038883a8013009c05d82fb010a020c04280a9014a00ac0278017001201d200fc149004a0222007c82317f200cc00f800f00370044017400f80a20174007853903aa20fc00d8a72801f01ec01e8085017a011c007805d018a026403c806507c1) (ReplayFast.packedGroup 2 0x17f200440178001000a13f401f8003006a01a417d808a800b2b34001cbf9000e0a043ae80030002021c01d40038006001400c4007916613d4000400589f20002001c02700a6012c2c4804680030bec5fc812d000628a4001858f010a001c1398243126e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478461 : (runProg 6 (evenMask 217) (s2478461,get4 s2478461 0) p2478461).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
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
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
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
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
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
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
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
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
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
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h28 h44 h52 h56 h58 h59 h64 h74 h81 h90 h94 h122 h123
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u26 := (R u90 Z1288 90)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478461 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4001,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u7 Z1146 7),(R (R Z2195 u44 44) u59 59),Z3293⟩,⟨⟨(R u7 Z336 7),Z4089,(R u7 Z336 7),(R u7 Z336 7)⟩,(R u90 Z1433 90),Z2389,Z3522⟩,⟨Z641,Z1609,(R u56 (R u52 Z2659 52) 56),Z3762⟩,⟨(R u90 Z908 90),(R u101 Z1892 101),(R u121 Z2939 121),Z3926⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4036,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,Z1193,Z2259,Z3324⟩,⟨⟨(R u1 Z398 1),Z4107,(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1496 u94 94),Z2437,Z3602⟩,⟨(R u7 Z722 7),(R u37 (R u1 Z1678 1) 37),(R u101 Z2736 101),Z3858⟩,⟨Z973,(R u101 Z1934 101),(R u57 Z3106 57),Z3946⟩⟩,⟨⟨⟨Z159,Z4053,Z159,Z159⟩,(R u57 Z1254 57),(R u101 Z2311 101),Z3384⟩,⟨⟨(R u90 (R u74 Z486 74) 90),Z4130,(R u90 (R u74 Z486 74) 90),(R u90 (R u74 Z486 74) 90)⟩,Z1559,(R u121 Z2516 121),Z3647⟩,⟨Z768,Z1755,Z2788,Z3880⟩,⟨Z1038,Z2029,(R u121 Z3149 121),(R Z3965 u14 14)⟩⟩,⟨⟨⟨Z293,Z4070,Z293,Z293⟩,Z1375,Z2365,Z3439⟩,⟨⟨Z546,Z4151,Z546,Z546⟩,Z1585,Z2632,Z3719⟩,⟨Z810,(R u52 Z1834 52),(R Z2856 u120 120),Z3906⟩,⟨Z1106,(R u121 Z2109 121),Z3211,Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4006,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u71 Z1163 71),Z2205,Z3300⟩,⟨⟨(R u7 Z341 7),Z4093,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1437,Z2406,Z3530⟩,⟨(R u74 Z679 74),(R (R Z1629 u28 28) u64 64),(R u52 Z2663 52),Z3778⟩,⟨Z919,(R u101 Z1901 101),(R u121 Z2943 121),Z3933⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4040,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u56 Z1200 56),Z2266,Z3333⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z4112,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,Z1504,(R Z2459 u64 64),Z3613⟩,⟨(R u71 Z736 71),(R u101 (R u65 Z1704 65) 101),Z2748,Z3862⟩,⟨(R Z991 u28 28),(R u101 Z1941 101),(R u57 Z3116 57),Z3951⟩⟩,⟨⟨⟨Z183,Z4057,Z183,Z183⟩,(R u121 Z1274 121),Z2325,Z3390⟩,⟨⟨Z497,Z4137,Z497,Z497⟩,Z1565,(R u52 Z2557 52),Z3663⟩,⟨Z778,Z1765,Z2799,Z3884⟩,⟨Z1051,(R Z2060 u120 120),Z3178,(R Z3969 u14 14)⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4074,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z1392 u123 123),Z2374,Z3449⟩,⟨⟨(R (R (R Z570 u10 10) u28 28) u44 44),Z4157,(R (R (R Z570 u10 10) u28 28) u44 44),(R (R (R Z570 u10 10) u28 28) u44 44)⟩,Z1591,(R (R Z2644 u116 116) u123 123),Z3739⟩,⟨Z864,(R Z1865 u116 116),(R u56 Z2869 56),Z3912⟩,⟨(R Z1124 u94 94),(R (R (R Z2140 u10 10) u44 44) u58 58),(R (R Z3236 u59 59) u64 64),Z3987⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4010,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u71 Z1171 71),(R Z2221 u123 123),Z3309⟩,⟨⟨Z360,Z4099,Z360,Z360⟩,Z1447,Z2411,Z3575⟩,⟨(R Z702 u94 94),Z1651,(R u37 Z2703 37),Z3827⟩,⟨Z948,(R u37 Z1907 37),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z3937⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4044,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1219,Z2272,Z3351⟩,⟨⟨(R u90 (R u74 Z469 74) 90),Z4116,(R u90 (R u74 Z469 74) 90),(R u90 (R u74 Z469 74) 90)⟩,(R (R Z1525 u14 14) u26 26),Z2474,Z3617⟩,⟨(R u71 Z745 71),Z1727,Z2762,Z3868⟩,⟨(R Z1020 u116 116),(R u37 (R u7 Z1974 7) 37),(R u57 Z3124 57),Z3955⟩⟩,⟨⟨⟨Z189,Z4062,Z189,Z189⟩,(R u90 (R u74 Z1328 74) 90),Z2335,Z3425⟩,⟨⟨Z512,Z4141,Z512,Z512⟩,Z1571,(R (R Z2591 u116 116) u122 122),Z3689⟩,⟨Z788,Z1799,(R u56 Z2808 56),Z3896⟩,⟨Z1076,(R u57 Z2070 57),(R (R Z3184 u58 58) u64 64),(R Z3973 u14 14)⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4079,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u90 Z1423 90),Z2378,Z3475⟩,⟨⟨(R u74 Z583 74),Z4165,(R u74 Z583 74),(R u74 Z583 74)⟩,Z1597,(R u52 Z2649 52),Z3752⟩,⟨(R Z888 u26 26),(R Z1870 u116 116),(R (R u56 Z2883 56) u64 64),Z3916⟩,⟨Z1129,Z2145,Z3246,Z3991⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4015,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1182,Z2255,Z3318⟩,⟨⟨(R u71 Z367 71),Z4103,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1473,Z2430,Z3589⟩,⟨(R u7 Z713 7),Z1659,(R u37 Z2719 37),Z3835⟩,⟨(R Z964 u81 81),(R u37 Z1912 37),(R (R Z3101 u122 122) u123 123),Z3941⟩⟩,⟨⟨⟨Z141,Z4049,Z141,Z141⟩,(R Z1233 u120 120),(R u37 Z2291 37),Z3373⟩,⟨⟨(R u90 (R u74 Z480 74) 90),Z4120,(R u90 (R u74 Z480 74) 90),(R u90 (R u74 Z480 74) 90)⟩,Z1555,Z2487,Z3632⟩,⟨(R u71 Z751 71),Z1749,(R u56 Z2768 56),Z3876⟩,⟨Z1027,(R u101 (R u71 Z2000 71) 101),(R u121 Z3138 121),(R Z3960 u14 14)⟩⟩,⟨⟨⟨Z285,Z4066,Z285,Z285⟩,(R (R Z1363 u28 28) u59 59),Z2346,Z3433⟩,⟨⟨Z525,Z4146,Z525,Z525⟩,Z1581,(R u52 Z2600 52),Z3708⟩,⟨Z800,Z1819,Z2817,Z3900⟩,⟨Z1099,(R u121 Z2093 121),(R (R Z3206 u94 94) u122 122),(R Z3978 u14 14)⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4085,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1428,Z2382,Z3505⟩,⟨(R (R Z621 u5 5) u14 14),Z1604,(R u56 (R u52 Z2654 52) 56),Z3757⟩,⟨(R u90 Z904 90),(R u37 (R Z1888 u5 5) 37),(R u57 Z2926 57),Z3922⟩,⟨(R u7 Z1139 7),Z2185,(R Z3260 u123 123),Z3996⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4003,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u7 Z1148 7),Z2197,Z3294⟩,⟨⟨(R u7 Z338 7),Z4090,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u90 Z1434 90),Z2392,Z3524⟩,⟨Z644,Z1614,(R u56 (R u52 Z2660 52) 56),Z3763⟩,⟨(R u90 Z910 90),(R u101 Z1895 101),(R u121 Z2940 121),Z3927⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4037,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,Z1196,Z2261,Z3327⟩,⟨⟨(R Z410 u10 10),Z4108,(R Z410 u10 10),(R Z410 u10 10)⟩,(R Z1497 u94 94),Z2439,Z3604⟩,⟨(R u7 Z723 7),(R u101 (R u65 Z1692 65) 101),(R u101 Z2738 101),Z3859⟩,⟨(R u52 Z977 52),(R u101 Z1935 101),(R u57 Z3110 57),Z3947⟩⟩,⟨⟨⟨Z161,Z4054,Z161,Z161⟩,(R u121 (R u90 Z1265 90) 121),(R u101 Z2313 101),Z3385⟩,⟨⟨(R u74 Z488 74),Z4131,(R u74 Z488 74),(R u74 Z488 74)⟩,Z1560,(R u121 Z2519 121),Z3651⟩,⟨Z775,Z1758,Z2796,Z3881⟩,⟨Z1041,(R u56 Z2031 56),(R u121 Z3150 121),(R Z3966 u14 14)⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4071,(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z1389 u123 123),Z2369,Z3443⟩,⟨⟨Z551,Z4152,Z551,Z551⟩,Z1586,Z2633,Z3722⟩,⟨(R u1 Z814 1),(R Z1840 u44 44),(R u56 (R u52 Z2860 52) 56),Z3908⟩,⟨Z1112,Z2112,(R (R Z3232 u59 59) u64 64),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4007,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u71 Z1165 71),(R Z2217 u123 123),Z3302⟩,⟨⟨(R u7 Z342 7),Z4094,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1438,Z2407,Z3534⟩,⟨(R u74 Z683 74),(R (R Z1631 u28 28) u64 64),(R u56 (R u52 Z2664 52) 56),Z3801⟩,⟨Z922,(R u101 (R Z1904 u69 69) 101),(R u121 Z2944 121),Z3934⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4041,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u56 Z1202 56),Z2268,Z3335⟩,⟨⟨(R u65 Z424 65),Z4113,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1509,(R (R Z2460 u44 44) u64 64),Z3614⟩,⟨(R u71 Z739 71),Z1712,Z2753,Z3863⟩,⟨Z1017,(R u37 (R u7 Z1962 7) 37),(R u57 Z3117 57),Z3952⟩⟩,⟨⟨⟨Z184,Z4058,Z184,Z184⟩,(R u121 Z1277 121),Z2329,Z3395⟩,⟨⟨Z499,Z4138,Z499,Z499⟩,Z1566,(R Z2566 u58 58),Z3665⟩,⟨(R Z779 u14 14),Z1787,(R Z2802 u120 120),Z3885⟩,⟨Z1058,(R Z2061 u120 120),(R (R Z3179 u58 58) u64 64),(R Z3970 u14 14)⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4076,(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z1393 u123 123),Z2375,Z3467⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4159,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,Z1592,(R (R Z2645 u116 116) u123 123),Z3742⟩,⟨Z865,Z1866,(R u56 (R u52 Z2872 52) 56),Z3913⟩,⟨(R Z1126 u94 94),(R (R (R Z2141 u10 10) u44 44) u58 58),Z3239,Z3988⟩⟩⟩,⟨⟨⟨⟨Z35,Z4011,Z35,Z35⟩,(R u71 Z1172 71),(R Z2222 u123 123),(R Z3314 u120 120)⟩,⟨⟨(R u71 Z362 71),Z4100,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1469,Z2414,Z3577⟩,⟨Z705,(R Z1654 u94 94),(R u37 Z2710 37),Z3829⟩,⟨Z950,(R u37 Z1909 37),Z3097,Z3938⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4045,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1222,Z2275,Z3352⟩,⟨⟨(R u90 (R u74 Z472 74) 90),Z4117,(R u90 (R u74 Z472 74) 90),(R u90 (R u74 Z472 74) 90)⟩,(R (R Z1526 u14 14) u26 26),Z2483,Z3618⟩,⟨(R u71 Z746 71),Z1729,(R u56 Z2764 56),Z3873⟩,⟨(R Z1021 u116 116),(R u101 (R u71 Z1988 71) 101),(R u121 Z3132 121),Z3957⟩⟩,⟨⟨⟨Z191,Z4063,Z191,Z191⟩,(R (R (R u90 Z1336 90) u94 94) u122 122),Z2340,Z3427⟩,⟨⟨Z514,Z4142,Z514,Z514⟩,Z1572,(R Z2592 u122 122),Z3690⟩,⟨Z794,Z1813,(R u56 Z2810 56),(R Z3897 u14 14)⟩,⟨Z1080,(R u57 Z2074 57),Z3186,(R Z3974 u14 14)⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4080,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u90 Z1424 90),Z2379,Z3491⟩,⟨⟨Z597,Z4166,Z597,Z597⟩,Z1598,(R u52 Z2651 52),Z3753⟩,⟨(R u90 Z901 90),(R u37 Z1875 37),(R u57 Z2923 57),Z3919⟩,⟨(R u7 Z1132 7),(R u74 Z2156 74),Z3247,Z3992⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4016,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,Z1184,Z2256,Z3319⟩,⟨⟨(R u71 Z368 71),Z4104,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1487,Z2432,Z3591⟩,⟨(R u7 Z714 7),(R u37 (R u1 Z1666 1) 37),Z2722,Z3837⟩,⟨(R Z966 u81 81),(R u37 Z1913 37),(R (R (R Z3102 u116 116) u122 122) u123 123),Z3943⟩⟩,⟨⟨⟨Z155,Z4050,Z155,Z155⟩,(R u57 Z1248 57),Z2299,Z3375⟩,⟨⟨(R u90 (R u74 Z482 74) 90),Z4126,(R u90 (R u74 Z482 74) 90),(R u90 (R u74 Z482 74) 90)⟩,Z1556,Z2488,Z3635⟩,⟨Z758,Z1750,Z2773,Z3877⟩,⟨Z1028,Z2011,(R u121 Z3142 121),(R Z3961 u14 14)⟩⟩,⟨⟨⟨Z287,Z4067,Z287,Z287⟩,(R (R Z1364 u28 28) u59 59),(R Z2353 u14 14),Z3434⟩,⟨⟨Z535,Z4147,Z535,Z535⟩,Z1582,(R u52 Z2601 52),Z3710⟩,⟨Z803,(R u52 Z1821 52),Z2843,Z3901⟩,⟨Z1100,(R u121 Z2100 121),(R (R Z3207 u94 94) u122 122),(R Z3979 u14 14)⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4086,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1429,Z2383,Z3506⟩,⟨Z628,Z1605,(R u52 Z2655 52),Z3758⟩,⟨(R u90 Z905 90),(R u101 Z1889 101),(R u57 Z2927 57),Z3923⟩,⟨(R u7 Z1141 7),(R (R Z2191 u44 44) u59 59),(R Z3262 u123 123),Z3997⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4004,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u7 Z1149 7),Z2198,Z3296⟩,⟨⟨(R u7 Z339 7),Z4091,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u90 Z1435 90),Z2401,Z3527⟩,⟨(R Z647 u69 69),(R Z1627 u28 28),(R u52 Z2661 52),Z3764⟩,⟨(R Z913 u81 81),(R u101 Z1898 101),(R u121 Z2941 121),Z3928⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4038,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u56 Z1197 56),Z2263,Z3328⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z4109,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,(R Z1498 u94 94),(R (R Z2456 u44 44) u64 64),Z3610⟩,⟨(R u7 Z725 7),(R u101 (R u65 Z1698 65) 101),(R u101 Z2740 101),Z3860⟩,⟨(R u52 Z980 52),(R u101 Z1937 101),(R u57 Z3111 57),Z3948⟩⟩,⟨⟨⟨Z164,Z4055,Z164,Z164⟩,(R u121 (R u90 Z1268 90) 121),(R u101 Z2317 101),Z3386⟩,⟨⟨Z493,Z4132,Z493,Z493⟩,Z1562,(R u121 Z2525 121),Z3658⟩,⟨Z776,Z1760,Z2797,Z3882⟩,⟨(R Z1044 u5 5),Z2033,Z3155,(R Z3967 u14 14)⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4072,(R u7 Z304 7),(R u7 Z304 7)⟩,(R Z1390 u123 123),Z2370,Z3445⟩,⟨⟨(R (R Z567 u10 10) u28 28),Z4155,(R (R Z567 u10 10) u28 28),(R (R Z567 u10 10) u28 28)⟩,Z1588,(R (R Z2641 u116 116) u123 123),Z3724⟩,⟨(R u1 Z817 1),Z1845,(R u56 (R u52 Z2865 52) 56),Z3909⟩,⟨Z1115,Z2117,(R (R Z3233 u59 59) u64 64),Z3985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4008,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u71 Z1167 71),(R Z2219 u123 123),Z3303⟩,⟨⟨(R u7 Z343 7),Z4097,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1440,Z2408,Z3572⟩,⟨(R u74 Z685 74),(R (R Z1632 u28 28) u64 64),(R u56 (R u52 Z2665 52) 56),Z3803⟩,⟨Z926,Z1905,(R (R (R u121 Z2945 121) u122 122) u123 123),Z3935⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4042,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1210,Z2269,Z3339⟩,⟨⟨(R u65 Z428 65),Z4114,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1515,(R (R Z2461 u44 44) u64 64),Z3615⟩,⟨(R u71 Z740 71),Z1723,(R u56 Z2755 56),Z3864⟩,⟨(R Z1018 u116 116),(R u37 (R u7 Z1971 7) 37),(R u57 Z3118 57),Z3953⟩⟩,⟨⟨⟨Z186,Z4059,Z186,Z186⟩,(R u121 Z1280 121),Z2330,Z3401⟩,⟨⟨Z500,Z4139,Z500,Z500⟩,Z1568,(R (R Z2588 u116 116) u122 122),Z3666⟩,⟨(R Z782 u14 14),Z1788,(R Z2803 u120 120),Z3886⟩,⟨(R (R Z1072 u69 69) u81 81),Z2064,(R (R Z3180 u58 58) u64 64),(R Z3971 u14 14)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4077,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u90 Z1421 90),Z2376,Z3469⟩,⟨⟨(R (R (R Z572 u10 10) u28 28) u44 44),Z4160,(R (R (R Z572 u10 10) u28 28) u44 44),(R (R (R Z572 u10 10) u28 28) u44 44)⟩,Z1594,(R Z2646 u123 123),Z3746⟩,⟨Z876,(R Z1868 u116 116),(R u56 Z2875 56),Z3914⟩,⟨(R Z1127 u94 94),(R (R Z2142 u10 10) u58 58),Z3241,Z3989⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4012,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u71 Z1174 71),Z2252,(R Z3315 u120 120)⟩,⟨⟨(R u71 Z365 71),Z4101,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1470,Z2418,Z3578⟩,⟨(R u7 Z707 7),(R Z1655 u94 94),(R u37 Z2712 37),Z3830⟩,⟨Z952,(R u37 Z1910 37),(R (R (R Z3099 u116 116) u122 122) u123 123),(R Z3939 u14 14)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4047,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1225,(R u37 Z2278 37),Z3353⟩,⟨⟨(R u90 (R u74 Z476 74) 90),Z4118,(R u90 (R u74 Z476 74) 90),(R u90 (R u74 Z476 74) 90)⟩,Z1553,Z2484,Z3619⟩,⟨(R u71 Z748 71),Z1732,(R u56 Z2766 56),Z3874⟩,⟨(R Z1022 u116 116),(R u101 (R u71 Z1997 71) 101),(R u121 Z3136 121),Z3958⟩⟩,⟨⟨⟨Z247,Z4064,Z247,Z247⟩,Z1341,Z2341,Z3430⟩,⟨⟨Z515,Z4144,Z515,Z515⟩,Z1579,(R (R Z2593 u116 116) u122 122),Z3696⟩,⟨Z798,Z1817,(R u56 Z2811 56),(R Z3898 u14 14)⟩,⟨Z1087,(R u57 Z2076 57),Z3192,(R Z3975 u14 14)⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4083,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1425,Z2380,Z3501⟩,⟨⟨Z599,Z4167,Z599,Z599⟩,Z1600,(R u56 (R u52 Z2652 52) 56),Z3754⟩,⟨Z902,(R u37 Z1880 37),(R u57 Z2924 57),Z3920⟩,⟨(R u7 Z1135 7),(R Z2164 u122 122),(R Z3258 u123 123),Z3993⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4034,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1187,Z2257,Z3321⟩,⟨⟨Z386,Z4105,Z386,Z386⟩,(R Z1494 u94 94),Z2434,Z3596⟩,⟨(R u7 Z716 7),(R u37 (R u1 Z1672 1) 37),(R u101 Z2729 101),Z3841⟩,⟨(R Z969 u81 81),(R u101 Z1932 101),(R (R Z3104 u116 116) u122 122),Z3944⟩⟩,⟨⟨⟨Z156,Z4051,Z156,Z156⟩,(R u57 Z1250 57),(R u101 Z2304 101),Z3380⟩,⟨⟨(R u90 (R u74 Z483 74) 90),Z4127,(R u90 (R u74 Z483 74) 90),(R u90 (R u74 Z483 74) 90)⟩,Z1557,(R u57 Z2490 57),Z3644⟩,⟨Z764,Z1752,Z2784,Z3878⟩,⟨Z1030,(R u56 Z2025 56),(R u121 Z3143 121),(R Z3963 u14 14)⟩⟩,⟨⟨⟨Z290,Z4068,Z290,Z290⟩,(R (R Z1365 u28 28) u59 59),Z2358,Z3436⟩,⟨⟨Z540,Z4148,Z540,Z540⟩,Z1583,Z2606,Z3716⟩,⟨Z804,(R u52 Z1824 52),Z2850,Z3902⟩,⟨Z1101,(R u121 Z2102 121),(R (R Z3209 u94 94) u122 122),Z3980⟩⟩,⟨⟨⟨Z334,Z4087,Z334,Z334⟩,(R u90 Z1431 90),Z2385,Z3510⟩,⟨Z631,Z1606,(R u52 Z2657 52),Z3759⟩,⟨Z906,(R u101 Z1890 101),(R u57 Z2928 57),Z3924⟩,⟨(R u7 Z1143 7),(R (R Z2193 u44 44) u59 59),(R Z3263 u123 123),Z3998⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4005,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u71 Z1161 71),Z2203,Z3297⟩,⟨⟨(R u7 Z340 7),Z4092,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u90 Z1436 90),Z2404,Z3528⟩,⟨(R Z651 u69 69),(R (R Z1628 u28 28) u64 64),(R u52 Z2662 52),Z3776⟩,⟨Z917,(R u101 Z1899 101),(R u121 Z2942 121),Z3930⟩⟩,⟨⟨⟨Z88,Z4039,Z88,Z88⟩,Z1199,Z2265,Z3331⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z4111,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,Z1502,(R (R Z2458 u44 44) u64 64),Z3612⟩,⟨Z728,(R u101 (R u65 Z1703 65) 101),(R u101 Z2742 101),Z3861⟩,⟨Z982,(R u101 Z1939 101),(R u57 Z3112 57),Z3950⟩⟩,⟨⟨⟨Z179,Z4056,Z179,Z179⟩,(R u121 (R u90 Z1271 90) 121),(R u101 Z2320 101),Z3388⟩,⟨⟨Z496,Z4133,Z496,Z496⟩,Z1563,(R u52 Z2553 52),Z3661⟩,⟨Z777,Z1763,Z2798,Z3883⟩,⟨(R Z1046 u5 5),(R Z2058 u120 120),Z3158,(R Z3968 u14 14)⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4073,(R u7 Z305 7),(R u7 Z305 7)⟩,(R Z1391 u123 123),Z2371,Z3446⟩,⟨⟨(R (R (R Z569 u10 10) u28 28) u44 44),Z4156,(R (R (R Z569 u10 10) u28 28) u44 44),(R (R (R Z569 u10 10) u28 28) u44 44)⟩,Z1589,(R (R Z2642 u116 116) u123 123),Z3733⟩,⟨(R u1 Z823 1),Z1846,(R u56 (R u52 Z2866 52) 56),Z3910⟩,⟨(R Z1123 u94 94),(R (R Z2138 u44 44) u58 58),(R (R Z3234 u59 59) u64 64),Z3986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4009,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u71 Z1169 71),(R Z2220 u123 123),Z3306⟩,⟨⟨(R u7 Z344 7),Z4098,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1445,Z2409,Z3574⟩,⟨(R u74 Z691 74),Z1642,(R u56 (R u52 Z2666 52) 56),Z3823⟩,⟨Z940,(R u37 Z1906 37),Z3052,Z3936⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4043,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1213,Z2271,Z3341⟩,⟨⟨(R u65 Z431 65),Z4115,(R u65 Z431 65),(R u65 Z431 65)⟩,(R (R Z1521 u14 14) u26 26),Z2469,Z3616⟩,⟨(R u71 Z742 71),Z1726,Z2758,Z3866⟩,⟨(R Z1019 u116 116),(R u37 (R u7 Z1973 7) 37),(R u57 Z3123 57),Z3954⟩⟩,⟨⟨⟨Z188,Z4060,Z188,Z188⟩,(R u90 (R u74 Z1322 74) 90),Z2332,Z3424⟩,⟨⟨Z503,Z4140,Z503,Z503⟩,Z1569,(R (R Z2589 u116 116) u122 122),Z3670⟩,⟨Z787,Z1791,Z2806,Z3895⟩,⟨(R (R Z1075 u69 69) u81 81),(R u57 Z2067 57),(R (R Z3181 u58 58) u64 64),(R Z3972 u14 14)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4078,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u90 Z1422 90),Z2377,Z3471⟩,⟨⟨Z581,Z4161,Z581,Z581⟩,Z1595,(R u56 (R u52 Z2648 52) 56),Z3750⟩,⟨Z877,(R Z1869 u116 116),(R u56 (R u52 Z2878 52) 56),Z3915⟩,⟨(R Z1128 u94 94),(R (R (R Z2143 u10 10) u44 44) u58 58),Z3245,Z3990⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4014,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u71 Z1175 71),Z2254,(R Z3316 u120 120)⟩,⟨⟨(R u71 Z366 71),Z4102,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1471,Z2420,Z3579⟩,⟨(R u7 Z710 7),(R Z1658 u94 94),(R u37 Z2716 37),Z3833⟩,⟨Z961,(R u37 Z1911 37),(R (R (R Z3100 u116 116) u122 122) u123 123),Z3940⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4048,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1231 u120 120),(R u37 Z2285 37),Z3372⟩,⟨⟨(R u90 (R u74 Z478 74) 90),Z4119,(R u90 (R u74 Z478 74) 90),(R u90 (R u74 Z478 74) 90)⟩,Z1554,Z2485,Z3620⟩,⟨(R u71 Z749 71),Z1735,(R u56 Z2767 56),Z3875⟩,⟨Z1023,(R u101 (R u71 Z1999 71) 101),(R u121 Z3137 121),Z3959⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u14 14),Z4065,(R (R Z269 u5 5) u14 14),(R (R Z269 u5 5) u14 14)⟩,Z1353,Z2343,Z3432⟩,⟨⟨Z519,Z4145,Z519,Z519⟩,Z1580,Z2594,Z3707⟩,⟨Z799,Z1818,(R u56 Z2815 56),Z3899⟩,⟨Z1098,(R u57 Z2080 57),(R Z3205 u122 122),(R Z3977 u14 14)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4084,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1426,Z2381,Z3503⟩,⟨(R (R Z620 u5 5) u14 14),Z1603,(R u56 (R u52 Z2653 52) 56),Z3756⟩,⟨Z903,(R u37 Z1885 37),(R u57 Z2925 57),Z3921⟩,⟨(R u7 Z1137 7),Z2170,(R Z3259 u123 123),Z3994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4035,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u56 Z1191 56),Z2258,Z3322⟩,⟨⟨Z387,Z4106,Z387,Z387⟩,(R Z1495 u94 94),Z2435,Z3599⟩,⟨(R u7 Z720 7),(R u37 (R u1 Z1677 1) 37),(R u101 Z2732 101),Z3854⟩,⟨Z970,(R u101 Z1933 101),Z3105,Z3945⟩⟩,⟨⟨⟨Z158,Z4052,Z158,Z158⟩,(R u57 Z1251 57),(R u101 Z2310 101),Z3382⟩,⟨⟨(R u90 (R u74 Z485 74) 90),Z4128,(R u90 (R u74 Z485 74) 90),(R u90 (R u74 Z485 74) 90)⟩,Z1558,(R u57 Z2506 57),Z3645⟩,⟨Z765,Z1754,Z2786,Z3879⟩,⟨Z1032,(R u56 Z2028 56),(R u121 Z3144 121),(R Z3964 u14 14)⟩⟩,⟨⟨⟨Z292,Z4069,Z292,Z292⟩,(R (R Z1366 u28 28) u59 59),Z2359,Z3437⟩,⟨⟨Z541,Z4150,Z541,Z541⟩,Z1584,Z2613,Z3718⟩,⟨Z807,(R u52 Z1830 52),(R Z2855 u120 120),Z3905⟩,⟨Z1102,(R u121 Z2106 121),(R (R Z3210 u94 94) u122 122),Z3982⟩⟩,⟨⟨⟨(R u7 Z335 7),Z4088,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u90 Z1432 90),Z2388,Z3512⟩,⟨Z635,Z1608,(R u56 (R u52 Z2658 52) 56),Z3760⟩,⟨(R u90 Z907 90),(R u101 Z1891 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3925⟩,⟨(R u7 Z1145 7),(R (R Z2194 u44 44) u59 59),Z3291,Z4000⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478461 ok2478461)
