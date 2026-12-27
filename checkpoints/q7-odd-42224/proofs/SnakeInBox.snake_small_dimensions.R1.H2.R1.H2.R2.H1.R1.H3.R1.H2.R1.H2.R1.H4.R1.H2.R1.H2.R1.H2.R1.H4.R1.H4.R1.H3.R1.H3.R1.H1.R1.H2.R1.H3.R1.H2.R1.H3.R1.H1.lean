import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1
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
private def s2479316 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 141304224555201) (lf 155653) (lf 155653)) (node (lf 10847144907794660253730) (lf 126458870415456) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 1646665) (lf 130307497681093)) (node (node (lf 647199) (lf 3178833) (lf 647199) (lf 647199)) (lf 7449468971) (lf 1712335) (lf 7449960547)) (node (node (lf 10256632915856673923090) (lf 11274936360) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 294932) (lf 1777753) (lf 62129722499121)) (node (node (lf 14966579355) (lf 126456722931776) (lf 14966579355) (lf 14966579355)) (lf 106115691372719) (lf 69825498701915) (lf 16577781975))) (node (node (node (lf 2483134469) (lf 3178761) (lf 2483134469) (lf 2483134469)) (lf 22542605918217) (lf 128107668906121) (lf 4353927054535982596134)) (node (node (lf 5435957257) (lf 3342703) (lf 5435957257) (lf 5435957257)) (lf 62125695688745) (lf 114912724066449) (lf 13429734148749317144652)) (node (node (lf 48930482233365) (lf 1409103) (lf 48930482233365) (lf 48930482233365)) (lf 7010591510958326464662) (lf 6510288921) (lf 9445818464107210014928)) (node (node (lf 35736342700049) (lf 15302418532) (lf 35736342700049) (lf 35736342700049)) (lf 4362584112) (lf 140202699612375) (lf 17114816747))) (node (node (node (lf 1368199) (lf 3195163) (lf 1368199) (lf 1368199)) (lf 128104447385737) (lf 1679555) (lf 57731273498697)) (node (node (lf 5570207763) (lf 14362402902) (lf 5570207763) (lf 5570207763)) (lf 97318390276241) (lf 6107619411) (lf 139104127590573)) (node (node (lf 7969822190145161560200) (lf 13893025846) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 549471593488007194) (lf 4501428942933745877018) (lf 549504032302579762)) (node (node (lf 6644080675) (lf 138551887888456) (lf 6644080675) (lf 6644080675)) (lf 811075) (lf 141302345490649) (lf 2089087))) (node (node (node (lf 110512261111941) (lf 3350935) (lf 110512261111941) (lf 110512261111941)) (lf 1053937981860438178) (lf 7315496973) (lf 132506789404901)) (node (node (lf 1677893637) (lf 13892780056) (lf 1677893637) (lf 1677893637)) (lf 417827) (lf 47834326425623) (lf 140203907735787)) (node (node (lf 1302559) (lf 117660227125306) (lf 1302559) (lf 1302559)) (lf 35738356211759) (lf 8389369947) (lf 9224480056518695862450)) (node (node (lf 125905424130211) (lf 17046683727) (lf 125905424130211) (lf 125905424130211)) (lf 125907840344261) (lf 6778806307) (lf 140204310388927)))) (node (node (node (node (lf 1204357) (lf 1157564758318907584) (lf 1204357) (lf 1204357)) (node (lf 100617059377319) (lf 126459138850916) (lf 100617059377319) (lf 100617059377319)) (lf 44535120437257) (lf 130307497435301)) (node (node (lf 1302673) (lf 3162463) (lf 1302673) (lf 1302673)) (lf 11879702699) (lf 1712209) (lf 16040943843)) (node (node (lf 118207768879251) (lf 123156577386536) (lf 118207768879251) (lf 118207768879251)) (lf 34638307581975) (lf 53332287348809) (lf 508967238280806448)) (node (node (lf 1318945) (lf 13422362691) (lf 1318945) (lf 1318945)) (lf 140200686117023) (lf 69825498701855) (lf 8523849851))) (node (node (node (lf 10000343173) (lf 3178765) (lf 10000343173) (lf 10000343173)) (lf 468396903785332744) (lf 8560262138234951729288) (lf 131407277777063)) (node (node (lf 10805715085) (lf 10201653272) (lf 10805715085) (lf 10805715085)) (lf 62125695639569) (lf 132506252353737) (lf 139104396091627)) (node (node (lf 396334361072533512) (lf 15033794656) (lf 396334361072533512) (lf 396334361072533512)) (lf 9076653869361651826838) (lf 119311441666201) (lf 9445818464106941382832)) (node (node (lf 106113677910169) (lf 16912449603) (lf 106113677910169) (lf 106113677910169)) (lf 12953575601) (lf 9371950412022486253726) (lf 2072701))) (node (node (node (lf 40133852209157) (lf 3195173) (lf 40133852209157) (lf 40133852209157)) (lf 8560081976655523119240) (lf 1925327) (lf 7047274569)) (node (node (lf 12013707411) (lf 16107233392) (lf 12013707411) (lf 12013707411)) (lf 132503030833297) (lf 14698569875) (lf 1957999)) (node (node (lf 10404369013426501148690) (lf 125356540198966) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 12953542829) (lf 14832853147) (lf 2007251)) (node (node (lf 11476983971) (lf 14362001487) (lf 11476983971) (lf 11476983971)) (lf 1859779) (lf 123709890961569) (lf 69826438225983))) (node (node (node (lf 110512261243017) (lf 3342661) (lf 110512261243017) (lf 110512261243017)) (lf 130304007577771) (lf 14832738501) (lf 132506789404841)) (node (node (lf 5704425477) (lf 125354526933016) (lf 5704425477) (lf 5704425477)) (lf 3691405331) (lf 4353827965996922093590) (lf 140203907735727)) (node (node (lf 6375612447) (lf 131953878499386) (lf 6375612447) (lf 6375612447)) (lf 69823350956063) (lf 68725987057741) (lf 974951)) (node (node (lf 125905424130181) (lf 15301640276) (lf 125905424130181) (lf 125905424130181)) (lf 1026932878649893058) (lf 15772459235) (lf 9445881521099733975230)))) (node (node (node (node (lf 1335431) (lf 3195139) (lf 1335431) (lf 1335431)) (node (lf 127005338427555) (lf 131956831289446) (lf 127005338427555) (lf 127005338427555)) (lf 3837319124235667931144) (lf 8707908163813707907236)) (node (node (lf 1433759) (lf 3318163) (lf 1433759) (lf 1433759)) (lf 12819226795) (lf 53331750395921) (lf 1941613)) (node (node (lf 100615985488019) (lf 138549740404776) (lf 100615985488019) (lf 100615985488019)) (lf 531454995955236886) (lf 5973401625) (lf 132507192107217)) (node (node (lf 35736342749209) (lf 1597519) (lf 35736342749209) (lf 35736342749209)) (lf 140200551866543) (lf 105785658228184424664121374) (lf 8523833451))) (node (node (node (lf 11074117765) (lf 3244303) (lf 11074117765) (lf 11074117765)) (lf 92919941079177) (lf 630851) (lf 9076870068535266394278)) (node (node (lf 14026940553) (lf 12483354682) (lf 14026940553) (lf 14026940553)) (lf 11216124835161333678096) (lf 8855446076609906966728) (lf 139104127639725)) (node (node (lf 119307817394327) (lf 16912842876) (lf 119307817394327) (lf 119307817394327)) (lf 101717107875993) (lf 123159866572952) (lf 974931)) (node (node (lf 123705863905425) (lf 13422420040) (lf 123705863905425) (lf 123705863905425)) (lf 12953526433) (lf 436900847076180000) (lf 8389607516))) (node (node (node (lf 40134926082057) (lf 3309863) (lf 40134926082057) (lf 40134926082057)) (lf 1400875) (lf 1053962173398220994) (lf 62129454227529)) (node (node (lf 7748434236364146507923) (lf 11543969816) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 132504104607889) (lf 51132995510293) (lf 62129856897071)) (node (node (lf 119859250946194) (lf 139650191573046) (lf 119859250946194) (lf 119859250946194)) (lf 12886425772) (lf 14698569883) (lf 2023635)) (node (node (lf 55528088969251) (lf 15301640271) (lf 55528088969251) (lf 55528088969251)) (lf 55531042054213) (lf 8302034753247350751392) (lf 572024230268092478))) (node (node (node (lf 1207006482650996740) (lf 3293511) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 15906218149) (lf 14832738445) (lf 128108474212521)) (node (node (lf 1237015) (lf 139648178307096) (lf 1237015) (lf 1237015)) (lf 12550824099) (lf 135804653068487) (lf 9372026984762366017742)) (node (node (lf 6375596055) (lf 13087801408) (lf 6375596055) (lf 6375596055)) (lf 69823216705567) (lf 6241820749) (lf 8523800663)) (node (node (lf 1026915284316102788) (lf 17046683732) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 56630687899719) (lf 1876069) (lf 141304359002353)))) (node (node (node (node (lf 1089541) (lf 3285391) (lf 1089541) (lf 1089541)) (node (lf 8486285992611741450374) (lf 139654083887216) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 110514274869385) (lf 1892455)) (node (node (lf 1187857) (lf 3211631) (lf 1187857) (lf 1187857)) (lf 16040583343) (lf 101553310987325458780586000) (lf 68727060930661)) (node (node (lf 7895918115861830975622) (lf 12886310976) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 100617327796375) (lf 5973385289) (lf 141303419347177)) (node (node (lf 6509830169) (lf 14362894422) (lf 6509830169) (lf 6509830169)) (lf 7084410014100092207262) (lf 123710025195679) (lf 17114833147))) (node (node (node (lf 13221798021) (lf 3211543) (lf 13221798021) (lf 13221798021)) (lf 128104447402121) (lf 876611) (lf 9076870067985174806694)) (node (node (lf 7674638256168252833928) (lf 13422878792) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 106114751783081) (lf 1728595) (lf 139104396091597)) (node (node (lf 7969714099905612644488) (lf 12214362166) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1531963) (lf 8255152219) (lf 1007667)) (node (node (lf 1008911880453079184) (lf 123158724870216) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 1597507) (lf 123710025212121) (lf 16980599021))) (node (node (node (lf 92918464454789) (lf 3244337) (lf 92918464454789) (lf 92918464454789)) (lf 102815948431523) (lf 7315529805) (lf 7584161865)) (node (node (lf 172051) (lf 10201096216) (lf 172051) (lf 172051)) (lf 8855301943827497287824) (lf 414377900465750036) (lf 69826438291503)) (node (node (lf 17593931038732) (lf 109963645616186) (lf 17593931038732) (lf 17593931038732)) (lf 35738356244535) (lf 68725987057755) (lf 2056371)) (node (node (lf 55528088969221) (lf 16107044943) (lf 55528088969221) (lf 55528088969221)) (lf 55531042021381) (lf 9445746396616225063072) (lf 141304358887615))) (node (node (node (lf 112161729912964) (lf 3244363) (lf 112161729912964) (lf 112161729912964)) (lf 3288719399) (lf 663631) (lf 1080992019110232232)) (node (node (lf 47832447000599) (lf 105564391079976) (lf 47832447000599) (lf 47832447000599)) (lf 409636) (lf 9076798002144061571222) (lf 9372022478413690945710)) (node (node (lf 12819112095) (lf 12885590080) (lf 12819112095) (lf 12819112095)) (lf 96114251527134608856825886) (lf 139103322218701) (lf 7986667575)) (node (node (lf 56628540153895) (lf 131955757547606) (lf 56628540153895) (lf 56628540153895)) (lf 127008023060679) (lf 486445941139456068) (lf 141304358904001))))) (node (node (node (node (node (lf 286725) (lf 141303419248833) (lf 286725) (lf 286725)) (node (lf 96218610196643) (lf 131956428636256) (lf 96218610196643) (lf 96218610196643)) (lf 44535120453701) (lf 125909316706469)) (node (node (lf 647215) (lf 3211601) (lf 647215) (lf 647215)) (lf 4228243495) (lf 1695943) (lf 8255299691)) (node (node (lf 10256777031044749778962) (lf 13892911144) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 1499191) (lf 48934106603593) (lf 508967238281003088)) (node (node (lf 12819095703) (lf 131954281152576) (lf 12819095703) (lf 12819095703)) (lf 106115691372703) (lf 53332690034719) (lf 16577781943))) (node (node (node (lf 2483200005) (lf 3211529) (lf 2483200005) (lf 2483200005)) (lf 26940786647049) (lf 8560262142083443769540) (lf 4353900032388126785574)) (node (node (lf 3288604689) (lf 3252619) (lf 3288604689) (lf 3288604689)) (lf 62126769446959) (lf 132506252353741) (lf 13429788193594314408012)) (node (node (lf 396334361072549908) (lf 1695916) (lf 396334361072549908) (lf 396334361072549908)) (lf 9076653869361651925158) (lf 5973286937) (lf 9445818464107210014896)) (node (node (lf 53328528744465) (lf 15435874371) (lf 53328528744465) (lf 53328528744465)) (lf 4362584096) (lf 140202699579551) (lf 17114816731))) (node (node (node (lf 1630343) (lf 3244315) (lf 1630343) (lf 1630343)) (lf 128104984289417) (lf 1794253) (lf 57731273498665)) (node (node (lf 1812127763) (lf 15033491552) (lf 1812127763) (lf 1812127763)) (lf 132503030833321) (lf 5839151123) (lf 130307497500845)) (node (node (lf 1269787) (lf 12214501430) (lf 1269787) (lf 1269787)) (lf 12819325099) (lf 14967087323) (lf 2023669)) (node (node (lf 11208532131) (lf 139651399532616) (lf 11208532131) (lf 11208532131)) (lf 1614019) (lf 123710025179297) (lf 69827243663455))) (node (node (node (lf 92919001391241) (lf 3178821) (lf 92919001391241) (lf 92919001391241)) (lf 1053944579064430763) (lf 14027432133) (lf 128108608659657)) (node (node (lf 46730922074117) (lf 10201235480) (lf 46730922074117) (lf 46730922074117)) (lf 417811) (lf 52232641372183) (lf 132507192090799)) (node (node (lf 2214846491) (lf 123157785346106) (lf 2214846491) (lf 2214846491)) (lf 35738356211743) (lf 53332555767885) (lf 16980549861)) (node (node (lf 125905692565667) (lf 17047347326) (lf 125905692565667) (lf 125905692565667)) (lf 112713432342661) (lf 7181492323) (lf 140203773386943)))) (node (node (node (node (lf 1335429) (lf 1157563658807279808) (lf 1335429) (lf 1335429)) (node (lf 127005338443943) (lf 131956697071716) (lf 127005338443943) (lf 127005338443943)) (lf 48933703852041) (lf 134705543946405)) (node (node (lf 1433745) (lf 3211615) (lf 1433745) (lf 1433745)) (lf 12819243183) (lf 53331750395977) (lf 16846282987)) (node (node (lf 100615985504407) (lf 125355600674856) (lf 100615985504407) (lf 100615985504407)) (lf 279253416822489110) (lf 6510288983) (lf 508967238012370992)) (node (node (lf 2214846489) (lf 13423370312) (lf 2214846489) (lf 2214846489)) (lf 105015911309487) (lf 69825364451415) (lf 8389615723))) (node (node (node (lf 11074084997) (lf 3195149) (lf 11074084997) (lf 11074084997)) (lf 468400752277372936) (lf 8560262142083443769480) (lf 128108608413863)) (node (node (lf 11879456909) (lf 11275395112) (lf 11879456909) (lf 11879456909)) (lf 62126769446929) (lf 123709085524113) (lf 132507057873069)) (node (node (lf 84122774184073) (lf 15302230116) (lf 84122774184073) (lf 84122774184073)) (lf 9076653868811560468630) (lf 123709622395033) (lf 9445818463007429755056)) (node (node (lf 123705863954585) (lf 16913031292) (lf 123705863954585) (lf 123705863954585)) (lf 12953575585) (lf 1843297) (lf 68727732019293))) (node (node (node (lf 40134925950981) (lf 3227941) (lf 40134925950981) (lf 40134925950981)) (lf 8560118005452542083208) (lf 1794243) (lf 7047274537)) (node (node (lf 14161191059) (lf 16912539772) (lf 14161191059) (lf 14161191059)) (lf 106114751733905) (lf 981902380672499858) (lf 62129856929895)) (node (node (lf 102815008776339) (lf 126456051843126) (lf 102815008776339) (lf 102815008776339)) (lf 16980123835) (lf 14967070931) (lf 2007219)) (node (node (lf 8338730055520019054755) (lf 14362992726) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1613893) (lf 141302345441489) (lf 572024230805094494))) (node (node (node (lf 6198790635083801870468) (lf 3211591) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 11611234469) (lf 15906480325) (lf 128108608430249)) (node (node (lf 696341) (lf 126454038577176) (lf 696341) (lf 696341)) (lf 12550856883) (lf 4353854988144777674774) (lf 140203773485287)) (node (node (lf 4228112411) (lf 138550948364346) (lf 4228112411) (lf 4228112411)) (lf 34638576148527) (lf 6510321741) (lf 974935)) (node (node (lf 125905692565637) (lf 15435874388) (lf 125905692565637) (lf 125905692565637)) (lf 918844288368394372) (lf 15369789603) (lf 9445881521099197104318)))) (node (node (node (node (lf 1597587) (lf 3227907) (lf 1597587) (lf 1597587)) (node (lf 127005875298467) (lf 138553901154406) (lf 127005875298467) (lf 127005875298467)) (lf 3837319128084159971336) (lf 9003056068993060733092)) (node (node (lf 1695903) (lf 3342687) (lf 1695903) (lf 1695903)) (lf 16040452267) (lf 62128917192777) (lf 62129722712165)) (node (node (lf 118209782145171) (lf 139649252048936) (lf 118209782145171) (lf 118209782145171)) (lf 531458844581478422) (lf 53332287332425) (lf 132507192107185)) (node (node (lf 53328528793625) (lf 688195) (lf 53328528793625) (lf 53328528793625)) (lf 140200551866527) (lf 105785658223678075989245982) (lf 8523833435))) (node (node (node (lf 13221601413) (lf 3260687) (lf 13221601413) (lf 13221601413)) (lf 128104447402149) (lf 876621) (lf 8781695141208057757862)) (node (node (lf 11879587985) (lf 12886007872) (lf 11879587985) (lf 11879587985)) (lf 97318524526761) (lf 8265082710607389065360) (lf 139104396091621)) (node (node (lf 119307280507017) (lf 17047060606) (lf 119307280507017) (lf 119307280507017)) (lf 106115288604825) (lf 1794139) (lf 974899)) (node (node (lf 123708011454617) (lf 13893173320) (lf 123708011454617) (lf 123708011454617)) (lf 12953460897) (lf 436900847076114464) (lf 68727664902236))) (node (node (node (lf 9740061028098951421956) (lf 3195179) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 1342130966160039970) (lf 1679437) (lf 7047258185)) (node (node (lf 1220629) (lf 100065759117336) (lf 1220629) (lf 1220629)) (lf 7084346957107568115856) (lf 414379549934633028) (lf 69826572574767)) (node (node (lf 2214813717) (lf 105565599039546) (lf 2214813717) (lf 2214813717)) (lf 16913006778) (lf 9224371956933029675162) (lf 2023603)) (node (node (lf 6778298403) (lf 15302516836) (lf 6778298403) (lf 6778298403)) (lf 46734143692805) (lf 9445746397716005191840) (lf 572022031244836926))) (node (node (node (lf 95117487743109) (lf 3342663) (lf 95117487743109) (lf 95117487743109)) (lf 15906218125) (lf 15906480269) (lf 132506789159081)) (node (node (lf 30238247673875) (lf 11544100904) (lf 30238247673875) (lf 30238247673875)) (lf 12550824083) (lf 122609976533143) (lf 8855513644349823500462)) (node (node (lf 6375858207) (lf 109964048269376) (lf 6375858207) (lf 6375858207)) (lf 69823216672815) (lf 8389369941) (lf 8523800631)) (node (node (lf 1368103) (lf 123159664394326) (lf 1368103) (lf 1368103)) (lf 12027664488512367419458) (lf 59930162520101) (lf 141304359002337)))) (node (node (node (node (lf 1409359877) (lf 3293443) (lf 1409359877) (lf 1409359877)) (node (lf 8486322024707295297670) (lf 139654889193596) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 119311039013061) (lf 61029808365639)) (node (node (lf 3288473613) (lf 3244399) (lf 3288473613) (lf 3288473613)) (lf 8781505959783715651750) (lf 101553901283135817486237712) (lf 62129722662989)) (node (node (lf 7896026205551422750854) (lf 1409091) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 105015642742935) (lf 48933972287513) (lf 132507057660081)) (node (node (lf 4362346513) (lf 15033172035) (lf 4362346513) (lf 4362346513)) (lf 9371810785588751483038) (lf 140202833862871) (lf 16980599019))) (node (node (node (lf 7231862348606289805445) (lf 3227927) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 101716705222821) (lf 876635) (lf 1908841)) (node (node (lf 1204243) (lf 1105999) (lf 1204243) (lf 1204243)) (lf 132503030849705) (lf 5839167571) (lf 139104396091565)) (node (node (lf 7969822190145161576596) (lf 13087719478) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 279255615845777434) (lf 6241869851) (lf 811091)) (node (node (lf 1335331) (lf 125357748158536) (lf 1335331) (lf 1335331)) (lf 565315) (lf 123710025212113) (lf 17249050869))) (node (node (node (lf 110510650499205) (lf 3309873) (lf 110510650499205) (lf 110510650499205)) (lf 129205167038635) (lf 6241755205) (lf 7584161833)) (node (node (lf 5704425491) (lf 13087473688) (lf 5704425491) (lf 5704425491)) (lf 1466419) (lf 414379549934518292) (lf 110620845065368920025317422)) (node (node (lf 50579682574356) (lf 12482895930) (lf 50579682574356) (lf 50579682574356)) (lf 35738356244527) (lf 6510321755) (lf 1859795)) (node (node (lf 6778298373) (lf 16107823216) (lf 6778298373) (lf 6778298373)) (lf 97926090784102505085681668) (lf 1859683) (lf 141304358756543))) (node (node (node (lf 253969) (lf 3260747) (lf 253969) (lf 253969)) (lf 4228259887) (lf 647239) (lf 1925227)) (node (node (lf 30238650327059) (lf 11274838056) (lf 30238650327059) (lf 30238650327059)) (lf 409620) (lf 9076770979996205891734) (lf 1974385)) (node (node (lf 14966595743) (lf 117660629778496) (lf 14966595743) (lf 14966595743)) (lf 96114251522628260181950494) (lf 138553297944780) (lf 17114783975)) (node (node (lf 56628540137507) (lf 138552827412566) (lf 56628540137507) (lf 56628540137507)) (lf 7896134315035445444742) (lf 486445941139456036) (lf 141304358772929))))) (node (node (node (node (node (lf 1161964990027153412) (lf 1157564759124345056) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 100616656707747) (lf 138553498501216) (lf 100616656707747) (lf 100616656707747)) (lf 44535120453641) (lf 130307766132933)) (node (node (lf 1216014783430770704) (lf 3244369) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 7449468967) (lf 1827023) (lf 7449960491)) (node (node (lf 10256777044239291965458) (lf 11274977320) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 34638307680279) (lf 5973401685) (lf 508967238281003056)) (node (node (lf 14966841503) (lf 138551351017536) (lf 14966841503) (lf 14966841503)) (lf 140200686117047) (lf 69825498701911) (lf 16577650871))) (node (node (node (lf 4630683653) (lf 3227913) (lf 4630683653) (lf 4630683653)) (lf 216195324652584968) (lf 7969930299079227113608) (lf 4353927054535982366758)) (node (node (lf 5436088337) (lf 3187075) (lf 5436088337) (lf 5436088337)) (lf 35737416572945) (lf 123709085556881) (lf 13429788191944845590604)) (node (node (lf 396330512580509704) (lf 1409108) (lf 396330512580509704) (lf 396330512580509704)) (lf 9076653869361651925142) (lf 123709622509769) (lf 8892402629997261095088)) (node (node (lf 53330676293657) (lf 16107044931) (lf 53330676293657) (lf 53330676293657)) (lf 35738289045536) (lf 8265145767599913156766) (lf 17114816699))) (node (node (node (lf 1122313) (lf 3277083) (lf 1122313) (lf 1122313)) (lf 6789194545579406164104) (lf 1925325) (lf 7584161895)) (node (node (lf 3422740499) (lf 15301927012) (lf 3422740499) (lf 3422740499)) (lf 106114751766673) (lf 14698602707) (lf 139104127393965)) (node (node (lf 3959676955) (lf 117659958689846) (lf 3959676955) (lf 3959676955)) (lf 16845889723) (lf 14832853203) (lf 2056437)) (node (node (lf 11476967587) (lf 688207) (lf 11476967587) (lf 11476967587)) (lf 1630403) (lf 141302345490641) (lf 69827243663423))) (node (node (node (lf 110511187435657) (lf 3195205) (lf 110511187435657) (lf 110511187435657)) (lf 1053944579064422562) (lf 14832771277) (lf 128108608659625)) (node (node (lf 5704458261) (lf 117657945423896) (lf 5704458261) (lf 5704458261)) (lf 3959873587) (lf 4353854988144777773126) (lf 140203907735783)) (node (node (lf 2214846487) (lf 125356808634426) (lf 2214846487) (lf 2214846487)) (lf 69823350956087) (lf 68725987057749) (lf 2023543)) (node (node (lf 95119098552453) (lf 14362001492) (lf 95119098552453) (lf 95119098552453)) (lf 125907571875973) (lf 6913024035) (lf 9445881521099734106334)))) (node (node (node (node (lf 1597573) (lf 3162371) (lf 1597573) (lf 1597573)) (node (lf 127005875314855) (lf 138553766936676) (lf 127005875314855) (lf 127005875314855)) (lf 3837319128084159971396) (lf 9003074085041039229124)) (node (node (lf 1302663) (lf 3244383) (lf 1302663) (lf 1302663)) (lf 16040468655) (lf 62127843418185) (lf 16040943787)) (node (node (lf 118208171548823) (lf 126455112319016) (lf 118208171548823) (lf 118208171548823)) (lf 531458844581576742) (lf 53332287348761) (lf 508966138500743216)) (node (node (lf 4362346527) (lf 647235) (lf 4362346527) (lf 4362346527)) (lf 105015911309471) (lf 69825364418591) (lf 8389615707))) (node (node (node (lf 13221568645) (lf 3162383) (lf 13221568645) (lf 13221568645)) (lf 468400752277356552) (lf 8560262142083443753096) (lf 131407143297191)) (node (node (lf 10805715081) (lf 1409159) (lf 10805715081) (lf 10805715081)) (lf 11215908654132681310224) (lf 132505178546321) (lf 139104127639781)) (node (node (lf 119307280507029) (lf 15436447846) (lf 119307280507029) (lf 119307280507029)) (lf 106115288719529) (lf 123159866687688) (lf 1007735)) (node (node (lf 123708011454623) (lf 17046683715) (lf 123708011454623) (lf 123708011454623)) (lf 17248559295) (lf 436900847076180048) (lf 68727664902236))) (node (node (node (lf 22541666230281) (lf 3211559) (lf 22541666230281) (lf 22541666230281)) (lf 8560118009301034123400) (lf 1925315) (lf 57731273269289)) (node (node (lf 10403111059) (lf 17046757502) (lf 10403111059) (lf 10403111059)) (lf 132504104607913) (lf 46734814781461) (lf 69826572574827)) (node (node (lf 119857371898002) (lf 131953610063926) (lf 119857371898002) (lf 119857371898002)) (lf 16980074669) (lf 16846151899) (lf 2056439)) (node (node (lf 1351717) (lf 15033172047) (lf 1351717) (lf 1351717)) (lf 46734412161093) (lf 123709622460577) (lf 572024230805094462))) (node (node (node (lf 7379382255801213173892) (lf 3227975) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 11879686309) (lf 13758931085) (lf 132506789388489)) (node (node (lf 5704425477) (lf 131951596797976) (lf 5704425477) (lf 5704425477)) (lf 12282388643) (lf 122610110881991) (lf 131407411994799)) (node (node (lf 6375596059) (lf 139650460008506) (lf 6375596059) (lf 6375596059)) (lf 69823216705591) (lf 8389402717) (lf 974903)) (node (node (lf 1026915284316102818) (lf 16107044948) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 1026932878448541828) (lf 15772475619) (lf 9445881518900173848766)))) (node (node (node (node (lf 1597603) (lf 3252619) (lf 1597603) (lf 1597603)) (node (lf 127005875364007) (lf 139653412798566) (lf 127005875364007) (lf 127005875364007)) (lf 3837319128084159954952) (lf 9003074083391570215076)) (node (node (lf 1695919) (lf 3195245) (lf 1695919) (lf 1695919)) (lf 12819226791) (lf 53331750363153) (lf 68727060930667)) (node (node (lf 118209782210711) (lf 12215222326) (lf 118209782210711) (lf 118209782210711)) (lf 105015642841255) (lf 6510288981) (lf 132507192074449)) (node (node (lf 53330676293663) (lf 1597524) (lf 53330676293663) (lf 53330676293663)) (lf 140200551833775) (lf 123710025195735) (lf 8523833403))) (node (node (node (lf 11074183301) (lf 3293455) (lf 11074183301) (lf 11074183301)) (lf 97318121824393) (lf 745551) (lf 9076843046387410583718)) (node (node (lf 14027071633) (lf 1105987) (lf 14027071633) (lf 14027071633)) (lf 106114751783085) (lf 8855378520966094717072) (lf 132507057823949)) (node (node (lf 119307817394325) (lf 102266795671606) (lf 119307817394325) (lf 119307817394325)) (lf 105565532897448) (lf 6376104027) (lf 1007715)) (node (node (lf 123708011454609) (lf 13422461000) (lf 123708011454609) (lf 123708011454609)) (lf 17248559281) (lf 436900846807679008) (lf 8389492828))) (node (node (node (lf 9740205143287027277828) (lf 3309867) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 96218878664867) (lf 5436448837) (lf 7047258153)) (node (node (lf 1677893651) (lf 102264782405656) (lf 1677893651) (lf 1677893651)) (lf 8855234388183685070992) (lf 414379549934632980) (lf 69826438324327)) (node (node (lf 6241394715) (lf 12482797626) (lf 6241394715) (lf 6241394715)) (lf 16912957612) (lf 1810525) (lf 2056419)) (node (node (lf 2751766533) (lf 15435874383) (lf 2751766533) (lf 2751766533)) (lf 55530236715013) (lf 9445746397716005126304) (lf 141304358985967))) (node (node (node (lf 112711552868493) (lf 3162443) (lf 112711552868493) (lf 112711552868493)) (lf 8707655931444491223180) (lf 8707854109071898083468) (lf 1080992019110461640)) (node (node (lf 30238650343447) (lf 100066832859176) (lf 30238650343447) (lf 30238650343447)) (lf 837769598262853778) (lf 9076798002144061571270) (lf 9372026984762365821102)) (node (node (lf 10805829787) (lf 12885549120) (lf 10805829787) (lf 10805829787)) (lf 69823216672799) (lf 8389369933) (lf 7986798679)) (node (node (lf 30239321546787) (lf 125358687682646) (lf 30239321546787) (lf 30239321546787)) (lf 12027736546106405347394) (lf 59930430971941) (lf 141304359002305)))) (node (node (node (node (lf 2483101701) (lf 3326211) (lf 2483101701) (lf 2483101701)) (lf 1384489) (lf 128107668906181) (lf 61029808136231)) (node (node (lf 2214731785) (lf 3285391) (lf 2214731785) (lf 2214731785)) (lf 1450033) (lf 101553901350691461298487312) (lf 68727060930637)) (node (node (lf 1253401) (lf 1597612) (lf 1253401) (lf 1253401)) (lf 135802505322663) (lf 5973385241) (lf 141303419314385)) (node (node (lf 6509830161) (lf 15033983072) (lf 6509830161) (lf 6509830161)) (lf 1581121) (lf 123710025162911) (lf 16980599003))) (node (node (node (lf 1122439) (lf 3277079) (lf 1122439) (lf 1122439)) (lf 97318121808009) (lf 12175328519692063703106) (lf 62129454243941)) (node (node (lf 1543675923) (lf 1695879) (lf 1543675923) (lf 1543675923)) (lf 132504104607919) (lf 6107603027) (lf 132507057627309)) (node (node (lf 7969822186296669536392) (lf 109963377180726) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 549473243359494186) (lf 8255168603) (lf 811059)) (node (node (lf 2617548835) (lf 126457259802696) (lf 2617548835) (lf 2617548835)) (lf 581699) (lf 123710025212065) (lf 17249050861))) (node (node (node (lf 92919001325701) (lf 3277119) (lf 92919001325701) (lf 92919001325701)) (lf 102816082649251) (lf 7315497029) (lf 62129453998121)) (node (node (lf 204821) (lf 109961363914776) (lf 204821) (lf 204821)) (lf 450611) (lf 1761367) (lf 110621361578709332567638062)) (node (node (lf 50579682574348) (lf 13893058618) (lf 50579682574348) (lf 50579682574348)) (lf 35738356244511) (lf 68725718605909) (lf 1859763)) (node (node (lf 10773348921001831055364) (lf 16912449615) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 97926681079912863791333380) (lf 6913040483) (lf 140204578693311))) (node (node (node (lf 385041) (lf 3293515) (lf 385041) (lf 385041)) (lf 7449485359) (lf 778319) (lf 7449976939)) (node (node (lf 47832446984211) (lf 13087604776) (lf 47832446984211) (lf 47832446984211)) (lf 3355738132) (lf 9076798002144061472918) (lf 62129856946257)) (node (node (lf 10671579287) (lf 123158187999296) (lf 10671579287) (lf 10671579287)) (lf 106115691405495) (lf 1826911) (lf 17114783959)) (node (node (lf 56628540203047) (lf 139652339056726) (lf 56628540203047) (lf 56628540203047)) (lf 8486430125394151096454) (lf 468429893160960036) (lf 141304224686305))))) (node (node (node (node (node (lf 1106053) (lf 1157564759124345024) (lf 1106053) (lf 1106053)) (node (lf 127004935774371) (lf 139653010145376) (lf 127004935774371) (lf 127004935774371)) (lf 57729796874309) (lf 130307766132901)) (node (node (lf 1187975) (lf 3342673) (lf 1187975) (lf 1187975)) (lf 7449600047) (lf 1958095) (lf 16040960235)) (node (node (lf 100615582834835) (lf 117659019165736) (lf 100615582834835) (lf 100615582834835)) (lf 30239992635415) (lf 48934106603545) (lf 4169459615997977296944)) (node (node (lf 8191210140627843104918) (lf 139650862661696) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 140200686117039) (lf 53332690001951) (lf 2056315))) (node (node (node (lf 4630814725) (lf 3326217) (lf 4630814725) (lf 4630814725)) (lf 468400752277372964) (lf 8560226109437932765320) (lf 4353927053985891008550)) (node (node (lf 5436219409) (lf 3219847) (lf 5436219409) (lf 5436219409)) (lf 62126769446953) (lf 132505178579089) (lf 132507057873125)) (node (node (lf 396334361072549896) (lf 14362706006) (lf 396334361072549896) (lf 396334361072549896)) (lf 9076626847213796245654) (lf 123709622509721) (lf 9445818464107209818288)) (node (node (lf 53330676293649) (lf 16107724912) (lf 53330676293649) (lf 53330676293649)) (lf 4362469408) (lf 9371954918371161129118) (lf 16846250171))) (node (node (node (lf 22541666164741) (lf 3178789) (lf 22541666164741) (lf 22541666164741)) (lf 8560118009301034123428) (lf 1794255) (lf 62129454243913)) (node (node (lf 10134659219) (lf 15436144742) (lf 10134659219) (lf 10134659219)) (lf 132504104607917) (lf 14430134419) (lf 8855504637150434525356)) (node (node (lf 6107389979) (lf 123157516910646) (lf 6107389979) (lf 6107389979)) (lf 9224227823600260169882) (lf 16846135515) (lf 2007267)) (node (node (lf 12013838499) (lf 1695828) (lf 12013838499) (lf 12013838499)) (lf 1728707) (lf 123709890961617) (lf 69827243532351))) (node (node (node (lf 110512261177481) (lf 3227973) (lf 110512261177481) (lf 110512261177481)) (lf 11879686315) (lf 15906513101) (lf 132506789404873)) (node (node (lf 172037) (lf 123155503644696) (lf 172037) (lf 172037)) (lf 3691405347) (lf 4353854988144777773078) (lf 132507192058031)) (node (node (lf 4228128799) (lf 126456320278586) (lf 4228128799) (lf 4228128799)) (lf 69823350956079) (lf 6510321749) (lf 1040503)) (node (node (lf 125905692598437) (lf 15033172052) (lf 125905692598437) (lf 125905692598437)) (lf 125907840311429) (lf 15504023779) (lf 9445881521099734106302)))) (node (node (node (node (lf 1204359) (lf 3187075) (lf 1204359) (lf 1204359)) (node (lf 100617059360931) (lf 139653278580836) (lf 100617059360931) (lf 100617059360931)) (lf 3837283095438648967176) (lf 9003074085041039229092)) (node (node (lf 1433735) (lf 3277151) (lf 1433735) (lf 1433735)) (lf 11745452199) (lf 62128917192781) (lf 9224444023324234498218)) (node (node (lf 118209782161559) (lf 131952670539816) (lf 118209782161559) (lf 118209782161559)) (lf 531458844581576726) (lf 5973401673) (lf 132507192107241)) (node (node (lf 6509830175) (lf 1695811) (lf 6509830175) (lf 6509830175)) (lf 140200551866551) (lf 105784551419033653416149022) (lf 8389615675))) (node (node (node (lf 10000375941) (lf 3211535) (lf 10000375941) (lf 10000375941)) (lf 97318121824421) (lf 647245) (lf 9076870068535266394310)) (node (node (lf 11879456905) (lf 12214919222) (lf 11879456905) (lf 11879456905)) (lf 11216124826914795094032) (lf 132506252353681) (lf 130307900350637)) (node (node (lf 88520954929289) (lf 16107536496) (lf 88520954929289) (lf 88520954929289)) (lf 106115288719513) (lf 119311374549144) (lf 974947)) (node (node (lf 106113677861009) (lf 17047249022) (lf 106113677861009) (lf 106113677861009)) (lf 141300197744817) (lf 3579091739248066953248) (lf 8389607532))) (node (node (node (lf 40134926016521) (lf 3227943) (lf 40134926016521) (lf 40134926016521)) (lf 8560118009301034107016) (lf 1925339) (lf 7584161893)) (node (node (lf 14161240211) (lf 92369177608216) (lf 14161240211) (lf 14161240211)) (lf 132503030800529) (lf 51133264076821) (lf 69826572574823)) (node (node (lf 119859250970779) (lf 138550679928886) (lf 119859250970779) (lf 119859250970779)) (lf 16980123821) (lf 14967070875) (lf 2023651)) (node (node (lf 2751766563) (lf 15034081376) (lf 2751766563) (lf 2751766563)) (lf 55530505183301) (lf 9445746397716005191888) (lf 572024230804963390))) (node (node (node (lf 7379454313395251101828) (lf 3260743) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 11611185293) (lf 15906611405) (lf 132506789388457)) (node (node (lf 10000416900) (lf 138548666662936) (lf 10000416900) (lf 10000416900)) (lf 12282388627) (lf 122609976631495) (lf 140203773452463)) (node (node (lf 4228112407) (lf 12885450816) (lf 4228112407) (lf 4228112407)) (lf 69823216705583) (lf 68725718556749) (lf 8523800679)) (node (node (lf 1026915284114751620) (lf 16912449620) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 1630279) (lf 15504007331) (lf 9408965512754617893054)))) (node (node (node (node (lf 873787397950718084) (lf 3260675) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 6715398561535624495238) (lf 138554572243056) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 114912455614661) (lf 9003074085041038983332)) (node (node (lf 927837191354318982) (lf 3309933) (lf 927837191354318982) (lf 927837191354318982)) (lf 16040452263) (lf 62128917192721) (lf 68726792478821)) (node (node (lf 6715326495144419672198) (lf 12483657786) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 105015642841239) (lf 53332287332377) (lf 132507192074417)) (node (node (lf 4362346521) (lf 14362001475) (lf 4362346521) (lf 4362346521)) (lf 140200551833759) (lf 140202833862875) (lf 8255135803))) (node (node (node (lf 13221666949) (lf 3326223) (lf 13221666949) (lf 13221666949)) (lf 128104984289447) (lf 876623) (lf 9076870068535266164902)) (node (node (lf 14027202705) (lf 1597575) (lf 14027202705) (lf 14027202705)) (lf 132503030849709) (lf 8855446076609906966672) (lf 132507057823917)) (node (node (lf 6789122479188201341064) (lf 105565330604086) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 105565532782744) (lf 6241869907) (lf 1007699)) (node (node (lf 864779649745617040) (lf 117661166649416) (lf 864779649745617040) (lf 864779649745617040)) (lf 9445602264933327044768) (lf 436899747296051232) (lf 17249050875))) (node (node (node (lf 9740205152083120300036) (lf 3178801) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 129204361732267) (lf 6241787981) (lf 57731139051561)) (node (node (lf 46730922074131) (lf 105563317338136) (lf 46730922074131) (lf 46730922074131)) (lf 8855301943827497320592) (lf 396363501956268052) (lf 69826438324271)) (node (node (lf 6241394709) (lf 13087752250) (lf 6241394709) (lf 6241394709)) (lf 1564735) (lf 53332555817045) (lf 2056403)) (node (node (lf 6778331173) (lf 15436734566) (lf 6778331173) (lf 6778331173)) (lf 55531042086981) (lf 9445746397715736690848) (lf 141304358887647))) (node (node (node (lf 112159850864772) (lf 3195211) (lf 112159850864772) (lf 112159850864772)) (lf 3288719403) (lf 1695823) (lf 1049465172316979368)) (node (node (lf 47830836387863) (lf 102265856147496) (lf 47830836387863) (lf 47830836387863)) (lf 3422855189) (lf 8191327264458147414166) (lf 9372026984762097385646)) (node (node (lf 10805829783) (lf 13893107776) (lf 10805829783) (lf 10805829783)) (lf 96111964126363120197550110) (lf 139103322218715) (lf 7986798647)) (node (node (lf 30239724216359) (lf 126458199326806) (lf 30239724216359) (lf 30239724216359)) (lf 12027736550504854511682) (lf 59930162274341) (lf 141304358904033)))) (node (node (node (node (lf 4630585349) (lf 3350935) (lf 4630585349) (lf 4630585349)) (lf 26940786663461) (lf 128107668971721) (lf 4353927054535982596166)) (node (node (lf 3288473609) (lf 3309935) (lf 3288473609) (lf 3288473609)) (lf 35737416622121) (lf 132505178579145) (lf 68726792429645)) (node (node (lf 48930482233367) (lf 13423181896) (lf 48930482233367) (lf 48930482233367)) (lf 135801968320663) (lf 6510288969) (lf 141303419314353)) (node (node (lf 6510092321) (lf 15301640259) (lf 6510092321) (lf 6510092321)) (lf 35738356162593) (lf 140202833862815) (lf 16980598971))) (node (node (node (lf 1237127) (lf 3326231) (lf 1237127) (lf 1237127)) (lf 128104984289445) (lf 1695949) (lf 7047274597)) (node (node (lf 1812111379) (lf 1106004) (lf 1812111379) (lf 1812111379)) (lf 106114751766697) (lf 5704933395) (lf 139104127590605)) (node (node (lf 7969822190145161576584) (lf 12214460470) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 549473243359494170) (lf 6107586587) (lf 679987)) (node (node (lf 2885984291) (lf 131954818023496) (lf 2885984291) (lf 2885984291)) (lf 680003) (lf 123710025179345) (lf 9445872513900345131228))) (node (node (node (lf 110511187370117) (lf 3326271) (lf 110511187370117) (lf 110511187370117)) (lf 837765199746654370) (lf 7315628109) (lf 7047028777)) (node (node (lf 5704458261) (lf 10201194520) (lf 5704458261) (lf 5704458261)) (lf 483379) (lf 52232775721031) (lf 132507192090855)) (node (node (lf 50579682525196) (lf 12482936890) (lf 50579682525196) (lf 50579682525196)) (lf 69823350956091) (lf 6241869909) (lf 1728691)) (node (node (lf 95119098552483) (lf 16913129596) (lf 95119098552483) (lf 95119098552483)) (lf 97926681115943859833552900) (lf 7181475939) (lf 140204310388959))) (node (node (node (lf 647185) (lf 3342667) (lf 647185) (lf 647185)) (lf 4228243499) (lf 909391) (lf 7315742819)) (node (node (lf 47832447049751) (lf 109962437656616) (lf 47832447049751) (lf 47832447049751)) (lf 3355738132) (lf 9076798001593970114710) (lf 62129856946225)) (node (node (lf 12819095707) (lf 125357211287616) (lf 12819095707) (lf 12819095707)) (lf 140200686117051) (lf 53332690034775) (lf 17114783927)) (node (node (lf 10846928735012546469922) (lf 125359358771296) (lf 10846928735012546469922) (lf 10846928735012546469922)) (lf 8486466157489704943750) (lf 486445941139210276) (lf 141304224686273))))))
set_option maxRecDepth 524288 in
private def p2479316 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2fbe18d824c97db2c3417d4b338e861d1c5994beb898215fc2724be98f121f3a5f3c8a5101a0012433c8a310cd2f8e34c8be297cb01a41264825914620925f1c5650f692f863bd86e50c5d2f7e32383f108192f763a687430d721efa55ec32d15792f6e27d84fd098a169a5ecc35917af25b41a6893297ab03ac5d7cbaf05f52f4e3c78bd18ada1ec243fc87f08792f3e16e8ba0979b0b741884bcb892a104a55ac327064a0a5455a4bc98eb618e25e3c66f141d2f160728128978707341224bc18e9a0c8a5dfc4bb0a062ef61e884d6977701a42144bb98bc617945204bb78aca13525dac73709a903ce07a80f314992e061e88b8097671a4430a4bb185fa2ebe39f84d4975b03e43bc830e97570fc43114a35858a0ad404b42ad855a28d40424ba9833216da417c82f01092e9e2ee861e974b1e645b389f097470b7c5d0c0dd05f52e7e06982fa973b075c5254b9983f22e625cdc49b010a2204452882c97330b941ac876d06192e5e0f9830c972b08341914b93833e0e9a5c8c56709a92e3e25d84d4971b11b430a4b8b8cc2183a5c4c4930b6d2e1e089832690f321e421e4b85832e0e8a5c1c4bb09a52e062ee85f896ff043c27d4b7d81d6159c5bc4b7b8bfa1cec26b4b798a260f4426d4b77821e0c925bac35706452dce1e584da8a37146c028812896e31da450a4b6f8eaa1d14338860e96db043c198832496d719943074b6981ca135a5b3c7990f3e28ec4b64b65869e24ca5b1c0e505f904be097824496c319cc395487b840a0c8a40cc43d103221ea5afc1f30c450dae0fb836b0619099614781c904c92d7602885230249290e3b187550bd2290c3df4b5b87ca184a5acc0f102452d5e0f4824b0c1e184c235802d07d529ee0d58a7a96ab1974249841296a7043c1934b518bce1e041fc86630c6929963bb8a64969f199412341f181ca0c020f6c1ed001607c25a6c1af05960ccc1db437b810a0dec42ec833113a21725a5c6990f5d2d260f4824a968f05ec0598096968b043427c4b438dc22d063548720967f165459ec4c509e92cee0858096967306241d14b3786ca0e8259ac2bb012d2cce106863496631b941068630965f1d543f34ad78f322b5a15ec2d1057a025a596c4ad012d21d6059828d012d203e407887508792cae08783f909f52ca636785850fa12c9e2ee85fa964b229c4084b2387fe19ac1fd4b218f121eba340c67d0d0217e20c0c1810a9e169a58fc4bb09cd2c7620880a108192c6e072851b0fa70bec39f84d68fa31f4c39687d096331e5419e4b178e661ce43e74b1593da1ff44f34b138dd20aec3944b118ee60db41874b0f8daa1f2a586c7390f612c2e47c834b11ed2c2643b843c960f1dfc192439187220e4c04b4b0592fe1acc4c14b038fe62c062cd877d0fd12bfe16f82fe95fb16143e74afb871e0c9257cc20907160c8257bc4a90a56176257ac3870712025a579c24d0386093a578c37d06492bbe104809695db0b0c0f3824e95d707841254ae991f20d3c4794ae78bce1832572c6c10c1d2b8e34885550f7d2b8616186bb0e552b7e3bf839706492b7623584690f7d2b6e106824a95b31e643df4ad78dca1f9a55fc5010a5614a455f486f913a21ba56ac7a5068d2b4e1fc878109f52b4603b8274957f2afc4f34acf8f1e1ec2566c62d0fdd2b2e1018248959308141768326958f0e143bf87e6958b177431f85fc9587005c560c3c3078a10a255fcaa713e52af61048ab395660e0455dc75306512ae610282ed06412ade1458ab582f2025a559c38106412ac615c820904992abe15c8096955b093c12681c303dd2aae215842908c60fb2554c505154f12ec26b4aa58d6e0b1c551c4a910061caa550c77d09f12a7e1fc86349083229c4204a9d953a0afc1618982953b2464166892e9537079c33882489533159c28a84da90a7229c4294995932a005a54bc4a908552a5645f89c7012d255e4ab88b1002d2a4e47f89bb0cde26fa548c2cd0e512a3e0c0814c951b021421e882f114e21da545c567033e16c2544c5e70cca18c2543c17d019a045a542c197074d2a0e0fc8620950314444db4a7f8d221eba53ec5730f61055619f87b102aa0e8a53dc1b1012d29e632589bc8e270a7438b8713044e07343074a77859a06a41db4a75810a015c41688a5104129ce3bb86210e7a0c42538c6910aaa1ed241bc873103f021440f883694df15b42d84a6d8392086a535c2c3123d29a60d681b5012d299e28289b494cb07e41864a63839a0be2530c3cb09ad28b63bb8a2c94bf1adc3074a5d859e018c1264a5b83ae0be252cc2df05f5295e0d283a294ab256451dc2df1471205640a877f1475294e1ac8a51833e0e8a527c4c90ec1293600280851022229c4174815949a1fa2409c005102a204a526ca4d147724f416e8a3a949b0e3c4ac82df1475292e16f82f894930b7417d4a4785ba0bf2522c385071e0d42521c5770af21142520c005087a204c4518878947f12bc1678728947b1e3c3d74a3b936a28e607582fa946f02141578a35905a229442b4a338ada16b2518c669041a0932517c3d109a511362268016945b07e4310873d061928ae3bc80f90a1a13a2514c4e70e7e0c3a513c48f0ad616da512c55b0afe16c2510ca211447142c28f89b6944327cc28789b8943f279428589e6943b2874504864514152876327863f1421) (ReplayFast.packedGroup 6 0x1ed43d785610aea1e2c43c493b85ba0c3a319c6330e9e18da48ec013115923f6019807691932f9c409884710f21a7c0ee40179192005a46dc8c312752316465891c917f22a446d48b9915e23f2453c8b3114d22b645f8994914b230445248a3918a228a44ec8cd113922564558894912322b444848899172222245ec4831645114645e845090c322ec43043c580860f121dcc8b5077122de0208a6c87ff120c1ff43fb89060fea1fec48307f90fde23d83f687eb11ec1fa43f388f60fca1fbc3bd07ed0fd61de83f487e70ef41f94451916e114200ac01508a1003600684508027004c2284017934e005a49dc99d002d24764d5801691b7236c00b48fd9276005a453c971002d22964cc80169147268400b489d935e005a44ac8fd002d224648e80169113262c00b48619322005a225c44b002d0f161e2801687730ee400b43c7878e005a220c441002d0f0e1e1801687930f2400b481d90c2207242fc86110bd20fe430883e904f2184413443d912210f2042c89101090016448800490e322444384817913a205a427c8a3109d212e451884a9077228c41d486d914621b243ec8a716112046453881090cb229c44a4835914e2192415c8a7105520b6452882c90632294444443d90fa10f2042c835010920b64168084903720c404240059036001240bc8170009207640e800495df0cc45774b57801a2d5a621c803188521de23f887697730f045dc4ac18a0a2e3a555cac115552b7e1cb8ade978b14745e24a438792290a53bc33314ed2fce3398bf298131dec60446118cca18425a1c7f116852c9e31f8b2696470f145914af985d62be2588c2e516212bb63378aec95630cb45584aa58cda2a9236ec47f0db9126e23c849a87bb0eec1ee46db88fe1b6a2c9c47d0b25163e23e858e8b2311f42c843df87760f7a1edc3bb07b5126623c8498893b11e424e4bf9890e2fe262bc38f19a521d62438874968f12145a343eb87860faa037c03d00dd01ae01e806a80db00f403644b5890212d2259c481096512de24084b6896312042584119807e046208dc03f0235045e01f811694db0a3c536421980820862379c4870de5085e02082168437010410d4a1f98ae287a2d3c4850b4d132e1e384ca87d30f0c1f446f1890e1bc237ac4870de91bde24386f68b5312142d445a5890a16921ffc3c507fd0fee1e283fa8df3121c37c43fd878a0ff20c0c48503012a1e01f8a8699cf12ac04b4ce5870a1fe41db4ce38d9e33862ee862099bf1cb43d84cdd870a1fec1db4cdb8ff6166c2e94cd98ae6300266bc78107f218ba5ddc3f9177520ce4198084964b0014592883899ab15cc5ea4cd38efe1e943f7485d85c60b840ea881286ef21741bb4cd181f20c42667c74f0e861852408c8110009333602c824499971b3c3e64cc987821d02663c57d0fdd33161e8840c99870f442ff4ab781662ada660c5650f6117ae2f581ca997f15cc5d74cbd8eaa18c265dc73d0bf532e60898324996f039465ac57317d932ce0348972901b00140ee880d114a211a658c573159d2b36566832a989b15cc6264caf8bf61cf417e4cad94b2254a655c59b095214942e74ca985920adc04b4ca78afa1f3a43bc43d0db621dc4538898994b141463b4ca38a3a2eba650cacf122d327e282851d11c932763c2811506492b7e3bf859f15be1d643f44c9b81ca2eba64cc5470a861fa2640c51d1901325e01f8041119a1dfc195468b8d161fa410487590645325608380ee9927003c01f8007007a03bc09b4c919476254a647c0191025323608784f697f725745fd4c8b80d20502644c6e10fcd321e3c487ac990b233c0eb88e899070b7c61e4c8181ca2ec263fc6b70c2d31f60728a4898f70dfc3f54c798a32256263bc55517a931d62c6858b151931ce4b98c718a322f52266c4cd09a531be3f786c90e0531b628c8515137131ae35b81e70c2d31a661788d298cf30044f14c65821a167427b44fd890a12042eb44f789ee1d4427e4849914e2122631c78107f213f2630c37910bb21740424833913a20ca62fc4e30c452cbe3728b2f17c1317628a851d11cd316e0eb892a98b30b745324c578a2a14144f94c558ed61db44a24c5385ba0c32628c6bd0e4d313e2aa8c4d81d62fb21f6c3c307d9312e33386e50e5131264a28c4789761414622c0eb09a9310e2de81b514d22bd437487ea98830b7452d4c3f81ca2e3a61ec0e505f530ee0e68c3698730fe427a4c3785ba0be261ac4bb0a0a134a619c6990f6930c649b8c2f81d62922266c73b099a17f2616c10909f118460f385e70c2130ae2aa8c0095df0c94191810b15dd30a61048322984f00d40774c258a8a150c27a4c23841a2d444744b718ece2dc2610c46908ca108a60fc3830702025a60ec3cb0845306e24384851282240c4eb87eb06ae299260cc7570fc929e653c865f0c92243253cca7911fd305e455865f117130560758b8e955f0b2c557468b8efe1fac3f484870eb21a2c191820d0de5304e1ca8397012d304625585d6981f043c09f47ed80c602e23f5c7ed0e9a1faa606c7b10e6e134a30bc6170e8e1842605c4bb09d1302610586ef0c61301e336860c969301845a44c0588ca1caa601c73305f530063c487b097ff179c5f04bfd859a0eda5fdc8b1012d2fe62f385e90df12fde3b181e90c1d2fd612c81ca97e70b3c5f8c0670499)) (q (ReplayFast.packedGroup 6 0x187a32ec4930cba1c2a6fac7371bb533460fc8cd09bbb37743f24df38bce18d26f8c3631bdf06541d14ded86220c3440b816f107a040a6f5c74909e937a639884bb097e188c408886b07e511d624f84749bcb0a3c6f24de783b60bf2578c77315e137960e48260966b0b3c59a4af185ba0d94187482b85d62bc20afc15b02be05ac038882b105d378e254842c99cf174c2ec859f19cd378639c87cc96770cbc60f8323064a085459d4c5185da0bbc1e144a785ce0ba440842c98592129c6284ddf83f208aa6eec6c90c3d376e3b885850f9534763b884e51a3a1f2a1e6c51309b6349c1e68a8c9bb30a5c10b4dd78bf21cec2694dd58aba1ec26e9c113098e2b4a6e8c507171d3736172836d14c937263a4860c8f570d5c3f540479b9223544af851d008e373439b8dcf0f56037c26a4dcf8ae61ed26e6cdc912be29f40234dcb897e135a6e4cba31476238a6e3c16502e216c20b1c35d0746058c19f4dc584fa21da1b5c2e506d5370e39d86229b831b843d087e49b7f10344d84dbd90f217844094dbb853e0d9c1d04db987b207645bd4db78aca30026dac1cf102136ce1b687cc8d431a8421e88968daf1b5c3e64db1935a2a326d7c2a503420e9a6d6c29d0e0936ae29189b4960f0e145834da980a2104a6d3c56f0d3a1eb26d2c47908fa16b26d1c3bf0776134a6d0c47908fe1c0a6cfc5e70cc6183a6cec0d314c136664e8899f1519011e0238d9911ed366e1ab83a29b33241464188ce9b2f0d7c1d14d9585560e9a6c9c857056136460d0881a808f011c4778d8f93de320c4b54d8d845a06f41154d8b8332048a69acd291a6a1a6c43e40d78d361a4c2fb887f103a12fc06b84d69b13277c00a800d00262312023c047123b257c5d188e28f730d3c492451b938e2472023c04714762352023c0471906146c3aa87450f72147407282fb03e21cfc0e681d716d225941e586148a37146c4b48caf12ca075c0f84caf8ec61acc3df451b92ba147432d80e50a360bec0f889530e7e07340eb8d5116d2259448b896307961d8c6578a430c2934066c28d009a07340c6c3c6bb0d8a36026c2c6b30d7e36064ed8015001a004c00b4d019416274c35c8015001a34026afcd810d76357a6c1c76b163d360649786b3125535f60d283a69ae70a9c48c40479ae6011a6a2c37506e620ba023c0471a73146c4a94caf8d221b044b281d7195d146e1a78916809b05bc091404791aa14744ad89551afa03940268d8112d21ff44b181a50252146c0238d4506ce0da468d899505fa073c0eb8d389a8b04a4023804d074a0a7c11182fd132a2c5c6a2881a9b031474072804d12b625541538c3d03e20e846b3c2e105c607546b34d7f83ae0c026b3c8131a3501360268d669afb23544b687f30fe2258c6a889689ae7320c6b98d7b91ae35e61a788d09aef06742db448f8e1a123c24b882e9ae735cc1af8d7711da1ff452888e69aef35cc1af8d75854e0e826b9c8f10fea1fcc3f888d711ce35c64768d6f854e2e4a6b6c227003a08aa6b5c27d0f9935a666482e51271359e0d081289acb1fcc3f88a029ac711e423f870a9ac3115c22a84da9abf1b045054d5d808e04a26adc3c707921d826acc47908fa16d26abc9e10fea25d26aac4d508b6135a6a1c027102221322a0c2b1044d051e25e81470abe350c2a04d53877e0eec26b4d118f02198c6884d51834a353e15383a69a9b06441ae83a29a970a7c1ad83a09a9335244c387f1130535263fa87ff1431351e445858e9a8b06440b881229a8712f429a84d49a8316140824d3f897a155c2c085409a7b12ec25f8d3b964a041269cc82d105e218c40884bf09aa135c22d83dc82d3059c0b487ce9a4b11fc23e87ca99930efc6644d0b8f2a1624692448f8e1a1c142478d0a9a6f1e541b786d30f9934d669485ff07ae21f2697c9031a5d34ce36486309a631a6c43c4d2f801a005400988949a5b0d7c6894d2b8d9e1dbc3e54d298d26177c2fd4d27897a155c26a4d2586e21f3a603c3e1180d348e1f086630c190b66048808905b12476006891c9a430d7c5c24d1f81e20caa67ec97719f934761f786c90c5d346e1b38369103534662ee86430bf5345e34386f29173250400a800d002622e25c8c51701be2e4268ac79515f9344e3ca8cca9a230fe42f38b510c5e0a5c37a82170d0e070c3074d0f851a1bca686c3d10bf9342e366887c9a130fbc2064afd8ee22bf2665c76f1995341e40d886d07e934163bb81f90c8617743114cef801a33ba5e4cbc909fd340e491892f0d7233d60068cf49a03004c4514cff897e135267ec0150026003445347d789ee13ec3eb875b0c5d33ee2478a8c99f313dc27c8043098a131c00a83c699ef1a1442ac00510aa094a67ac013002a2242679c75b09e933c6348870c99df00540098956923b005448e4ced911e163a41bc47b106e0fda675c6130c1e11ac1f54ce98ee60c32669c77b0dd618ba591c90111f62932584c99b139a293256ac2a30d2a2a32449c78917d20e8c1d087b102d214d42c780a3103e224a540c6eb0bda1a3a536c3b910c229324d7c2eb04b2077c10281cb0e9e0c9c191810b0716025c03182c1048926ae4e7850b1395269e4d38a8111b9269e287852311c9268627b84f90f020ff24cec2eb071e2b524ccc2f305e2112a4cac2e105c6204a4c8c0590171262e2f0874092e3) (ReplayFast.packedGroup 6 0x2d2276cc75d0e9e08343358ed89be719946f94a618bb61cec530861281af074c06b4f0f8ebe0c6427f4f0d8eba3272036cab104120ae4036802b048d0fee02183fa80db022c0368ab0993b307c64e80969e173aec036824a9e130bac104838b06453c1e3af84f49e0b17bc10386309e07131c08984fe892b12540d385b69e0312542da4bab8c8217745d54eff9d6638f277ec3cf07aa290277dc32703060c8a77cc72b1d9a1ca277bc7a5071e1f9a77ac03f00820c9a066c0cd13393bce1238ebb05ad3bc6104839506453bbe3ba87350c453bb6123802b0499016616080591dd70794127487b85da21ea6e1cdc309d105f603083e5084d0336066817c9db33b64191824d00ce307a70dc20d0c620c8c19381831c353ba63b783670db21f32773c0611dcb07a41274ee38ace16c2770c78919953b7e440849a9dbb0bb417788a69db70fe42144ed9807a01041264ed7870e1ba43f34ed38d323b4a76ac5890f9d3b4e2ee863d0bf53b463b78ce282230bbc60f8111012d3b3e24384850fc93b3634386f8822304441924ecb80d2093a764c3bf07761362763c067049d3b160d3839f067a06fc13b8a4c82fb05f408c4ec38bda1b7c31c4ec185da084c1934029827600a409f462b8c560ff275fc02d07d937462b98dd09d7b0bb41e24ebb848e02bc1254eb981d603744714eb78f122f425c3c2ef170d3ad62f381e903c20f1431a46518ca21c2a55dca0f13862df44f8432195760c8231bc7810cd60fe431b4c19976e1cdc6604b8d89061214243877d183213fa239c47317190bd600a8013001a114417a8d5a9d671e2c34b87ae9d5b135c39d85f881af17dc06b84bd09ad156e2ad85810b613a5624985ac9b7b177c6de4e8f8d9e1882194c33305960ae460f809702160ca2715c56d01ba2fb264ac77b192922c64aa895b116225ac74281d303b638ac17d80d9102625c434f869710f238fe2b08e3e9c571ce458689951c553a1618082f901b2039c39c82e1161a204c715c7af0ac215d47154e838ab616042d64b3b8f062cea6bfcbe710c60f6a69cc6991641325637783870fcd22c64588d3896b303ac18048b192be2d644b38eb112c618fc0758e8308023a144aa895b06020bec0e681d703a6076c16d82dd05c6265447b8e95126a20441ab8823192a2f542aa857312d622c446a819702520e9c04f805691630d5c4ae88b112b601a429583311d5a346c4b6877f0fe62bbc04581b119cd3256282851d12c223543c28b6c96b3257c0758b591afe23da5acc95f01d6325446a81970a3a0bec16d82dd074624d41ab820d0f062d641954c0381d6300a64ace8300d219ac4af80eb1d62258c29582fb05b60b747478935066208343c183271c3e3252758c5151d5f159c5ea4adb86622b6a74ace9507413ab60cd83a7053a0aac127867312d13aae04f837a9d530cc4085813e9d4f0cc45184ea5828205dc09e4ea3866208341268141027a05dc59a4e8f92ba22c416e8e8f126a0cc4106824d156e0502750c27b0b6e16c4053817310353a7e1808e9d81d6257a74dc0d910253a660758e9787a214643e94e958ed20e8c0c6819b1d22206c4098e93932a39fa748c27d04f21882741ce8312b13a3e16d82dd126a3a36106878306620c8a741ce8312be03ac1e887d29d17146426b4e89864e1d7c550440f882a103c28783f695af1fc43bd8ad69d0f1cf452d4e8592be1cf451c4e838a32257a740c7fd15c139e60e981db132a39e273fc0d905f539f617c873d0bf939ee0e988129cf30bec73bc0d9102139d60eb82ae9ce719847374e7181d62efa737c5e71cdb1d8c3064e6b8dbe17b466b4e698462109a733c5e716a2376466b4b2d9896398c596470d813e02843864bff8cc22ffa71ace350f5d39962cd87f70fc9398e372877b0fca06143f34e6181fa0fc440981c10c45397e050809d0b6939766e184e49cb707e43124adf82162b7a72cc3f109c9395e06f8dd096370f4458d4e5585861c8a729c1bd05f12b561b08363105a215c56a85590ad2388c1574ad5905a215c3d887b50f1a2b541574e5185562b5634e8ad49c9f07dc0fa8a4c9c9b0b1c35b860d0c1e1cac0f5846307d5392e2cd84f509ee1d5c263811703061fa23ebc3f90fad392639f84e89c8f1a642fc4e4583f2390e1b2877318a539062ac8e3f8f1a1ec271ec7b10f5e117c2ac88789c770e841d38df106c2069c5464e39854a069c1d34e37831204da2bfc5870afe2a326eec57d1bb938d639a85f89c6703741804e3186020be407089949c5f20bc40d8811132a035417d4cbb99760be2716c7ad0bf138ae34b88789c5307cc3134e27839a0c02712c58b0ee21b3c3e54e218d2a3882711c2a315aa2a34710c78b0f5d1b4e36986cd15192176180885d05f5387e0148035049538760cc8a6e9c371f6414c839a9c3307cc3124e17817a040270ac64707e2104a3edc10f16fe13dc3af87db0649338e31e8ce28f5b1cd43d64e1385da1e0c109832a9c23124c2da4e0f99961cd430f4bdb89ee13ec5ed875f030a3272706c3f10c4937ee6fd860c9c0f1e447034e0b89761392698c36705460e92349c6931a6138261ea89949c0f1e4c5464e05808a104a701c73b0c3d33ee24b8cfa9c0303e42868bad0e7e139a6ffc72b0e420a3437c4d1983ae34626fec3ef09d537ee01c83ea9bf3067c2d94df787e2))) (q (q (ReplayFast.packedGroup 6 0x276c3fe8727053a271c38f8555074e06245ea850109f91c7e2408719090e276c3fe871f0e4d2e3634189df1a32273c4918b8d1282294e1a68a5312b9319e1b28a50971b276c4ef8f81139e111c224843f171a278c633834d19dd337e0538a8c98cf263c23b82df1a16292c52c835f0f2a0cfc01183a1074602fc7624b8d8efe3dba341cd1913b61a0c6338b8d19be3d9c07383009ecf076c0ea89d30cde240a66fcf7d13c62c8422f89db0b56263c7b382fb132a38fc4468789131e11dc66f4f6781d6271a66fc8790cfa3dfc3e687cb06d2163a633cd191ece1a0a4d5c99505f11a0e66f863b18ce273c4ed8485090e2fb43da87b118022c343c387370f1a1e2c7bd89e305f225046f88f6906ae0d843f7877b0efa275c4e589ab0d060c240fc84e912060fc433989b29ed3008c4c7847718a624ec7bb81bd017a2322633cf7d18cd306e7b48c1a99e733cc31c4b8d8ece2e343fb89e29f0715cc4e34f7f8c7619fc33e869713a619b433089b31bee275a38fc481090a0a7438f83a7031217527bec71913b6120424284870fee1c9c3f58f57853a3d5a341c4770f622c3439a87370622188c34184e3114216c47bcc1a7103d3dde6f8898f090611dc1d183a114ca069c14f89d7151a2ffc34f89d29edb0f446064f6b83f20c2a767c29d1725138627086229793120c242848714ca0c3418789d703e603c45e44d1992ee1c644ed8481090e3b3c4018d189d9f1c644ed8481090e34644e787f90ffe278c75b89de9a333dfc393471993b63ddc4918f6b13a6276c7be87190d22111c6c38f271d9e34644eb4ecf9ef21dec76787870f5d2e362418485090e1d943b387690eda1dac4f189d71282272c3f58f6d171a1d5418d86389f031d943b38f6f13c5392e3be8e4a9eff0b1c4914f7d9ed63dfc4e9821d0d22276c2418447012a248c6c38f271f02278c68c89d717c23b242f78f7d042d3e064ed84471246361c793869116413dfe4ed8f778d6e248a7b5c9db12461adc4e984471b0e3c9c48186911eee3dac4eb8f7f128218fc2ee898f08ee2c9c3d781d303b61e343c58a490bf21ed422d8e9b9d3621e27bfc6911efb1ebc7bdc4470892121421f84870f1e1e246778c5713c53dde4ed8923088e361c79389030d223ddc7bd87af0f0e1e247b689e29ef7121c7b981f3090a250462983570fd63de27bbc9031eee3dce3b4876d1ee53dde0f989db12461adc4e984471b0e3c9c3488f771ef32c844f14f77931e11dc2238449090a10fc24387f7139e1ebc3da8eb30e721e3c3c6856905f20bec677887f03a6076c62b881d12823dd605e83109ee7275c10689409ee30d5c1ac8f0f0fdd3dbe3cc87f11d9d3db63bf8ece9ed719a47644c7b890a121c63d4f698ef63b3a5e4c78117913d9e2b689ce99d30b9467443139df63c2404b430b86261ccc1854f65989e25e27b1c29d07413d86482865513d13d7e2cd83fa9ebb12ec07c84e89eb71cf4397830c9eb3368c06d8810964b03b406d8b251c2d2fd61038bf49eaf0d5c1d04bcb809e2f2a674c36d19d13d561d383a306020be41528d1b1ea7039c4ca4f51813e04a206bc0e51bce035c17e4f4f81c636e27a6c4b909a93b5e3ac8ed69e971ca423387229d5b194c1e885191d593d263e782870f953d1e042889e99131e846444f458d4e183a7a1c6a9117130b62638c2c9e83075c4644f3f906620f40824f3d941e0d944a44f3b8e720be279cc69f0ad21ed279bc1d5039e204a79ac77b0c6618bc3aa85ef158e325410b4f33904e21ca798c32f06493cbe2cd85270ba53cb658b8a6497eb0bc42f781df17e93cae16e877703f20c42794c6e90e4534ce0f98d329e4f1af43558d889e4b096c35586df0d1d37263ad8dc89e47193c3854f218666018c09b4e618eee39826f4c3bf1bd134f61df8d3c935f00444d74b2b8f0a2caa787c7a50f421e8c6774efd8082010c3194ec98906121c3194e238556388a1e6cec9079937a639d8de89d4335647504ea38cd23a8a700c3bb1df91b4e23f86d299f711e467d457f88fa15fa514c7791451339e3bc8e0098eb11f463a479789fa339a0a3c797028d38963b887ca9c071dd47014a9f865a2a7a088c00f022135fe1dd8d7e8faf1dec3eb4db18f2638925abc9e11b6126be19889ae956b3bd455a4b4996922d5a595c52916553ad63328eb480db0cb40364b2f8ef62cba733c6631ccd37563c68dd4999b0b046664b818ea63c3a320c641170105f6338817c9dcf19c47734ed78ff23b5a778c77f1de139963be8e6496ff1e145bf4b8b8bce2e2a69fc7931a7d348e2f38d22980f1ad46034d838a0a360a5c3c785170d3c0e3c28f029cd7199c7354e738d6639ca6c3c6b11b0d36163568d8495031e845404cd38bda334a67ac92319e933be4ae8cee8c57010431548fd88da23f245ec04311790ffe02183fe87fb010c1fe4f1f8e9a1d3c14882990d1d3c761d083a706b6069c40d4f1b8a56378a6c5c1c904311a0e3a086210d061b72686c5dd0c823432286c7430e9e33aa230c0f90a1a362a0aec46102b93c6617d82f901ce36d278bc0e701b2073c1528a4c9e2b1a443da43d587aa076c2fe4f138c8e0fc4701ce0309d13c463a787430c1d3c3610687831be53b661be82eb064533360f28ccc953f19ac3c1820d07f22a7c31a82cb05723c3254fc20d0cd63b6454f4b498ce2) (ReplayFast.packedGroup 6 0x1e643f88ad70c66398c1ca83fb148629ea7bbc38f05d60caa7b9c20d1d7a37ca7b8c209012d3af61778ebc9ed314942eb4e4b87f2392a7b3c00d002600544524b6596ca286a79ac65f0caa26ea792cb5100820fe433185e7098a131c1e3851b07ca348c23386130056109a785c7f90dca2b1a76dc73305f132760cc8c9c9d931ccc5d04ea38ff20fe437286671e693a863728e6495f70bac57d4c398a4a30e252dca5b13d1398673089ea9d371fcc3fb8a169cef1b9433387209cc327944f683f917fd39463338be09a331e9468c4d77802a222268cc2eb0ec133e65d1895299a3197c32d89be99531fc46574c9d81ba048a63dc03f008613ea62dc9d70fd21f9c2d186e9012d310e01f80410641307e0b7812698270bbc4564bdb8bce079c3094b7784f638ba577c1cd15dd2dbe0788b6d83e62cee1ab8320966f1b943184b35869e2452599cc5b11e52cb62be8e10945728ac2c94af58b6e14d42c94aef8d22183a55bcea10745297e0f385e714bd0c4e3968bd08127024c1894a9f81262a7a557c093155d0ca6049832885eb024c17a41118126044255ac093193929ee0498b2c94d3024c5ed4a5381263a8a526c0931675290e0498b34801b024c00640138126004a51ac093146926be04989ae945f024c67c4015812600524f1c093183d277e0498ab693af024c609439181260e424e9c09315e9273e0498c429397024c57749c7812632a24d9c09315690af604982bc931f024c5214977812629ea4aec09314d1025e049809692831cc42b28a2e924701841f18eda920724dc3bb898089431a642fd405b80b60f8c250842c91c319ac1fc8b32909319942f38eb516923c2a058c0b1016e09323d3c54d0ec11c7e2f687a71e4914ee078882a80d702b4035453787ca0f0a27ecd5f12621adc50b44878b62115c2da448581e2120e175832689030d641d040938126277c4e38923069a28ec4ae44778f0a0bac5b6444981421c2a223c1a71b2910fe3ca833e866b125c6bb427f83e603c41904093938e09fc4f1809312ee0cd413f89e3012625dc3be89cb09761414658895d18f61fec4e780eb176d0cd66588cd084ff33644e34095865a0c82049c4fd012a25743c78b7704fe275c04989030906121c33285e71d92346431781f3041a1dec4a089e306ca314a13fc33513a609fc04a895d05be1e3c27e839d0f52024c48186fb090a121c3b486450f5e1a4434e86951246079c0b18a5905f21ec4011843f06ae0d641ad89410efe1fbc3aa874516de18544d983cb088e0e9c224880b0fd511260c48555131e11dc24084850ba214042248a8d014a027420a44498aba271a223c4fd0126263c23b82ab1ca220bc29b88490e8217940ee443f812a257416f878f09fa058c4c78477067e0e8429d8e50866b02544ae878f169613f213fc09512ba13f469689e2812b02544f1833506ca0da41b3894113c610fc4eb8b2113c613f434e869504fe1e2427e898f08ee34ac1d387b10a6a394213fc9e3073a263c23b818904fe273c0d38a8d0ab2300219ac09513c61e2427e80931206332c4eb843f12821dcc5908c530d3207cc19a89d2887f13f40498903090608343c18df31a72274a19ac6651d9109fe4f187a909fa1bec2408485100e30ac2ea409589fa121c2428c57128209fc49182a305560a7416e898f08ee0cd461b8a49004610fc1b18f67105e206c3bd877d13ae272c3228095062206f473b409593ae008c4a080931206263c04a8309017a03e4730881111c226cc0dd81d300d2086c54d89d2887f008c4c78477074624ec62980bd02ca0d060de8a4c866b121c2428c570eda250213fc3a1074e0d841b18a49033613f4710898f08ee207c71f815710fe046e34e87b4812713f42238093089210fc10e865b04fe3da44a08a5312ee0a9c19a8d75074e292459b83590312034c4f18cef0e3e3d9c470877b0efa275c08d81f9068204da529ca5309fa3da44a082dd1c42292417c81d5039e248c1a4895d1d3615d45674e9b94a6263c23b8e3f1d353da65298f7b1f061ec25bbcb4b13a509fe05d84fd14a6111c224843f1c4209fc6778923069225dc71f82a71aea0e9c0b3819b16ee3c3e34e85750f692dde27e865b131e11dc43c8a8d1e6e0a0c113427f89fa294c71080bb131e11dc3c782df04fe2b3c3d782f90a761a745bb4cd18892111c21f8cef090a121c787837f0fdd0d06022822a84ff294c3c784fd131e0b7c52c8341067e388417c8023037e09fc42a471f867210fc7878485090e315c4a0876d05ba1c7c1ab87ef0efa1dec4e58cd113ad294e529897713be0d3c4914c1b833a16d2529c9df14a6306c4a083571ed23dc44f14f539ea60c027b8c449088e10fc1af8cef069a248a7b7c0db05f53da624284870f321dfc3f74c1b9aea13f2529c30313be087416e8a53139e3da44f187f30f32306a7b4c4fd054e2cda529c9df14a6248a5e4c7371a552dde79b887893b7161454542178392085a38fcbc9175a272a38cc0f109d513f65bb89df09fa1c7c4e3848709021c644ed87210fee33644f1471f9246276c27e87190902121c39289cf058e1c7a7b3c485087e121c7b84ecf820e0c9a68cc7691ee63b244eb4b77890e120438c89db09fa1c8439287ff0ffa2dda5c6c7350c412dde4e7871f9d9e25da341c78516ed13f668c868313be2e342408719090e)) (q (ReplayFast.packedGroup 6 0x239c46c88df1f8601841ab838f11aa238c31bc72d0e660bec07680db07420e8c76282f8881f0bec19f83a107460be41ea8115817e3b12030cec9008e233c473876b11ca23647e187690ece1ccc3b28ad711da238c57788e90c9e0bec07680db088e0be40e681d311a220745f388731042014c03088dd07a2124c2074061841a0fe431b866b0dde18d43ae85ef192e0cac0898115117e025c03082c104912bbe2f3866509671f5c4684313881a10541fb8f3300a5011e02384b306263f0c577876d1d923154469894f0a4e06cc66d8c4f1285011e25983131f862bbc3fd876b1d921d941c28047065e305c0878b010a4e1f72023c7fb070a087447288ef16021e944718c4f008d2bbe259876d09da2bbc25983131f861cb43b28385065e310c5aa810f1e62384c559875d0e961d641778f0b180627bc4f68bb3169627a25d9c72d0e6627bc45682fb01a6249409b81eb0f5e00b45d94b558ed612cc4fd872d17a227ca577cec90966195e47788e70e5a33044714531806e184a259c4b30a62195c189876d1669195e7e183130fea1e6464a87330eca0e14087832f188639547de8b9f026d14c61898ec91af113f600680151f6d12ce189876b069e249a189cfc30ed61da4764872d0e6612cc2808c17062616ac293852511be236446b88e311ba197c27e8cd111dd13f63cc87f31d422c0447683571ae90c4e1898c0312f10c4e60b84b3043a13f4189865715de14a47c68faf16a90c4e27e876d062613b64a3894f1f5e250a189c4fd182e12cc280876b0ed21cb439985310a520c4c27689cd133628144dc865f19a30bec06d82f91b6a1ebc3d88f3710d6220c22f855d09a2369c1fb840d163a1272276c4b309fa14c460b852906263f0c3998cd105f603b406d82f91f5e073c4d489dd142e204479b86e517fe3c742768c5712d533463b68767054e196c6a78195034e35d47d78d63135227047e58f93050e0dea189c9e7062627ba298c5e7182e12cc7e18ec911ce14c46b783f91ca223b232bcec911ce27fc29489e70cae26e227ec4fd0e660bec17c81d701d627a2577c21d1d923b6a27ec76d09fa20de601894289fb1d8c2f385f11f861ea460b84b30a021ccc3b28cd10a522bbc17d82f9039a20dc27e8b8b01d627b241bc73305f2073417d876b0ed2353c6ba816701d61d8c4f38925136a111c36084931f26185414383cb106e1032668c7631d921ccc47382f9039a23443608b8b1ae112ce39984b3147225e2517c59b1f121bac51744b38eda3f34259873319a228e44a14cd18eca3f0c60b859b021e2a8427b875f0eae010c7508acd06ae0e3c4eb809919a235d44ec89a51f9225a2668cd7513d931ee51c89e4945f166c3f98aa109ee131402189771e5e15e40068a2e982f1dac60189e48967300c2598b558e66296a259cc030965016e08783f91656374c3318b5118c6334c2628041042a084c2d183c7012e016c0064aef843a334460b87f11f49105e3f88416896725e47e68fc30eda1dac3b4872d0e661d947e7894313ce043c25989ef15de1d2463d8b2b16fe13e44da83ef0b46197c28f8b5513da1b9433082f90f5e0734492869118fe271c1e5872509121032577c76d1286043c2f38fc30ed61da43998f25136a2d54577866113d912ce08789e70f321d8c79289b516aa12cc4f64b558a3e0a9c17d83a701a606240ca81a71aea197409c8287008a20dc5aa4f2587f22cac3318b5119a6084c79244b38dca1fc435984b29f9f1dac4f24edb990a3b6a7e6c7331d720bea7e4c72d0e66058c6a58fc89f971cb439981631a96111c7e4cdb5105d2ace1978e55042a2aca70fc331041a387c6f98ebd064d3f1e198820d06413f0e3b387331f853f1641b84129f8728e44f84fc18eae2a827dfc20d06513ef61db87e9015e3eee2d180969f730834194824c9cab06bc0d480968caf075c32b482b821e20aa572c6691ca92b763d185a10fc912ce2f386611ce6335c390872315ba02dc25947d78ec6079c57245378cca14a41fc806916a21f5c2148207021214da7dbc013117d3ed64c489b1137639ec40d4fb386c20a8c1d04fb1801a004c00a88a29503096c5404faf8e5a33023eec7590eae0c943ee84f89f5b290c5184fab841a0cc47ce80970eba3ea63778f869e3b1cb43998d4b02c620bc1528f1c9f4f25dc6084fa58f321b9433086b318b63e8e39080b70e45105e5ff86b31ce60fec20b8e769f431b0430a4da78e5a38846d388789f3f084c31a4f9d9dea275c4e54aeb840a2baa0dcc08b03713e6e1ab86c90afa1faa7ccc8e50eea23aa4a0c513128136d639982fb05f2008c06d8db49f2f3bd44eb8323064a085408580969d8b06547624f9580ca025a7c6cf8d12213e4e153865c9c3f0174198820d06420c9c7768e1f13be04da7c8c66516913e3e02e8029027a277c01a82449b8b19f46e246578e5e195a7c6c72f13de28344e081d70caf0f4432b85fc9f170cb41068b87153e19944248eb500da3aec3a58ab49c9714947254f898f321fcc3f24cbd8dca32f26d5c51d1b5532f63348cbc9f0f18e445e86309f0b19642064f83969627e4732c6690dca18ca65eccbd1cc93e0653182449eff0d3c4964f7d8d5a18527bdc7690ed627da577c72d0e660be457787ae9ddb1d7410686351dda3af277ec35714ad29ee33486e51dfa1dac62a89fb041a) (ReplayFast.packedGroup 6 0x28044e6899b121228143c48ee91679244e5cd8501154226b44898a1b033e15b45c9887116462ada73fce5f0459300e1de83bf132e16142724b9b9736300a70bc97b1b6a25e2709c83d020136d62b38c46980725f42808c029a0f30544934b9b9a0e2e6a59acdbb1669341e6838aee9b4f3ac44f2403d807a3e526b8c6b30cda183a6b1ceb11209341e5368cdb94a20d7c758895e997b3adc4c24c158b0a360a5bcca51140d15fe3148324892b140424a83310afe261c4be8b7909092f0e2b38c14890b25ec2c2820d0f06315439b879509ce12144a94b79866208343c1810f0a520c9c4bc897318de289e2b380eb16f225fa2bfc495066208343c1857f140e27344cd88c3182e289c1fd863714062f0c4b182df0f2a0d7c6cb8a5902a60cfa5e1c33105d6120c191813306ae0e8c1d0829d0546091459581cd13b5289e087848313ce194651d89628aff1254198820d0f0614043288c1707f637cc65e89ad119a27f44e18a0f0c6e067c3298a19074e0e8c5138e11088e0a8c14e83570afe3f1c6948133178532f63c1820d0ca2305c1fd8df30662067c6cb83a306ae0c8c1758c9791622592328c10f0ca23f1c0ca8d9a98ab1614106878315fa1f2c1ab86c906461d747c34c17866208343c180690cd62b6c12681cd053a0be41d082db16e919462808331041a1e0c30c84dd021e14a45c38fc7064e1d941ab82db07420e8c17d829d0312069c0698eed026e19a4022805d002e194444444958a0212544be8c039d5e25e20cec19d1e01125624a8b9b940e2d564e6899b12122d166dd8b3d90e22c8c59acb2b074e0e8c1528d1a965706340cd881a96473cdc4ed487185c639fa276c87110a1125624a8529080214042768aef9d6227c2276cac709da36ec75889e5138a16140cf83a71a9e121c2da82a517352b1e1b48dee818b385c08080c505f5250623d8d06892b0c0c4a085011542278448989c31436067c537856d17260e8c0b98495053e2f4c1bd4aa19d6229ee75b89ee928329b47588895135a27844a0891294db0d34758892493b73d4c17c494192da29445258d4b14b22e4c1ae8f168caf11a432b4895920a27144c9895f05be1e541af8d971496296419f83a103aa045241bc5a709fd1d963c18ec0899b0f442668b788caf39cc35983eb00722e2a328c65909260a8c7e24637866208343c186690c6a1d741938efb02663eb2276c90713b624120c0cf4910ee1f2a089c4c7022603440c08f02877317bc7cf42d58b36043c29384f90eae13dc02187f31f122c0414c8fa713ad011e0238769180627aa030c5270b361b9433487f71d4232f451f87eb0eae0a545a28096808f1db441b80611f861d94023820d182e166c7e6810f0662149c744404780c2011c7e1876b1d921cb43998765119e241c087859b0a4e13dc55080430ebe1d5c7508acd120a243c1ab8385071e275c47c88f701320bec07680db07420a8c0b1833d149606fc59140618eda0b5403084ec85ab0b540308fc31d921cb43b28637041a0ee41c2832d0642310c191810f1f161d6447788e91e162d2c47643b98c6e083416a80610eca194408783311f8e2e1c193875f05da31bc59583b912fa26144bf8973128225e2328c0611d92195a31bc061008e1cb4488890919822412314c35714a1103e2088b1d00a50b563b58047120e083403089fb1d9223947e1872d0eca0b541c78961192e0fec6f98f8313e90b56764876b15de2392030c76d00c20b5459a893686272d347dd87e885ab01843b687651f86315402388f50c52253476488d3081e24f44a3831305aa2522314c8af0f321b9433487f11cc6290c7a58add1e861c8a189c6530e5e147c1ea8ec90eda1dac3b4849312860f442238312881f14a41fc80690cd62eec669842b08c622e42d08b3c85ab179c33287d7122901867e18799008e1dac3b28061081e1fd41c28f0b158e0cbc64a86c918860d3c72a83b7053a3efc16a80af120e2424487810f1e62384c190813f026e1d743a582ef112a18a42948037006a23fc30984930ca2242a207c0611f861d94207810f14f62d54198820d170e0c9c17683b9114e001c4eb8ccd12310ee610683311f860e541c7839706ae336c5368d630772001c02e8fad13b2269431b896887730ee4430863712ad358e19888ad13da001c02e8fac99b708347e188db000e275c666892894db1cb43998cdb02c60cfc5258a59067a0e8422380bf039a008c13b81bf053a29b402e824499b7245c5fd8ccd12ad3346666892498df1d2c3ae820d1f223dca5aacfc314f60e3c1ab804711f2240447d890911ee18dc4824a7b80c2103c08780471f861dac3b48ec90e5e3f1c56b88f9121e242453d890b0c9e2d5447f851f09260f54223831307a224125aac10f1f8e011c2948c63120a15f428a8a8a94f7011c7e18ad7021e3f1c48787990ed61da476487330eca179c3b189050a2a016c47f865909260bec076844705f20c4c0e683cb09a218542d686910afa31ba02dc52900b5103e03087a9008e3f0c3b5872f0e5a1ccc3b2897b1392265c4f9890714f627e45778357071e0e544b08b5513ea193c64b840f136d325e034866b15b62ece0e68a4a96ab083419885e70cca37cc3eb8ef300863ad40838e1e95df1dac0238907041a0cc47e187651f8e310c43d8107021622947d58ccd124d01867648d7b1d92)))) (q (q (q (ReplayFast.packedGroup 6 0x3bca04dc8950136032c0dc88c30e3227cc106878312fa305c4dc83fb1be627fc73889e68373032c4be8895013606e419889e7143e31b4075810f00d204fc0c48a590ab506e6500897d1336273444a821d060606e44f3439b9792139a0dcc87101d62f5417d83010ae2157c39c873d0e7e0b8477484d7004e2f9c40e8005108e21fc42886d503fe188431f81dc81972a8444a833101360e6c45980cb0e3225ec28584848197225470b89810662026c3c2810f161e29a41fe8069027e0624065874909f225e42be85151dc5032e1988785021e026c034813f037207cc53483ef019615fe501897e87370e6c2bf4a25841a1e0c3328eb515b50e6e04d889506621e0c1cd871916be142c5124b5f841a1e0c198819f132e272408a896107460bac5ba4a258b0a026c44a83310f060e6c38c820d18aa1ce439b82fb09ce034c07881b902751c6610687830662043c5348b871f8e2b247c783c48aff15fc3b187430e962254198809b19b61c64749863f0bba043c534832707de2d7a2bfc57f0f0a369c50f8e931806067c6ac8a2494430fc44da457f912a0cc4510857f0e31323e3398eda8e33369c2c28e93143e18fc38c8c0308f628922bfc8950662043c04d857f00d204fc0dc81f3144229a41f78a031d2506e624181b9064115fe510889506620e6c04d83fd14d2323c2bf8a5106be22c2510c89506620e6c04d8a2119be0ffc6c58a0913a2267c51289f49b1701a4198867115d610ac21483e515863144083813f016a26ca66fc33101362c3c0658cdb9d6227a2065c33100d2043c09f839b19b6032c0dc4cdb866201a4087813f064a0c843af8abf041213e45a38ee6819719c41988069021e04fc175879f08ee26cc4ef80b51dce093c21680ef0c06032c3b04a21912a0cc404d83fd14d208741988cda8aff0cc410e82eb0b0a28842bf4c8f866226dc4fb89c9132e28843248b93033e21c414e811512c20e8c6c582eb06ae1f244e583250132018c0838c8f1a35336e6d38cdf05d6336a66fc585144615fe2bf8cde873700fc020808d011e310c241839a96db19241f887198e322db2779c5670b593b6e256842a94d3043c5344ec9869a2462762c16f09cd3b0675889788aa3397c11544cb8aa2132a2bfc0f10afd3abe52c895b12aa2d12749ceb113d53a264e2899316893a1e4d189d516892d5674385fc912b22545aa897c964721c45914e3783ae1a82587c785021e29a4056813d161e0ff26cdca5912c12c3e02f8ebc815b1e14087813d027602b44d948959d6222544bc4a6d88ba35fa44aca6d1d622252536ceb114da2412512c19f0b0a142c1d38ac7074616d42438a25161d365e05385b494db29b40cf83a3074e0a9475b89dd13523d5468d81d51d262c8a685c34d12493116152881a97870d3448f4abf8ebe3af45bf4a038bba258e31f862291331d8c309484391321b7204dc09b108627c2484c4c3017a13a2421c09b079912560ef824505660b0404b43cd9d62281a0dcc17903720e6a089c2090489026e1e6897d1336273424a8a0112120cc408980f1021e042c09989f312c6279c6c1858b0b1a03ac4388a5905f60c0455f873905c2009c77488131612210c5958149074e026c0ac496393e6140446189b90c920fc42748e030e7e1cec3678623140607cc5218f80822714044cd89cd14020874181811313e6258c069852d08022afc4f384bb09aa3554438855f05f60c0439c873d05c2009c7748813103a204443c8869109a1b541ee81ff0c7e18824b1c9f30a02266c4e6833112c601a44f38137097606240758bd507460e9c55f82fb060235542af8357053a009c39e8995039a0c84127887903e618ec36a862092c727cc280899b139a0cc410e8303137219241f8887116da162c2c6896317860e8c1d08189033604dc0228413082211540138bb90c463a440de8b0897870d5c3e48e190641258e438830105f2039c39c873d05c23ba431188db902221340ff41138a02230c4e68a0106621e1429489e707fa26e4324811301a629644b18af908ee0e3404b835701322ce426a84d71aaa0f4c438855f07460e8417d8bb9031a3a441708b0882270cc43c28ac90226236c02e81370312365c2adc9631b3611da1e6c4950a02156c1e6857d0b0a25ec3c2810f0a5225e41fe84ff097231121e6c55b079a03c408789791b0625ea1e6c55b079a2f0c4bc4b6d89ca1cdc39d87cf16da188a5e1c97b0a022f0a1e6c979092a26044ba89090a0214a44b98e3706ae11dc4a987951a160dbc3e586d50ace03ac0ce83cc9c6f125429483fd0f0a140459c8c458ace3112647c99713b6073412281f3040a188445285e5191d337e66f89d5137a067c1d38ac7074606747088367146d337e6018d8b09ce13ac39b84c108f61f3c3e58ee9033e0da436a83a70b6a121c66f4d8b936e067c0ce8e368ab73ac424a85011b1614a44f289eb138a264c2c2819f0ab60e9c1d185b5090e2b1c587c367014e381c5878a8c822b0b7c17d82f900460b7c1af8795067e365c08a83a09b173ac44848d8b0a5938de1d1836906ce121c6ac8e07103e156c3e586d510fd362e0cf8d97074632f64af835708ed044e17781129737034c71b4b3d98863dc41904b3989721cdc65384fe8f871cd43e18620956f2ce409b4913851e362a484cb9b1212261c65e897c92132e6c24a8913140e) (ReplayFast.packedGroup 6 0x34663bf8d1897b719945ed4f21835e3c8249dc0471275314e0238c5298cb149c6324dcb8ec6372a56ec77d15b93c9e3bf8f7695f71dfc57d43b98f060ee2147c6bb1e4d085e14782168faf179c3eb4fa78c76191432788eb11d2179c2594f9f8cb6233a717cee3018a3e9c68183a107460aac151818d01d60bec39c8ccb0f9a1b241a68e2e9d1f018c1224e2f923624b470b820d0f062a2449547199aea237c18189510b560e841d182ab054606347cf881a89bf0b8c17d40c59dc603141b28718818b0d7c1ab80eb018a38bc4ad8955168a23dc19882fb05b61ce45ca868312ce137c4b04e2f818a0d5c1758fa708ee3e441ab80c506622e5407582fb0e723494170821d06ce0d9468d884f03fe3a3c3228e2f13ee3dac5544e8f81d60bec39e8fab1ed62aa474789f69f570ef43118e2e9f4f03ac77182fb0e7234946114fa58cb608aa611cc23069a23ca611cb45069a246a062cf9111b2237c5a288cf01d60da41b3836512a216ac68d883b1f3e1914327865911d6308c4a088e911ba083406282fb16a21cfc27488e49f3f237c419888f109e233c46c80eb05f63dac70b873f05c22aa426c84d703fe157c611858f03713e56382870b08b212627c8c2ab1f1b066c1d34f6b93b63dbc17d4ee399b2285c13f8b8513ba26a41b383691a87039428e82fb03e21cfc6a1802709ad1d960cb80df024509fe66c8a171f0609fc4ee89a90eca253c578caf1074629247b58c368ecb277413f87c7142623bc4d48951066208341d18c1703121d941fd8f0d1c1e28323b2c527021e2e1c3b2802911891f1e36787cd0e7228e213fc8ef135208741ab835f06ca25ac4a782eb08ee0cc44fd8b950a0a284c32284df0d9e0d5c39a87c70c4209fc1cd44df8c8a1b3c1b383650f9603ac26f48938f121f344a885ab1dc60e8413e88929dc71e245f487cd07420e8c2c68ee29c5f236474689a29a870b8471744df89760bec180873d05c20b8c30f862109be07fc6a184d69f1703c46054c9f8f060c8a611c51911d6327c61188dc9f0733647c0c9111efb27744d48b449ef31e145a94f738d82263c3eb4ec18d221c820c8c1911d8138be4ca8e2f1b223652707c3a107460aac1518e0e9aef004c0068d769c4b272423f847d1c4936460c88d909ee30eec1e085f89edf009c4ca4d679b5e30f46b381f09ed705941a04ec78ce6290c76380968c6f149c1fd86369eab0ffc54b4f5380c605027a1c13f041225da799c7630ffa19bc359898f0c1930462958c109e5f332c4974f2d8ae20f5c2694f25814e027c2094a978ce62a5a78ec3fd191a26da78bc52719193c1e1de83c10c3d3c0625d85031cb13bce5b6864907e21f243124b958f062e5229fc53f097e0522771c0a304fa28da760c1a1105d34ce6748d330f9925463e0839d12a139e601384da9abb00cc1f540e381c6357272ec6b70e5538ee22c85b69ad735ac51b4d61953204a400f8d609c370a4c37c4c1d983a134a6d3c2830c4132b63628cfc993732b448c497d8bce31bc70d495192a225f44bc85670136235c4be85171935358628b84db0b6e04a40508d610812126c02b8d41904e221a62ece5f024d0f6e43383da8caf32bc32b8e7296f30f5c26d499b8bd2183a4a8c09b12a2239c4e6899b13ce039462e82fb06021cfc5b48027132a065c1d183a70252027c68d4951813625444f98ac71d62238c4e281a514ae0e9c1b38b7901ba0bec09482e11a7b027c00e8e2e96f30d940d282f9060238c417082e301c2346c408809f118620e46a08126940f074c69e49f3877e0eec4c98b6911b125462908c5d11c50d06011893b017a0d0204dc9f3013625445038b7913e2261c50d85150aca27844d682dd1ede2ebc61b8cc1181a37c43da80ed0f161e3422e834110fa38ec1b0839f1b4e20ba5ecc04f1c9d2de64f98987013625445ec8b7886830e841d18c53014609e41a04c45874e2c8c6224e0f831a385a584c6cf1c1d27ce4f9809b128e25f416e8365186e24ec72183a107460bec05e81bd04f2063405180e716112fde5fb83ea9b9717a47be46ad8bd21ab45fb48998cca226238ccdcb0e31385e417881b1cf2276a6ecc9351b970d3448a4ba78c7e2e9a266c5150ca613326d3c0a70b6d365e0768de69a23036c6e54cad869a32b2681c47f08fa1f421e6c1e71e210b9e1b2864b079a0b9a284c5090c9a0fc472e4cff8b0a142474a4cf39d92254a43bc9a90f123322248ccfb0db621dc4508491103d337e1f2861683731b3c0dc4c6d81b633fa633c10d09ed293e1798a4e98bf1aa428d4c558d52340a4f9c9f31d812f260fc8ce096eb09e413e8de106192d7e1f7862290ff2aac01c842883b3076443f4b0f84562b6e6b6805495430fe463180f1154129a63b18a6895431e04185830f03e61ce458b87cd0afa1b246794a6987f21e0433185e71a221b646b84a1f8ea63c1a501c2a503360e924ffc1951ef127ce633809b13733ac44a146d98c6a18bc0e18dd8879b07e43258f2d1ed63d6c62f42e786ca07e45328f2d1ed628b417382e902e21b640818839107a0f3440848c38146365a459c30d061e03f472748958d9207cc319487f87b217f240ec92b07a2247a3e2c7410f8a188238cc36506be24d21e6c833054a35b204dc09b079a27c22adcd0d141d0f3604d83cc890b0b8c7b741b98c421cd469540cb8926)) (q (ReplayFast.packedGroup 6 0x1d9c32a8a031a0634c439c87350f220c3c18681d903ee07d436d88a1113e207c0c680fb074a001410f83bb0bf90fde3b385ab0f9e19545018d031a6236ec1d1818d10660214417888f113e1b6c21c843b0bbe163c0ec84a685cf1d9c17383bd1a0903a63b38cd91a0626a44a782e71426280c13f8d310b5636ec1d183f7031206344e08085105e14ac254889f01d215f43e787d10f221b6a074c9a91a062a842e889fb0aaa2b0407484a7894e22ca1fbc7670742340c66c89a9129e0b9c1fb489397863194477876711be34c4449438b8ece0e2c69887c9133e274407582fb07420e8c39c819b031a35aa4cfc9d1133e2d121c5cd4707161f244a88c171a621d9c0758b5905f60e841d184851d2e076c39c819b031a2bdc3e6827d1f6921b60eb8b58893b0f445aa43f7853e0f4428c8a030caa34c41d18b35031a21b461a83f7081a104424e822308b2330a61ac3d1177e055c61a4af7895214ac3fe83a107460a740c48af70bae15dc2be87d10d9231543934c178f9234c46a38d031c5234c44878d0301d60e841d18e9905f6066c0c68c170e723ef45084e29934a2d126a3cfaf071531966a389509787237c46c8b4487173e744a8838b19b228321c5c38b147622c21c5c76704fe0bac0758e9719b2270446589dd135214ac5a289111c5219cc1c54b33801e001c45f47c98f920d5c1b2894311c60d7c4af82eb13d2264c4e2836706d2254459989ed1f020bac4c989c511c63a344da8b45120a0cc423b8e17172a27940cd89eb0a1e0e9c1f88f2496673e4470b47c998ca0d944a887c10f923cf4504cd31129a03ac74b893d095224e449f8b4511ea19cc74089148f930d7c64b895106ae3f0c69882eb1666267c4e88a0b0f923df44dd47c98ece14644e8899f05d60d5c0758b4505f6242c39e833108ee2e544fa87c914112cce4a88c651f862f0c1758d3106ae03ac7e28e2906020d345994fc5869a24ba5e1c0eb1d2e2f0a74cce991f7d3f0e6328faf92a223a46a3ceb91a6223b474b88dd0952237c46c8b45119e19cc74088d098cb31944a8c76712a131961b2835f06ae1d9c6328d4711d2267c4e889e91292259413f82eb1efb38a45a2890a9a8f31947be836506be0d5c6a3895f128627bc17587890f5e1a644f68f819c523a244824d4786ca351c3b3827f06be0d5c66c896b05d638a47c04f7d9f3a238a632cc65141a33644f44c6586ca31944a18d4799b2253a632c35f06ae1d9c63288e3138a264c4af89b51d1a0bac5a28905066211dc5ca89e513d6143c2ee8fae98cb0d9c1b4835f06ae1d9c7ce8f7d12b625544ac896b0ca614641e88789180234446ea87af0ade1a5c5468d4716aa026458e896111ee0fbc087833118ca2cf26a3c4bb07a22efc0768dbd0e820bdc2fe41819a4a21f46a3818096ab075c5aa4f7d86ae33644e08f7d122211dc73889fa9d1b0bac31f86550ca626f474688fe9f5f0fc47d78b6c83fb0c3418781fd03f603ca76fc56f0d41339e2c28ce6890f121c76f85b49f7f26d469889be950f13fc54385529b8b2c84600845f0a6a37127decccb1dd228da24ec82d110212727ddc67d1f73178c30f489581f22252699c7731a6539267188f3701aa21725d6c1d303b60bec5908eb31c7e0b8c46448959c922eb2265c53509821392185c0f9099622541854f458bd23d127dbc1ab1d513d563fe8cae97df0a947c6438b86620e341c58a4312ee025c0318bef027d3c6e2f38661171618341dc803980720f0a714c52b066201a423b8b951ea9384e336805f07ca3c6a3e4c35707e2302c78080f10f9238a41904817902e384a7d7c7c90c3d2f660258bd89f4f1cfc17c4a538aea1ec231bc7830c6e0834529806301253e7e324863f13753e7666c88ee9f1f27ec08788ee9a6303140cb83a3018a037c28e87671aa6065c69883691a860bec39c8d249ed725543ca8d689bc30eec1e0899f0c9e17f2265c7731bc22eb2067c0cf09953b8e00680151ab52d4e3b38ee2818b1d9c06247c7807a109238ccb53122d031637d80c51aea1bec0628d0301d61c6437d80c51dc61f1c5248915127223d44a58e0f0fae2522717c519123d1f5e33287d696a718ec322864f12ce1f5c4b2497d841a1e0c19887550eb22d4c7c347c78df603143e347198e323dac37d8e2f018a0cc437d8ee312a20e7407582fb14b21ce44588917199625944b3866512fa3dca7b5c6fb1c5e03141d082a7147623da38cc6fb1dc61c647d38f9e8e331bec06287189eb303b47ac497d8f0625f2517c781145d3bd63c18ef49987194c6614bc98f062f22049c2eb0125190e3bb86429e271dfc7ce4bbb8cd62eea415c785105522ce3bc88b295431dcc5504c198a2a306259cc3bb1ed5124623f849086271df418945098eea14224bec66512f91cc63988b38945f149c5174acd8efe2b3277ac32d1f7118de295863683731dbc0dc4b098ede2c226dec3c11b79387e0038f8e98b71dfc62d40618efa01825e4c6651c3d024e77a80928fb71dd478947c38f0a1f6a396c72d0f85190e3218bc8892b004424a4f9d86623e727d5c7831f7d3e5e3c18f9685ab1dfc16a4eed8ea63bb23eec77f0fb92eee2948bba924719ac4914f77808e2f32608c1b1182122662f388989e031dd47804c8f80ce323a6b8c7631ae12eae3ba8baa98df1d4c637482b865e20aa52fc66114bd) (ReplayFast.packedGroup 6 0x7cc62941ed83da070c7c34c3998722462649c73d05f50e6e3b8839a98fb1e546d94c658fce0a443474c558dca3bda61cc6b1195930d60e68a9d049d02be0578426984702bc04584ad1df11a2607c86891c063e6c2754c1f85520a845464c17895a1ca25f9cbf311a92fde3c4876717d21f341d08b210dfe37125ebc58509d5239e47388d911be04545eb4bf3869a23425ebc8d51d6e23441a688ee81f703ec4714bc385d6327a03ec77f00f90dc63d787b108be3eec350416d86e20cfc0b687ce975b109c244870a8d971b2c7dc4b799c7e0e841d1818d1c452dd63bf832317e6275a489c99d12263c9a230c0df08c10dbe34c8b3885030dbc19e82810f992da63348b378ef62cda5aac6c30d5e004a59ccf3b0f5d2cd627384e501fe2502598c7cb0fa209ec7034495840a125257bc66f1cb928ae3bf866916610ef60d285210ada30046be827b17a638fc3da87b11c3a16dc6ac84590e6e1e2c0b980a7151a20cc1bd83bd111e28aa578c20b1f511b663bd86d895432b144b246038c061d8254bc78f067a058c1d08277146d2a3e3368eda950f06c472a809a94871dac1f886490c4528260b38c1e940711fc7a386dc823f0e8c08f893a939b0ef41df84e8933f1ad4395426184c226724cdc20d172a1d7431a498f8d5e266a4a8c2ef197125260df88128a7f079429f4947841a3992459c75d0bd21142450c1e1048d226643c878d1c79225e3cc8ca88ac7076c73d40c38ac6155c26880c2912b290c161800f000e0044448454d8a9a16a2449c279074121163a48743187120a606f8dd08f931b943348a4301621ca23b2c4ad16c11cb63bf809713ae1bbc3f34071832e01c2384c56316f11b5616e82df12691a8e26285a1150d1a366c28d010d52282a344c779112917de0bc83988bbf19b45a1406780ce109a2c8c7f71955141e3fb84a90b363da2259c57d1e0111b66ea87350bba178c3d88edf0f5d07c60b8859080fb0e3c1914071874601f40388cb71436320c5eb415b8aaa2eba03ec19700f90416322862080fb01f463e850702b611ec23e843080fb14740cb807d139231f40ad407d80fa31f46ac815a80fb0414181835700e201f45b38b03139a056e072807102b504161ab807100fa2d9c5818c7d128d01f665b807d190612ca03ec5df060601f4072851d008e12ec2368197196e277403882fb150a0b7c13d810480fb0c0c28e8cb713ba0394038807d140a06940adc2fb074e0b7c13d804d020b3aac5e2407d996e27ec3bf83030a3a26a44ee80e506ae16ac580859b1d361fbc17d86c90e7e0b841718b691aaa07c4026815b004e350c442881117ce09ec03e883910c617dc08283dd024a1964204870a8c6f29244a745df996e31f44a745718d1a0a4c379445188a2004c771453f80e609d2259c7990f4a25aa253c47d087111b60b98ec4819f1a34344899d019e3462026c16700990b9e4e482e6887311ec70589c888631dac70544078a9e2a3a1c5c6c918ad0b9e4cb8a8c84ff1a346f2407d80fa0a1c3848705080e12620ecc69f0f69057e7a883a6823715bc08d4071970a01c40ec835f19b225aa0adcf6f03e1038e692878913b9030e6de85fc80e30ce40ec851d1a62065c06f8cd907460e9c09489dd06d20d9c04f8a370a3a065c06f83a306d2076466c89dd06ce0e9c094809f10662114061876501c601c2061c5711aaa14fc0ad4071905a20a4419884502be01c42af8159018605220ecc27f043a1474698819701be0e8c1d3812906ce027c15781d910b109fe13f851d032e037c69083a31aa6256c6b388f684ff09fc4808c2284ff147406f819702520e9c11181f08407080c0e5404388da3572002cd31000a09fc002804301d63aba021c95101d2010c173879f069a3d542aa838a87ef37ec307438b9c5e2f5213fc9d91c510016074804305ce09fc7df87670a3234c448789d9134a03ac5ea8871185e2d640ec87d305f615c42af81cd10f20f2c1e987390e7a0b8444c8005142221443248ee90daa07fc310427f85ce010c3b38d3101d225441ce827f0716240447b835f0f2a1f341d083a304fa028c0c68a3687171ff43378f7306a109fe3cf8f550aaa15e413f8c7111fd09fe35987fd131e09fa173c0431a6203a44a882e707160e9651d8968871734c44a880e900863f14173c7630d661ff4336898f0c1e07345ac427f9e6619bc5fb40439f061d9c13f80fb01d2254466c89310086270428c866f03ce31fc1e581f781d61f4a021c2c300d2010c54d894f03e6390a0ecc0eb16721f4a021c3310cde14ac7098069152e3edc575804314862b0c12681071e8503ee07d8bc3119d03ee7ce8d3111da03a44a887fd0d66263c33784b281d303a447187c912a203ec0ec890513d2264c4e28767124a383c4f682e703ee2bc44a142e78c76194c74084a9136907de4828331138a264c70789ed0ece0e841d18189033606346498a3704f209f43e687d10e721e5439682fb116227ac069863683b327a44c989c513de0e8c7428c0102ae2eb207dce8901d303a41c58c2f129103a607d87c9071603a46988d030ece0e841d1819b031a2dd451b40fb8716254466c8a09129d03a64a8889301d21ea43b386551a0634c42d58a0314120b9c07d87cd0fa21ce439a87910f260c3c18681d902e207dc4198085111e225c2c788b308621a8c7b840fb87ee))) (q (q (ReplayFast.packedGroup 6 0x18647bd4a8995120012604cc6f00092ffe725800497f718647cc4a81950200125faceed000928be517800495cb2b940024a5f94be00125f0cfad00092dc630c8b7097b73f1c0024ab395660012566cacd00092b9e5738004979339dc0024bbb9ca2001220bc41700090186030800497373a8c0024b8b9d4200125a8cf0b0009240e30c8902969f2f6c00243b987720012599cbbb00092cbe77a800495af2f240024ad39f0e0012491c923000923864708004953f318c00248499092001254aca9f00091c7e38f800494f32fd40024a4d9be60012518cec30009287675a8004942b32540024a138c3237fa508ccd700092806597800493ef39bc00249eb9cce00124eace6b000926f65c5800493472b5c00249819ce600124b3ce630009252e5ff8004921b347400248eb949a0012466cdd30009232e6918004918f367c00248c199a6001245dc61914f122de60480048c23184400248b598960012457cbe1000922ae5a7800490632d44002478395a60012108c2110009085610a80048417082c002462d8c5a0012103c2070009084e109800487f30fe400246e78dce0012377c6ef00091bae37580048dbf1b7c00246ed8dda00122f7c5ef0009083610680048ef71dec00247818f020012334c6690009199633280048cd719ac00246778c3219da37cc7830009198e33180048ccf199c00246f78c3222da10cc61904311bce30c86f28437186410d46398c720012319c633000918c631880048c6b18d4002462f8c5e0012378c6190de11b9630c8a1c8d471b9400246798c321bda2f6c5ed0009179e2f3800487ff18641ff46758c321be2330c6190ce90ff630c83fc8a1328c400244ed8cc200120b2c6190cf100fe28e850880230b34337872a801f05941d140078022003c00388ad185e00fa1a2c02508210cae3be86a283270fd4276820081eb068c62e408f81c2379a046c0f50326048a01fc011000e003c01f8a3b1159021e1d18b9b14b101062cd8f16807f22bc047808d010e2fec418803f00823c9c4668011001e001c175832b06fa229c24188b5117622ac1988344915700fc0208011001e001c175832b06fa229c1ab88c0906322bc01f8041011a021c0478bfb1e4e20c41be88aa9183004446048ab919a004400780071156229a460cb85166522ae0088007001e22a668c88ac906322bc3c288c1011a021c0478bfb1062144445488ab0696232a455c08f011a021c66a8a9491531e144608831007e010479388cd0022003c00388a70a2222d445d8cde9063310c01f80411e4e233445a88bb0022001c00788a9065e0cc44538345968a22aa002c00513023dfc4f58c4d142500164b38831068a231c00248319062252c61789ea906320c450988eb1346243423b8de513ed268e4d18e93140226f43fb8e87142926f64188a131a0200124d1c831142628444ea89a3137a33dc48649bd937a252c475847713ee20c45098de593d636ce2b98c46937b20c46d98a12918f0d5c4188a131d2628044ea89a3118e1fdc1c78a111956252a463c8311426268c5fb8a14800b20c450988eb023a3a4c50088c713d600142b98a1517aa146428289bd13ee166c6f28b00906320c44b34de598220e424b3c967147627aa496c2b71e5123ae47589eb0a3a03944968cbf142533de7108e3f1e1e33da6e8c739174136f606e86970d3e32dc17d830105c2076c520856117d902fe16f8a59017e292a496c92d1b7a2e8c47540bf86be02fa6e2c069021e303c55e8e54995b1e546564dbd869a259a05fc795017d36ee7d384d29b6727544d18caa9abb07ac30a4b3190363574546418f89263a0c67f85850ad616d40ce818f0da62cc43854d858d3235f62b687b487bf0f7c012802705fd2e26151839f171238442ac8173151935ae0f38fa0826339540988abc8fa703b43e980270601359e0348333049d35762b18d289a8f158c43c4c0f8a52303a3b2c4ad011619cc3948ecd0ec9350e137803103dd34f619682cd0ff233943bf8b4d1caa3b5c7894bf980ba3b92450c20511412ea63ff82cd0d6619bc3918763020e2af472a8ce5076e1be45fc89e3088a1d941fb4b7781ba273e17d82e106020694091812907460e9c0b7809f003a2dda418c34d1259203e3f88ad88daf15543488c86831703d40c581228b230dfc3d287fb1601115628389cf0b21007e2b3851d0eda037c09481231532349c5da85b11752102405080f5003e11541ee8863106220b4407859306e61b5a5d4c567175134862b98ac09a3301c400243bd877a2942682c33105da08147478f1282ab1e3c1ac82e502a934063c387b10ae627aa67bcb2310f1337e0cb80dd170a0bec1d3836906ce0b841808d3d02511a262b18e308a131da432483f10d11012e32f876b03f20fc42848a4317d618942c3873d0bca178c7ad8311050e03f40254cc386ae24ea65cc1cf05c20be265bc0d509bd2f2e2828430849701a4335824a96d7179c5b545a1808e131427a8b3f0b42026a42ac67119bd1a1602382df0f2a1d0227dc6691dda2e52245c2a1055220ca084c4c7021213ea025cbcb151a20bc24588110096104a081c311061a05bc08140bf8502008c58c833f0f9a1a140df80bf10a932b6140802306da2c446748b190f9a02f40de8cf68f2f25743cb4cab9f663c3c654836316f132a67108e3f1e1e2a347118f8c993f) (ReplayFast.packedGroup 6 0x2e8446f4a5794920be401181dc9413191423f847b008e295c49f8a0906662b7a504ca57127e06cc31389e10ff61bec04d85dd13a21cf450480910b3e0e243f583b71a1e345c3d087e9160227245898a6308f2333c78883cb0ce226c42878bde9627191423f847b008e2b7e72d89009413282456f80f119852b7e31389e101361cf4504835713a629944808b9f1e41282650483b694af06cc31389e10ff60cbc66e8adf141328d4490462781361cd40238d2481c3011c071409b808e026c4e8863f01c1141e1a789208137011c04d89d90c8a038222ac34b12b5026e50489010cde11fc23d804701c2189c32481f3136211543e080e314ae141c551809a94af237c52b843d887a25d222ac04713c22c4c28388df138a01c428e84a708aa25d2589c2f11626237c29088df05e211f423c81990b692c4e58982c312412c4e0348a9b12412a8e1668be48a0f19bc29580690952378c21583ff0a0e27844bb8975059a2a8c3048d6692ef34644e2450789521fdc58989770a0d2b1e1b28d0294af0d2c5d1895a9413011c32580e08083192c02380e10082273e46f843d80e22712157c5231b51010615789d91242192c23d804708fe18940fc893f0e6a11f43e589e10e7610f417886dd07fa26c442d80411391216e2878e588dbb1fdc35b84a90a5619b4395892d138e25dc2cf85d6887b271428a8da50aaa159444b89dc855f192c093c47f08f20a9c38540e188f611fc30f407b8a4206946ac83a700f61ed43d885b716761e3422c87010d4101ee0d28521008e35644e780e1196e0e9c52b827b0ad215645048899103210f45208bb91c62223c42d889f037a0abc36e807b013e230c313812709c6164a504c521088e15642b481a51ab20e9c52b89cf11322e2471180e1104a015c50448f186da3402473c04701360bc447388d7130e25bc4ba8377996e14840238c9d174603740cc82fb02520c04524873905c200744788d3b0b0a2bf472f8f4906ed23c60268ed491cf0bc447381a50a42356447889ad16ed23c617888e70a4206940238d59158e295c1d38cb704f60d944788c03193a037426e8129013e3cfa478c2f111ce14840d28d5919bd239e023809b11ce23c26a3cd470d4132d624f8bc8958b075c56249e783ae3a124d5c85d1e6e03b44d542f193ce03ac65a82f09d0f0b041598096825f348c104812f157913ee27d8508861f0cc4741400f85ba011c61b82fb001e0c3a741c10715f53a063398eca9cf7099413a4e7785de3b3a739c6f91db12da62f7820716d10f6e32787af0e6a17e42fd87b51e1e25c4013857307b52d6e3388b5a9cdf06bc7a94e6b8cd601a45974e678eb23cc2732c64707e23bba731c2eb00f9397614386dc97cb0ccc5f24b3789da179c59b4e558ef61a8c3f34e518bce1d82725c3f90211390e35989bc9c5f1a8c3f24e2980c604fa70ec9e31395386e691813e9c331dfc77b4e138bba011c6ff8e1706b63a441d04d658df635943cc877b1bf5382e36481bd038218826ffc35d031a0e8a6fdc6a30cd2379a6f9c6670d46379e3f387e50e463e8c0c283910516275c1cc44fb89f6018c4f14de593c60eda69ec3851a7933961978ce49107220c7ca4dd381e224ea1d7c333075e2abc6e2c10b0641298639e82ff039a298264fc6cf0c8a0fc470c876498fb1b3c0238c7c940b0d5c64f492986622e52328c331041a092a178c9e712520bc432843418216025a178c34d1409003e007834084bb091c105809684070bc412e82029b3f0b2c3f64007800e3712098c007026134f60038d3c9753001c5d44455800e1152543c007150d1e5e003879696eb001c5ba4039800e00e23e4c0070f911cb6003872c9b17001c7714d5b800e3b1a669c00719a534ce0038d8a98bb001c62e4537800e14da691c0071ca92f860038be09567001c5594313800e0c4a62dc00718b501860038060965f001c5974ad7800e2b5a54ac00715292abe0038aae8653001c1944ab5800e2ad2628c00718a123ae00388ea9a3b001c6ad4999800e266251ac00714690f0e00383c28793001c1e4444b800e112a561c00715851136003844c878f001c1e34441800e11024d0c0071341278e00389e293bf001c4ef49d7800e275a1c8c0070721274e00389d29397001c4e549c7800e271a43ac00710e90af600382bc968f001c5a34977800e25da4aec00712b9025e003809695a32afc087832f00511626003859b160630444e942d98ae20a5c3798d1704321114227800b0386053404482d915a105a62c481690b612cee7598cb7161a1ec43da82f9011e1e340e98f40906f01c445644ad8f0a2dfc0878527106d019e33984ad00cd1d961f886490d9e1f6c0788b3b1611186630c8764975318645d44d0f8c32343a611c6191c352f0e30c8c228ae318642b840059786001262acc5500091b6636c800495e32bc400241ed83da00125b5cb6b0009244e30c89128497092c00244fb89f60012515ca2b00092da65b48004966f2cdc0024d178c32345a3e4c7c900091cb639680049337266c0024845908a00124a3c94700093406699800499af3a9c002430b86160012669cf1b00093256782800492fb25f40024b95972a0012637cf0d00091f5e3eb800498c7186478e46578cae0012512ca25000929a6534800498bb3eac0024c4b9f2e001229bc5370009016e02d80049887)) (q (ReplayFast.packedGroup 6 0x37ac3be83f90a6e198c2f388c109ea1b644f5860f0c2613142358014947f271403888df08fa10e421b807f010610bc21a8081142a3664020805a92b701844d8812713ba2714383893b8ed210dc03f8083010210bc21a876b05ce0fe43b6893f0ece27844e2852512b61344646893a9467049c36e8a08945f28544ec4627824e189c4ee4a15824e277423f84791429038e09380e292b710dc21a842f0106020403f87670ed6256c4f040e181c2278250ac6990c9e1c0a504c0e313c1273e2e980b50b9d26863be859b1b81263646689c4824f0104093495d89521caa4adc59b05cd049e093894780c226c249dc97500e2237a346c5190a0f11ec23c841288631d9c3e54127886e10d42178083010201fc2838975024e271403888cd11be0b9c3c083f90a521ff42d084310f8203a469885f10ec629a44ec868d19a510c62838975138a01c446f843700fe020c040842f086a233417385290f020fe42d089e10862366433183e311820ee2218c50712ea049c48089c500e2237c21b807f010602042178435119a0b9c4f08b670a521e041fc85a108fe11e449084311b0e276421e8df291cf166c64648e1885610a4231800c919b11f423d8bca915f166c3f24861812e0af4373872890b714ac0d985d88ee71dcc656401f8332007a3bbc76f1de50f6e34c83da83fb1ddc0fe48478ede2db2422c76f193d1de63bc8b3490170ccc5d442818f2a0a020b6c79502d920263ba885a8f9302243e4412f866604ba27dc33309f520163ba8e588ee31dc45eb48038ce62a8a400c3331cdd1ff62948e4a8ff706bc6cf4007865e001a3fbc08b150d1fce3378c6a887b1ffc21e45ab8b562012296c5ab0a591e5e2d588088baf16ac40544b78b5612da258c5ab0961169e2d585a68b4b16ac2d242f18bae0bc22e8c5d105e117562ea82f08ba7174c17845cf8b9e0bc22ecc5d905e106c60d882f0836b06d417841ab83560bc20d6c1ad05e116562ca82f08aef15dc17845c98b920bc20d9c1b305e1170e2e182f08a4f149c17845258a4a0bc2295c52b05e116fe2df82f08b8f171c17845cd8b9a0bc2252c4a505e112be25782f08b97172c17844ab89560bc2254c4a905e116f62de82f08b7716ec178459d8b3a0bc22e2c5c505e1167e2cf82f08b33166417845978b2e0bc22cdc59b05e1128e25182f08af315e417846dd8fee0bc22dcc5b905e117062e082f08c23200c17845918ffa0bc22c4c7f305e113463fd82f0894f200417844558dbe2d0221ec7f10ffa239a218c2a71e450f8e3b186bf1195049e02081270fae24821dcc015002600344304127824e0bc42838975077214544e243b9833e3562093c04100c226c4335847d08f6011c09383e30a0e25d45638d25127e1e1c39b87950df20834272895b13920bac1fc8525055e23844668b3f077217b443089231b150f8e218850707c510c646f851d13890f8e4ba8127023a03a2157c78107f218d2093c061136227843cc87f3138a049c28e850511be27242c482ae824f271423e847b024e0abc16ac43113910abe03089b1138a25d403888df00d214ac4f087f30f3201043bd866b07f22ccc2cd8b0305aa16844608aab07c63044422839105e9049e03089b1138a27843f98799008211f40238a15024e10e454a8bfe824f25744e289e10fe61e64199852b00d216243cb8141139215540698b8e80c3018432c8127120201046d086911242271423d84790a3210341e583d10c222742030c2af05e2049c480840100822764334843d13c21a8c3fb8a3f08aa274c4ba806107f622bc31987550416259c04b406180c2273a22ac7f70d4628047af87ea887b10f4093890108fa11ec023845512ea2b1c49f8d251a061cdc3ca835709ca256c4e48477139d11560238454855f011c2d582af0f82239c22ac45501c50abe28f847b08f20abc1e584a71f0a2762157c2af1389129e4f0851f024e240425380410d4611f423d80470e7e0b7c16e84e512b624fc4e4820d128e315c2798f26894f147c36e42af8a3e11ec23c82af13a2104e3298cc4855f049c48080410cca104c15789dc8827147c38342af8bce11fc23c89811cda276434886590e05049e200804108f611e4023865f055e237c21e8413081a0f2c4e283d1094e274409382f109a216444ee87078aca36922c8c65f08fa11fc23c876313022d9c4ec8f930e0616b46ab8ae289a3100432f804708f211ec15788df087a104c20683cb138a129c1e889d1024e0bc4020847d08fe038c4c08d250b5a276439c84d10cba088c17e41278082011c093898113b21644698897508ab34943ca84548b2301043c089e116ce166c5818f8906ae0a6451780f1021e24ec49f41278082011c07189e10e0e292c4ad85910f4a25d45c5812713b11c1e2cd85270082011c0e6822304421c1c4d080f1021e2f3449f47078bce11fc23c87490eae18545c586910e0e276236ec47d08f216b40ab8d588c4f11f423c8a32887b14644e242af8cbe0aba0abc15705f501064e2804105e2026e28a85671b49010604d85dd13a2189c4f0804113b2211c49086dd154a10f446f48478136179439e898d00fe11fc23d8479008e26c432489c50a320be431282fb187a121420980231022088441180528083026c2ee89d10bca1cf450489750082263417c82fb0046077442380d917cd282604d873d1412) (ReplayFast.packedGroup 6 0x1f946e082c90f46146a4e2c50f07e22eac0f98e0504892576339895c93631df42cd87e8931b1dfc6828331049e017403188ad13ae0bbc4e54977938e24923ecc72b0fb21c924bac59f0fc625c644a87288183011c2b185f305c61d0406082fa82871be40a148c1932625c44f480e911822c824b8cc010be2264c59085611063117c418495b840a17aa4a3c5770af20b52418c67d08f11b6674489788107020c295810f10620fe427b82150db124fe0d889b28423043c19781b3027e2b4403289e30d05020e333852b095227543c083f901c220c44f5842b07c2084400a803d184a06ac041493b8a9e169a430c611036a06b4430486f90de223a491c77b1c5d1eae36e829d138e0e842cf87aa92431b24317489996e639b2020c04111310dde0208376920301046a348df8082279a466c04119ed003e020800e87b701041ed48c98082384a460c0411b7922a60208cde831f01040c7487d808232aa00fc041003d21e60208b3080970104025448b8082122a349c0410d2521d60208c1e86e301041b8483380822a5a417c041195120b60208b7888db010423640c38082030a40fc041148107f602081fc90370104707481980822f620c8c04103211fee0208d908f4f010470b479f808228da397c0411c6d1c1e0208c448dcf010470346a180822d12346c04113fd045602081148c57010459540d78082035a156c0410559189e0208efe8b330104700454d80823a122a5c0411c7914de0208e4e8a0f010456a449f80823182247c041091d11fe0208d1a88fb01046a2447b80822a3223cc0410d4111ce0208d3488d3010440c4439808221f221bc041103d10d60208832885f0104417408580820212211c0411059104e020887887cf010440d43b9808223221d9c04112e103ce02080f286f701041bd43b1808229d21d5c5671761094625185d8842731bc1068b8707f501be03781cd0f3e0be416f8e9e82870834544412793c63cc2037c79d0f361d543b1806f0026005400683c3024e1852037c7550ec61afc30a83e107961e7c03782fb0e7e0b7c4af8e8b12b101be3cf806f05be3a72037c7550ec61afc30a83e708c611cc1dc8ba50f3e01bc06987870eae1d643aa8e9d1d721fec128874d0eb23872037c4130ec61d5435f861507ce0f8430783b9174a1e643ce879b0f3e1edc75c8e9d01a6118c3b387870e9a1d5c3ac875500de1fdc1d583b10766348c0a1821311d60c8c0b282970e4d01be74e80d308d2118c3c387570eb21d5403782518286084e075894280df1d643aa832f04a2042c08781070a9a0f0c2ea852d0282084c03781cb0116098a109c2130636059415e83b684a30cbc3a687570eb20c94193813b070618ac256854d0a5a17520a1cb1106da33a4078833f067a07cc0a18251039603442204413869e0ee63cf83b9192225e21dccba50f3e34641a2c767132602fc4af42e79a32249216accfd0026005400688a8824f1b0467a40e38e7a0c1c31140af80360d1204dc4ab0849020e2cc85d08103152c3d3407f91a201c448c406192621594650405b8a4e3232020c04100c22744517806100b6271421b8435085e020c040807f015e140428285150a320b9c4d883f90cce12a404d842b1d7e11a423585cf0bb21c84395859d10e902be03089d1138a11ec23c80af082626c2057c0af138a049c21189dc815f0b5405783b901c626c21dcc06113a2141c4e240af87720b5403089d100b627143978767015e27844d886a30ca60f4476085f8877301844e889c508f611e431d8667198a26c216ac47b08f20f2c31382d50c76199c6df42d580c2016c4e2843907d23afc23f83b90e520b5429588df00e225d4163892085ab271423e847b08560fe416a43b9824e27743518687077111fe02d812713ba1c845e486df077327841dc87891c4a1654262878107f2149427a443980c2274402d89c5024e2774234846b0e421cac35186e713c21e24712868d136214942ec8b470b9d108e38384a8815f199c02d8437086a10bc041808100fe1d9c3b5876d13c20b9c49f86a307f2275456e8a010772275c24f80af1e95026e33389c5086e10d42178083010201fc282851501360b9a071c6270952199c4e2847d087203861fc85250845026e1fc85250952108a030c947013624044e2806111be01c44ba8663086e10d42178083010201fc4c682e70f020fe44188a95040e24fc29b852501c22784460859b09ea131426383c712460ee2070c76d01c5026e09380e1086e01fc0418081085e10d403088df131a0b9c1fc8781043a271403889750a3a198c09389dd08fe11e45cd88c113b2196c38387030a4a166c34884f51b9213141f083b880c3271423e847b00c22f2c4e44061938a198c1fc88310bce284414b806101361b66294859d012e00f4255842a8a6f026c4e240618a520fe409389dd138a11f423c8a9f021a025c01e842b0956159428a85ac80b7271421b8435085e020c040807f00c2140428285150a3a146417388df13621b642cd877d119a366402083f900b614da466c9c500c2145436c86dd145d1b6636c897512ee278236cc9c500c2145428c89b11276049c36c4061824e256c31380610db313445044061886e01fc041842f086a02044ad86271466276450a8d9900c226c44e2812712ea201c03888df0a5628fc46682e70b361df402083f90a6f))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2fac6fa86cd0da633ec2b585ac814b1374601818e8043080428585850eda137460180f50922014c1ba836d0562154418481f509ce13ac26184c1004221ac0ce83f48043210440881490046008460d80a502b10ac62c2830509ba300c1b9837506ca11f4211885708be123c27384e501fa0c241588d6d0456204420281c10b5a1d042b586e6891f0f9c2618f3688bf0dd41b9842310ae20841b289410ee20c241588b0e8403014c1b9837506ca117c21188570a82014c1b983750a1616143b6845f09ba300c248830909ce13ac26182011281117e2c2850b118639fa100c05306e60dd41b2850b103208b446184231b2503d6248805306e60dd41b285850a1613743b680f918060c1427384eb01ea0c4439b84c309820fbc4a0842303e6376c42b86c90c6618ec10080510a6e2d74555802313a108062c280f90eda142c27583ef00a60c1418881f30922139c39b8ddb0d9218cc31d837306ea03d4042889f10a22504260873b09ba300c1b28201037a138467f86d308be0ab424744e18c761b6c33e85fb09c2242c3348a0a89c31994276890e8923014c2c2850b0eda124407c830509ce13ac18887370c3a376a248c0530b0a142c3b6849103f2192c30d84e1060b1cfc18284e689c31384188461b8b0a1cec30d84e489c313843e2461b8e6a186c6ed449180a60db41b283570b0a142c248839b0c8a0c240dc44918b0a142c24888f711aa254c4b48333059a1ffc1db8189116216c44b28555145d1e461a588f889230d2c764405399ce161428584dd0eda300c5148afd0fa22c5c07f80fd0e6e1e4c3c886c9061a13940f9828507de187431984910c7616b45718423010a1de4373882110a2116c20a881900a6000c1004ae38b0a1db42858afd0f26137460187d10f2228a407f8b17061a0a1439b84e50c3a124460d4ad5814a16b2555c4931d2a1b4c22d84148aa316144618550952f18440d983b6918716144614a5b86ca003a51fc2a51bbd11a62348cec911f11a4447404196721a5c17c8e7d1c12010251bc32d041a39ca512c4a307d5280e1ab8c588f2f10f43cb45998f5e1ce439a878b0f1a0bec2fc87b51b9e036422d85991afd27ae34f86970d3238fc43889008dfb01a44e140af808e08744d683030df21e1432489fd0a1e0fc417c873d05c20c0456e8623050a02bc46d467f8cfe19f456e46818f0a278c6148ab48c8318444f5461f87e217741e88f0118162eac30f8641163a10340b882850d021bf45014a15981e043c3fb89b2908710e442149c98df6286c2b28515135a25da20bc4171c3900960138025060127162b98977890a37543d88c0d0f6a2c343c5845d12020be24bac0eb09b523066f88e3907ce0a7c1b083a0882f0bb4177889c86bb31044a143458ab211ea19ec6cf1c062c245b786248677257c19d834513e20cf4482841713da0a9c1d0835d1a963e444c987c996460f9a19ec77b1746238c19e835706b2250c106833112522f6c43d875905de042c4568cd10e590cf61d08a4b053a073419e8943041a0cc4682824500c601746098f12867b264c00742778ac61fec6ca83e6837f0b7c19e83a10746292c52c8cb704ee06fc3fd80231025168e56b81071449105e4c98417138a23044a187c911c628fc49285a313ba29d448248c1932610fa3e4c7c9120a24942d1c6a3073a0b7c4e485a30d6e2b522d1c77b152e168c2768a5a882f264c20b89f10d4610fc4a189251392165c46089750f42128c28d497593ba2aac4e448c18d46259c39684af12ee24944ee87268f9328ac10683310eba1f246254417882e27bc3c786fb008e0d7c46087cc882f0e7416f87a9082e27c436c8a37120a15e42bb8aa50cd22e8c50a85ed08aa03a4254876307ed105e3bd86a30f3225d43f289050b36105c52d4adf8fce12bc4eb4add8c9237da56acb9d13d12b1e3708dc11557167c53149c5822a27c24a4c943087f0d64007433b9292257c6ff82df14b227141d083a30146054c19d843f13e10cee52c80d91d72292c16f8993001e250c55582770675232631f88c8938b296406c8eb9149607346ff82df06be0d641ad89f112862aac04c819b17de0e9c482829d014e0cc4789898d1d021d6431d866f136a316c4f489c513c92aae0e689930f4e10bc4f48f19120a19bc49282c3131925264af82df132627b432282fb1a5a292c4f88023150e27bc3cc80d91bfe25247c88aaa9293008c1d083a30546054c315894906752aae023899306ae0d641ad8943085e1dfc4088e0b0fcd2a1e4af89ed13262a1c51e460d8c1a118c3904a018f121ec45e88555095e329c2ea49a38b2e248a4bac6690f32268c49189670b2e25d444a8a00954b15dc2bc851a954706b42ce82f088cb174c23282f0953f15e43df48478a1e161442345a38d4624b46f38fa3012e1d542d183fb0c5d2a5e3518667196a379c3d187a10a352a561ae8dee872f0e5c2cf87e8951b0b0c5b04a878d3a37fc417835b105929d63518ae494d31d9c5f44a63938e1c9a520c1ad036a025a51fc7a31246395477e8596946f27bc51780e9174628ce685895e945f01bc6574a158d72317a508c365023d2826254842a9403128c25780970a361b8c354872293ff12bc17849eb895e17346f249e7895e1c9a4f0c5970a35277635e86ab0a35276624083a3014620ca4e8c2b1045927263f5877f13ae) (ReplayFast.packedGroup 6 0x290c39d84e883db1a0c2808b07064207cc4f889ef136a27b44f2878903531ddc66540cb81820cc43ae874b0ea61d6417581ed03520914127812f03e6082418c8315076e04fc09b833d062e19c433786150d22345c3de80cb13de1ebc3c7895e81971ef428080cb0a4e13440698cbf064f285c50d89c1108a27ea065c7bd01a614042d587ef0afa306450b80cb13810c5e060833109360bac20b80d3062e306419386730ffe28345be89c0864f030433085ab069e24cc06083271da224ba18bc0c105d6105c5b8844113de0d3c3ff893313da0c5c4f4449b952e14ac33044419d6e27c220bc0c10ff213443fa8661000e0c4c4af832997a627ba189c0d3183209066da89fa835307b417787590ea61d2c3ae80c106622abc19481a90706042c11b8ea9026e090419e861306250cf601b8c50862703bc01b82b9155e0afc14e839d153a24ac31e8925067a0c4c3f487e707fe167c3648bad0a590cf626887f517c624c2120caaf035207b4198810b026e1d4c1948237057e1d2c3ae80c1048200dc30989330ede1d4c19481f3057e0e7454e831712550c9e003852b1b6a27d218bcce30181090615f82ed05de22420f6c75303da08d419441ed85de0bb402e806313c60bac4ab8331025e0edc0f6843d04822a5a0f6c33100c6278c09783b705de0bb402e82eb12ae005c0f6889d09a21fd4120cbd3118907b6177806905da017444480c10c8e018c4f183fd0ebe1d4c198818f114a043c19084ff03e615f40dc418f8c8e011c1f8850f067903061988e6b0df2083462e84fb01820914455812f00ba018c47589e30eba0bbc1768bdb11461134444844b088203c4085810f02663d9c25a80970a1e2bc445684170b520f4425d84d3182a126a060cc5d06620304031824117ea23aa060c5a3041a1be4198831712523de41ab83850182077c2f781ed0d9228dc25040c1841a0cc418b8f7912520e1437c8327020e0d5c0c781af0116073462e84fb146e12b401a803103ca264406086c90943011c49987cd0f2a245a060c1af066205042d18c5d09f6083437c8e6b12fa2b4c2ed87470bda129436384b10b96171c3df8047165e18ec2d18a37023a030449584a114363e3c4f7896b0f2a12ec16f8740894b14b425244ad889a0f2437a8ad2862f063c0d7808906621d7c17782ed062e043c5ed8137070a00d475e844b09590c5e17682ef0eba063c0d7808b18ba13ec10686f906622b4c2758385062e1bd409b8035089913ae37c875d041a2b4c17782ed031e06bc04585a318ba13ec7358331169a350c3f684eb028200d422684410dea12c426844eb8a5a172a0c7c5a3039a28dc10686f91cd60cc447589e30eba0bbc1768bdb0216043c04b8ad315e21bb4275818f01820b6c29b81410a8207941aa85518a5a129a2a0c8a3089611040f7889d1a720d3c6c44537839a034c17f40c198ba13ec73580c0831f043c0788b2f0c76168c62e84fb1cd6063a275cbdb021e03c4597863b0b46317427d8e6b06620edc0c7c1b30182011c6f08abb144613ac4da818f13c913ae60a89b716fa27d2272c331048a04bc0318de4818326fc02386f9041a28dc4b480c113f213944948357070a28643ca87cd0d920b7c56985db0e8212ec4f644e598ba083419882ef05da005c02e824503ca24ba060c20d06623de40878c09156627b45058ad116fa149a020c7b10ca615a43d78697008203042a542d985b227b2270c1b10356025a260c3ff0b45100e201854c893715542e8447d8a2a15944bb42d985b211f45a98a19142e36cc758859b13f10b6623e8a17134a126c16c85011389126e1ba894d08fa285c03888ed021e125a16cca3b12d20dd44a6892f08fa2d4c50c8a1700e223b41ce82d9092f36cc4fc42d995f60cc47938c570f4a0bac1c7877f185a323456682d9122511f6075847c89231d0c247c7e50fd2275c1c882990bed11f6497834d14b225a222fc59b08be275c4d8445f836212ac17844438a322eba219c62b0e0d100e0e981db13d616621bacc2f13d90db60f98f76860b17bc10382ae856303c47bb425d8baa174c254852e844b110c25185d5030a16a2100c52b191503d625487208043008475b80a59b6a27ba042c4030b59014e15c8d228043014c1b6836500422c2c029836506da33cc029835706ca0db424880f5010a02941a589690cd230ec11240a58402235a042c50b0eda0214248805306e60dd42c280a484030d2c46a4085804203d4248805306da0d941ab863b010a073410088f711aa254c112871912d1089619987ff059a29dc5a6825c8403014c07a802106ca02140e6863b092208043c88305069608941588653196630d2182c3331d910ac64c1897f160a1d8c4de42258c9e25fc3eb891884030d2c46b41f583d22d6a0cecad50b610216029876d0a16161418282f880431244029837306ea1614285876d060a008432d865f033a108c04287791102227c39b8ddb0db610cc24d85ad02ae16d20cec0210eda142c248805306ca16144618e5f03ea376c39b84e70612067411241f5804216142858e5f11861db402984910c761b240fa822506ca06720fac1f3061237f4319419d839a196c32a863b1abe05642f387630c1d056632a897f069e24aa0a4c5e70c1d00863b6850b0922014c1b983750b0a0084052c0a5092e306a052c58509ba300c05289410ef2)) (q (ReplayFast.packedGroup 6 0x1fb40178225140201e41a789fa828f0ff406985010a5a051c4f481b98ace1cc426a41478bba1cc45de868512bd051602981cb066208d409b813f0a020c4c0f980730256032c06081b9062e105c1d4824f028e05144e18a1917562f1a0a2c1470662030406580730256014c18981cb046a04dc09f850103720c5c20b837d04a625a40a289be84a708d4198807300a60304065812b0626072c09b813f0a0206e418b84170752278c1ab877509ba07cc32087ed005e12941128bab00f20d3c50089c0828b1e54060831303e60cc40e58053046a04fc2808073019604ac09b81b9062e105c4f1809906ae1dd4521873d0bca178c58c833f028a0a0412944ad925e0d3c50b4253885e214c12944a5846a0cc403980530182032c0958313039604dc09f850103720c5c20b83a9049e278c1ab877509ba19043378a010fda2834017834f08e301e4112c4710449051e11a833100e6014c06080cb02560c4c0e58137027e14040dc8317082e0ea4127863b06ae1dd40f98147088227c20a3c33100a6072c0dc8317046a01cc06080cb02560c4c09b813f0a02105c1d4824f0c76278c04c837d06ae1dd406981f30882270c4b683f109761dd427588050d9618940a38d5502e21b445ab44418d9e2e34665441783e60edc19282cd046e0ebc22084171376211450744179756105a220c9bf1756282a1d7c7430e9e129211ac31300a601cc1988063046a379218bc0690a5604fa0dcc0c100e6014c095833103720c5c1d783b7059a11021d7c35713c60df41d48619143234544b4431789ba072c0298331062e278c031852d027d0c5e0e5831300a601cc1988b4d076e2cf411a852d1d51072e189820900e6072a189c0730662139411ccaaf075237120e5c10b06362d3404b41b9825601cc06081cb037213920e5c12b01820cc455783a902160c840dcc1f3025f191425685850371014e029812e825701cc0658f13070a2d32039c0c1019601cc0e582091a460c4c1ff813b062e04ac11c89fc86270cc40878e290d0108e6069833109a21fd43e189fb18322792095c31700e6072c104813b01a608e409589c309a21fd44da8c19138104ae03981cb041204ec0658d23062e08e427d812b0662042c557824f0c76025c18f8107018213741ff820503e634cc74083af09a21fd418984b0875f13741ff83af113913ee1988b070dfa04fa11cc31701821da403981cb0412348c0f980cb06621004324850f09d603c4583813f0052018c11c89e3139627c4286861f141d13ae28783f10c920c9e3b48dc2862f03043b480730396082409d81f306620c9c27580f1021604ac557824f0c760c5c1f8850f1b850c5e03981cb041204ec275812b0662042c557824f0c76348c04b831f020e030419384dd07fe1f0410281f3062e26d44568d331d020ebe01b83ae862f03c43b480d3023a141458f8c15158215f425385550ba212ac690831689d70c9c3e080c100e6072c1048d2303e6032c198813f005201a40318239046a278c4e584eb136a143420b8db5152d13ae0e582091a460cc4039813f00c6278c03483270f820304065850f09d613ea193c7c1064e01cc0e582090276348c10281f301960304198839b027e3aa4083810f063e2abc04b83ff136e22946b38c8f1a6600dc31d83af884a1284255439b866201a40318681136d0c9e3e080c100e6072c1048d2303e6032c1988401064e04fc01480630472278c34089cb0e9e1d0c67589e519b227ec3ff83b4864f030432484010ed201cc0e582090276034c691820503e60cc408e81070216043c0958aaf012e22941278037005e27944c885190e3a19844fc8cbf0d9e0c5c31087bb0f7a176c30a413b9a460cc440083410275072e0658331075e3de4122805d00c6278c4e583210e9e041c0858097064e22940e58255124d0c9e06080cb06623de41d78247048a01a402e80631e26278c4e5874f0642041c0858097023a0114193839b0a6222240e58255123d14c63d480c10662143c27dc8470c2204cc42289ec873722740e5825512650c9e1ce832713fa270c50d850f094e35242498e14864f03c41938f8f136e1ffc25387bd0cc2147c66789e50796159c4ba4327864e27043ff84a7137e142c2c2839a864f143c27588470c220c9a275c847094d12d64fc89fd1a262582252c5310a190ed64fc84a513f901ce06080cb06620ed41d6868300e601a42958d671d0219c4122863b03e612843fa84b1096a27e44fa8be313f512d66da84b193da27a46c289ee894312844fe84ad9b6a27c2250c4a113f2129676889f4894316140dc84419b6a27b2039c0cb06620eb434183b50a0201cc29684d103532a5c2538133138633644e0413386621a0c0608769064e33646ea89fd143226b478083f10236388421c8c0b111607c2039c0cb06620eb434183b5018204c4280811d03521104083810b0266091412781f30412081424d8661012e33943ff871d0fda0cf403983170942247c5d58847141d128675b89fc8883032c19883ad0d060ed4060852d03db2a5c25381ec882f26fc4dd8ed113850cf64528889108e22720d4c3ad076a032c19881a9049e2fe4031850d139506a60658331075a1a0c060866f035215440f641a98cde032c19883ad0d060ed428080c1026609140f989b513da14b44f284d11cca06a44f8431781e21da47c789c107e2) (ReplayFast.packedGroup 6 0xcc4176820503c217ac4508289112a0b0c0858efb06421d0c1c68f4504c5001e0608053000e01a400b81e11f3e0cc4060800700d201e4078810f00a608f403189e3002e071c0ef81e10462094c04b8925038a0a6c36481cd00560e6c68689f48057141470183f1123d005e029800700f2043c08380f1005601a40608769114a22241f8850f181622b2003c05301820cc40398253002e001c08787851ef22e1c1fe812b028a0c84564875f09fe00d429383850896169a00bc0730662094c557812f00a6005c0a280f1020e018428a80310196034c01a844b114a12ec60a8bb7113a23143fa81ca819700c40978061002e05140838053019607a46da88a48197005c1988031025e01840a2810701e201cc0608053039a04b44018d3d067a07940658926825b005c19881410312014c0a28107006200e4097806101820ffc0398253155e09343308425091214542b385b68063018400b80c107fe01cc1988253155e0934029800b038a071c0f0812d0ce600c409d880107023bc414d86f1088a0fb425b84248063014c00b8030825b01cc1988253155e093402981e10182198469e812f00c2005c0a280f1039a032c4fe89f5136e03ac0e183d1047d032e06588470ab5032e60a89c280c30cc4029801703660504018c145020e309a00bc0730662094c557824d0182014c018801705de041c73b8abd06422c1c3a787430e9a0df40308679019614ac33081e70c0e097c3478355094e06a2065c073066200c400b810704a62af404b800902622abc12680530a5a19c420f81ef04de1fb2030c031002e0bbc1988107160e01cc19088030a5a032a018c13100e60cc41298aaf049a014c060800b03be078401888031a7a14b424d86410c22278c23887ec8063014c0f081df026201cc1988253155e093409780c1039a1984295803106ae0e141be84b512663454594896880630c8443d83b701e21dfc09685aa802f04c4039833104a62abc126812f0182014c0e6801703d200d40f2812b01e200c44f1849b076e14b43398061025b341c09640618b561dfc76c8060825b1fd41a580eb03d900c60f48031083e14b42578660802f2294098850100e60cc41298aaf049a04bc060876900a604cc078812d18160fc444486730ce2080400b81ef11462f8c1a788c482672294060833106420d5c1c2837d113a255c68a8d130196005a039c13300a6082403980c1021e0ffc1028107007203c411981f3085204ec01a88a509d62222099c053045e0cc41048d2300e60c6c1db80c1021e0ffc0858097040a041c01c831f063204bc112814d09a2129c099414d8662014c11782050072082404b80c107fe089469183b703e6053409987bb0f6e34740f486e509410536029822f0662082469183b7040a03043fa82350b4a053411c835503ca090662688c484730d244ce827f18ad08d622787a308961bcc3f781e5080e09841aa41338a020cc41db80530b5614ac2e58133111200c60188990844b2a5c033852c83531efc2bc8577002501ce0d4837d0256034c0978053039a3134039834f15fe25aa039c12b00a60cc40d48c2706fa0e141ab803501a608bc11981f3018207345568355101601cc0f6caff12d901ce3b481ed00e625a20f6c7951e5d06a6095833103da2c1c0d441ed80a600d40698205039a0bbc1758aff12ad06a6798874f06621a0c029812b0412348c11783b7027e140401a80d3046604bc0f68317035107b62b381ed0b560d3c3de8899155907b63ff89c90387159c6008240825f0cc41128ab11a46070c11a88ad05de041c095813f01a607b4097832083db014c0e6837d15fe257a097c053045e07cc1988b0701821a0c1db89e5025e0c5c0f6412f93e204bc4f687ff14f508d611a80528387014c19881c304722bca129c3831b8905161988144847f0d2c57f8aa0844b0894339867113da27a402981cd01823b4c11bc7b913dd08d60f28924844b014c119823f01820cc44da8225046a07a401a80310cc204ac69e810f13e2279442381b3152e05044f186410fd908d602988ad03be2492112c0c106620bbc0838b87157a0c8458389e51a460d5c1be89f1027e257c42387950196332c4f641cb8efe0e1469e83310d160edc2d281b28373077c48f414783ca247a0a2cabd1c3504ae1988abd1a4604da065c9e30596014c55e8d23066201e409b80350c2219043f6826f08e101e602983310462018c4f1832080a701e4198831303e6032c0608769028e06e402980070d0626fc1ab80738c8a1102029c14701821da403c814500a6072c1988235026e034c09f8501062607cc039812b019627e432286cf13ca11041ab83b7064a08dc3a183b514c218820dcc14701821da403c81450662072c0298235026e0c4c0f9812b00e6032c2008649037227e42208357076e0c941da8237075d06e60608649028e01e402981cb066208d409b80d3027e140418981f301961e14293868306ae06e43b4844113d906e620083fd0371051e0a2805303960cc411a813701a604fc095814680f3051402981cb066208d409b80d3027e04ac03c814793fa149c4f88c1916c901e619880c100e6014c18981cb046a04fc09b82cd1d020edc1be824f0cde0ff418e835701a6140403c81470a5a06e44da407986620304095807300a6072c11a813f026e051416683b713c62dc41ab85270c82))) (q (q (ReplayFast.packedGroup 6 0x14a42938137008e1e147bc86831366277c3fb80a915f600ee03381e900760f2c54c406792a60b7c17f81cd0076246405883e880c30cc40568527021e131c0688f0302fe153c49d8afb029d016602c82ed040a019c493405980b204ec096877f0662249c03082ef1d0639dc7898961058202dc5d980b0816f00241f640b1888a11ac03a8e7a80c3249c02c812d066202fc01c83c300c209146668e8713ae3712030c13b13ea249c09680bf00c227e4106863d0bba01641e580b1069a391c4fd40b1841a258409d89f5000e25ec4cb88c905563e344644061825a001c4bd83310586142474080ae80b3016403089f90cd219cc0984061924e04b43bf833100c2083473b80670eba0bb457888a5199a275c04b810b17b5019e09683310efe39dc05f8f131df6333424a88a480c3018409d86fb00b2198403488bd025a0cc4295842509563c4c16d82fb05f2034c0e68ea50255018637d805902761984003897b027627d42238401132e23241ed8961069a27ea02cc12d0f82001c4bd833100ce02c4789808900c602dc493849500b2018205bc12d1e26018c19880b681630cc417782ed114a04bc03383fb025a1dfc003897b0662275c057899a80cf04b4034806701623c4c17782ed114a27940a383ff028a10a20a3cf130eba001c198820d116e092c5fa81e505ad02c603389f900d204ec4fa800712f60cc405880b7841a051c12640b1813201a4200899707fe177431e8429084e310c280852b091202dc05889e5049e07cc0e686210c461b441f9886b10e611cc21b868d0b0616d2033c12d0662052c7898b7500ce0ffc106414b80d204b43ae8a2b07fe10a44f281459d6214aa09dc12d066204ec4b0814500d219c42d18aeb07fe052c4fc814d00ce3c4c3ae874b05de07d4452414d825a1dfc03485a307fe34cc198867115d60f94628841b114a3c4c778810701120b3c1928d5b0c121f620a5c12d066201a42d183ff0ce219145d9824f053a052c1f28c51028e3c4a0a5c4270c2e1224678406180c222920a3c2c1124d05161fd813118dd04ee096877f000e25ec19882eb071e0c3c789892910f60ffc45280af02673b9c05b817c826304b400380af12f504be02c8926825b001c4bd89fd1a32279208aceb1132627c408a8cbd14a102be01583fd06621f043bf8061015e043c5648afb025a2e4c28f819f1d620a7419d895f115a292c5e9805d14a207344f7824506ae10f434182d9165a2e02096c52711cd02be3e08061005600c41988c7b05be04b44b080af15f504b605f89970efe1da419882db0e721cf416f89951e2625841c7807d10f607cc45286210f4a0e3c3bf83310d921fbc70c812d033e18ac36e86d105b104b62be83a7053a04b40d885c10b8a05040178990825b147c5e88e1113f610f416c40bf80ba018c05f88a482570cc40a081b1012e030449340af843a0c0c078812b015e0cc400c80e7114a0bb4102807d1b3504ae3b483f10a1e2734274873f09860bec0738130815f1da4181821d135a04b44fe83f10a1e21c4095889d015e03c427481310e7e039c17d40af840a06ec287887107e226b4198811d0606087455c8ac906ae02bc1d183a1039a063414e8245008a10440128817026104ae287887107e21da44d683310606087400c805d025e04c4078813701a60bec39e82e1025504c63b48dc31c0613a41428130825f143c43883f10ed226b4181821d03120e9c1d1835704f604bc0788dc309d204c646d873f1ca504be3b487f706622cf457781aa825b0cc4087878513e22b240758eb1113a0bec29382db127e00a2095cadd148601e614288da80e70e3404b406180560cc410e82ef020e0184789807900e6044e4b68a59019703ac4f8407385de01ca03cc9ad0176034c4f8851900f101ce57c8073012e03441c6875106490186015876900c6041c05d8331043a01844d687f7026e04fc069850113e201e65ac82fb0fa63a5c170880c80c3018c05d8331043a3a0c03c80d300c229642f8895512be0c0417d851905c21f4c4064079820e0bbc198877f00f20c92030c0d314b2325a015c0610056247a03cc357156d01ce0a58af9012d00ae00389730662047410e89b500e6270c0748d310be226fc549802b15d901ce1988e8314a9018603c89c300e6018444482ed1a0a3c4c160891e80c3247c0398079138604ac198806101830acc089406180c226d4003812f00f2270c19880c1019603c408589b71b06025c743857d199a0c6c096853f0d82345c62b8352825b15c4096412f80c201cc4da8079138604ac1988661049e247c743810b018104ae02e8063111202fe1768f1280f3001c4b98fbf00c301cc0308889000e25cc4c48769123e0b0c4d78d0512b202fc4e1406180e6001c4b986fb043a0184549898900621da403c89c30256100c4e0412b9312247c1a680bf12b101e6198805d123e0b0c1228769006201e406589b703e6177431086c9025626d2096c77f0fde315c3d0826482571dfc3e080c101e20c6c58f857d0fde1fac3c38b670dba33044e040c186620302065c331021e26d4060cafb14a901e62808a67136e318c2cd8515136901ce0dc8147111101861988a6b123e014c444820503be091a029c05d1dd500c6198863b0c8a192431f89bf137600ac576891e8057018c02e801711120bbc78989c3000e25cc68c89b4802f) (ReplayFast.packedGroup 6 0x249448c843d1262159468c86dd126501560288555124a009449780c5125628bc2b9893080a3249402888d1004a24bc062892b123231c448f8055126201bc21e8d1912662f5428085150a0a117c4934055923200944928c71123e0144468892f123634644bb89330a02145428286dd124e043c2cd8fc108bd014648c80711249009602c89191ae6196c012822d03aa35d411582831b1a353c48d8871102618aa012c91900b2246c35080591232353c04e8d7502ce35cc32d8303123604ac1bd8283050e089c6b681cf004a32dc6a880511022220a012c91900b235cc32d8d751a9e02740b3830302560dec1418227039e35b448d802500aa208c40884851249009602c89191ae6196c6ba8d4f013a059c181812b06f60a1c385891b018a009420581f7124904ae48d891900b2353c04e8d7502ce352c5258a5907ce036479b40259a9e02746ba81670cb61f240128283050e089c382870b039e117420483dd10c621a45f38827196e0152062c0590caa075c062811510da0162062c0590caa075c2f88401124a207473e409383e63384106407f8f4a02da03ec6dd116901e6143827d0741016602c807f124901ce770836906ce20ba02cc35105d623cc1988079125601cc102807d00b2024c4998e831e2622441678bf881270b9c48c4059823a24644978059018a24ca02cc8f300e608140f9802f09ba0d4403c892b01a20ffc19882eb1d063c4c57d889101e204cc02c407d80e607cc479835100f224ac068802f066219c4337891f00b224bc28780f115f62114499407391e60d4403c892b01a200bc19882eb00fa24cc03986710cde247c497850f0ec901ce03c892b11e60cc41a880930e9e1d0c5a4812b00e6042c083809711220784101407395f201cc190412b91e60cc41a882eb00fa24cc08e891914ba24bc062c0c51249024e1988e770126018c75d8aeb03d22242068c3310df219941068e770126287475d407991e60cc41a882eb123201e448f806901a2083433589291eae0932068c5f1023a246406880e91265045617c8e7d19760b84171802514d90346479802f0bba18fc198835105d6011c03e8afb03e603c44928d830afa0e2c3104079808e23cc017850f0ca60cc41a882eb0606246c08a873d0e7e0b8417183d5102601e437c820d01a2120c0498efb00fa0734078806317c224cc65d84e7125e162c3494079975601e456e4115808e23cc017850f0606246c17d82f9004607340e980d10bba2eac1f88add121201e2068c8f306620d4417589190df20834494809306ae018c7b18244819b19ac18240bf8dba26c205bc6dd1ca902d6282851911a2249c108891e81671d8c72840b1819a2bea057c61114820eda056c32d0706278c5578bf0815319cc01d409b85863a02048c5970aee175201ec097007a06c404d813f07de3e2a042cb211c7e300441887cc80cf083437c802f09ba0cc478989d70eba0c84578834080b300bc275802a807701a42958a08805f00a401d835714a200ba014c03b00b21e1408783310a4e00a455f8f790412083403089b3012e0c5c0c283fd1919018603181b1027d00a602c852700761e1408783310052387c0d88315136500ee02c8785021e0cc4341875f0076149c55f84f9005216740d88b3c807701640878bdb06620c840f986830ebe00bc01d85dd0ed218fc31183ef16fe2e04280857d1516016419886830ebe00ec0878bdb0c7e1da42ee832103e600bc2f8862307de2dfc294811d01d202bc4f8403b8076016419886830e961d742948abf03ea336a01dc02f00b2043c5ed80af022900be02c83310f0a043c56480070076034c03088a7006e25e404289730122149c033802f18321a0c23b89850eba1d2c5be897f1ad60d42033c00700cd00be1ab800700b200ec1988785021e2b2403088a712f202442938567026a14040428973005e0174069804707fa02a427f857d176a1f3c2d689870912124c4eb8983059e02e2054c5270076034c2b385011e990246003805906621e140878ac900c2229c0428973007625e402e80d3027e024470f81790412083404b83fd03622dfc28985671e99024608783310d062f6c3af83fd16fd021601d8037006a017408780070662303c294808512fe3b9c338885513be02cc2168b3d0e36119c25b81aa810b0cc402e8c0f007600dc5998529006a011c08785dd010a1a0c190875f03e62dfc1f78962810b01741988e1f13be05e40f98209049e025c31d80b516be1092030c059000e011c3c2810f06620bbc5c384c712a207cc106806100d2303c2948a151366277c08487dd016a0fbc2bf8671049e10b4305860280c3001c02c803b12f20cc45c3820d03e61e1426382ef01a6011c087897307fa2dfc27f85010a4e15f42b38031183226145be897f0ec601bc3b085db0c46021454c403b86621e140878ac9000e00ec45382ef170e2544056820d0a520ff4030403b800e1e1408783310032017409b813d0a02149c294897312f200ec0458091041226cc59e82db0516091412681cd03d218ec4bf83d1099a0bfc68880c28077001c087833100ba04f44bc852912e6149c01d806795ae289a01dc0070662043c03382eb0ebe017409e897901d614a429381370f0a0ff427f817b168e025c05480b100760c82058c0470fee0cc418a8ccd1489019e003810f0662017409e897901d6)) (q (ReplayFast.packedGroup 6 0x1db45398f0701661894516816f0bca006c1b0804f009603f427180c5054e0a941cf8423090d03166b6822b1026397c1f3404f8c9628b400d80b30bca1cf40fc8a730eda1894783825b023a0d841b2816f03f2192c3b680c5009e10d441e812b820602f452440c58eda05346b688c105f604ac409404f947e028402780c510de0fca062caf50b6902d602280c480370d6405985e30bca1cd439e85db03f2192c51686430eda3c1c12d811d14920be4095801b1e6e204441c81030096152c3b68a4902560be40e68025016a0f6c203ca17069e260a1edc3db07db30bc4f743db869e35c44b940b58eda0f6c13d80b486b302cc39a864306b22f4450643598c9628b4321823112fe0d641f4c23312c90f6e32e822b0e0a1c2c0508459029e1a94432882287ab3cdc1f343cd9b9a0ed64bd834b12c10ebe10f802484b72f3c12d439b80de1d8c2c886b3145e19b425487210af215dc39587130e9e22ca1c6ce3f10e9096e12d838d11de2364466838d0be223bc46c80b3164638fc39a85e30766294c23c438d97e62e646bd437d825637b212dc64311d1072612d80248163398c77b80b1052e072410c436781da36e2169c0fb11ad024e6c180931a3d015602a82ac858f3ae452c8bf285171ac401242618952199c430417781f635ea0b0c66f07ed02ae2c887c10f3202ac0b08579058e238c3548177168607b44728bfb095216ec46e8dc10a061d3c3a183f70c92187c4744161862a16443cc8caf11d2238c13084a911ba058463442618b221e6465780ab15b21d0c395828b112a167c3f489df0ba902ae3cc859106fa32bc05586a90dc22b643a387430d1e37043f382910b3e0a2c04b889513cd02ae1be86fb01561d0c1b3880e815716443cc837d195e02ac3f287e90e2e1c3c471826118d102ae2c8879906fa32bc2be859b0b2e167c47284fd0d72238c25d80ab0d461c5c145895d10122372145c8e3190a2d62055c4a30fce1c9c53183a913be0a2c44a85d905a614bc20e80ab08e90df616387990b220df461788e286fb234c3bf8235846a00921b3c31511d90d16172835913b10b1e2bb837c84c30e3c46a88e904c225740b088dc84c323a45ce88ce82c309841c7816111a9098616388ef04c208c446b87990a3e1dfc3f4857d1516238a0b0c2c711de058411888d711b2275c04c88c884c3098447782c782c2192446c840284c305842ee86490efe1f04023830311b21e6411888d711c614641e8861f11ca166c4d88d110bfa0f543f2835703a6075c36486211126236a0cac3f1063505863bf86a318aa23541b388ef032a1d543a287a10f4628ac27e838d11d2058435e802482c31e843d184fd02c2235c01282c70e4e2f4c251416188a6233c3c788d90f5e1a5c0128d4b0f6205842518e39152a0d120b0c72714c61eac0b08260871b13b41c5c6b50c1906563bf8c5511aa0d9c477878f16a2259c3968a7f11ae39541ab89670f1e1a8c46c81cf03da233c27687af074623a434f8697004a298c6a587b1095e06542ac843886cf1dfc62a88d5062a0d9a1bec57909f90d9e3cc81cf03da233c2768b9d11d10b26164802486ab1b742cd892286a71aa435c82d486a31e24774836717ed0d36362802486831644657433f86d220ba19ec7d700490c7e14e831e864326643b0431f8e560c7635b802486371da45d3428d89520a3218ac6bb00490c4e04b84af060b298c01242ff8cde0f320f3c67103ce359a174c25f0e5509be3b1826e85cf12a442d41e383c6009216bc015001a004c1e242cf80e223a2165c8e500e22792160c1e700490afe3b48b8c855b30245ca429b8b0e3b12146c4e105e10a2608787430e960cbc7988b07142a01944f1427f8aaa38b213ec1cd18fe0092137c06f0cad09b66ae802484cb084c106884884c71dd41f88ddd1e01098671c834484bf0b1c012424b93ae1fa211ac6e115be08d211fc349004908e62b68df8846b1aac5634233869a0092064c28b0fcd00ee336876300de164429584a90f7e1cac39085770af20a3467e84e11e8a1b8422a85e905e209b406482d3012e00ec2ce83fe819319b40448bc30b522a3c27884f309de04e43b080c9184d0386254866701c108c61a78024845b0afc01242259746325a10fc349069e25aa0d3cd190c3d06560ca81a7085d080e26984bf097a207a100c2871b4d07de14181fe83df1dfc3be894483db259c3bd86a30e460af46f341cf92ce1dec35186691bf62abc39141cb94960d344a941c7895228920e2c6c10049070e4f28021128506e63ca88f08353148c06b80e51d590096012892482fb1bec54e86730e4505e634c864f1c6905de36e89a082cf31b44088f591cf2291a0a7cadb1f4905361cf800e8297206c7c88fb306c61e9a012c025185e24520a3c07101d104de6e98136828b0d945c2413b8d22181430089210e0504d62be8808826310f4517412f8a323352096c7731495008e3c5878d0825006e00d8023045104ae1748f7480a31c14028870281ff03e47bb40c5853a08aa05ac8390552087c217810301fe0c42059c76d0c962a0a056c4a90a560bc204ec06f016500f625d852b0116019401e8d9d0281009604e8925004a140428e8515016902760128925013a0bec16f891706963354498409d81d6249202cc177012d0156106866b0159014605382ac804b0094497805100aa) (ReplayFast.packedGroup 6 0x16443cc86a905221fac3f2874f0d1e0d0c18981ef0efe248c055820300e200fc4b94313867625e2148c6a90dc216442cf83050b3e1aa43cc85910b7612bc40780970e8e1d0c63241ef83de165c2cf85910f32096c1488f670d7211aa148c5910f32167c3548487101e1d1c3a1868f0fce0a4418944878d5216442cf85bb060907be2c887990fca30bc0f743b18aee15e47b341a98b221ae42bc872704a22f740648b4683473d944c241418552146a092c937128634c44a6407d895201f2079c9a30195035e5998944819b14a4034867313aa1e041fc80cd0b422382047c08f0352035c0e98141034603cc1d881248347068c3868bc48907078456544758a5203363c080cc883f1bdc20f422584660892089c0dd17462e14542804d04f60dea065c1130466032a22ec52b00d21172065c0cb1435095601484dd0a5601a42608d32841f083c12a85ea88e708cc13c44718a2a03ac69340cb88e2032c5f644718ae627c20aec57502b909e65ce88b082830504382827904f6314a0dac1b513fd04ee1e58d090275057e3fd815e88db2c843c487cd14d214d441841cf8f32073a1adc31d137909de1ad827683cf08b40f340cd8cd601a406687fd1585046e2428dd5023638844d5841288d7128c18241cf887a0c540e7445f854225721cbc77f072d1176754803d807a025a22dc61105cd11663d88b0d0f6a1e2c39782f888af07841038248889f128c4cf40af859a19bc196806d015d112e11f8224889332dc34484478c4e3ce4011444191de01c44f744378c9a37da21ac8dd00e226d2216c63f0bba17e43da87af08b6008a051c1d703a6076c2ee863f008e0b8c4ca881110b2226c426842d07420e8c74880a31ce910b672e842983ee1882167c015059d08d63708417054a1c9c25787a10df61f9c11a835707220e841d186d5014620cc4aa800f1269109e3378f44884b1d8c35f857915b1108e2bb8cfc840724dc4a1807111a5031606289e8818734a42ff8b7b0bfa1a6c06185e10405107e03b8274859f004c0068837117d098e2ee8262818b0b3c4bf4025818a009217fc2ff0049079e0f3802480a7014c01240c18182009204dc09b004910764ee802488372a3401244178f560092205ca750049101e7438024880b2d3c01243db94f200921eac92d00490f365408024876b1c7c01243a595ca00921cfc49500490e6e5aa8024871b2bdc012437d931e00921bac7f300490dae52f8024851f0a3c0124359999a00921a7ce4d00490d2651a8024863f2bb401242e595c20092162ca9b0049095e12b802484ab0954012426784ce0092134c26900490ade15b8024856b0ad401242b385660092139c27300490b0e357802484b30964012427584ea009203ac07500490aa63618024854b1aac012427184e200920efc1df004907ae0f5802484d709ac01242a185860092142c2c50049096e3be88ae845714647b64229877216620e5c02503960b641a489828447177456e421f85321bca0f2c2e51471072e1d289ec82a7118c573414f85b2260a0a0c285050e314a09fc1e5004904ae0178907105623da07ec937005e23e2063c5811a7e349c0a985b0816735e4477404f809e2e646178979185e08da027c76d00360c0c3c78d6903f233a41b588cd0f1e38fc3d787b10cfa15d4421403b8d6628bc01d855518e625e200dc25b0036137408e81f90c961db478382a4809704fc0638140803702cc027864b03f2006c11582a702060a84154822900961db47838a7302de03f41ea401b809e006c12d811d03f2192c3b6812b0c4a0d643858405029e35047ca412b8166013c1538223004a04ac0e58984825700940598a4b043d040e01289fb069e25ea059c04f0036096c08e81f90c961db402580b30c4a29cc39e816f02560dd4245883d06fa0fc408180bd063d0df602581f90c961db4539816f06b2189412d811d00360dd41508437110e02cc2f18f0706fa1c0c34e838c86fb1c0424c84570f590dd61ac87050e161a7420284991a82053a1acc2a908910c7e202870b0446291a095c25b0c9607e408e804f00961db4539816f01661cf4115848b107a04ac3b6864b03f2013c11582a1009629cc0b782a907ce08a478380fd1e6d02d64e38024809f013c1ff80b5132e096c08e81f90eda0a9605985e505ba0be452481d506f90536254866d0e5502d61ba80b30bba02d2062c6af0d86360205ac0c5016a05344f440c5803607e4325876d0dba3cac05986250e6a138c3e580c513e102d63b6864b03f2383400d825b004a1adc0a689b50a5612a4336842b016a1caa0a6c0b3018b0f04236404f87fe006c12d81f90c961db402789fb142e38344e0852b0952190c506866d13de10ac0a68045130a08ac062831e829b184428284bb1c1a270429584a905ce19b42aa8c1c818b006c36e804b06ca286a027c04f05b2101c012404f83f21db40278e45018a33a41da864b1c1a25cc1a58958818b0f3400d864b018a07e41cd864312fd031600d825b0b220b9c2aa8c47069637344af404f809e27f400d81f90c961db470689c30c860e6c507404f809e006c2c881f90c961db432180c5145e05345528e0d136a12a42ef414d803616446528a2e818b30bc4f4404f985e279200dc1f90c9629cc00d850b01661cf43b6825b023a147c31283f310e620fc095404b8c9628b200dc1f90c96)))) (q (q (q (ReplayFast.packedGroup 6 0x1844254831d05d105ee4da89ed001a27bc3c48611095209842f3817b0bb20b9c2ea85010a4a3ae42be89e514920bec4a1873f0df224320bdc00d185627ba0bac175046e05d40ac865b095a18ec2b3851501d62a645d883cb04f905de11f895e82eb3adc06541598cb6195410e8a0b02b200345068c4d1ec10566065865502b23adc5064159828a05620b0c00d13810516065839d1a321b62096c2dd025a2962064c23f12b22b3c52c84cf13690316196868081632e8c4ac40ab87ca09b202cc4411309012e4a189451052234a01dc2570d1d0036118804b0b2200ec2bb8a2f001a032c02c8075986225e202cc0e9028e05144a1404b809600340658591007615dc51780ab062a02c402c404b8076012c00685910aee01d418a80b18b2200ec2bb8a2f02c101d60658a2f015603a44bc897b1ce225ca025c03b0b2a13143c2804b058e043c29384f88097047401d85770b2a1e7426285530b2201d42e98175009501d600680cb0b2200ec2bb8a2f0156149402cc0c5028e2c6c4b9404b8ba6273c0db403b801a032c1188353007501261918325042a016201dc59104620d0c118804b001a032c0a3859100920b54251803b00ea23e433482e480eb08c4025800d019611cc0554049801a032c1188591009600ec02480c5028e02ac36f83b5074a0322025c03b046200340658591145e1d8c35985e709da15e44a3804907ed00ee00680cb046216440588a2f0ec61acc4a3803b1a32264c35089050cde01d421386ad029a08ec0f0823d089a0a7415d8a85058e14ac270804a8077164400680cb145e15544bc80eb0076328c0bb40b182f61aa411880b102c3164422f816082f702c4254800d019608c42c882d50d72284c33981618466003406580ab0b220c4c0a380c992a62e7447c40b18462003406580c50b2208c400680cb01620b5435c84a3142619dc10e8147015603244b940b1801a032c05580c5028e02c44b98677043a0326075851907a208cc617895317460b1c55380fc818b25e44c980e91b5622a2058c00d019602ac7cf83fd028e25cc1e880b1158a23e2058c59105ca1aa42c880b105421c8a058c4af09120034065851907a21e6c35485910dc6103404b83f112f6167405885550b8e13dc086817701be136a058c7bf0e861d2427a8527163605da055c97f028e27a2024c59100910246624894280eb1aa422285e90ec60582024c4a90cce115200acba311ed003611887990b22012418a800d0af210942518bdd04a201d40d480c902f62d1c2cd86c90d46138404b872b07fe02ac0628015191e0cdc01f809100e205fa048c31301620d7201fc8f900e2241200ac63b018a06d42ee8c430f8200544bc897b134e187a00acadd059500360f78799062a012401f859119fa00540068013059e146c1e183c503fa15f42cd859f1ece0244657880f1f621d0c1118d770ca63c041014223895203243e34203807e1e6418a81ef0a36003400a8013012216446578fb1078a0f246b28bbb1a5e12746bb4091862a07f42cf85910b76024401f81ef009233f41678013002a00341e183c503fa167c2dd85910f320c5410180c90f8e35dc28d859b09663d9a064c6e901921c9a101c1fd0b760c542cf85910fbe0c120fec03f03de146c0fe877f084507f603a87990b22248c01f81ef062a146c006801500260f141e483c3078e33f416780490fca13d437483b1051a13846bb82f10c92098c38a8e6d1f6101d618a80490f32164403a41ef862a01243cc85910b2e15dc03ac5d3139e12444074049862a16443cc80490b7232bc2df859b00ea02ac29780c502fe01c41a1417f92f2039418081d7083623e203ac0490b2216fc2cf807501231a8c18240758466164402485b90f3232bc2df85c30b2e167c2cd803f062602444fa8f6703de258437482df05f2025c0eb8075120e02d43f640918b220c4c024852b0afa3c0452a4049807e1e642c889230092128c25784a90b8e32bc10180910a4e2054621824b03fa1f9436487110dd2203c04b874902fe154c7b382231f6107f62c8874303f9092e3cc87e90fd61d0c3888ad884071dfc12540918b221e6402485c70b9a0244364825b04b902462c887990092171c657892309520ff4251803f012225fc67e89731206177456e832b12f502463cc85911246012425483fd0b8e128c01f82cf065601242c885c70b9a0972024c799009216443f4877f007e080c2ea80910af2108c28d42038f3201242c887e90e8617240fec31515b101262c8803f06820e4414885d5031206c44bc80ab0f321644491826712fe18fc2ee876912de02641ab850101be0e641c78203024604a407c81ef12f61b24292862112e60c1c02481fc873333e405543918682164401f839100e20b1c29381b107321752211cc2f11710e462c8834384660c4a1a0c59107220c4c01f834300e20b1c29383410733155462383b086831e642c8834086871e642c8803f05220d062ea848f13be1f8418a8726852315dc2bc8cfc84cf00fc3cc859106821094211403f8f32164437086a905221f943a787430d1e2b6401f85c704ce1c9a0dac43512e500fe370859105221fac01f81b513a500fe3cc85910522248c37086a90fd61f943a7868f06860c4c0f78f1f0efe17dc17884a9007e20541f8850309120e640c1874315b215543248ac101a6381409c403f8dc2) (ReplayFast.packedGroup 6 0x26643b084c907b622b2043c03101961dec0078087149a02142f381f50cc6257c0688a1d115a2dac309841908ae0a7424089431d7a09a42f540d192be00fc00785e70062032c3bd899309921d841778948810f00c406586eb010a003c2f381f5007e1dec4c9862d040e08344568943010e146c264876105e60222043c6630bce232c1f084671cd2184a039c03100e6032a042c0310196021c04289ef00e716240394085810e0e7401880cb001e00fc04d814f010a241405bc9931199028e4c9887c8137252c1aa83fa810b003c1ce808506d6053a042c09b1286003c4c9833d0109026e00789b50bce00c4065839d1456050c106814f0d92196433285e7058210145b58ceb005a1a446d68248810f26d428f803101961dec007839d010e241404d814f09261964160840502762daa04dc00f010e0dac4824087936a003c2f3809b010e028c276831d07ed028e1ce8d6f029d026e01880cb073a1b243518f93029d021e5c9800f073a0a74153814f063a13b40a98724807f003c2f3803101960e743a2806f0f421e943d183130a361f5401f85d7166e13b460386b503e6052457389b5039a118c392829d045e241432f822680ff0aa4465403f873a00c406587a506261b740a787d5001e01bc4f7895f132605544a18143119a2412007c00f120a27a44c981d70a9a11cc4f7400f93d200fc47180310196264c1ce800f0c7e021c05b814f013601fc4a1409b85421774198802f014622b402e813f048a026c0f98a43136902de4f4800f0c7e264c20189ef1f22232451940a38efe0cc40ef82ed040a341477d8406810f0e7405b814f014600c406583310efe0bbc18781071e26257c192806306ae021a05bc63f0062032c1ce80b712860c3c4af83130fe20ca436e40b7932601fe21f895f080601ae11989ee801f00fc47189e90062032c1ce80671286003c05d806b00fd003e01f88e313d200c4065806712860e7405b814f054219a45b4800f115a017409f8a49049202f41b640b7807e238c05b89e880ff053c007c0310196264c0e789ef02aa003c61b895f06ae158c223807e816f00c40658067014701ac4a1409f854219a40294089887e257a042c87d13dd019e3bd8331041a019c73b808900c60d641cf88ac80d7264c0a5403f93d200c4065803f13de01ac3f8807384660cea035c9ef073a053c11989ef0062032c4c9839d12be0c4c2c481a5074632dc5258d4d04ed00fe01f89e88063028c01889e9007e03a2018c031010a264c051878919962fda018c993014600c4035808506ca01cc454851102f636aa042c09f01461e245e88084813f264c1a880a2810b264c05185f1010a264c051803100d6296c04f83690f3e2a1204fc39d029e00c40d083a306be257c05180310132264c03589050f8222a42888dab02f612a4337831d05820a841ba872511fa09d40e48c22810b1e243b3808480d70d446d78e490ff611fc1d1403181f6027c1ce80b7029e1f0403589051326296c4a1833101a20d5c01882ac81a30e7405b814f0f8201ac48289930c76296c4a18331002e0e8414e8bf9115a041c0188ad6813f264c04f8a5b1285027e1ce80fb016e053c2f880a30f121d9c4c987af06a21a443d880d1013e11b4175835706d21a84482879f05fe02644e540d181f6028c3b383a106be257c1d387890f62264c1a887af060602dc2f886a11c7e055c315890510621cf4170884f0852034205bc0a30f12264c3d78a5b06a2250c05b833f074102de051869d0d2a1e243b38993054e0aac37f89050f9631d401740a393de28cc1ce833906261f044f78797073a0ce4189835f13de2c5405b8d75120a028c07440b786be1e544c981be81470e7419c8313162a34b419e409f873a0c4c4af87950f621f043d488070df60d7c3b3899301d217c42364031863e01a4018407d8dba1e940a68397016901e636e80ca809b011c3c782df199100fe038899300e2011c224804d0a4636ac1ce809f0d32053c01f86970d3e32dc344830105f20454586889b0046104c090863f00f214d41d387cb053a01f4065409f8892027c16c8dd11695027e04f804d0a221ebc3c387890f1e032c1aa80b712c20d5c1c7811f128901e603c86da813f1ebc39c82fb01aa1a24216403f83ae0e7401f80470bea32dc2f986970d3e1a440268dab09521bec0e981db03ae01c42888993054219cc22f87250dba1b24065878906a228443e68c010f960da446d85350c420602026c0a3077605e406e830103ae065c5c283a70252013413d809f0f3d028e5d08e330e721ebc58682e11d6632dc0eb81db05ee1a241dc85330a6a028c065835114d2057c23f40a38e721ebc0eb8691073a2d2c0a782dd1d661f0436e80a30ef61a8c2058235082e1c9c2518d2e82ff166c065417b920a27944a183f918dd05d63ac8bc0818f155c063415993c60ea4257872a828b14942ca82f081c307ac3094083842e1a3a035c1590196196c325865f028a18ec0ba898312f225cc035851519b226144c087631c8604c41e581cd0aaa36ea035c983043a003425481a302fe05ec1fc85250106038421583e107ca01ac67e85950ba105ee4c1800d130a05ec4bc417f930a25e44c189d502f736cc4bd41758c76032c32f864b0cb605640ba817b02fe3134256417f8c76032c32f864b0cb605640ba817b001a05fc62689c082ff)) (q (ReplayFast.packedGroup 6 0x28bc436897e839307240758080839f140428285d302fe25ea0e4c2fb05be254c0e48233130907264b788cc836b01ec0da41c1827e065a0dfc30105f203b4170881e837b17b40bc80cb0c7205fc1fd41b7820e067a0dac0cb043e067a0d4c7430e96272c0ac8096834f3acc2a688df10e2074c11441a5854a0c120cac6c9032a050a0d0c7c10ce9032e3f280ca833f1fa406541978fce032a0c8c7eb019506062cf80ca82f7134406541798dd6032a0b5c3930195057e1c480ca82bb0e1c0654159872a032a0abc6ef019505561bf80ca82a70e1406541498dd2032a0a3c6e10195050e35180ca82831f8c065413f871e032a09dc7f9019504ce3bd80ca82431e8c065411f8f42032a08ac77d0195044e3bf80ca820f1e94065403d89c200f2082c2dd14ad03a63ba81a681cf1dd430f40e380e60dda070c3ad02b102be00380ae81b301f413240d58ed619fa068c77515b90236290808c80931be402440cf8eea10da05fc52b051902f63c487cc816f1ccc07140a783c6083a02ac32d00a9005e3378016814714ac108409b85420e32036c00700d9009618e802481130cbc12940878f021ff2007c147001d021668c800e8103003c4bc407f8f7e08cc2bc82f480fb00bc63784dd07f501ee2cb80ca80e701c4007406b801e01c4163403f8b12032a018c0e701b2207a016ceb1001d00a60238879087610bc23d8811097a14f44c5401d8bca0412007c993005a250c0448993003a00a40168943033e00fc482800f073a2e4c5288df1149230dc14e83611d72073401886450c92053c3cf89b5063a0dd404c806911fa0b14033c6f704e900c60168943005230dc52480e701b229445c98993003a067c01f803101961e943b4800f0be220342f281fb0c421b240358357120a00a40cf802d1286003c01880cb13260e742b6887d0a0e1ed40a780a70d2216cc17f8cc6807f31641b183610e0d00b6014803113260c0c0168905007e0ce411989ef1c8238e46b7856d033e2e4c52884590f6a0a7c0ae816b06f500fe014895f06520e74189803101961fc40168905073a053c1538b93005100b601f802d123900fe014800f066200bc26e803f0eba0b6c3a582ef05da22b40f4805d03ea0bec29680d3027a3a9418c8407048900fe007801d005200c4065877f1e2618a401784dd07fe0cc4191887b064a07cc0788107007d00b601880cb0efe007400782eb071e00b4471830f139611dc198802f07fe398c57d887b03e603c401fc8ad09d604cc4da402d803a0e74016814f043a00a40188993046627bc710807a805b0a8401f800f0cde00c40658029005a019c4718073077a27ba039c6b50fe2301444b40678cde0c3c198801717f222b201fc03101961e9400785e90d4e1b840e4868e805b003c3378031019600a428d802d0fe227bc160898d007338ac471402d801e00c4065838f0f4a1dfc01487e9193215f444b89ef071a122411c4029801e00c406580390f4a00fc01689430efe0e3c014866f0dba32241cb87e9112a165c227851a805300e40168943073a00fc007814f00520b04175825912b500a603989ef003a38844c986450062032c01689430efe00fc10e80390ed2003c7878e3f105a104c21c884f13b600a400c800301ce22b40fb82fb061e1ce439e88e30f5e188410081910dfe0e9a014c84b043a1da42f88993132a077417d81bd03823ae4311802904aa2882016c07313de0e7401f801d001e00c40658993060600b443e814e805b0b0433786dd063a0a841ba845f07aa113c1f5800b005a086c124403f920a00fc4a1801d1326316461b8f2b14920d8c1b080bd1e6e10ca01fc9050062032c01c800f00ce00fc4f74067871e1dfc3d287630b12109470c89b10fd2033c4f0403f8062032c01c838f0efe00743d28769001e264c1ce80b7029e02fc36e89e519121fa42cb851b08a61ad471f8b230766104c33f807d136900e601880cb073a0c4c36e8589150e27ba00ec39d007e053c00e800f00721d8c4f780310196264c43e88cd128605ec7c8890500ce238c2888112807f003c00e86630072011c3b189ef007e17c401880cb13261bec4a5831d1cc20fbc0f686dd0ada067c2858beb1afa1ec43c58e3b08f1007600780390ec627bc01f85e70062032c1ce89b5003a053c27686a30136147c5e9819f14de257c2be8086803b01fc4a1800f00721d8c4f780310196264c00e80810601007601880cb0cb201fc4a18039001e1d8c4f78993010a0bec17082e3119a17c44c98905101a019c637801d004e238c1f78523082102164c980819d722334033890480ff003c01c8763014627ba01cc00f073a01fc0a7803912be292c0e6835a80730e7403f814f001e0214331803f0bce00c4065877b063a0d6c0688ae703c6293c01c407f810a003c01880cb0102257c03f80d181a207ac0f188ad0736232c1e6851a81a3198c463837d02810206042800f149607344638691038a28f44f7407f801e021433185e700fe26641f280e080ff00c4065877b001e179c01f8a4f00fe241432d82a7010a198c04080870d921c1434888c715ce078c01c40878ef6315c31887ef140a250a03fc00f010a198c01f85e70062032c3bd81f500fe035428d8087192a22b4264832101a1035600780850cc60b041be407f801e01fc04240878062032c3bd800f010a179c0fa803f010e) (ReplayFast.packedGroup 6 0x240461b4023890a3dc465d87b50f5e158c2b7802280c300bc295857d0302139c078831700c20564270408b82fe045408380cb02d6067a01ec239130a020401e822511ad00f611c8985008e081c0ec821d01d630bc49b80fd0976141462384d70aaa0f444b9852b00d206d401e81ab1d5100f619881a9011600f20dac113007e00345d287bf04e230e414581b50ca108e6103896f0061076e34c864f06de074c0ed8598845f050c1d241d983c20764488808101d6296411988f683b3081c0f088fb006307642a681d303b638fc759881f0062137a0ecc57503b1051e038810d844e06f2009c1470a4e05fc08a80cb0eae048427c828f0026043423540b981720a3c03d85ce8453050c78a80f4844f15cc61941e183c2081a0a3c11f028e032a110c757019507864368080837b0b1c47741ad8266047c0de4175820e0702079c12101e505ae14c816b012d026609d866703c23d2c04c411982a605ec1968007022606b45208209157a0c8c0ba82ef03fa05fc08c4005827e00120a2c1450b9d02fe1978a96816b0adc05a8181017d081e1038a0d189a27a210fc759023e343c5ca421182fe3232103c20713d1083e3798928840f03ac52c83e8840b01ec0fe41f7828217520fac5d5028a1c9a0f7c6c90036050a0e8c4e113fe025a0e4c1b30c220bc2031c17b0366018c10a83b7059a2abc15c8243047a06040c88d170de63c4408f819e813304cc0a1821503da02620d3c5270302319a0cbc62f01960fea0c9c23f031325ac16f82fb01d627ba0b6c2d102760eda04cc1430276065a024c23f12d61be4197825f0132050c09d8153032e0edc3ac81af00910266003891113520ce413c8a0d05be011c0b6828114962c8c1f381cd01320d6c3a588ea8307054c0bd83b681ff0fb44a7401f800e0cb44778ba3193a14ec4b540038c9e191432d8659141a179c48889c1003e060c477800303e6081c106894f01fe27ec292818905621e0a0c4c749098e07d41e341838cb227043278a0d0cb624444f7864500d2168c617894e800719143278a0d0bce18ec32c89c1055e27ec32d891111de01cc4c28055129e27bc07c85110ed6179c25d80e51aaa2aa47ae83ef07ea18d44358133106a0c2c1ee83731eee000c0c9401f8cb227043278a0d0c8a18ec00f85e7055e029605289fa803f19644e0865b1222193c506801f005a079c4c2401f91de191432d8911041a253c32789a913de118400f415d85be0b744b58a37129d048e07083b6815b02b40c14117839223e2056c0b90d2215540068229015a184410f40ad81721a442aa8c87022e02e41148543001a261409181b30159051636b80b8824702e43488555190e1a442aa800d0245045e05c86910aaa003408b8c8702470c7411d411781721a442aa800d022e321c4f740c585b6031208bc0b90d2215540068227022e321c4774117895202e4348855501be045c108822f0a3a321c00689110952100431d86670cda28340fb8b27028a3d3c0e88189025213541108de8822f02e434885550a3a321c06f84a90a8a15242a38543001a045c14c8293047214940a281891746048c4b580f1068e1d4c27c411781721a442aa8c87001a037c2548a41028a07ba07dc07301f502e60068079030a02e40a481170a8602fc0ae8a710881057603c80b90292061408b8543017e151c00684a9034605740fe814505e214040d38943179e238a0d3c555189e27ec61f88ee822f02e43438116817301e423780b901961d5c090811f002502e60d380b9194a020205cc185030601e42a18191095205740af821505e20af4394842104e602e20d3c6910aaa00343da89fa83070a9408b415d948205741074117801a11bc5388d888027004c16b817f022a13d427f85270322060c1028153022d061618e86910aaa003411d8185137604bc4f4418580f211bc0d3863b1f3e194c79a814303da061447f41a7801a092c03c846f04a2069c06589b7136a15543488db30475069e1258989001a1554348823b08de1a1c0a18d77164e14cc0ed81a684a3048408f8d76849700342aa8691047601e434885551ee2092c1e883cf010209442fd81d3083a14cc2a1854703fa250c3d98a490f1600c2128c6910aaa1eb2125c69104fd08ee4e08a0d13de194c28c83d11bad032e0bf81150195070608981c0841f18442de820f148108e672b89fa846b36ac28c88dc845f097c3944229863a003a113c2d300e2087a111c9110036253a10fcc871309085e031821582be057404b42118ce612a43088a90830b19a409980cb032e16ec0c28970841f05240c84205859e33f2030c0611679080e4f18381075212bc0d0872883fb044c0a9819e83ef321c0f7cac113f507b609987550242047c16b862e83d3097c39141e18cce305a0efc983001a261207ac66701e907760ee88d70102320c4a9823319aa26120eec8d70a3a02020e4c96f039207744c281ef039207744c281df130607f403c41df839207744c2898303be07a40f0897f09da07dc0f681fd8f121ec42b9808083db04cc0a180cb032e03cc0c0817f03da1c820fbc96f03df11f404041ed895212bc25183fb012e33f414a8a3083d307240ee808103be1d144c2896f01d607a446f897e83d3260c71389bc83c325bc46f41df8d2207244c181df063a25fa0efc65503ae32ea0eec0811306003428a8c77087a))) (q (q (ReplayFast.packedGroup 6 0x2364003802b11f50016007801512de0f041df8013000a38ac4d486850696255200fc00f002a001449c87671ed60b741198876801f003c00240158042020411b80150026081c2b688df186600f200ac013000a0054118800500263adc00f404d809a2552010c01301be018405c802080c3004c28a82070142018418180e50ace2e4454c8c9d19020f646e38a0680c301840508005040e004c37d800f018225bc046812481830304050811d002614544f940c18462004c10380610142037c046894e814300143b38207002614543278567066a368c636800f08e203ac6da870909aa2ed439d81690172028418186d310f21f3469b82011162030407e82d2818304ac51b88ce8143081c32780b9002600143b385150ace03ac5da816909b60f2c26a873b0e1236d45be8471066a368c63686d310f21f34100837311a6028449e40b9840e02e40094061840e004c28a864f03ae0d9c03082e301b60bf2030c0130a2a0014103864f1bc2031c69480c307ae06fa009c0c100c227bc4c9801280c308c403040c18182037e66c8004818303040de844b00c1035e364830481830304103802b00c103060608061040e08fc65888b0818301840598c2f013d02ce003823112210186002800f010202cc0f080d703be03ac5248005040e003c47c896f01021d9c49b80fd066214145df8aa912e60f64034815905660824060824d039a19ac17e80611da1035e6178db301f902ce002800f01020b4c66c898501332e8c67940618e720b841718ccb0506236a020c161137d00f60e5803d01022414010808f000a264c3c4820700c201044da406181020ccc002800f0ce601a4030403d804236dc0024021804227bc118808080430014007802115d22442010c20716fa0084002800f153a072c01e80d7013202ca06bc00501320b4a01ec03d000e027e118894e807b0014103898512e624dc07e8315087a01a433983310b0a05f466b824d0d9218fc0f982bf086100860e5820716fa0b74010803d187a02ca01ec00505ba2e841694021800a008400780d7007a0ccc118809f13f611d44e040d7800a00840078a9d01ae07941d740d7840e18fc2ee80050ece003c4c2897312f60c5421e80690ce614a40be86c9063618841f781f310fe0922066c2930341028606b88f48133037c0cc85670a2a358200fc9a901c623ba00ac96f01c60b4a002c01f002a0014103823f17a622c202bc1330bda05e4318401f802a0014103809913de028447780b9000a145c00a82071222015c4a78113003d015e4d485170ace0b746cb8e57033203ac54c8b6307a2074c0b38129031611c402b40a1814202e60eb8030814303ac48880070c6d026611880148127050c12f8098811f241400389428113052419781530226348c0b68089012d015e411888b00ae164c05085ae807b00f44b9408d81ca145432782dd148e0234047406185ba30d417c403d819a25ea018c51501d60eaa00ac0811d62001600a823100090056002817b002a00c40a9832d0232060c1668aaf0302064410f81fc806303fc1038c4d132600c200ac061000a00f411f8014811712bc03d81410592069445c406180c2001401e80228113042c044821905da3cc2011c17b11ea233c0898153065e06cc011407191d606043ac81fc80c3081c0308c41122101860028207007a2414467857301d6313c0ed84430396116c47f403d800a081c015c23f04f100a60c081868047060c1a481810216399c0fe40138062081a002c1d9000a003401e808100e20b1c01f8ba5040e004c0898331005e12ec28284850fa6311c79680eb16b2157c52c82fb1aa6074c40f88b105b619ec784813f041e0702009c081000a30bc0758a591bb1001601e808100e20764103800502fe004c0de802303960a8403c80930a0200a411a4023802600f40408147040d004e10381d9007a001426e802f004626a44a7801300f2052c0e540138a4e05fc01581cb0172004c03081490286025c1fe81a680571374017802a80470014040802300f2089c0e5402389ba00bc293817f0102087401181cb054200a4030808b0ae608ac49e834512b101860d889fe805312a40a2895c8047089c0404005810201c4011807903960434030802f0a0a1dac1138331000a2704034815916b2073406040058a0a12144d4876b0c9e12ec089830307a22efc0748b831cfa0bdc1068563000a25ac07985050c9e0f4473e81d3177e0bdc07487d3090a01c42fc85db0e6a2b4c0b186c9164a1c143818d8305560a8c246802880c3089c015c9a90296253a011c08100e2008c0de82cb00561414030809380e223644bb855d0ade12143e98eb3037e074c40f40618ed6044c038864f0d3228f446a8107027e0bac0ba819f0d9215f4049402b810201c446c81bd11a615cc43e822b0f6a072c21a869108bd008e0408023005e00ac03080e682b31384017833108b90186017850513521dac25d8331022603ac738881b14b227041ab896b00c206da079c6930be614e43a0402b8ae608ac61981cb1e2a117c015822e8047008c4fd894f01e6039e0e580e701730a8429584a901722572079c9a90295039e4e086530a0a065407483a501e60a3a011c573045630cc0e580230c7e08a46d989b6804730cc0e584851d66375401186910d3e117c117816b0a0a039c49e898902b105ae4a2899702b3) (ReplayFast.packedGroup 6 0x2e00f800b0092000c118803500ab02cc4a78c7d075d00d602a88fb00690156003823100a900d600187890d9e1da405e8d2b1c7e3884787803480ab000c3c486cf0ed210c46658c0102e615842ba81990b1e388444740498462023201cc611002a02bc0018203054a038201ac17308d1002e00f800b0396003401a8911189a241201ac0070069002e00a800b1b56237428c88e28017000c0e5801f002a00e44db800b120d011600181cb001a00544e089110017192400540398006007c0e5800d007219240058911025e2412005c00304be00f4308802b01d2026c0b6872303160f2c24484af082a011406c8249065a1bdc14b821b04ea002c03b40398c22005446e88ff01ba026c52482fb095e031449e401f9d62007a01ac003002a0ccc0e5802b059a05b4074803d048e010c03340298006201439d80ce803f08c40d04015846200540c9401383660cbc0a98113003e060c11f82b5050a0d240888012802b00c400a86fb02d6041a00ac00300520ffc01a80150a56116c25480c1184207242a1857a806b125c4f64029802a14ac051803508b612a43088028806b27b4617894c80532a8c05680288063313403f4029857a053200ac029002a0292014c0290062000c003856d18023ac45e980f512be022409d8174806315b400a8401007202440018c43073a00d400181f90036192c5e9856d161a1ec40188a6506221cd439b850b050e0a6c311849f09c6067201ccd6302d600a201acc2f0385005600a8eb113dd005601480030ed214a40b58039065e00543c2810f051206bc4d9875d157e02e402f813d01a600d406180c1183203d201cc4dd08020e746b18eb70063000c3b4864b17a615b43d88b0d0e6a26e400181f914ca0c44311820102de0fcc1bc885f10e500a603680391d72306200ac32f0f0a043c607852900ca2b44093401382a2042c0144003802a0204009804900aa000c037802102d20164075803100d600fc11987bf0aaa296463c8bae80d7065403a4031810203ac09480a1006101660b4808100de008437c8129021a051409080ab024a058c1e58c510786027404384b9099211440758059010a05e4135868e80b302044bd850509ad0126001806b058e026400ac2310007004c18180150092020402a805901d6045c0168093029e31344d4891100060a9c52c82fb074e1cfc0cd818d1aea2c8c1bd8885050e0a0c3858f951f4a146420484d680e32f2c0f88c0a80b3004c00a80550092067a02ac07d00d2052a024c015002601240c9832f000e069407a80eb183205ec0d98183050a01c41a44049802a004c02481930f12001c02a8a7d01e901560d9832f01fa184401e825f0245012611f80490312001c3c48cc101e9012675b8048802b00540408c4d00b10056036801301be038c02a8015189a020a02ac055010615cc75c8bec81c73ac401c40df81f602340408cd9130902360368cd900ff08fc48e406d837a08fc6c740158df208340a0812b002a01b419683fb0e962ad40a380e31d75015e05c817d011900e601c89ee8027055c00980df02ce00fc099806f004205a402b87bf0aee01fa07fc06f00420d3454f40df82ae004c0068167046201d6040814f1a62045a009c15700ea004c07f80930106037c49c88f50236253206fcc2f0107020404180f4802701d407f8157002631344a14013985e020409f8a4102f6004c063407582ae01d407f80850252045c0838611028603f466c894301be1d0c0dc81768287041c0868085032e045a083cc4d01eb264c48288cd13d901d603a89ef010a2614075815d05f501d6042807519b208b40b68943018e0ccc08381f319d205da063ceb91491024e07e809302c1015e0948179023e031c02b4093828601e401e80f4810703f4049816080af020c02b40ed87a603b4554419f810a045a0cbc6110952097c01e872a82c3065c3a28129028601e40b081ec832f04cc094814300f2065a0abc157033e06b2050ca99039a0f2c05041ad82ae00b40d5c081189a26120abc23102ae250c0d4cc4d129d06960a180fd027600f40f44157985e068209fc13302ae04fa0d0c9ef047e2f4c4af419f805a059c08b412d928604b44af4195887a065209fc20b027d015e0d6810d00ad066649c82dd10ed00ae01581ca80c7233447a400580c600120cac26f000902ae055800480fb01f40024011802200120c5c44f000902be0578004830f120c00240a7814e00120bec1eb000905b6160800480ab0154002416b83ce00120b4c1c50009059e19e8004829b05340024025804a00120b1c1e3000904c60988004802f005c002409d813a0012037c06f000905861c58004801f003c4184159801e20320a5c5a3000904160078104828f084c002414587c600120a0c665000904fe5448004825731bc00241298bce0012092c9f70009048646380048233003c1ef410d8cc60012083c8ab000903f6276800481e7003c1b8409b81360012074c3750009039e1fb800481cb372c00240e3943a001206fc34f0009036e007847881b30c7c00240c785860012061c61300090306336800481730f9400240a18c2a0012046c617000901862f48004807b0c74002402b8cde0012010c7630009007e0bd81210409005600286f900aa0cb406c4013800a1994160822d0666093c10b83b6801f17c4002c207001e00544b7801f000a)) (q (ReplayFast.packedGroup 6 0x18aa003c871043a00240188013002a0bec4d4894f05c2001c0ac8027001d001e0178006800708040014013985e004a00acb59002500466988012801f2aa4009400d89b2004a005c6450005002607580128003006c00980eb0002326a002c0010026001400f814e800b000400180130016003c181801b005a001405d8009029e1da40428079003a00341fe802b006226a4488804113f6146425d83f1101232e40128c0a801f0004001801b005a0014004814f010a01e400e83fd001a0044018800f129d00460038527022a0422006c0e9038e026a002c0010026053c00a80d30022003428a80048023000400180130022006c016801501a6053c3b48017010a00741fe802b006226a4488804113f6146425d8ac107e2202429a807110ba2232008c0010006001c00d802d002a053c00c808500f200741fe8031129e0044488401b800206aa00cc0e9006e03ba00ac0010026053c00f80010006004c005814f002a0c0c3b4801b004600640dd8085003a0ff40158031135201044fd851909760fc44048c0b090a00960768032803b001c03c803d016a053200cc0010006004c0058023029e005400b801b06061da40148019004a0ff4042802b003a00c44d4804113f6146425d83f1197220246058485006705c440b4031989a004a00ec01300060ff4015801d1b66241a015c0070a4e0842014c2410025008e00380010026053c00a801b0346077c01188a71dba029c270802900f2073c66a402999b2004a011c001002600940978972802f001c01582a101d20cc400b8053078500560098001029e005400fc00d0a2a31dc09840158026005400d801f006206a4000814f00f200f40f78029004500c60098c2f11e900a625480c10e41007e042801e80470004001814f00f2280c0114025807a030402b401f80260004618401b9d62004a00ac003000e00040a7803d005605b415080e9002a006c1e181c701361c9403c801f00d214ac054818707fe138409c84f3010a068c2e8401f8006010c1f58275088a033200dc007000605b402e803300ce092200ac013000200b44b7847d1309004e00080808023006c020400b823a001e0008007010201cc62681bc800f00040ee400582b604c2000c01f0002002c0098003003e002c0d9800102f600541fe8011000e1bec0028165005200940bf81150a4e13d450f84650eb61d243ab84c508a2039c34380ca8053004404f402582f60054118800f80062704111891113f61b240fc800e800b007c000800b00060ccc012815f155e055436a8357000a08740148a39011d00a600183330ed20be40e68b970489009619981b302f608b41db4007800605ec00a83fd0082001c00e801b129e00344a6401b800607e400d86c9001e00940bf81150a4e088427a402593f600344fc401d839600344884011803e002c0008011003a009449c8062804b1bec61780f4803b000c1998005043a06cc0bd8c4d045a0edc1ab808f1492034c09b4011800600540d9817b07fa00740af8215069200444a6808b095e00c40fa4011800600741ab8c59000e004200ec003002a05ec1fe801d004624f44a6825f004a1b24018857d02fe25142878028806325340a48031128a36cc4a140318a4e069c0e84025807a0644393807b030212bc25188b90062025a011c00303f2006c364819100f605fc0c08025004626fc00789f880470c1425784a3012e008c0078f670063018408f803a804709446bb806100750076003811d004600466178904800f06cc0bd802b0666072c0038bfc801f000c324876907e2143c19380b7061a290c1ab873b026a0642005c0310015001e166817b002a085425780110e5206140fb4001803e0004024800f0006001c367821d0ed200541fe839d04622704111832f047e25ac3ca818f0f96040c2be805a800f08c450b800304be08c43b4801d129e08fc05f896b0f2a001a00ec003009e0eba007c0490002007c001800f0d9e192c3b48f071199003e00187890c961da400a8b21189a38fc600801d137e2694591800f01e6223405e87cb07e205cc2c7401d80061e243b4825f047e0074026812c803b001c05f400b846201b2003c03d0c220d5c1c189e30f9a12bc06b4001803e002c01a8003046200e402a80030c8a1b3c3b480150f12000447f850f07e2332c3ed8625061223d4197884480030054000850f019100060018c4d000e1e2432286cf023a1da400a8d2b0b161634783823f1c423c3c36a841310ce209441d884b0232007449e83f10fb6103c0008100807308c40e580391222000c00a81cb007223fc1f8850f11f622ec3b48789047e23dc56784cb01e500e6001825f007a1844015809b000e0ccc0b68053031612bc20f8246806b000c00a800b09ba269c3b4839d046200d436786451e0e00e448888ff119e02f41f88db10fb60344365862501f203dc2f2828303fe0144426869d087100e60018015001613744d380350ed208c432286cf007206f44e083f10fb62c2431280f101f20d5c0f98095129d00e6001800b006a00543b486450d9e3c1c3c48d2b0b16388478784131096007401c8003002a13744d3832d047e211405888dc8073000c469893d01ba324c068401d80061da408281fb003900d6001801f002a002c26e89a70396011401a88ff11f6300459080d50ac215d406d4035803e00ac01c80c70095) (q (ReplayFast.packedGroup 1 0x8cc3df85550aee002400a8a5905f60734677873f01ca0f2c0064003800200140058047000e0024018801505f626a448881d50e7a26546ba8d4f0006) (ReplayFast.packedGroup 0 0x3000200b40028011007e03fc037802102d2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2479316 : (runProg 6 (evenMask 217) (s2479316,get4 s2479316 0) p2479316).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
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
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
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
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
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
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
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
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h3 h14 h22 h26 h28 h58 h60 h64 h94 h106 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u90 := (R u26 Z1288 26)
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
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
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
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
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2479316 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3306,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z940 u3 3),Z4148,(R Z940 u3 3),(R Z940 u3 3)⟩,Z1818,Z2573⟩,⟨⟨(R u7 Z315 7),Z3689,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u7 Z1145 7),(R u101 (R u71 Z1988 71) 101),(R u37 Z2712 37)⟩,⟨⟨(R Z514 u3 3),Z3988,(R Z514 u3 3),(R Z514 u3 3)⟩,(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),Z2223,Z2875⟩,⟨⟨(R u71 Z746 71),Z4074,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1584,Z2385,(R u121 Z3039 121)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3351,(R u1 Z41 1),(R u1 Z41 1)⟩,Z973,Z1864,(R Z2616 u179 179)⟩,⟨⟨(R u7 Z341 7),Z3825,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1189,Z2050,(R Z2776 u22 22)⟩,⟨⟨Z559,(R Z4006 u22 22),Z559,Z559⟩,Z1388,(R u60 Z2242 60),Z2906⟩,⟨⟨Z775,Z4092,Z775,Z775⟩,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2420,(R u121 Z3142 121)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3443,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1012,(R u101 Z1890 101),Z2650⟩,⟨⟨(R u1 Z396 1),Z3924,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1220,(R u57 Z2076 57),Z2797⟩,⟨⟨Z598,Z4040,Z598,Z598⟩,(R (R Z1472 u30 30) u157 157),(R Z2299 u173 173),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨⟨(R u1 Z821 1),Z4112,(R u1 Z821 1),(R u1 Z821 1)⟩,(R u37 (R u1 Z1678 1) 37),Z2467,Z3211⟩⟩,⟨⟨⟨Z183,Z3613,Z183,Z183⟩,(R Z1072 u69 69),(R u37 Z1915 37),Z2674⟩,⟨⟨(R u26 Z454 26),Z3950,(R u26 Z454 26),(R u26 Z454 26)⟩,(R u57 (R u26 Z1244 26) 57),Z2185,Z2834⟩,⟨⟨Z705,Z4057,Z705,Z705⟩,Z1558,(R u14 Z2339 14),(R u121 Z2945 121)⟩,⟨⟨Z894,Z4130,Z894,Z894⟩,Z1750,(R u57 Z2497 57),Z3255⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3315 u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z948,Z4153,Z948,Z948⟩,Z1831,Z2586⟩,⟨⟨(R u71 Z320 71),Z3750,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u71 Z1158 71),Z2011,(R u101 Z2738 101)⟩,⟨⟨Z523,Z3992,Z523,Z523⟩,Z1358,Z2228,(R (R Z2883 u64 64) u184 184)⟩,⟨⟨Z758,Z4079,Z758,Z758⟩,Z1589,Z2392,(R u57 Z3106 57)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3372,(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R Z994 u28 28) u148 148),Z1868,Z2627⟩,⟨⟨(R u71 Z362 71),Z3896,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1201,Z2054,Z2781⟩,⟨⟨(R (R Z572 u28 28) u140 140),(R Z4010 u22 22),(R (R Z572 u28 28) u140 140),(R (R Z572 u28 28) u140 140)⟩,Z1392,Z2258,Z2910⟩,⟨⟨Z790,Z4099,Z790,Z790⟩,(R u94 Z1634 94),Z2434,Z3158⟩⟩,⟨⟨⟨Z156,Z3489,Z156,Z156⟩,Z1019,(R u101 Z1896 101),(R u60 Z2655 60)⟩,⟨⟨(R u65 Z421 65),Z3932,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1224,(R u121 Z2109 121),Z2806⟩,⟨⟨(R Z625 u5 5),Z4044,(R Z625 u5 5),(R Z625 u5 5)⟩,(R u94 Z1528 94),(R u101 Z2311 101),(R u121 Z2933 121)⟩,⟨⟨(R u65 Z849 65),Z4116,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u101 (R u65 Z1704 65) 101),Z2474,Z3231⟩⟩,⟨⟨⟨Z187,Z3641,Z187,Z187⟩,Z1106,(R u101 Z1936 101),Z2680⟩,⟨⟨(R u14 Z458 14),Z3954,(R u14 Z458 14),(R u14 Z458 14)⟩,(R u57 Z1251 57),(R Z2194 u171 171),Z2841⟩,⟨⟨(R u7 Z714 7),Z4061,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1563,Z2343,(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨Z906,(R Z4134 u106 106),Z906,Z906⟩,(R Z1759 u106 106),(R u121 Z2519 121),Z3260⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3319,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z956,Z4158,Z956,Z956⟩,(R Z1842 u164 164),Z2590⟩,⟨⟨(R u71 Z330 71),Z3756,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u71 Z1169 71),Z2026,Z2753⟩,⟨⟨Z531,Z3997,Z531,Z531⟩,(R (R Z1365 u28 28) u155 155),(R u60 Z2233 60),Z2888⟩,⟨⟨Z764,Z4083,Z764,Z764⟩,Z1594,Z2406,(R u57 Z3116 57)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3385,(R u65 Z67 65),(R u65 Z67 65)⟩,Z999,(R u37 Z1874 37),Z2642⟩,⟨⟨(R u71 Z367 71),Z3908,(R u71 Z367 71),(R u71 Z367 71)⟩,(R Z1206 u22 22),Z2058,Z2788⟩,⟨⟨Z579,(R Z4015 u22 22),Z579,Z579⟩,Z1428,(R (R Z2275 u106 106) u124 124),(R u57 Z2921 57)⟩,⟨⟨Z802,Z4103,Z802,Z802⟩,(R u94 Z1644 94),(R (R Z2458 u64 64) u176 176),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩⟩,⟨⟨⟨Z161,Z3505,Z161,Z161⟩,Z1023,(R u101 (R Z1904 u69 69) 101),Z2659⟩,⟨⟨Z436,(R Z3941 u22 22),Z436,Z436⟩,Z1228,Z2135,Z2813⟩,⟨⟨(R (R Z650 u69 69) u78 78),Z4049,(R (R Z650 u69 69) u78 78),(R (R Z650 u69 69) u78 78)⟩,(R u94 (R (R Z1547 u78 78) u90 90) 94),(R u101 Z2320 101),(R u121 Z2937 121)⟩,⟨⟨Z868,Z4120,Z868,Z868⟩,Z1726,Z2483,(R (R Z3235 u64 64) u191 191)⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u22 22),Z3649,(R (R Z270 u5 5) u22 22),(R (R Z270 u5 5) u22 22)⟩,(R u94 Z1120 94),(R u101 Z1940 101),Z2689⟩,⟨⟨Z493,Z3959,Z493,Z493⟩,(R u121 Z1279 121),Z2213,Z2853⟩,⟨⟨(R u7 Z723 7),Z4066,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1569,(R u14 Z2347 14),(R u57 Z3011 57)⟩,⟨⟨(R Z916 u90 90),(R Z4139 u106 106),(R Z916 u90 90),(R Z916 u90 90)⟩,Z1773,Z2541,Z3292⟩⟩⟩,⟨⟨⟨⟨Z35,Z3324,Z35,Z35⟩,⟨Z966,Z4164,Z966,Z966⟩,Z1848,Z2594⟩,⟨⟨Z334,Z3820,Z334,Z334⟩,(R u71 Z1175 71),Z2033,Z2764⟩,⟨⟨Z541,(R Z4002 u22 22),Z541,Z541⟩,Z1381,(R u60 Z2237 60),Z2896⟩,⟨⟨(R u14 Z771 14),Z4088,(R u14 Z771 14),(R u14 Z771 14)⟩,Z1600,Z2412,(R u121 Z3132 121)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3424,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1006,(R u37 Z1883 37),Z2646⟩,⟨⟨Z386,Z3916,Z386,Z386⟩,Z1213,Z2064,Z2793⟩,⟨⟨Z594,Z4036,Z594,Z594⟩,Z1447,(R u37 Z2284 37),(R u57 Z2925 57)⟩,⟨⟨(R Z808 u78 78),Z4107,(R Z808 u78 78),(R Z808 u78 78)⟩,Z1659,Z2462,(R u94 Z3193 94)⟩⟩,⟨⟨⟨Z179,Z3547,Z179,Z179⟩,Z1054,(R u37 Z1908 37),(R u60 Z2664 60)⟩,⟨⟨(R u26 (R u14 Z446 14) 26),Z3946,(R u26 (R u14 Z446 14) 26),(R u26 (R u14 Z446 14) 26)⟩,Z1233,(R (R Z2142 u58 58) u170 170),Z2824⟩,⟨⟨(R (R (R u14 Z673 14) u30 30) u142 142),Z4053,(R (R (R u14 Z673 14) u30 30) u142 142),(R (R (R u14 Z673 14) u30 30) u142 142)⟩,Z1554,Z2332,(R u121 Z2941 121)⟩,⟨⟨Z880,Z4124,Z880,Z880⟩,Z1732,Z2487,Z3246⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u78 78),Z3665,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,(R u7 Z1135 7),(R u37 (R u7 Z1962 7) 37),(R Z2698 u124 124)⟩,⟨⟨Z503,Z3984,Z503,Z503⟩,(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),Z2219,Z2858⟩,⟨⟨(R u71 Z739 71),(R Z4070 u106 106),(R u71 Z739 71),(R u71 Z739 71)⟩,Z1577,Z2369,(R u57 Z3015 57)⟩,⟨⟨Z926,Z4143,Z926,Z926⟩,Z1799,(R (R Z2562 u58 58) u178 178),Z3299⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3310,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z944,Z4149,Z944,Z944⟩,Z1819,Z2577⟩,⟨⟨(R u7 Z316 7),Z3690,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u7 Z1146 7),(R u101 (R u71 Z1997 71) 101),(R u37 Z2714 37)⟩,⟨⟨(R Z515 u3 3),Z3989,(R Z515 u3 3),(R Z515 u3 3)⟩,Z1341,Z2225,(R (R Z2880 u64 64) u184 184)⟩,⟨⟨(R u71 Z748 71),Z4075,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1585,Z2386,(R u121 Z3040 121)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3352,(R u1 Z43 1),(R u1 Z43 1)⟩,Z982,Z1865,(R Z2618 u179 179)⟩,⟨⟨(R u7 Z342 7),Z3854,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1191,Z2051,(R Z2777 u22 22)⟩,⟨⟨(R (R Z569 u28 28) u140 140),(R Z4007 u22 22),(R (R Z569 u28 28) u140 140),(R (R Z569 u28 28) u140 140)⟩,Z1389,(R u60 Z2243 60),Z2907⟩,⟨⟨Z776,Z4093,Z776,Z776⟩,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2427,(R u121 Z3143 121)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3445,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1015,(R u101 Z1891 101),Z2651⟩,⟨⟨(R u1 Z398 1),Z3926,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1221,(R u57 Z2080 57),Z2798⟩,⟨⟨Z599,(R Z4041 u106 106),Z599,Z599⟩,(R u94 Z1475 94),(R u101 Z2304 101),(R u121 Z2930 121)⟩,⟨⟨(R u65 Z840 65),Z4113,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u101 (R u65 Z1692 65) 101),Z2468,Z3225⟩⟩,⟨⟨⟨Z184,Z3632,Z184,Z184⟩,(R Z1073 u69 69),(R u101 Z1932 101),Z2676⟩,⟨⟨Z455,(R Z3951 u106 106),Z455,Z455⟩,(R u57 (R u26 Z1245 26) 57),Z2188,Z2836⟩,⟨⟨(R u7 Z707 7),Z4058,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1559,Z2340,(R u121 Z2977 121)⟩,⟨⟨Z897,Z4131,Z897,Z897⟩,Z1751,(R u57 Z2499 57),Z3257⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3316 u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z950,Z4154,Z950,Z950⟩,Z1836,Z2587⟩,⟨⟨(R u71 Z321 71),Z3752,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u71 Z1163 71),Z2022,(R u101 Z2740 101)⟩,⟨⟨Z525,Z3993,Z525,Z525⟩,(R (R Z1362 u28 28) u155 155),(R u60 Z2229 60),(R (R Z2884 u64 64) u184 184)⟩,⟨⟨(R u14 Z759 14),Z4080,(R u14 Z759 14),(R u14 Z759 14)⟩,Z1590,Z2394,(R u57 Z3110 57)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3373,(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R Z995 u28 28) u148 148),Z1869,Z2630⟩,⟨⟨(R u71 Z363 71),Z3900,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1202,Z2055,Z2783⟩,⟨⟨Z574,(R Z4011 u22 22),Z574,Z574⟩,Z1393,Z2267,Z2911⟩,⟨⟨Z791,Z4100,Z791,Z791⟩,(R u94 Z1635 94),Z2435,Z3166⟩⟩,⟨⟨⟨Z157,Z3491,Z157,Z157⟩,Z1020,(R u101 Z1898 101),(R u60 Z2656 60)⟩,⟨⟨(R u65 Z422 65),Z3936,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1225,(R Z2112 u106 106),Z2807⟩,⟨⟨Z637,Z4045,Z637,Z637⟩,(R u94 Z1530 94),(R u101 Z2313 101),(R u121 Z2934 121)⟩,⟨⟨Z859,Z4117,Z859,Z859⟩,Z1712,Z2478,(R (R Z3232 u64 64) u191 191)⟩⟩,⟨⟨⟨Z188,Z3644,Z188,Z188⟩,(R u94 Z1107 94),(R u101 Z1937 101),Z2683⟩,⟨⟨(R u26 (R u14 Z459 14) 26),Z3955,(R u26 (R u14 Z459 14) 26),(R u26 (R u14 Z459 14) 26)⟩,(R u121 Z1274 121),(R Z2195 u171 171),Z2843⟩,⟨⟨(R u7 Z719 7),Z4063,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1564,(R u14 Z2344 14),(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨Z909,(R Z4135 u106 106),Z909,Z909⟩,(R Z1760 u106 106),(R u121 Z2523 121),Z3261⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3321,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z958,Z4160,Z958,Z958⟩,(R Z1843 u164 164),Z2591⟩,⟨⟨(R u71 Z331 71),Z3757,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u71 Z1171 71),Z2028,Z2754⟩,⟨⟨Z535,Z3998,Z535,Z535⟩,(R (R Z1366 u28 28) u155 155),Z2234,Z2889⟩,⟨⟨Z765,(R Z4085 u106 106),Z765,Z765⟩,Z1595,Z2408,(R u57 Z3117 57)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3386,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1000,(R u37 Z1876 37),Z2643⟩,⟨⟨(R u71 Z368 71),Z3910,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1209,Z2059,Z2790⟩,⟨⟨Z581,(R Z4016 u22 22),Z581,Z581⟩,Z1437,Z2276,(R u57 Z2922 57)⟩,⟨⟨Z803,Z4104,Z803,Z803⟩,(R u94 Z1646 94),(R (R Z2459 u64 64) u176 176),(R (R (R Z3183 u30 30) u58 58) u190 190)⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3519,(R Z162 u3 3),(R Z162 u3 3)⟩,(R (R Z1046 u5 5) u22 22),Z1905,(R u60 Z2661 60)⟩,⟨⟨Z440,Z3943,Z440,Z440⟩,Z1229,(R (R Z2138 u58 58) u170 170),Z2815⟩,⟨⟨(R u14 Z653 14),Z4050,(R u14 Z653 14),(R u14 Z653 14)⟩,(R u94 (R (R Z1549 u78 78) u90 90) 94),Z2325,(R u121 Z2938 121)⟩,⟨⟨(R u26 Z873 26),Z4121,(R u26 Z873 26),(R u26 Z873 26)⟩,Z1727,Z2484,(R (R Z3236 u64 64) u191 191)⟩⟩,⟨⟨⟨Z285,Z3651,Z285,Z285⟩,(R u94 Z1122 94),(R u101 Z1941 101),Z2692⟩,⟨⟨Z496,(R Z3980 u22 22),Z496,Z496⟩,(R u121 Z1280 121),Z2214,Z2855⟩,⟨⟨(R u7 Z725 7),Z4067,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1571,(R u14 Z2348 14),(R u57 Z3012 57)⟩,⟨⟨Z917,Z4140,Z917,Z917⟩,(R Z1787 u3 3),Z2548,Z3293⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3325,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z969,Z4167,Z969,Z969⟩,Z1855,Z2606⟩,⟨⟨(R u7 Z337 7),Z3821,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1177,Z2034,Z2765⟩,⟨⟨Z545,(R Z4003 u22 22),Z545,Z545⟩,Z1384,Z2238,Z2901⟩,⟨⟨(R u14 Z772 14),Z4089,(R u14 Z772 14),(R u14 Z772 14)⟩,Z1603,Z2414,(R u121 Z3136 121)⟩⟩,⟨⟨⟨Z87,Z3425,Z87,Z87⟩,Z1007,(R u37 Z1885 37),Z2647⟩,⟨⟨Z387,Z3919,Z387,Z387⟩,Z1215,(R u57 Z2067 57),Z2794⟩,⟨⟨Z595,Z4037,Z595,Z595⟩,(R (R Z1468 u30 30) u157 157),(R u37 Z2285 37),(R u57 Z2926 57)⟩,⟨⟨Z811,Z4108,Z811,Z811⟩,(R u37 (R u1 Z1666 1) 37),Z2463,(R u94 Z3197 94)⟩⟩,⟨⟨⟨Z180,Z3550,Z180,Z180⟩,Z1058,(R u37 Z1910 37),(R u60 Z2665 60)⟩,⟨⟨(R u26 Z450 26),Z3947,(R u26 Z450 26),(R u26 Z450 26)⟩,Z1235,(R (R Z2143 u58 58) u170 170),Z2829⟩,⟨⟨(R (R (R u14 Z675 14) u30 30) u142 142),Z4054,(R (R (R u14 Z675 14) u30 30) u142 142),(R (R (R u14 Z675 14) u30 30) u142 142)⟩,Z1555,(R u14 Z2333 14),(R u121 Z2942 121)⟩,⟨⟨(R u26 Z884 26),Z4125,(R u26 Z884 26),(R u26 Z884 26)⟩,Z1734,Z2488,Z3247⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3666,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u7 Z1137 7),(R u37 (R u7 Z1971 7) 37),Z2700⟩,⟨⟨Z505,Z3985,Z505,Z505⟩,(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),Z2220,Z2859⟩,⟨⟨(R u71 Z740 71),Z4071,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1579,(R (R Z2380 u78 78) u106 106),(R u121 Z3036 121)⟩,⟨⟨Z932,Z4145,Z932,Z932⟩,Z1813,(R (R Z2563 u58 58) u178 178),Z3300⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R Z3311 u124 124),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z945,Z4151,Z945,Z945⟩,Z1825,Z2579⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z3691,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,(R u7 Z1148 7),(R u101 (R u71 Z1999 71) 101),(R u37 Z2716 37)⟩,⟨⟨(R Z519 u3 3),(R Z3990 u106 106),(R Z519 u3 3),(R Z519 u3 3)⟩,Z1353,(R u60 Z2226 60),(R (R Z2881 u64 64) u184 184)⟩,⟨⟨(R u71 Z751 71),Z4077,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1586,Z2388,(R u121 Z3041 121)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3353,(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R Z991 u28 28) u148 148),Z1866,(R Z2619 u179 179)⟩,⟨⟨(R u7 Z343 7),Z3866,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1199,Z2052,(R Z2778 u22 22)⟩,⟨⟨(R (R Z570 u28 28) u140 140),(R (R Z4008 u22 22) u106 106),(R (R Z570 u28 28) u140 140),(R (R Z570 u28 28) u140 140)⟩,Z1390,Z2254,Z2908⟩,⟨⟨Z777,Z4095,Z777,Z777⟩,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2430,(R u121 Z3144 121)⟩⟩,⟨⟨⟨Z141,Z3446,Z141,Z141⟩,Z1017,(R u101 Z1892 101),(R u60 Z2652 60)⟩,⟨⟨(R u1 Z401 1),Z3928,(R u1 Z401 1),(R u1 Z401 1)⟩,Z1222,(R u121 Z2102 121),Z2799⟩,⟨⟨(R u14 Z602 14),Z4042,(R u14 Z602 14),(R u14 Z602 14)⟩,(R u94 Z1477 94),(R u101 Z2307 101),(R u121 Z2931 121)⟩,⟨⟨(R u65 Z843 65),(R Z4114 u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,(R u101 (R u65 Z1698 65) 101),Z2469,Z3226⟩⟩,⟨⟨⟨Z185,Z3633,Z185,Z185⟩,(R Z1075 u69 69),(R u101 Z1933 101),Z2677⟩,⟨⟨(R u26 Z456 26),Z3952,(R u26 Z456 26),(R u26 Z456 26)⟩,(R u57 Z1248 57),(R Z2191 u171 171),Z2837⟩,⟨⟨(R u7 Z710 7),Z4059,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1560,Z2341,Z2999⟩,⟨⟨Z902,(R Z4132 u106 106),Z902,Z902⟩,Z1754,(R u57 Z2503 57),Z3258⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3317,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z952,Z4156,Z952,Z952⟩,(R Z1839 u164 164),Z2588⟩,⟨⟨(R u71 Z327 71),Z3753,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u71 Z1165 71),Z2023,(R u101 Z2742 101)⟩,⟨⟨Z526,Z3994,Z526,Z526⟩,(R (R Z1363 u28 28) u155 155),Z2230,(R (R Z2885 u64 64) u184 184)⟩,⟨⟨(R u14 Z761 14),Z4081,(R u14 Z761 14),(R u14 Z761 14)⟩,Z1591,Z2401,(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3382,(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R Z996 u28 28) u148 148),Z1870,Z2639⟩,⟨⟨(R u71 Z365 71),(R Z3902 u22 22),(R u71 Z365 71),(R u71 Z365 71)⟩,(R Z1203 u22 22),Z2056,Z2784⟩,⟨⟨Z576,(R Z4012 u22 22),Z576,Z576⟩,Z1425,(R (R Z2270 u106 106) u124 124),(R u57 Z2919 57)⟩,⟨⟨Z794,Z4101,Z794,Z794⟩,(R u94 Z1636 94),(R (R Z2456 u64 64) u176 176),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩⟩,⟨⟨⟨Z158,Z3500,Z158,Z158⟩,Z1021,(R u101 Z1899 101),Z2657⟩,⟨⟨(R u65 Z424 65),Z3938,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1226,Z2126,Z2808⟩,⟨⟨(R (R Z647 u69 69) u78 78),Z4046,(R (R Z647 u69 69) u78 78),(R (R Z647 u69 69) u78 78)⟩,(R u94 Z1535 94),(R u101 Z2316 101),(R u121 Z2935 121)⟩,⟨⟨Z864,Z4118,Z864,Z864⟩,Z1723,Z2479,(R (R Z3233 u64 64) u191 191)⟩⟩,⟨⟨⟨Z189,Z3645,Z189,Z189⟩,(R u94 Z1113 94),(R u101 Z1938 101),Z2685⟩,⟨⟨(R u26 Z460 26),Z3956,(R u26 Z460 26),(R u26 Z460 26)⟩,(R u121 Z1276 121),Z2201,Z2845⟩,⟨⟨(R u7 Z720 7),Z4064,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1566,(R u14 Z2345 14),(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨(R Z912 u90 90),(R Z4136 u106 106),(R Z912 u90 90),(R Z912 u90 90)⟩,(R Z1763 u106 106),(R u121 Z2525 121),Z3262⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3322,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z961,Z4161,Z961,Z961⟩,(R Z1844 u164 164),Z2592⟩,⟨⟨(R u71 Z332 71),Z3811,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u71 Z1172 71),Z2029,Z2755⟩,⟨⟨Z538,(R Z4000 u22 22),Z538,Z538⟩,Z1378,(R u60 Z2235 60),Z2891⟩,⟨⟨Z768,(R Z4086 u106 106),Z768,Z768⟩,Z1597,Z2409,(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3388,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1002,(R u37 Z1879 37),Z2644⟩,⟨⟨(R u71 Z369 71),Z3913,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1210,Z2060,Z2791⟩,⟨⟨Z585,Z4034,Z585,Z585⟩,(R (R Z1442 u90 90) u124 124),(R u37 Z2278 37),(R u57 Z2923 57)⟩,⟨⟨Z804,(R Z4105 u106 106),Z804,Z804⟩,(R u94 Z1647 94),(R (R Z2460 u64 64) u176 176),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3524,(R Z163 u3 3),(R Z163 u3 3)⟩,Z1050,(R u37 Z1906 37),(R u60 Z2662 60)⟩,⟨⟨(R u26 Z443 26),Z3944,(R u26 Z443 26),(R u26 Z443 26)⟩,Z1231,(R (R Z2140 u58 58) u170 170),Z2817⟩,⟨⟨(R u14 Z656 14),Z4051,(R u14 Z656 14),(R u14 Z656 14)⟩,(R u94 (R (R Z1551 u78 78) u90 90) 94),Z2329,(R u121 Z2939 121)⟩,⟨⟨(R u26 Z878 26),Z4122,(R u26 Z878 26),(R u26 Z878 26)⟩,Z1728,Z2485,Z3239⟩⟩,⟨⟨⟨Z289,Z3661,Z289,Z289⟩,Z1125,Z1957,(R Z2694 u124 124)⟩,⟨⟨Z499,Z3982,Z499,Z499⟩,(R Z1282 u90 90),Z2217,Z2856⟩,⟨⟨(R u71 Z733 71),Z4068,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1572,(R u14 Z2349 14),(R u57 Z3013 57)⟩,⟨⟨Z919,Z4141,Z919,Z919⟩,(R Z1788 u3 3),Z2554,Z3294⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3327,(R u1 Z38 1),(R u1 Z38 1)⟩,Z970,Z1858,Z2613⟩,⟨⟨(R u7 Z339 7),Z3823,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1182,Z2035,Z2767⟩,⟨⟨Z546,(R Z4004 u22 22),Z546,Z546⟩,Z1385,(R u60 Z2239 60),Z2902⟩,⟨⟨(R u14 Z773 14),Z4090,(R u14 Z773 14),(R u14 Z773 14)⟩,Z1606,Z2415,(R u121 Z3137 121)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3427,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1008,(R u37 (R Z1888 u5 5) 37),Z2648⟩,⟨⟨(R u1 Z389 1),Z3920,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1217,(R u57 Z2070 57),Z2795⟩,⟨⟨Z596,Z4038,Z596,Z596⟩,(R (R Z1469 u30 30) u157 157),(R u37 Z2290 37),(R u57 Z2927 57)⟩,⟨⟨(R u1 Z814 1),Z4109,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u37 (R u1 Z1672 1) 37),Z2465,(R u94 Z3199 94)⟩⟩,⟨⟨⟨Z181,Z3610,Z181,Z181⟩,Z1060,(R u37 Z1911 37),Z2666⟩,⟨⟨(R u26 (R u14 Z452 14) 26),Z3948,(R u26 (R u14 Z452 14) 26),(R u26 (R u14 Z452 14) 26)⟩,(R u57 (R u26 Z1239 26) 57),Z2170,Z2830⟩,⟨⟨(R (R (R u14 Z676 14) u30 30) u142 142),Z4055,(R (R (R u14 Z676 14) u30 30) u142 142),(R (R (R u14 Z676 14) u30 30) u142 142)⟩,Z1556,Z2335,(R u121 Z2943 121)⟩,⟨⟨(R Z887 u22 22),Z4128,(R Z887 u22 22),(R Z887 u22 22)⟩,Z1735,(R u57 Z2490 57),Z3253⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3668,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u7 Z1139 7),(R u37 (R u7 Z1973 7) 37),(R u37 Z2703 37)⟩,⟨⟨Z509,Z3986,Z509,Z509⟩,(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),Z2221,Z2862⟩,⟨⟨(R u71 Z742 71),Z4072,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1580,Z2382,(R u121 Z3037 121)⟩,⟨⟨Z935,Z4146,Z935,Z935⟩,Z1814,(R (R Z2565 u58 58) u178 178),Z3304⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z3312 u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z947,Z4152,Z947,Z947⟩,Z1830,Z2580⟩,⟨⟨(R u71 Z319 71),Z3696,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u7 Z1149 7),(R u101 (R u71 Z2000 71) 101),(R u101 Z2729 101)⟩,⟨⟨Z522,Z3991,Z522,Z522⟩,Z1355,Z2227,(R Z2882 u184 184)⟩,⟨⟨Z754,Z4078,Z754,Z754⟩,Z1588,Z2389,Z3105⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3359,(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R Z992 u28 28) u148 148),Z1867,(R Z2620 u179 179)⟩,⟨⟨(R u7 Z344 7),Z3868,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1200,Z2053,Z2780⟩,⟨⟨(R (R Z571 u28 28) u140 140),(R Z4009 u22 22),(R (R Z571 u28 28) u140 140),(R (R Z571 u28 28) u140 140)⟩,Z1391,Z2256,Z2909⟩,⟨⟨Z778,Z4096,Z778,Z778⟩,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2432,(R u121 Z3149 121)⟩⟩,⟨⟨⟨Z155,Z3488,Z155,Z155⟩,Z1018,(R u101 Z1895 101),Z2653⟩,⟨⟨(R u65 Z415 65),Z3930,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1223,(R u121 Z2106 121),Z2802⟩,⟨⟨(R u14 Z609 14),Z4043,(R u14 Z609 14),(R u14 Z609 14)⟩,Z1499,(R u101 Z2310 101),(R u121 Z2932 121)⟩,⟨⟨(R u65 Z845 65),(R Z4115 u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,(R u101 (R u65 Z1703 65) 101),Z2472,Z3227⟩⟩,⟨⟨⟨Z186,Z3635,Z186,Z186⟩,(R u94 Z1104 94),(R u101 Z1934 101),Z2679⟩,⟨⟨(R u26 (R u14 Z457 14) 26),Z3953,(R u26 (R u14 Z457 14) 26),(R u26 (R u14 Z457 14) 26)⟩,(R u57 Z1250 57),(R Z2193 u171 171),Z2839⟩,⟨⟨(R u7 Z713 7),Z4060,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1562,(R u14 Z2342 14),(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨Z903,(R Z4133 u106 106),Z903,Z903⟩,Z1757,(R u121 Z2516 121),Z3259⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3318,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z954,Z4157,Z954,Z954⟩,(R Z1841 u164 164),Z2589⟩,⟨⟨(R u71 Z328 71),Z3754,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u71 Z1167 71),Z2025,Z2748⟩,⟨⟨Z529,Z3995,Z529,Z529⟩,(R (R Z1364 u28 28) u155 155),(R u60 Z2231 60),Z2886⟩,⟨⟨(R u14 Z762 14),Z4082,(R u14 Z762 14),(R u14 Z762 14)⟩,Z1592,Z2404,(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3384,(R u65 Z66 65),(R u65 Z66 65)⟩,Z997,(R u37 Z1873 37),Z2641⟩,⟨⟨(R u71 Z366 71),Z3906,(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1205 u22 22),Z2057,Z2786⟩,⟨⟨Z577,(R Z4013 u22 22),Z577,Z577⟩,Z1426,(R (R Z2273 u106 106) u124 124),(R u57 Z2920 57)⟩,⟨⟨Z801,Z4102,Z801,Z801⟩,Z1641,(R Z2457 u176 176),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩⟩,⟨⟨⟨Z160,Z3501,Z160,Z160⟩,Z1022,(R u101 Z1901 101),(R u60 Z2658 60)⟩,⟨⟨(R u65 Z431 65),Z3940,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1227,Z2130,Z2811⟩,⟨⟨(R (R Z649 u69 69) u78 78),Z4048,(R (R Z649 u69 69) u78 78),(R (R Z649 u69 69) u78 78)⟩,(R u94 Z1541 94),(R u101 Z2317 101),(R u121 Z2936 121)⟩,⟨⟨(R u26 Z866 26),Z4119,(R u26 Z866 26),(R u26 Z866 26)⟩,Z1724,Z2482,(R (R Z3234 u64 64) u191 191)⟩⟩,⟨⟨⟨Z190,Z3647,Z190,Z190⟩,(R u94 Z1119 94),(R u101 Z1939 101),Z2686⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),Z3958,(R (R (R Z491 u78 78) u90 90) u106 106),(R (R (R Z491 u78 78) u90 90) u106 106)⟩,(R u121 Z1277 121),Z2207,Z2850⟩,⟨⟨(R u7 Z722 7),Z4065,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1568,Z2346,(R u57 Z3010 57)⟩,⟨⟨(R Z915 u90 90),(R Z4138 u106 106),(R Z915 u90 90),(R Z915 u90 90)⟩,Z1765,(R u121 Z2529 121),Z3263⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3323,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z964,Z4163,Z964,Z964⟩,Z1845,Z2593⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3816,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u71 Z1174 71),Z2031,Z2758⟩,⟨⟨Z540,(R Z4001 u22 22),Z540,Z540⟩,Z1379,Z2236,Z2892⟩,⟨⟨(R u14 Z770 14),Z4087,(R u14 Z770 14),(R u14 Z770 14)⟩,Z1598,Z2411,(R u57 Z3124 57)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3390,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1003,(R u37 Z1880 37),Z2645⟩,⟨⟨(R u71 Z370 71),Z3914,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1212,Z2061,Z2792⟩,⟨⟨Z593,Z4035,Z593,Z593⟩,(R (R Z1446 u90 90) u124 124),(R u37 Z2281 37),(R u57 Z2924 57)⟩,⟨⟨(R Z805 u78 78),Z4106,(R Z805 u78 78),(R Z805 u78 78)⟩,Z1657,(R (R Z2461 u64 64) u176 176),(R u94 Z3188 94)⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3545,(R Z164 u3 3),(R Z164 u3 3)⟩,Z1053,(R u37 Z1907 37),Z2663⟩,⟨⟨Z444,Z3945,Z444,Z444⟩,Z1232,(R (R Z2141 u58 58) u170 170),Z2821⟩,⟨⟨(R u14 Z665 14),Z4052,(R u14 Z665 14),(R u14 Z665 14)⟩,Z1553,Z2330,(R u121 Z2940 121)⟩,⟨⟨(R u26 Z879 26),Z4123,(R u26 Z879 26),(R u26 Z879 26)⟩,Z1729,Z2486,Z3245⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u78 78),Z3663,(R (R Z295 u69 69) u78 78),(R (R Z295 u69 69) u78 78)⟩,(R u7 Z1132 7),Z1958,(R Z2697 u124 124)⟩,⟨⟨Z500,Z3983,Z500,Z500⟩,(R u26 Z1296 26),Z2218,Z2857⟩,⟨⟨(R u71 Z736 71),Z4069,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1574,Z2358,(R u57 Z3014 57)⟩,⟨⟨Z922,Z4142,Z922,Z922⟩,(R Z1791 u3 3),Z2560,Z3298⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3328,(R u1 Z39 1),(R u1 Z39 1)⟩,Z971,Z1861,(R Z2615 u179 179)⟩,⟨⟨(R u7 Z340 7),Z3824,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1187,Z2049,Z2770⟩,⟨⟨Z553,(R Z4005 u22 22),Z553,Z553⟩,Z1387,(R u60 Z2240 60),Z2903⟩,⟨⟨(R u14 Z774 14),Z4091,(R u14 Z774 14),(R u14 Z774 14)⟩,Z1614,Z2418,(R u121 Z3138 121)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3430,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1009,(R u101 Z1889 101),(R u60 Z2649 60)⟩,⟨⟨(R u1 Z392 1),(R Z3922 u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,Z1219,(R u57 Z2074 57),Z2796⟩,⟨⟨Z597,Z4039,Z597,Z597⟩,(R (R Z1470 u30 30) u157 157),(R u37 Z2294 37),(R u57 Z2928 57)⟩,⟨⟨(R u1 Z817 1),Z4110,(R u1 Z817 1),(R u1 Z817 1)⟩,(R u37 (R u1 Z1677 1) 37),Z2466,Z3205⟩⟩,⟨⟨⟨Z182,Z3612,Z182,Z182⟩,(R Z1070 u69 69),(R u37 Z1913 37),(R u60 Z2667 60)⟩,⟨⟨(R u14 Z453 14),Z3949,(R u14 Z453 14),(R u14 Z453 14)⟩,(R u57 (R u26 Z1242 26) 57),Z2175,Z2833⟩,⟨⟨(R (R (R u14 Z678 14) u30 30) u142 142),(R Z4056 u106 106),(R (R (R u14 Z678 14) u30 30) u142 142),(R (R (R u14 Z678 14) u30 30) u142 142)⟩,Z1557,(R u14 Z2336 14),(R u121 Z2944 121)⟩,⟨⟨Z891,Z4129,Z891,Z891⟩,Z1737,(R u57 Z2493 57),Z3254⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3670,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u7 Z1143 7),(R u37 (R u7 Z1974 7) 37),(R u37 Z2706 37)⟩,⟨⟨Z512,Z3987,Z512,Z512⟩,(R (R (R (R u26 Z1313 26) u30 30) u58 58) u154 154),Z2222,Z2863⟩,⟨⟨(R u71 Z745 71),Z4073,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1583,Z2383,(R u121 Z3038 121)⟩,⟨⟨(R Z938 u3 3),Z4147,(R Z938 u3 3),(R Z938 u3 3)⟩,Z1817,(R (R Z2567 u58 58) u178 178),Z3305⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2479316 ok2479316)
