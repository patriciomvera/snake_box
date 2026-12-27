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
private def s2470909 : Store4 := (node (node (node (node (node (lf 1204357) (lf 106115691405487) (lf 132507057856721) (lf 1204357)) (node (lf 396334361072533512) (lf 132506252353737) (lf 8389607516) (lf 396334361072533512)) (node (lf 96218610196643) (lf 15101305037) (lf 125354526933016) (lf 96218610196643)) (node (lf 11879653521) (lf 7584161895) (lf 131956697071716) (lf 11879653521))) (node (node (lf 92919001325701) (lf 4362584112) (lf 2007219) (lf 92919001325701)) (node (lf 102265185853586) (lf 14832672917) (lf 9445881521099733975230) (lf 102265185853586)) (node (lf 101716168335497) (lf 1843297) (lf 139649252048936) (lf 101716168335497)) (node (lf 12550824099) (lf 132506789388489) (lf 12550824099) (lf 12550824099))) (node (node (lf 5436219409) (lf 1026932878649892996) (lf 1040503) (lf 5436219409)) (node (lf 53330676293663) (lf 9076770979996205891734) (lf 3293449) (lf 53330676293663)) (node (lf 1053944579064422562) (lf 15369789603) (lf 139650460008506) (lf 1053944579064422562)) (node (lf 100617327796375) (lf 15906726117) (lf 100617327796375) (lf 100617327796375))) (node (node (lf 83572884127876) (lf 15705260236) (lf 2056315) (lf 83572884127876)) (node (lf 11208532131) (lf 119311441666201) (lf 3318163) (lf 11208532131)) (node (lf 12819226795) (lf 9003074083391570215076) (lf 2080894) (lf 12819226795)) (node (lf 549473243359494170) (lf 140203907735787) (lf 549473243359494170) (lf 549473243359494170)))) (node (node (node (lf 11074084997) (lf 106115691372703) (lf 8892402629997261095088) (lf 11074084997)) (node (lf 88520954929289) (lf 1080978823225868432) (lf 17249050861) (lf 88520954929289)) (node (lf 127005338443943) (lf 1135030266232520908) (lf 139648178307096) (lf 127005338443943)) (node (lf 16174686353) (lf 7584161893) (lf 139653412798566) (lf 16174686353))) (node (node (lf 110512261243017) (lf 17248559295) (lf 2023603) (lf 110512261243017)) (node (lf 4228112407) (lf 1098997070428668052) (lf 141304359002353) (lf 4228112407)) (node (lf 6789194545579406164104) (lf 123710025212113) (lf 109963377180726) (lf 6789194545579406164104)) (node (lf 409620) (lf 1080992019110461640) (lf 409620) (lf 409620))) (node (node (lf 14026940553) (lf 15436792007) (lf 8523800679) (lf 14026940553)) (node (lf 6510092321) (lf 6510288983) (lf 3260687) (lf 6510092321)) (node (lf 1941645) (lf 1876069) (lf 125357211287616) (lf 1941645)) (node (lf 9076653869361651925158) (lf 16175177957) (lf 9076653869361651925158) (lf 9076653869361651925158))) (node (node (lf 87421443301523) (lf 14832738501) (lf 17114833147) (lf 87421443301523)) (node (lf 6778331173) (lf 123709622395033) (lf 3342703) (lf 6778331173)) (node (lf 1450033) (lf 531485236149411878) (lf 138551887888456) (lf 1450033)) (node (lf 2072763) (lf 140203773485287) (lf 2072763) (lf 2072763)))) (node (node (node (lf 13221666949) (lf 140200551866551) (lf 1007735) (lf 13221666949)) (node (lf 6789122479188201341064) (lf 14698602707) (lf 572024230805094494) (lf 6789122479188201341064)) (node (lf 127005875364007) (lf 123710025195735) (lf 1376296) (lf 127005875364007)) (node (lf 132504104607889) (lf 7584161865) (lf 132504104607889) (lf 132504104607889))) (node (node (lf 112159850864772) (lf 9445602264933327044768) (lf 1859795) (lf 112159850864772)) (node (lf 12819112095) (lf 64877494992983) (lf 141304358772929) (lf 12819112095)) (node (lf 8560118009301034123400) (lf 9445746397716005191888) (lf 126456051843126) (lf 8560118009301034123400)) (node (lf 34638307581975) (lf 9224444023324234498218) (lf 34638307581975) (lf 34638307581975))) (node (node (lf 10134659219) (lf 8560262142083443769540) (lf 7986798647) (lf 10134659219)) (node (lf 106113677910169) (lf 6510288969) (lf 3227943) (lf 106113677910169)) (node (lf 7449485359) (lf 6980149284) (lf 139650862661696) (lf 7449485359)) (node (lf 9076653868811560468630) (lf 139104127590605) (lf 9076653868811560468630) (lf 9076653868811560468630))) (node (node (lf 118208171548823) (lf 14832738445) (lf 17114816747) (lf 118208171548823)) (node (lf 15369281699) (lf 14698569883) (lf 92369177608216) (lf 15369281699)) (node (lf 62126769446929) (lf 9076870068535266394278) (lf 126458199326806) (lf 62126769446929)) (node (lf 35738356244511) (lf 1144046262788341934) (lf 35738356244511) (lf 35738356244511)))) (node (node (node (lf 40134926082057) (lf 7084410014100092207262) (lf 2023669) (lf 40134926082057)) (node (lf 7969822190145161576584) (lf 14832787605) (lf 140204578693311) (lf 7969822190145161576584)) (node (lf 22542605918217) (lf 140202699612375) (lf 125355600674856) (lf 22542605918217)) (node (lf 3959873587) (lf 128108608659625) (lf 3959873587) (lf 3959873587))) (node (node (lf 1433759) (lf 13490495621) (lf 16980549861) (lf 1433759)) (node (lf 14966579351) (lf 122609976533143) (lf 141303419248833) (lf 14966579351)) (node (lf 12550758563) (lf 9445746397715736690848) (lf 105565599039546) (lf 12550758563)) (node (lf 531458844581478422) (lf 132507057873125) (lf 531458844581478422) (lf 531458844581478422))) (node (node (lf 1220629) (lf 8560262142083443753096) (lf 17114783927) (lf 1220629)) (node (lf 123705863905425) (lf 15101272279) (lf 3277119) (lf 123705863905425)) (node (lf 11879702695) (lf 9003074085041039229124) (lf 1867876) (lf 11879702695)) (node (lf 106115288604825) (lf 1957999) (lf 106115288604825) (lf 106115288604825))) (node (node (lf 963870386419851410) (lf 1513271053890756624) (lf 16846119099) (lf 963870386419851410)) (node (lf 15369281669) (lf 8389402717) (lf 1245208) (lf 15369281669)) (node (lf 106114751783081) (lf 9076870067985174806694) (lf 125359358771296) (lf 106114751783081)) (node (lf 69823350956087) (lf 62129722499121) (lf 69823350956087) (lf 69823350956087))))) (node (node (node (node (lf 10872832132) (lf 106115691405471) (lf 141303419314385) (lf 10872832132)) (node (lf 88520954929301) (lf 132506252353681) (lf 8389492828) (lf 88520954929301)) (node (lf 100616656707747) (lf 16980386013) (lf 126454038577176) (lf 100616656707747)) (node (lf 16174686377) (lf 62129454243913) (lf 138553766936676) (lf 16174686377))) (node (node (lf 92919001391241) (lf 4362584096) (lf 2056439) (lf 92919001391241)) (node (lf 119859250970779) (lf 1098999269854691524) (lf 9445881521099197104318) (lf 119859250970779)) (node (lf 128104447402121) (lf 436900847076180000) (lf 102266795671606) (lf 128104447402121)) (node (lf 12550824083) (lf 132506789388457) (lf 12550824083) (lf 12550824083))) (node (node (lf 9731940489) (lf 127008023060679) (lf 974951) (lf 9731940489)) (node (lf 4362346521) (lf 9076798002144061472918) (lf 3162383) (lf 4362346521)) (node (lf 1400973) (lf 15772475619) (lf 1572928) (lf 1400973)) (node (lf 105015642742935) (lf 16980484331) (lf 105015642742935) (lf 105015642742935))) (node (node (lf 1237015) (lf 14027432133) (lf 8523849851) (lf 1237015)) (node (lf 11476983971) (lf 15101272265) (lf 3195245) (lf 11476983971)) (node (lf 12819226791) (lf 9003074085041038983332) (lf 117661166649416) (lf 12819226791)) (node (lf 9224227823600260169882) (lf 140203907735783) (lf 9224227823600260169882) (lf 9224227823600260169882)))) (node (node (node (lf 13221568645) (lf 140200686117047) (lf 9445818464107209818288) (lf 13221568645)) (node (lf 119307817394327) (lf 1761491) (lf 17249050845) (lf 119307817394327)) (node (lf 127005875314855) (lf 1826911) (lf 100066832859176) (lf 127005875314855)) (node (lf 106114751733905) (lf 62129454227497) (lf 138554572243056) (lf 106114751733905))) (node (node (lf 900803498022609028) (lf 141300197744817) (lf 2056419) (lf 900803498022609028)) (node (lf 6375858207) (lf 1098999269451923604) (lf 141304359002337) (lf 6375858207)) (node (lf 8560118009301034123428) (lf 123710025179345) (lf 117659958689846) (lf 8560118009301034123428)) (node (lf 3355738132) (lf 1049465172316979368) (lf 3355738132) (lf 3355738132))) (node (node (lf 11879587985) (lf 57180510879817) (lf 8523800663) (lf 11879587985)) (node (lf 35736342700049) (lf 53332287348761) (lf 3293455) (lf 35736342700049)) (node (lf 1062946280492531852) (lf 59930430971941) (lf 126456722931776) (lf 1062946280492531852)) (node (lf 9076653869361651925142) (lf 139104396091597) (lf 9076653869361651925142) (lf 9076653869361651925142))) (node (node (lf 100615582834835) (lf 15906480325) (lf 16980599019) (lf 100615582834835)) (node (lf 160535408869413) (lf 14967087323) (lf 3252619) (lf 160535408869413)) (node (lf 62126769446959) (lf 64878166204454) (lf 139651399532616) (lf 62126769446959)) (node (lf 2072769) (lf 140203773452463) (lf 2072769) (lf 2072769)))) (node (node (node (lf 13221798021) (lf 140200551866543) (lf 974899) (lf 13221798021)) (node (lf 7969714099905612644488) (lf 14430134419) (lf 572024230804963390) (lf 7969714099905612644488)) (node (lf 819750800968704162) (lf 140202833862875) (lf 109962437656616) (lf 819750800968704162)) (node (lf 1466419) (lf 7047028777) (lf 1466419) (lf 1466419))) (node (node (lf 148437157003280) (lf 13758963909) (lf 1859763) (lf 148437157003280)) (node (lf 14966595743) (lf 64877092331542) (lf 141304224686305) (lf 14966595743)) (node (lf 8560118009301034107016) (lf 8302034753247350751392) (lf 131953610063926) (lf 8560118009301034107016)) (node (lf 531458844581576742) (lf 1941613) (lf 531458844581576742) (lf 531458844581576742))) (node (node (lf 10403094675) (lf 7969930299079227113608) (lf 7986667575) (lf 10403094675)) (node (lf 123705863954585) (lf 53332287234073) (lf 3309863) (lf 123705863954585)) (node (lf 4228243495) (lf 130307766132963) (lf 1638472) (lf 4228243495)) (node (lf 106115288719529) (lf 16980484325) (lf 106115288719529) (lf 106115288719529))) (node (node (lf 118209782161559) (lf 1712209) (lf 17114816731) (lf 118209782161559)) (node (lf 11342749829) (lf 16846119067) (lf 100065759117336) (lf 11342749829)) (node (lf 11216124826914795094032) (lf 8781695141208057757862) (lf 131955757547606) (lf 11216124826914795094032)) (node (lf 69823350956091) (lf 1144045712696983726) (lf 69823350956091) (lf 69823350956091)))) (node (node (node (lf 1188972293469110281) (lf 9371810785588483047582) (lf 2056437) (lf 1188972293469110281)) (node (lf 7969822190145161560200) (lf 14161584277) (lf 140203773386943) (lf 7969822190145161560200)) (node (lf 468400752277356552) (lf 1008928926708973726) (lf 126455112319016) (lf 468400752277356552)) (node (lf 12550856883) (lf 132506789404873) (lf 12550856883) (lf 12550856883))) (node (node (lf 11678236816) (lf 15369609413) (lf 2072821) (lf 11678236816)) (node (lf 14966841503) (lf 9076798002144061571270) (lf 1157564759124345056) (lf 14966841503)) (node (lf 15771984035) (lf 9445746396616225063072) (lf 1523770) (lf 15771984035)) (node (lf 105015777091763) (lf 139104396091627) (lf 105015777091763) (lf 105015777091763))) (node (node (lf 204821) (lf 1794253) (lf 16577781975) (lf 204821)) (node (lf 123708011454617) (lf 14564384969) (lf 3350935) (lf 123708011454617)) (node (lf 12819243183) (lf 9003074085041039229092) (lf 1884262) (lf 12819243183)) (node (lf 105565532897448) (lf 69826572574823) (lf 105565532897448) (lf 105565532897448))) (node (node (lf 1253401) (lf 132506252353741) (lf 2072701) (lf 1253401)) (node (lf 1368103) (lf 15101305051) (lf 109961363914776) (lf 1368103)) (node (lf 132503030849705) (lf 62129454243941) (lf 126458870415456) (lf 132503030849705)) (node (lf 69823216705591) (lf 141303419363561) (lf 69823216705591) (lf 69823216705591))))) (node (node (node (node (lf 9463472261) (lf 140200686117051) (lf 9445818464107210014928) (lf 9463472261)) (node (lf 84122774184073) (lf 1080987069898653896) (lf 17249050875) (lf 84122774184073)) (node (lf 127004935774371) (lf 139103322218701) (lf 131951596797976) (lf 127004935774371)) (node (lf 12953460881) (lf 7047274569) (lf 139653278580836) (lf 12953460881))) (node (node (lf 110511187435657) (lf 4362469408) (lf 2023651) (lf 110511187435657)) (node (lf 2214813717) (lf 990910679371776148) (lf 9445881518900173848766) (lf 2214813717)) (node (lf 128104447385737) (lf 436900846807679008) (lf 105565330604086) (lf 128104447385737)) (node (lf 3422855189) (lf 128108474212521) (lf 3422855189) (lf 3422855189))) (node (node (lf 10805715081) (lf 14362935495) (lf 974935) (lf 10805715081)) (node (lf 6509830169) (lf 9076798001593970114710) (lf 3211535) (lf 6509830169)) (node (lf 1351821) (lf 15504007331) (lf 109964048269376) (lf 1351821)) (node (lf 135801968320663) (lf 139104396091621) (lf 135801968320663) (lf 135801968320663))) (node (node (lf 47832447000599) (lf 14832771277) (lf 8389615675) (lf 47832447000599)) (node (lf 8338730055520019054755) (lf 15101272217) (lf 3285391) (lf 8338730055520019054755)) (node (lf 16040583343) (lf 1892455) (lf 125357748158536) (lf 16040583343)) (node (lf 1581243) (lf 132507192058031) (lf 1581243) (lf 1581243)))) (node (node (node (lf 13221601413) (lf 140200686117039) (lf 9445818464106941382832) (lf 13221601413)) (node (lf 119307280507017) (lf 1794259) (lf 9445872513900345131228) (lf 119307280507017)) (node (lf 100617059360931) (lf 69825498701911) (lf 102265856147496) (lf 100617059360931)) (node (lf 132504104607913) (lf 7047258185) (lf 139654083887216) (lf 132504104607913))) (node (node (lf 900812294115631236) (lf 12953526433) (lf 2056403) (lf 900812294115631236)) (node (lf 10805829787) (lf 1098999269854576788) (lf 141304358904033) (lf 10805829787)) (node (lf 8560081976655523119240) (lf 123710025113761) (lf 123157516910646) (lf 8560081976655523119240)) (node (lf 294932) (lf 1080992019110232232) (lf 294932) (lf 294932))) (node (node (lf 14027202705) (lf 57180510822408) (lf 8523800631) (lf 14027202705)) (node (lf 53330676293657) (lf 5973401673) (lf 3195173) (lf 53330676293657)) (node (lf 3288719399) (lf 7248609381) (lf 131954281152576) (lf 3288719399)) (node (lf 9076626847213796245654) (lf 16980517101) (lf 9076626847213796245654) (lf 9076626847213796245654))) (node (node (lf 118207768879251) (lf 13758931085) (lf 16980599003) (lf 118207768879251)) (node (lf 11342749859) (lf 16846135515) (lf 3187075) (lf 11342749859)) (node (lf 35737416572945) (lf 128108608413863) (lf 123159664394326) (lf 35737416572945)) (node (lf 1564735) (lf 1080995317913796782) (lf 1564735) (lf 1564735)))) (node (node (node (lf 1122313) (lf 140200551833775) (lf 1007667) (lf 1122313)) (node (lf 7969822190145161576596) (lf 14698569875) (lf 141304358985951) (lf 7969822190145161576596)) (node (lf 1384489) (lf 140202833862871) (lf 117659019165736) (lf 1384489)) (node (lf 450611) (lf 132506789404901) (lf 450611) (lf 450611))) (node (node (lf 1302673) (lf 125907840344261) (lf 1728691) (lf 1302673)) (node (lf 12819095707) (lf 531476438982516758) (lf 141304224686273) (lf 12819095707)) (node (lf 1400875) (lf 9445746397716005191840) (lf 138550679928886) (lf 1400875)) (node (lf 531458844581576726) (lf 68727060930661) (lf 531458844581576726) (lf 531458844581576726))) (node (node (lf 12013723795) (lf 8560262138234951729288) (lf 17114783975) (lf 12013723795)) (node (lf 123708011454623) (lf 6510288921) (lf 3326247) (lf 123708011454623)) (node (lf 7449468967) (lf 134706081112293) (lf 1753174) (lf 7449468967)) (node (lf 106115288719513) (lf 15906676941) (lf 106115288719513) (lf 106115288719513))) (node (node (lf 118209782145171) (lf 62128917192777) (lf 17114816699) (lf 118209782145171)) (node (lf 15369314469) (lf 9224371956933029675162) (lf 102264782405656) (lf 15369314469)) (node (lf 12953460911) (lf 9076843046387410583718) (lf 138552827412566) (lf 12953460911)) (node (lf 35738356211759) (lf 1974385) (lf 35738356211759) (lf 35738356211759)))) (node (node (node (lf 84122371432581) (lf 9371806279240076607646) (lf 2007267) (lf 84122371432581)) (node (lf 102815008776339) (lf 14832836805) (lf 9445881521099734106334) (lf 102815008776339)) (node (lf 92919941079177) (lf 1144037465621479582) (lf 131952670539816) (lf 92919941079177)) (node (lf 12282388643) (lf 132506789404841) (lf 12282388643) (lf 12282388643))) (node (node (lf 3288473609) (lf 13758931077) (lf 2007269) (lf 3288473609)) (node (lf 1318945) (lf 8191327264458147414166) (lf 1157564759124213952) (lf 1318945)) (node (lf 15772115115) (lf 15504023779) (lf 117660227125306) (lf 15772115115)) (node (lf 105015642841255) (lf 16175177963) (lf 105015642841255) (lf 105015642841255))) (node (node (lf 10268876947) (lf 1925325) (lf 16577781943) (lf 10268876947)) (node (lf 123708011454609) (lf 14564384921) (lf 3293521) (lf 123708011454609)) (node (lf 16040468655) (lf 8707908163813707907236) (lf 1966192) (lf 16040468655)) (node (lf 105565532782744) (lf 1648386740367253550) (lf 105565532782744) (lf 105565532782744))) (node (node (lf 396334361072549908) (lf 123709085556881) (lf 68727732019293) (lf 396334361072549908)) (node (lf 56628540153895) (lf 139103322218715) (lf 117657945423896) (lf 56628540153895)) (node (lf 132504104607919) (lf 7047274597) (lf 139653010145376) (lf 132504104607919)) (node (lf 96114251522628260181950494) (lf 132507192074449) (lf 96114251522628260181950494) (lf 96114251522628260181950494))))) (node (node (node (node (lf 10000343173) (lf 106115691372719) (lf 9445818464107210014896) (lf 10000343173)) (node (lf 119307280507029) (lf 1008921229187940496) (lf 139105067180253) (lf 119307280507029)) (node (lf 100617059377319) (lf 16980353229) (lf 138548666662936) (lf 100617059377319)) (node (lf 16174817457) (lf 7047274537) (lf 131956831289446) (lf 16174817457))) (node (node (lf 110512261177481) (lf 12953575601) (lf 2023635) (lf 110512261177481)) (node (lf 4228128799) (lf 1098999269854691476) (lf 9408965512754617893054) (lf 4228128799)) (node (lf 128105521160329) (lf 436899747296051232) (lf 1490998) (lf 128105521160329)) (node (lf 409636) (lf 132506789159081) (lf 409636) (lf 409636))) (node (node (lf 11879456905) (lf 15436677319) (lf 974903) (lf 11879456905)) (node (lf 4362346513) (lf 1777753) (lf 3244303) (lf 4362346513)) (node (lf 1941669) (lf 15772442787) (lf 117660629778496) (lf 1941669)) (node (lf 7010591510958326464662) (lf 132507057823949) (lf 7010591510958326464662) (lf 7010591510958326464662))) (node (node (lf 47832447049751) (lf 15906513101) (lf 8523833403) (lf 47832447049751)) (node (lf 1351717) (lf 14564270233) (lf 3309935) (lf 1351717)) (node (lf 8781505959783715651750) (lf 64878568865895) (lf 131954818023496) (lf 8781505959783715651750)) (node (lf 16980123835) (lf 140203907735727) (lf 16980123835) (lf 16980123835)))) (node (node (node (lf 11074183301) (lf 140200686117023) (lf 9445818463007429755056) (lf 11074183301)) (node (lf 119307280490633) (lf 1728659) (lf 2089087) (lf 119307280490633)) (node (lf 127005875298467) (lf 1576329145188270110) (lf 105564391079976) (lf 127005875298467)) (node (lf 132503030800529) (lf 7047258153) (lf 139654889193596) (lf 132503030800529))) (node (node (lf 9731940485) (lf 17248559281) (lf 2056371) (lf 9731940485)) (node (lf 10805829783) (lf 1761367) (lf 141304358904001) (lf 10805829783)) (node (lf 8560118005452542083208) (lf 141302345441489) (lf 125356540198966) (lf 8560118005452542083208)) (node (lf 1499191) (lf 16040960235) (lf 1499191) (lf 1499191))) (node (node (lf 7674638256168252833928) (lf 114912455614601) (lf 7986798679) (lf 7674638256168252833928)) (node (lf 53330676293649) (lf 5973401625) (lf 3309861) (lf 53330676293649)) (node (lf 4228259887) (lf 59380608049188) (lf 138551351017536) (lf 4228259887)) (node (lf 9076653869361651826838) (lf 16175177933) (lf 9076653869361651826838) (lf 9076653869361651826838))) (node (node (lf 100615985504407) (lf 15906611405) (lf 16980598971) (lf 100615985504407)) (node (lf 125905424130211) (lf 14967070875) (lf 3219847) (lf 125905424130211)) (node (lf 62126769446953) (lf 9076870068535266394310) (lf 125358687682646) (lf 62126769446953)) (node (lf 35738356244535) (lf 1144046262788374702) (lf 35738356244535) (lf 35738356244535)))) (node (node (node (lf 40133852274697) (lf 140200551833759) (lf 8188248114) (lf 40133852274697)) (node (lf 7969822186296669536392) (lf 14832787653) (lf 141304358756543) (lf 7969822186296669536392)) (node (lf 26940786663461) (lf 140202833862815) (lf 123156577386536) (lf 26940786663461)) (node (lf 483379) (lf 128108608659657) (lf 483379) (lf 483379))) (node (node (lf 1433745) (lf 15369576645) (lf 9224480056518695862450) (lf 1433745)) (node (lf 12819095703) (lf 122610110881991) (lf 141304224555201) (lf 12819095703)) (node (lf 11745452195) (lf 9445746397716005126304) (lf 139650191573046) (lf 11745452195)) (node (lf 531454995955236886) (lf 200118633341028) (lf 531454995955236886) (lf 531454995955236886))) (node (node (lf 7748434236364146507923) (lf 8560262142083443769480) (lf 17114783959) (lf 7748434236364146507923)) (node (lf 106113677861009) (lf 5973286937) (lf 3178801) (lf 106113677861009)) (node (lf 7449600047) (lf 130307766132933) (lf 1835104) (lf 7449600047)) (node (lf 101717107875993) (lf 16980484301) (lf 101717107875993) (lf 101717107875993))) (node (node (lf 963857191877664914) (lf 53331750363153) (lf 16846250171) (lf 963857191877664914)) (node (lf 125905424130181) (lf 1810525) (lf 105563317338136) (lf 125905424130181)) (node (lf 16174686383) (lf 9076870068535266164902) (lf 139652339056726) (lf 16174686383)) (node (lf 35738356211743) (lf 62129856946257) (lf 35738356211743) (lf 35738356211743)))) (node (node (node (lf 92918464454789) (lf 1581121) (lf 2007251) (lf 92918464454789)) (node (lf 120407194820755) (lf 14564237461) (lf 9445881521099734106302) (lf 120407194820755)) (node (lf 97318121824393) (lf 1144036915530088606) (lf 138549740404776) (lf 97318121824393)) (node (lf 12282388627) (lf 128108608430249) (lf 12282388627) (lf 12282388627))) (node (node (lf 5435957257) (lf 15369543813) (lf 2023543) (lf 5435957257)) (node (lf 4362346527) (lf 9076798002144061571222) (lf 1157564758318907584) (lf 4362346527)) (node (lf 129204361715875) (lf 15772459235) (lf 138550948364346) (lf 129204361715875)) (node (lf 105015642841239) (lf 139104127639781) (lf 105015642841239) (lf 105015642841239))) (node (node (lf 10268876933) (lf 1925339) (lf 16577650871) (lf 10268876933)) (node (lf 864779649745617040) (lf 123709622509721) (lf 3277151) (lf 864779649745617040)) (node (lf 11745452199) (lf 9003056068993060733092) (lf 2064508) (lf 11745452199)) (node (lf 549473243359494186) (lf 132507192090855) (lf 549473243359494186) (lf 549473243359494186))) (node (node (lf 396334361072549896) (lf 132505178579089) (lf 8389607532) (lf 396334361072549896)) (node (lf 1324087980348211239) (lf 16980353243) (lf 123155503644696) (lf 1324087980348211239)) (node (lf 12953460905) (lf 57731273498697) (lf 126459138850916) (lf 12953460905)) (node (lf 106115691405495) (lf 141303419347177) (lf 106115691405495) (lf 106115691405495))))))
set_option maxRecDepth 524288 in
private def p2470909 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x932304c20b0c111b2e14884368d9307cc11146c786820d82362c695034d1b0e21c83c509191b061e882608d7f0f2c1304581879a1602054c0cd044901f6054807c8d7b05bc11046bb82de196235cc4170332149a35bc0c30d0116061e985808d0305bc11244dd89ba134a11ac2350d010ebe1d783ec8d6b05741f6436f88aa0fa41b746b38af20e3c28b46b1887e16f434846af883610b415341b781f606dc03181218126048404a4603883a180a32ac023007516ee32a85bb09f5195616682d709f90af615e82bf08b6091a321c43d067e10da2c9c43d0b25162602e858884df09bc13582aa813b10f41b0406983460a3c034809d00ad13be20d842d055113ae21084350555138e0ca81b486e70dcc212837689c30b4432a44db88da190a26ac4db09a900ce270803289bb138426e44c189c21302268c4eb09a1132e27784e28067132c01944c7898e00ca2fdc1d70bf5056e0ec815a88a30c04228465d86021972084c4550211190e14686428cef0e7433b4629887a18a2356c3db06d11aae258831506691aa622d824306dd121612184848993132401945df884a10641b0401f803e04a20adc0230bbd012e025815a8d4f0d0407246a588560dc2351c07503951a860c4817700751a7e034829500ad1a7609d80e48d370c2c24942ed85da0bac250469980e60af234bc2f70bd51a5627880e90a0113961e4835c85870f2407a835c857b0af421382c2899b13bc26644c989ca1322349c1b10565194622086508d231114223852a8d1f06540d9468d879e102a345c1950b4d1a2600a82568d0f039c342c195034d06ae07481aa8d0701b415f464585ee19f22fdc1cb039201bc2fd45d788821912252c209040e00ea251c18b0bad085e10a82170075108e011804e86c7129421184a286bb0d8c20e835c821304241f583708d030e841ac467f882606a233ec463090119be19e866e8cf7018c18582be8cf304e407246778832107408483e506e1009e01381308ceb183c0d446178832107430b467388c6124a338c063056519be22a83e306dd19b622a8345086d19ae2118419079612322eec1d30bb909c613880308cc3119432fc2f9090119260ca866687170ebc206411b81d20e2c08d464385fe0bd2058c1cd0396058c05842ad83de088a152c2a5083e0ab2320c423039112160148254830b019422981b482eb06140ba803a85a70b4c324423d890a08f229bc46908d613b4300846f0a8210b420d823b0556065c33244c5898a00ca11ec469047a19ac284423d88d208f4321445181b6197a11ec46908a208f42c2445188d613b4300842d0856106c1e8823b05560d8402e862c847b11a411e852108de198c2a0423d88d211ac23785410c02198427681970cca10bc216842308360aac11e822303da07bc29b81d70392072c22886408cc311a4336850908d6180427680bd0cbe19842be466d88d219ae23785410cd3065c333c05b0351199602c81a88cbb10b420d865c8cc703a42cd46618192190a32fc42d08360b9432ec33b04c60a8a2c4c06d00ad114607d81050206162429b8451033207bc0d9465b8216072232cc0c90449195e1ca835a8cab09d4193465380ea0732328c4470a6d193e06182228c9b01cc160464b80e6072a324c0c50c8f0064040464588861622321c1eb0aa1022604481288c8301ac001463f8206072231ec23b06c118ee07d836a8c73057c07181408b67034c2d9463780e607322d5c4510b5518d61cc812a8c67035c0c581d9046118c601981fd0992139426c462f876a11fa316c0f901e2000a315c23b054518a619e8237072e0d7a313c43d01ee08fc1af462580e20afa311c3df06860dba310c3110c3f0a4415d461d80de00ea30dc2f7090105ee0bd803a8c330ee419f83588c2f042c1ba45ef80be0aa20c8c4690bdd05f60c8817d0075185603982430581184e124839f04891846231847e8233046407f403f849a00fc1254005825604b40eb8005008600aa2efc17f0bbd183e20a84808c1b0bdc155460b846e0d62304c4590395181e18a8457094107ee0fd85508bbf03b409442018402177a302c2110395180e21882a68c0311ac23682608bff04c407081328bfb040c0e645fb820e00ea2fcc3d306b517de22184450a36090c28a45f5876610222f9c26b04d212322f8c10b025d17be1f1849e8bdb090c22d82c08bd7119424045e9887a08dc1af45e7820606740e645e5820604a22f1c20b08b2127a2f0c37d06a1177e101803a8bbb041c2ecc5d9040e10a621481ce8bb7040c0ce81c682b7056c058c0b10075176610381c68baf05e401d45d5851a0a9a2e9c43d08620d042e682a88ba3115c15f45cf85ce017404b45cd80ba000a2e5c28f00ad172628985650746159a2e3c18d0819171618182a68b870a2c16045c1851e10da2dfc33d07320dc22dec28b057d16ee16785628b730a2c15d45b7876611fa2dac05d051e0a9a2d9c0d9007516c617c83228b5f0bdc15345ad81aa037401d45ab81fa06ca2d4c3c906b5169e07481a68b4b065c0d445a3819a088a2d0c1ef0b3f0324111459d852a10da2cdc197034d16660ca81a889db0bfc183826089af0c0c24644c38506063c2064173806605cc26184ed09ad165e1ce810b0261165607e83688597114c03282cb0565164e11b82a28b2316442bf83810b0116461c4837d0b0d) (q (ReplayFast.packedGroup 6 0x44e22081130b1d14de19e83c50d8210e429b86570026000c13f876c8127110422285770cce142416e80928357194c38c81cc8127024c0f684410cce142422285770ca201cc21f81ab0a42075c085800706d906ae22081aa86db09fc0e641ab8d7a1542049c4410aa2199c28484450aee1944039811b0a4205bc04982df0cb215f208dc1d70216071a049c4410aa205bc1b685850882199c28484450aee194403981ab00b2024c00a811a86db194422086670a1211142bb843f0f0e15f43b380e7067a01cc1458715087a0afc188878b06da074413f85ef847e17ba3c5c43d0f130d741ad83c104c11e1e22086bb0aa11e16085818a85db10f415482a705da1da2098c10b031604c23c1c23f01f20272068c0d701a200ea37bc39d0ded1aa623983190939013619e83950d821aa420284070be6013414345f9887203d42fc4655812a026c03886548f0310bc21681cb09320afa3bfc10b0ef200ec21983eb0c251df602684068ef7043c1ba4779842e17ea321c6430ed1007600e809a8ee7009401d46ad8042075c08581c7039a1c9c356804b01211a961cc862689df008400380970096003c09441cf87c61a9202ac28b087a189c001805500a210dc0e784ef08e20982352c39d0d49184e1bc861306e11dae145876b0ee51bee3178573073a0f8c1b946a58d4a1bea3b5c4730e521daa3bbc3e906860de22b8c443088a15c2089c43d0822104c0d3811308fd1c9e085872704fd1dd63b485ea8ee70e6419e86270ee309fc21b476f85ee13823b6c293086d1b8e371847107d212723b2c4710ec91dae16c87690dd509f6180833b04fa00ea33fc0590cfd197616c865c8aff1d3c2bf460d888a104c3ab45eb885a106c2d285eb00b218323b4c23b04c1178e25783e30bc51d9e20981a68ecb0fa42f146678826199a2c5c237067a0e5c360860b0ae60efc14582ff0b150d7611d83d506b91d8e1f186fa8c0b066c3024761887a1bd22e2c43b062a0a2c16c83030b8a174400880608ebf09142b8866f0ae5018602880608ebb169c2bc45838826169c2c1475b88ea066c21b47598cca0aa22dbc411072e0cf42db860a8eaf169c2b7474f8826169a089c0e70e9d038607081128eab0c0c21446f58822104c37a475388620a5c1b0475185960c3a3a7c3b306b516a607a833d0b511d36208865e8e970a2c2c545c184fe17023a4c33d0792182a36cc475034219b2015c399005500461518011054d10a615182a70be61b62015c33d0852189c015458b85b6164a0d5c413035516062c083c90b151d1e208862e8e8b08dc15240cb82e2032a071c0e30225192e22f864a8e870b742dc467b8766184210dc48f0435124e33d8492822f111c08b4679820a19e231ec0f107aa18f23a0c3c107aa0982273c40d04ce101a019c03309cd0ee61dc835a8e7f0eec1304683862a0a4c341473d882a069a39dc1d503951ce618a82df066919e60d0834501da19e239bc0e906a11cd61e783bd04c11cce21e86d306b11c0e0ec80230121060622f81808b8b0a2c2e241b988a606e230ac44f056506061708614803f060400f45c58876171237dc4570df5193622f864c8caf0cf432b4235878e08d22c4c2930b11194e22f865284ef117c13b46ff87361bfa360c3c50e050efe1df86c086df0d0c1b7406980ba01a2057c0af00f11cc6022802c8e5f08dc154472d84e60c9a1c1c2750706092a395c035004601e404c472985f61b8e1808260858b109420c835a825f042c22e8046803f03cc00f404787321b8a015c047005604ba13bc29300ea0b12067c277019e0c9a1bfc37f06d50c3618682b08017002c094426985520a9c13482408e4f04ac00481308e4b03cc099463f833a18fa391c43105550dee224837a8e4300a409945c585b2171238fc31308e6128238ec19d021e073238dc02d0131001e04a800701311c660ce8002808f04ac023812e8d97118c32f4653833e194a214c0f706ef03bc00141c78852071a14ac45b073e090c1bb41cf88e6115c3654053852a014c17a418b83b2062c0bc84a5007601bc0e7471780d6173a38ac07308be0b742e1471385f21c4602d86748e171154385468d88ba1a32387c3b50c211c3630781a68e170fac106849e8be3075c2f8470980be000a383c1d70b2d02be04d80af012d135e21d84d68a8310fc2228447088214f4291854105be042c0eb8073062a1c160e684350ba10646254845503211c0e1ca8701867a10e41ac46ff87be0d0c35446fd87be0d0c1b8466f872a19ba37dc315095a1272305c43d0c151be61f18455093a02ec24f46f78306101a0c2c19503091bd60d485af0901045e0ca82210366045c0d345af80b216ba356c007001e04ba062c0c50b610dee1bd86ac8de70f6c1b346f1861616e2377c19d08ba043c0e846ed84ea0c92375c28b05451ba602f82a90016025a373c2390bdd0576207840502ba0fca169c05b05a51b96059831e8dc70cf41ba46e1886a0a9a36fc2e7055103060fb80c1044505ee0c7817a87ef0fdc12546dd85461b6e15386d98022090236bc2fb06260cd2277c4ef04d21aba346c1d5094a07240e581110c3909fe0ce819f000506e603281b88313062413f868c8dab10f411b835f0da7107421882a8889b07e4226849289230f6424846d188ba0d1408783708d9f11040f986728197032c11246cd8032) (ReplayFast.packedGroup 6 0x63c085801f062a011c03981d705be1c12023c43f012600140c7801f0216073c33385050cce011c28081110e8e141a088c005003e17140494047887e063c002801f0126042c2df83e9087a1daa00fc18f000a024c2228667087e13f4023801f0ae5011e08583e3073a12b430984c308661de200fc093000a111433384fd031e042c21f801f042215040888245008e15bc10b87470ae9085e0498005095611a4222843f031e042c33384fd003e08442a08111048a011c3bb82e508760c0c26b8429051a08561eb8260831f00140268093088a199c278851500e60c5416f855080eb1d1c29a4005888e001403a852d0e9a14d2002c2bf021609d421f800500e6075c13e4005857e042c13a80750126199c2088413087e141c17685010c5e14141f1839d0dfa0a541b986d106e210ac21982b9042e084410a818f034e11fc0a080e7076600140a542b9894e0ae40e842ed80ea199c28384f509fd0afe02685108037093401f801a84eb11140268515021601d42ba866709fa024c208843f003e084429e8111048a011c37d856e803f199c222801f09f901d6223807504ea07ac292427580ea111c21f80930d22013428582bf0a66199c27981130a5209d429642bf88d20f8c1ce84a90df205ec27386a90e7e101a13ac667088e13cc348841305ba0a2c21d80c9035216bc270411385c2090c014839f090a0dbc12b826304c20c6430f407583d6044c21f827500e601d40eb810b04fb194c0e68421086a06ee0ce819180e60b743748002830310cc352827e80eb024c03a82750226013421f850f0a2e09f40c8851d07c612a4354807308d20b74145843b093206042f9824104c21ba41a181bb086d0646026809304fa01cc234843f05ba0a2c21d8181057e144c24b80c90ede10a203ac11304ea01cc02680930236064428e851704fa14641c482ed0a260b4403a42ed80e6046c02685f70e2909f6049843f05d909d62228554822300a41cf85f101ce166a00fc445009a145408581d7012610fc08d863f00d601bc001801f0efd01d613a824a809b0444026809300ea12c42238667087e1a44279831505be036c35586d70dc5044602680930416199c2228075096210fc38f81110eca098406d84b104160b94228870b09420c5c13e411189621d9410584fd04c20c54303836307d616b432e407580ea111c2098509022214d427b869105ba1522088c509009a024c21f820b03aa15b4039873b022215da2b6c44500ea15d4208865f0ad915de03982dd000e09fa176c2dd05d9142603a81150cce104c28385090d8a13d6333809308ea13d423984710ee914263338093009a111c27980750a0e10442f185050c5e140427fc33d0cce111c279844509fa1044209843f051610f421b819f033a06a40018059047e186c155407583d6013603a804d05ba044e33384f880eb0134222866709fa0b9422284130eae024c02684450a8e15b433384fd08860b9c35d875e809b013403a84470826044c28484f7012613fc18a80730aa30a2c2e84509888e01d408984ff0a1214d42a4c28b0ec114de238847304c1148636c84a707d20284130872905e9142621f809305da13fe2228575088a104c3ab8691012610fc19e85b7048a1d9c07384ff08e211cc28444ff887a0cf427f8509051a0db43b845098ed209841ea809c89ff10f419e87770782043c04e823f0b82000a089c04d00ea024c21f84690956044c18a849d07d20fac2d9873905fa0c141304113888a104c3ab804d012611a425583d309ad013602681130e9e152224cc469051610ec154805f00ba000c13f866c8227013408984130eba104432f85828227044c0268075088e104c24c84f78b4e14ba24cc11509321acc39b8578893301cc209843f092a032424c82d103520164145843b057e0c2c15382f70645126620985a70ac91256121871482271834026c0750126111c222843f009a151c1768524809b044c03a8447087e024c176843d0516013437a8534809b111c21f809305da14b421e84690d7614cc1f184a9078a0132176c28b06da10f419e8073057e09fc21b8471092a126417686ef0b990db621e85ee8227024c222844302261d7c2c585b70ae9044e0b784450cb215b203ac1150cce01d434a876680eb199c27b811503ba199c22284fd051610f404980750b8a1bd428340758cce0cf422384f3088a13f4049843f051610f43ad84f5022601d41b6850507c60e5433786d106e20ae400181c3094e08fc0c885eb0a0d0db633386bb09fd044e21e8667088a13f4145833d088e13cc0498413087e1e0421b827f047e1d62049c4450882199c21f86510a1215dc0398093022614840eb810b0236194c0e6804b033a000c01080f30251044e22086510cce1424222857700e6024c089811183aa034408885d883570e3c39b41138882154404980bd02260db4340858c8227110404980bd0226163422086810aa1024e22086670a1211142bb82dd0ca211043338509088a15dc049807303aa19fc04a4093888211142bb86670a12194421f80930b1a06ac29b8520835701cc0eb810b073a1ab40d54537888214dc2be436d8882199c28484450aee1944039843f0b0a14840eb810b073a0db22c2c4410afb1d3c2c245378882024c089858c86db1ab41b6411388820e5419e84450aee194421f8113078a10e429b80f10cad))) (q (ReplayFast.packedGroup 6 0x155a1d6c4ab0aad0e3e2588556869f12dc2ab42e385c6155a160c38f01d20b02038c4a9096601c2160c48d07660d3a103c42d08d611b410341e3859a0ac20efc23705ce174a0d9c3b501d2078a044c0d1020e02242ee416785820eb209ac1990366077c07d813502cd15f61d387208af718e40a542b783320ada1f5c0d707d505660ac80e082630e7c014813087bb10bc39d42bf82ae0f72089c237087a0afc08980ef01ee0924001828b00ba0aa2281c34100050c8e1f1849c840f10ec27685028317122c118404985ce0c8a021c1d9020618fc0c58207094a17fc06880430092108a023c047048e1c522bcc05b0c8d15ce0f880bf04450b061608023094915c6252823088a3018c228422b83b208ac251806f038d15be0eb83728ab709fc03981d5000d0aee16d82ba88930e142244375873a1174085837486cb0d9435a42c18582156a1d7c365075d0e0e1b2838287a30f442ad456d8e0e156a2a8c6230ab507460e8855a89ef13dc2ad437386e6156a097c12f0ab510ce219855a820b04142ad4495892a156a026c04d0ab51386270855a830306042ad454b8e4e156a2a4c6f70ab5126624c855a8237046c2ad401f803e156a098c1310ab51506309855a892f125c2ad402b8056156a29ec6790ab505761b2815c8a6f1bfc2ad45338cae156a298c6c10ab514be346855a8a5b19dc2ad45218c2e156a28cc6290ab5145e31a855a89bf17b42ad410f821e156a121c2430ab50f961f2855a87d30fa42ad43df87be156a085c10b0ab5115622a855a88b7116c2ad439d873a156a1ccc3990ab50e7e1cf855a87570d941d5445d88ba156a1cbc3970ab50e6e1cd855a87db0d941f6437986f2156a1b8c3710ab50dd61ba855a89b30d942c843e387c6156a1f8c36507e10d0e1a1855a867b0cf42ad424986ca09221f9c36507e50ea61b283a8848f0d9412343ad8b2e156a1cac3950ab50a861b283ac853b0a74150809a89070be424144c981de1792045c0d101161772089c2e702250c66081851885370a3414d8318815302a42cf44678e821b1a18cc43d0862145a023c02905ba075c22f8073008d0a4614882bb0c420c640384445800a065c1d2c467082d0b061ce872706e501b6149806d05810dde003871a86df14240d34323857e0e943138376861f10d433881cc856f119420b4215878608520fec2b704890276391809c83c71cf423f41438286078a062c3a306dd019606682d5064602ac26484df061e111426484d90902119403281fc8153033416a82f90cfa02a40a78661018a0c9c0558041099218c426f8750815f02bc04b451d888a0e141b5403380660f72176c3c105d9146e0cf86a2878f1da41e3451981de04aa1c1c5530706156a28bc74106c114260ca81970a450f462f983d10e0107760ee81ca8a0b166429a407d814e01f2281c2a30a0308cc13043c7878e0d6227fc479086d019603282b28773109c36e426b867e0ee2006c00d048209ac0a542bf846e0e942f482bf0da9104e11f84fe82db05b420944ff80be0a9227bc33d072a195c1ac801f09eb004c00144e9885a11dc23c87690545007602f801c89c700a4010826889ab135427441d188ba042c0e844858a76119c35c42538ee6094a219c399086504c622e8130889710f424241f3800a07ca098c1d30261112622486f28573112c15c419185160642270c45d0f09135e17386e686ff113c1bf44c3883e1d4a24cc3950b51125e1ca87488927035c3814485868218f2228c00509c510fe002868e84db1164302401f88ba007a0afc3490b010036136800c81c7057c0714433867a17e2214c1710827031c112441188be18da1f5c02301350dce22e865a86df0f24207436987b217d21a2c72d0815054e0a98368861b0f6420442ed867e0d6a15fc05f0ba50ae62318295832a105a082c0ed020a04b213ec6db0dd509d61be8366843303d4162421780ba1c220f9c49309c5078602c8598839f157c231841683770bfc3b441a3834616720c7c15503650036006824082b709a400982a880e301c42b04113805208dc1d2825480e301c42ab404588be01cc04b8095008a02c2038c54300ab01c402a411185f219d2084c43d0e5d01c60f48070814b0c342aa4093832e119c0f986c90b4a02940f040758042000a038c6cb0abd015606486c90a75013622e871c803f0d143bd4005800a110c00f857b0bae10fc33385030ae20b7c223853100e60c542de401f800a15c422184470a62199c28180730bae10fc00f820b03aa1cec2108435033e06ea00fc443000a10fc2b886670a06111c298801f03ae01cc16e8715048e00a4023c5cf012e017c13f85fd0005007e00284430a3615fc00284430a960014221801f0b0e111c29886670a0615c416e828b0e2a0db421e8247046e0e842e983c906b1007e00284430d76146a002c4470cce10fc049804d000a007c34884f30a160c5416f81130d060154299804703b212c406d86ab0672099414480370caa017c001810502b5015616f831507c60e742568763039e130c1b1842d02c6189401d4047803e111c023852f087e024c348866709e601342858113000a0b7c145807508d212ac21d8754808f111c00f80930cce13cc026850b000a0cf41cc81090d2210fc16f8683062a0a2c21e86b100aa01c407786d906be086411d85370a41007e0028093087e) (q (ReplayFast.packedGroup 6 0x5562cb819f086d009e0138154833b0f3425584690b0d062e11281690315063e1dd86be83170bdc24583448303110c13a417984fa040c13d80830665059e1d1821882b714c40dd857e82af0a0425d415583020dca0a9c2cd088e1a4c28e402b8622042c01541518cd214ea0a2c6010b0d050616c85b8800f1444293800709f101d626880748267055c0a9413180ea006c26084d2824b1df41434097812a1cc404b4123851e0a2c03c411f8516116c0f9411d876a0e241a6411b8b360cca081c28b05b20a9a079c2e3057503be0fa818e81af07dc0da40d18682068421b40b588421b82058c0710afd02761f184a6811f111c1c38594811b132c262402782160e7c013408b85ae15e2044c4b104ad021e0ab8151044101d61b3836b02aa03fa034c2e5097d018625885810461004e0088061054d002e009800a804f074c10484a50946009a023c343076100560c1857c800f011c2aa845f00e6075c16f800704fe1044083810b00ae02c401d80150176091c34c40578046036404c40078aaa0b7c023845f00e6075c00384ef01b206f405840478aaa01cc023811a808715540eb845f00e6179c02187090aaa0174021c1d708be01cc2f380570006067c329851b008a042c17082470085015e03981d700420b7404b404383ae011416f80730526015c13b80b505de0c7413680a2805f0084392400d83ae060c18c400980d200a40178085001a002407781250086109c046841902b500260068069005e01ac004800280d301d4034800301da0032034c06b00ba01a203ac0f3001901a60eb85dd01a20242017c00d03ae047401184a5038d005601482e90131003600a800d03ae00bc2b88231020612940e18217092500be00a81d70946089c03785db038e047c10b8090802b05e4044400d801a0054083802f01a2040c0eb8069000e1732034c00d002a041c017810300d61c22017c0d103ae0fac30e8094802b01d40eb822b0252008401184a50bf610940e3806b00de00ec001813701c9003617381d7045e035c0458087001a01ac037808d025204cc0838103075200ec2018423005e000a006c087011e075c11485db042e0b9411481d7038e03ec03a81cb084e106430485db0bba08bc06b808b058e024424980150042000c00684b509b209342b3856506f615aa006c03b00d202741558241001a09740a0409d80760274138825d0af5023e114807503ae072c21384190bb61774043822f091204c42c583ff02660084011808f007609bc12082ab0006027602b809f0611021e114822f00ea075c0438133004602342fd82c509120f24098408780ea075c114808b028a021c0e581c70bbe048c14f8090810f05141d1807503ae08a4325822f0116035c035806f011a021c09484c9020e0714172843d013a0a741b08167031610ac19f832107da129a0b3c2eb0635027604e8002828b0e8c03a81d70452192c11780d709120d541a9813100de02340438129020e07141d782e506420514216847108e609bc1304145886e129c146831a8263182419082e480eb075c03a817f025202240e08091033a067c3844075833e067403a40d783ae042c27080d70252145c011852f094a108421a811b010a023427140d789c2075c06b8023024a152c29740d781da042c0eb80d708ba0734035859c81af06740cf85a901ae075c09881bf050a0242098c19f033a13d42d480d709c2059c09881d7023618cc0a2842304ca026c142c00f00050996043832f050a099427545a98a5e067c0ce859d81e6000a2b8c1d702520224011857081ef105432f409d887a03dc11f809c8b370364069803a8b2f0a3c001414d829a05ca2c9c31f066d164617182810675163e12d827b066e02ec18f458d85ca0c0c2da417982f2034215ac2e70b2506c60d882b48b1712c406d823084b30e9c14082588b0f10ec181848c8b0b0e141b3432386260c8a2c1c6a10815160606a80dd007515fe17986c28aaf0a0c19c4305806e0a1a12bc3a704ad0bf617e830504c1009603981d501b602642ad8025094a192a18ec2ef06390aee14682fb0b250946145845b04860aec1cd825086471154191426388b60a2c1314487860211b617d826088d709ec19d4311825e042c329824485e711bc29d819708d611b43b4842d085610e42d281a700b2039c155848706c10bc617882f3086d094614082e30622090c29b850104a112fe06d809484fb0a2c13e44bd84f60c04198440f872e0cf4305426384860aea12bc281081d095612b825504c6098225dc2e901b60cea25cc4650c5d078e22781e2878f096c1e3408983b202220b3c1d902cd044e173811287d707641f5420785c6081a161c3a3058501c625a807086430c8425d44b7864212f2184c321061112ce19084be850f0c84143428586420a1218ec32106390c6e190831a86730ce42ab43338666155a19bc3370aad0cd619a855686630cc42ab433b8676155a06cc0d90aad037606e855681a7034c2ab40d581aa155a188c3110aad0bf617e855685f70bec2ab40db81b6155a16cc2d90aad0b7e16f855685d30ba42ab432b8656155a141c2830aad0cb61968556865f0cbc2ab42818502155a194c3290aad0c5e18b855686270c4c2ab4315862a155a13dc27b0aad0c061808556860b0c142ab44ad895a155a258c4b90aad0b96172855686070c0c2ab44ab8966) (ReplayFast.packedGroup 6 0x4a40448079017602dc14582bc80f300440048535088e036c25881d9031a08c403c82830042080429f8199074901e60fd817d01b612c40948339081605dc0b281e50439007606d84b102fa08c4008814100f2007429a414182520ce420582eb046a071203cc1af01b60a0c0a08377037e01e20a0c17d025212c406d8231050600ec0b0816304f606bc00080310d0e052a094c2fb0e69028e0bb81970455026e0bb8197028102460c7825c8043082c103803a801f0e9c14084b10b8d000600080210252003c04d809105be01e2022c12503ee0982012c017031e08aa00ec4b101b607f4252820905060ce417582350ab6011414c82e501b612c40fe84a5041207fc141801d01460ce411a80250aee19342088589048e043c001415b831e07f4114412583420674130409f84c2027c34f40ff80220bcc0ad83c5072a03fc1ef812484cb1534008854e82f30a2c16c819702ee05e415e426385f6175212ec1b9043d096e1948257877a160a12ac1f5043d06061ec818103a1012e20d8419083a07741d8821f02c200ec141804b067505ee1408591074e0cc4059807f02f60e2c2804251891e12ca10ec48f0439093e24783f08487123c1f74235891e0c7a117c4a70ac108ae24e8560845312842b0421f893e158210cc3630ac1084e18b856084230e3c2b0420f87d21582106c2130ac1082e1078560840f08342b04205840a15820fec20b0ac107d61f3856083bb0f842b041d187c615820e2c49b0ac106e61088560836b12bc2b041a5895215820d1c4550ac106862398560833b11c42b0419788ae15820c7c4590ac1062e23a856082f30b6c2de41678316004209bc2e502f1035e213830e81030004040409988620262043c43d01ad00ae043802a825f113c2c2408b85e6022a033c45300cd04660eb8136821b03c43c440ff88720f42074c479034500f623b803c81c703c4086402783a6009a006c3a3001902260c68088804b0ba401240c583060312066c43d09d1032e19f80e281870f240b340a988761632052c2d70aa50276213841906520cac36e4049836a0122043c043025e0abc122408180ba0862009c01303ea157a03fc3130ac101f60fa84f880b70eb42b04047887a09741e3402f83060e74017403d827a011a00bc4ad0ac1004e02d80170ab202a4009855d00ca154c002803d087a06b42cc80e703be0e1401f836706d6093412580870232137413c4065887a03cc17182370742186413083c70862020a01ec43d058e0b5c16785530aaa03cc11b83a10516186404182608027005c2ac803d05ae0b3c2a9855500261d2a01ec0170196030c02d86b70c9e08940d6807d029e03ac26684c4806f00142328197082d005e002847b043e04742ae803d0b46033416a822502d2053c01b807f0aa60e3400b803f06a20d340d281cf082e11f4032403783da0b542ae800500f6155405282b305620b2c2b080630616149c22c8081013a10bc01b4081800a0df41b3836b0e6e0afc26a80fe80ff0b5400282db00fe0df42f0836706d60d3439b80e707b203ec1d98511074e1024203812d04e612dc127832508ae1bc203fc2db05160e6c131824309be0c2c031832500fe09cc344403d807a0b5c1678553000a155408e855d04a20a041be85e101d214440c183a706ce0da41a6403d823a016c0d680e90186193c112808100fa053c01e817282ef0c542b0415d885e1902092c1250809056614682e505f60a9a0a2c2ff0161038e1e0878281c305640e280e081bf038c1d840bd833613fa04cc237083e08d4146861904c1022e1df8586810710f4180862a80270bdc3884011802212ac009403788ba07440ee401384b60f340a24011895607ac0c78013006e004404184f9017a05a40c182250a8a022c2874083802200dc0bb859a802306740f5818f0956161c237846108560c0c0a2866b04f608a4009801106760cdc17282d9061607f418f84f90b1e02e4041837503b9020e2b080df06f203ec04c808281bf158422084908133113429340838a72151c2928099037100de255818f0606161c237814504f6004420583e5006e054427c403785ca0682008c4ab00220c0c2bf40118456004425582610796004e1038586802312ac123819d0456098417e866b079610ec2c3842d002609ec0ae83ab0306102c1f9803700720042009c2d90206170c23580830025004621d81eb033a12ac00882e501be164a115c4ab04ba0eec0a24229884210bc24642278cd2143210cc06b012d085e14582db021107ee0be858a83ef0c8c2b0405185c200a41d3853708b6090c14882548047008c028872a809310f411b804900ba0a3c36f41f583d20542098c2cd026104de2cd809b012a008c30e410d821a04dc353412383d207ca019c447006500b60168035024507ce331853a83df0d3c2c341df879214ca0e3c18304ad055e2588156838b0c1420441c381e2119a00bc14f0c8e020403e801702e507060f2815080230a8c008824104b609ec25e86e50675035e1e484e506b21ccc00785d280cf019c06b41bf800200b4028413f808614aa025c04b081504ee1a3813b076103be1d1826a811f165c1344033811e16ac07781f7006504061a3869c81cb0d1c080813f01c906f616e828b0b6a004400141bb83d6157a04cc1ef03f5014604c8051013506d621e843109ae077a0d0c59b08d5)))) (q (q (ReplayFast.packedGroup 6 0x7c00385270572155200fc00705ca118c00f852703f2047a00fc0070882091c322801f061619cc0fc8526803f0a2c1728743057a106409b401d800a150a00ac00b05ca15740c181d7003a0e9c01480150e2e00f412c401d8016010c15781d705ca15740c18245003a0e7422e856d021600bc290801f0a960734042808e803b010c0d7807b000e110405185588017001427c80130a8500162ae8001001612c40ec80070306036c11881ed000a0b94231848105ee1a6c19a400b838213e2000c55d0022001c04a82650a3e061c258800b05ca036c0ec8009003a034c19a82310676055c05d82830076058c0b0800100620904152805d000603b409584010295002e0088038800f0084005800703ca198429d40218042157a022c1a30686083c1b8402183d6002e0108115000e011411e8543001615741e681a5019210ec0f4848d0a760bdc11182250b4215cc0a7817300820c9c164807d0086149a005c543008a00840038559009e01f40648115044a088c0b4816b02e207b40f4853b0b4a07c402c805100ae13b429381d70ade042c275800b04fd015e0d1843b047a097c1e18343041e019c09d822f091606f4185831b027e150405980b90592042c09086ed05ce14a2028c005071201d4263404f8a86001c02280c903d20ab429d40458a86004c2af85430042001c2ac8045009e0be4241860f0696069a027c4f9009e0be42ae860f034e039c028855300ae149a028c2f9000a183c0d380e7019208942cf814f0aba060c08a80c102e6154c0208029074e0c9c09682c901f615541b5805080af075c00a404f822a0b4417c80c90cb2167c2d880cf029e012e0558172808b04742ac403d8bfe13d2010c5110042048c2ac4023841e00f2010c5110abe001c2ac80f70b4d003e01d8773009d001e00781eb000d003e0038211008a003c0fe81d300ee02dc0c684a3042608640fd815a801f00840258007008a003c108817f03ca08c406d80608043001c022800f0096008410281ed0a6a008c02b806182a2141a02bc2df08a2015a011c5350aea061401184f88097001c022800f03b200e60e08506801f011400380d5012201140038211014215740c6800f00c208c401c81f504320cb4108818d0816086403f82570095003e02280a10aba0244003822d001d012e1e78260801f001c2ac81e50a7611940258197000e084400780d90431003e0038165088615640c681d90a760c2c04481f5001e054427e84f309f604d40d8837e8113084c003818d042200ec141808901b306042ac40898b0610340a48127009d012e0ec81650422012c0948089048e026c2dd40a1800e15640f280a081230244003802101ba011410584a30422045c14181bf01b20cda08bc007040a15740508558804703740114091838a01fc00382050ab20244050855c80470b9401140a1897214ea048c20b00420844141811680a7068417d828d04c6014c05082f4801f07d4007402383b2008a022c045000e02440f28226822f062412b826080970b1c19d8335050205dc2dd40458096001c04882110a1613c40c781fd03aa036c02240d983ba121a025c55900961a2c28f406783460674107821e8097001c1088559029a13c408e80db05ca15740c3806701a6012c10c833503ba11b2025c0070422034c109807f04c206740cf83bd03ba012c10f85910771034e180846a80cf036c108820b00ce0082048c0070ab201be0f281f280cf0a0c06c81770281011605b8175042601bc1ee815a800f001c03e803f847a016c2c383d7078607a406940078a86004c27c803f000a157c04881150ab204742ae801700ce01141578006808b005c0c18115027e028c0ae817904ce0ef402240a386fa04c42a9403f8abe156401f8017023a157201fc54305ca02442ac811d0aba019c01f81770136028c25e82470089019e172817a807f15740c182450aaa00fc0ae817904ce04940d9403f832a0df40338553059a054c01f811681a7098403f80d309b506ce0fb81a303a20e742a884e704c105e60e8839d0819036606c855681a70c0c17280a901a505760e8854881230244288409d83d21432048c5430122004c27c40918ab2024404e414d8d16156204ec55f047a016c181843b058102462ac81b30aba005c2ac81f305ca1a2c293818f029a02440ae81d10b3609240bc81dd090e0272051c19d03ba028a0cfc1dd0426096a0bec24502f9027600b846b06760cd41418213013a057401d4091831602420aec18b041a095206ac1d300ee05fc05b407783fa08440e98009031e03542c081070bba07240ae819f02b605dc03b417b838e00a4094817b04b105e614082e9031e062c0dc8091045207d40ee821300fe1404129414d80e605e2031c19b029a018c30a41fb885e06741b2837282cb06341ce821102c9034e19a80d30141072e03f815a8283050419d41bf866e04a4205416583a21034273828302c905360c781b90395045e08b843f029a08820dac543012a18441d983df007a01e20ccc297047e09fc3214155867e03c43c181550c5905960d18021024a05920cbc01702ee060410c417d8346083c0ce80df06f105960e881b5043d02de0fe8211046102562af81e900f3024c29d401d85ca0044004853501b612c40ec818d046204a40448079003a080c05b853f012a0664332407981b612c40ec818d0462) (q (ReplayFast.packedGroup 6 0xb400380cf008200b400280cf0705005600d855e800f00642ae801b00ee00e40648015016207a4038811305ee0c1c003832702ce09cc04f801d03ba0982003c02d000e008200ac005005a00642ae801f048e006c03b80290a3e15a401780c3012203d4168803d009e005401d857505ba0a4201cc0190036036c2a74023805a0b9c05c401b803600e401180318d7600aa011c02305920b440188552804700e401182f90192120c32c83f9064d00c6016810d00921452011c019005a00142878031019e008a003c05f000d00e600d8039058e157402080eb00c20262020c2d10aa500e6002844300720e1c01580c9044605b424185b1026602ac0468054807300840204031803200b4002850f019e1512010c2c70aba00c401c8007800a00b42ae801f048e00c4163802905920b4400385630a260084061806d0005010601582f90192167c11283270082053c02585b0807700141c28031005e060c1258273061a04ba01cc04d0da6041201ac00508ca04cc318402583ba0674012402d89f2004e009802b8032150a013c13b01ca093a011c00505a20e0a00cc1eb0032157a010c03901e200f200fc2e700560184043401b80b2044200ac03704c1003e02b801b0982133a004c08f00520a9c057802d012d0016002810b01ba0054004800f01be00fc08480210ab9003e004800f0a76024c2a1401d8a1e024c286400f83d20012004c1eb000b157c00280090016068c01480c5033600740c5843700ea032c082805104c100262af8005002a00a4062800905ca007c00780230a120dbc0d480e700b2056403480670d2e14ea011c01505ca068c06280270142031400a81a305ca009c0148105004601ec051859701060982013c029051a03a406880850005007e00a82e5034600a40628049019a03d4070801f01ee01a414681a100fe0bec02982f5006a02b41448332801300140058019001215740d1801f0043150c35d8510803f00a406280cd00de03d429e809500d1002601480e1016e002200cc1e50015003e00a82e7017a02ec02280f101f20a34001805d01d500162af80150032001422e8029018a1b2c17285430c220ecc082827f0c8a01d421b808900f100162af867b00320054014800f0042037412280c5020a075413f86cb000a01cc01340198882149c0ca81ce802b01f427c80190076004c2a180150a22011c06e80ff00a201ac00f826080eb0a342cb8075021e03c408082608077006427c803b09f200642af80130a86005428880d5008f154c0528046807703640858013007607bc2a1403b81b20314085845d005200ec05881eb04a2123201dc10b01b200a417f8307000200ec08b826081ab0374028806b01a903fe00c8015023e1c4c28f82d30ad1009e22e80c50006038c0878026803301f400c40df834a03fa00cc0190241036e0f58542808f0e4c3664019808e068c29384f90d0e111c01480c50176036c2a980a50aba0e4415b853b049a006428880cd0a7a01a4037809581d2000a023c4630a4e111c14a402f805e1572022c0f5018a00a4050804700f6067410780df0089019e0628029054a0a9c03d8067051605f2034c02900d2025403d41218a6a192428340d188f2034208fc0dd028e02ea06ac2610d960352000c199000103fe07f8000823b140c000411782aa0002041c0830001022e04580008197032c0004113828a0002032c0650001026604c800081df03bc000404980920002043c0870001043610b800081c7038c00040f981f2000207ac0f50001042e1e98000821310cc00040c381860002082c783000103de1ae800081e7043400040f181e20002075c1090001038624c8000816302c400040d181a20002006c00d00010376207800081b7077c00040d985e6000206ac0f30001034e15a8000819f044c00040cd87320002062c33d0001030614d8000817b0e5c00040bb8a32000205cc745000102de24b800081671a9c00040a383860002050c7410001027e0628000812b0bb4000409185860002047c413000102260668000810b0db400040818986000203dc769000101de0af800080eb112c00040738c5a0002037c6270001001e00385c880d70f04000406986be0002033c357000101861d0800080af001c0754055800e0eda028c3d50001013e11d8000809b08fc000404786b2000201ec35b000100ee1b0800080730d040004037867e0002018c3c9000100be1d18000805708dc0004029887a0002013c10104860de2010c00108ba0cf421e8395008e125c1e482450f0613dc13f855100ba01ac2e582f104c1007e10881a103950076000843d051a02f200ac001004e074c01540098002068c19e843d072a0f240e881df008e03841b84007869200062ac80150a86007400084f9001201bc2884001802a150c00080070e26157c22281e70a7500760038527088212140ca81e9039d00560008055000d003e00481d505ba12540398081009a0642005c0370a75000600081ab0ab1001602e806b00d10006000800b0ab2001400380950a85002e000855903760016387800680031444000855d000e15640c180050882002c1728015003a0a041d3802904b208cc11c8543003e0414001805d036a098417d85d5016a1abc296809f0b36086c199800f06160bbc36781430a75007e1be85e101ce18ec096401d802a002c2ae8001003a) (ReplayFast.packedGroup 4 0x1c2ae806500020454014815905ca16d404786af054a02d4301800300f6002401683bd000e0b9401480e301e604ec2cd83fb07fa0cea004c01903b60022000c02d000a001c014815900020044181808b0aba008c081805b07b6004c289812f0a29004e002802d000e0c0c014815905ca0a9403d80110116016c05a82150152023c00180d901da009a000c0010a21003e0168005000e00a40ac82e5003500060168005002a0e0422180070052056417280cf001e154c01083010026098429a80430232075c16681070892035c0ce818f00020aa2009c02d0026001400380cf0aa6091c1c084430c8a026c098813e8043001401680cf0aa6001c014815905ca16d40478103054a02d4001813f00f603b4166824b03c60394139830b0235003e2af802d000a004c00a83810d0a039c0678247000e0084322809b0aa61554166800e804300140168195000e00a40ac844305ca16d404782a5016a000c03d80e50b3606dc08040158a2200b4003855d005205640178014803f04e407d80b2803b0044181801b8046023c1538603054203cc2cb4009805a001c17280290b6a040c0044015805a001c1728029010e03d4077807a800f00540188006802b00b4002802b0aba001c1c384430036007c03b80c900820054058816707b20d9a003c511000a))) (q (ReplayFast.packedGroup 3 0x16400481ad01ce0e040d4841507ea017402f811d005219d423f80c105ee0ecc069803d0542154c0068043059a0fdc097400d8002078429340098a2200b42ae800100ba01640048709001a1412004c02d005e000402e805f023a016401481a9082a11fc0d683b301ce00f2000c005005a001c172802902b2000408a801d00020024007855f000a00ac0b7844304420e1c11280a708520bdc322848106d603f401a400f800200241fa8115001d0026004855f005a0014003855d02520bdc000802902b200ac1728645002e05b438686970c1e12040738461010200cc154807b006e07740cf83b1004a04f42914009805a) (q (ReplayFast.packedGroup 2 0x402c805f00ba00240088005070e110c0d48193035a039c2af800b06d6007c00140098002016400485a5013a00b400280cf000201640038009002215742a981a903d200fc28483db025e010a004c02d000a000402c80090b4a0784006851f0a7e14d406785530086075c166844900c5003601680050002) (ReplayFast.packedGroup 1 0x5088600ac000805900120e1c001816f0b4a166411280bf018e1af409986f30c61000e01680070aba)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2470909 : (runProg 5 (evenMask 217) (s2470909,get4 s2470909 0) p2470909).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h3 h14 h22 h26 h28 h33 h58 h60 h64 h94 h106 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := posOk (f:=f) (i:=33) ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mpr h33)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u33 (R u1 Z7 1) 33)
  have u17 := (R u33 (R u1 Z17 1) 33)
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u90 := (R u26 Z1288 26)
  have u30 := (R u94 Z1500 94)
  have u97 := (R u33 Z1659 33)
  have u37 := Z1871
  have u101 := Z1872
  have u38 := (R u37 (R u33 Z1874 33) 37)
  have u45 := (R u37 (R u33 Z1882 33) 37)
  have u53 := (R u37 (R u33 Z1883 33) 37)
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
  have u67 := (R u33 Z3913 33)
  have u86 := (R u33 (R Z4003 u22 22) 33)
  have u39 := (R u33 Z4081 33)
  have u103 := (R u33 Z4082 33)
  have u34 := (R u37 (R u33 (R u1 Z1666 1) 33) 37)
  have u35 := (R u37 (R u33 (R u1 Z1672 1) 33) 37)
  have u41 := (R u37 (R u33 (R u1 Z1677 1) 33) 37)
  have u49 := (R u37 (R u33 (R u1 Z1678 1) 33) 37)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2470909 := ⟨⟨⟨⟨⟨(R u65 Z21 65),Z1581,Z2897,(R u65 Z21 65)⟩,⟨(R (R Z572 u28 28) u140 140),Z2054,(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190),(R (R Z572 u28 28) u140 140)⟩,⟨Z944,(R u106 Z2366 106),Z3954,Z944⟩,⟨(R u86 Z1220 86),(R u60 Z2652 60),Z4154,(R u86 Z1220 86)⟩⟩,⟨⟨Z181,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R u121 Z2934 121),Z181⟩,⟨(R (R Z646 u69 69) u78 78),(R u106 Z2161 106),Z3260,(R (R Z646 u69 69) u78 78)⟩,⟨Z1004,Z2435,Z3998,Z1004⟩,⟨(R u121 Z1279 121),Z2685,(R u121 Z1279 121),(R u121 Z1279 121)⟩⟩,⟨⟨(R u7 Z344 7),(R Z1761 u97 97),(R u60 (R u57 Z3000 57) 60),(R u7 Z344 7)⟩,⟨Z768,Z2220,Z3357,Z768⟩,⟨(R Z1075 u69 69),(R u121 Z2523 121),Z4064,(R Z1075 u69 69)⟩,⟨Z1381,(R u86 Z2786 86),Z1381,Z1381⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3105,(R (R Z487 u78 78) u90 90)⟩,⟨(R u65 Z840 65),Z2258,Z3756,(R u65 Z840 65)⟩,⟨(R u71 Z1169 71),Z2592,(R u33 Z4101 33),(R u71 Z1169 71)⟩,⟨(R (R Z1470 u30 30) u157 157),Z2834,(R (R Z1470 u30 30) u157 157),(R (R Z1470 u30 30) u157 157)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1585,Z2908,(R u65 Z64 65)⟩,⟨Z577,(R Z2060 u103 103),(R u94 Z3199 94),Z577⟩,⟨Z950,(R Z2379 u78 78),Z3959,Z950⟩,⟨(R u86 Z1224 86),(R u60 Z2658 60),Z4161,(R u86 Z1224 86)⟩⟩,⟨⟨Z187,(R u94 Z1636 94),(R u121 Z2938 121),Z187⟩,⟨(R u7 Z722 7),(R u106 Z2167 106),Z3292,(R u7 Z722 7)⟩,⟨Z1017,Z2463,Z4038,Z1017⟩,⟨(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),(R Z2694 u124 124),(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154)⟩⟩,⟨⟨(R u71 Z367 71),(R (R (R Z1817 u67 67) u97 97) u103 103),(R u57 Z3010 57),(R u71 Z367 71)⟩,⟨(R u14 Z774 14),(R u60 Z2229 60),Z3386,(R u14 Z774 14)⟩,⟨(R u94 (R u86 Z1122 86) 94),Z2541,Z4073,(R u94 (R u86 Z1122 86) 94)⟩,⟨Z1389,(R u86 Z2792 86),Z1389,Z1389⟩⟩,⟨⟨Z520,(R u101 Z1936 101),(R u121 Z3132 121),Z520⟩,⟨(R u26 Z879 26),Z2267,Z3825,(R u26 Z879 26)⟩,⟨Z1182,(R (R Z2616 u49 49) u179 179),Z4112,Z1182⟩,⟨(R u94 (R u86 Z1535 86) 94),Z2843,(R u94 (R u86 Z1535 86) 94),(R u94 (R u86 Z1535 86) 94)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1592,(R u57 Z2919 57),(R u65 Z70 65)⟩,⟨Z593,(R u121 Z2102 121),(R (R Z3232 u64 64) u191 191),Z593⟩,⟨Z961,Z2409,(R u33 Z3985 33),Z961⟩,⟨Z1228,(R u60 Z2664 60),Z1228,Z1228⟩⟩,⟨⟨(R (R Z295 u69 69) u78 78),Z1657,(R u121 Z2942 121),(R (R Z295 u69 69) u78 78)⟩,⟨(R u71 Z739 71),(R (R (R Z2191 u35 35) u41 41) u171 171),Z3300,(R u71 Z739 71)⟩,⟨Z1021,Z2482,Z4045,Z1021⟩,⟨Z1358,Z2748,Z1358,Z1358⟩⟩,⟨⟨(R u65 Z415 65),Z1865,(R u57 Z3014 57),(R u65 Z415 65)⟩,⟨Z790,(R u60 Z2240 60),Z3501,Z790⟩,⟨(R u7 Z1139 7),(R (R (R (R Z2565 u34 34) u49 49) u58 58) u178 178),Z4078,(R u7 Z1139 7)⟩,⟨Z1393,Z2796,Z1393,Z1393⟩⟩,⟨⟨Z526,(R u101 Z1940 101),(R u121 Z3142 121),Z526⟩,⟨(R u86 Z897 86),(R u101 Z2320 101),Z3940,(R u86 Z897 86)⟩,⟨Z1202,Z2642,Z4142,Z1202⟩,⟨Z1556,(R Z2857 u103 103),Z1556,Z1556⟩⟩⟩,⟨⟨⟨Z161,Z1600,(R u121 Z2930 121),Z161⟩,⟨Z597,(R u106 Z2150 106),Z3253,Z597⟩,⟨Z973,Z2420,Z3993,Z973⟩,⟨(R u57 Z1248 57),Z2677,(R u57 Z1248 57),(R u57 Z1248 57)⟩⟩,⟨⟨(R u71 Z330 71),(R u106 Z1753 106),(R u121 Z2977 121),(R u71 Z330 71)⟩,⟨(R u71 Z749 71),Z2214,Z3310,(R u71 Z749 71)⟩,⟨(R u86 Z1054 86),Z2486,Z4050,(R u86 Z1054 86)⟩,⟨(R (R Z1366 u28 28) u155 155),Z2780,(R (R Z1366 u28 28) u155 155),(R (R Z1366 u28 28) u155 155)⟩⟩,⟨⟨Z440,Z1870,(R u121 Z3038 121),Z440⟩,⟨Z802,(R u106 Z2250 106),Z3610,Z802⟩,⟨(R u71 Z1161 71),Z2588,(R u33 Z4091 33),(R u71 Z1161 71)⟩,⟨Z1437,Z2806,Z1437,Z1437⟩⟩,⟨⟨(R Z545 u67 67),(R (R Z2035 u38 38) u39 39),(R u121 Z3150 121),(R Z545 u67 67)⟩,⟨(R u86 Z909 86),(R u14 Z2345 14),(R u33 Z3946 33),(R u86 Z909 86)⟩,⟨Z1213,Z2646,Z4147,Z1213⟩,⟨Z1560,Z2875,Z1560,Z1560⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z1582,Z2902,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨Z573,Z2057,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190),Z573⟩,⟨Z945,(R u106 Z2367 106),Z3955,Z945⟩,⟨(R u86 Z1221 86),Z2653,Z4156,(R u86 Z1221 86)⟩⟩,⟨⟨Z184,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R u121 Z2935 121),Z184⟩,⟨(R (R Z649 u69 69) u78 78),(R u106 Z2164 106),Z3261,(R (R Z649 u69 69) u78 78)⟩,⟨Z1006,(R (R Z2458 u64 64) u176 176),Z4034,Z1006⟩,⟨(R u121 Z1280 121),Z2686,(R u121 Z1280 121),(R u121 Z1280 121)⟩⟩,⟨⟨(R u71 Z361 71),Z1799,(R u60 (R u57 Z3001 57) 60),(R u71 Z361 71)⟩,⟨(R u14 Z770 14),Z2221,Z3382,(R u14 Z770 14)⟩,⟨(R u94 (R u86 Z1110 86) 94),(R u121 Z2525 121),(R u33 Z4065 33),(R u94 (R u86 Z1110 86) 94)⟩,⟨Z1384,(R u86 Z2788 86),Z1384,Z1384⟩⟩,⟨⟨Z493,(R u101 Z1932 101),(R u57 Z3106 57),Z493⟩,⟨(R u65 Z849 65),(R u106 Z2260 106),Z3811,(R u65 Z849 65)⟩,⟨(R u71 Z1172 71),Z2593,Z4106,(R u71 Z1172 71)⟩,⟨Z1499,Z2837,Z1499,Z1499⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1586,Z2909,(R u65 Z65 65)⟩,⟨Z579,(R u121 (R u106 Z2093 106) 121),(R u94 Z3200 94),Z579⟩,⟨Z952,Z2382,Z3982,Z952⟩,⟨Z1225,Z2660,Z4163,Z1225⟩⟩,⟨⟨(R Z189 u67 67),Z1641,(R u121 Z2939 121),(R Z189 u67 67)⟩,⟨(R u7 Z725 7),(R u106 Z2168 106),Z3293,(R u7 Z725 7)⟩,⟨Z1018,Z2466,Z4042,Z1018⟩,⟨(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),(R Z2697 u124 124),(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R Z1839 u34 34) u35 35) u164 164),(R u57 Z3011 57),(R u71 Z368 71)⟩,⟨Z775,Z2230,Z3388,Z775⟩,⟨(R u86 Z1125 86),Z2554,Z4074,(R u86 Z1125 86)⟩,⟨Z1390,Z2793,Z1390,Z1390⟩⟩,⟨⟨Z522,(R u101 Z1937 101),(R u121 Z3136 121),Z522⟩,⟨(R (R (R Z887 u2 2) u17 17) u22 22),(R u101 Z2304 101),Z3854,(R (R (R Z887 u2 2) u17 17) u22 22)⟩,⟨Z1191,(R (R (R Z2618 u35 35) u49 49) u179 179),Z4113,Z1191⟩,⟨(R u94 (R u86 Z1541 86) 94),Z2850,(R u94 (R u86 Z1541 86) 94),(R u94 (R u86 Z1541 86) 94)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1594,(R u57 Z2922 57),(R u65 Z71 65)⟩,⟨Z594,(R u121 Z2106 121),(R (R Z3234 u64 64) u191 191),Z594⟩,⟨(R Z964 u67 67),Z2411,Z3987,(R Z964 u67 67)⟩,⟨Z1235,(R u60 Z2667 60),Z1235,Z1235⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u106 Z1749 106),(R u121 Z2943 121),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨(R u71 Z740 71),(R (R (R Z2194 u35 35) u41 41) u171 171),Z3304,(R u71 Z740 71)⟩,⟨Z1022,Z2483,Z4046,Z1022⟩,⟨(R (R Z1363 u28 28) u155 155),Z2753,(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩⟩,⟨⟨(R u65 Z418 65),Z1866,(R u57 Z3015 57),(R u65 Z418 65)⟩,⟨Z791,Z2241,Z3505,Z791⟩,⟨(R u7 Z1146 7),Z2568,(R u33 Z4079 33),(R u7 Z1146 7)⟩,⟨Z1425,(R u86 Z2797 86),Z1425,Z1425⟩⟩,⟨⟨Z529,Z2011,(R u121 Z3143 121),Z529⟩,⟨(R u86 Z902 86),(R u101 Z2322 101),Z3943,(R u86 Z902 86)⟩,⟨(R Z1205 u22 22),Z2643,Z4143,(R Z1205 u22 22)⟩,⟨Z1557,(R Z2858 u103 103),Z1557,Z1557⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z1604,(R u121 Z2931 121),(R (R Z162 u2 2) u3 3)⟩,⟨Z598,(R u106 Z2152 106),Z3257,Z598⟩,⟨(R (R Z996 u28 28) u148 148),(R Z2430 u103 103),Z3994,(R (R Z996 u28 28) u148 148)⟩,⟨(R u121 Z1274 121),Z2679,(R u121 Z1274 121),(R u121 Z1274 121)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u106 Z1755 106),(R u121 (R u106 Z2978 106) 121),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨(R u71 Z751 71),Z2217,(R Z3311 u124 124),(R u71 Z751 71)⟩,⟨(R u86 Z1056 86),Z2487,(R u33 Z4051 33),(R u86 Z1056 86)⟩,⟨Z1368,Z2781,Z1368,Z1368⟩⟩,⟨⟨(R u26 (R u14 Z452 14) 26),(R u101 Z1891 101),(R u121 Z3039 121),(R u26 (R u14 Z452 14) 26)⟩,⟨Z803,(R u106 Z2251 106),Z3613,Z803⟩,⟨(R u71 Z1163 71),Z2589,(R u33 Z4093 33),(R u71 Z1163 71)⟩,⟨(R (R Z1442 u90 90) u124 124),Z2811,(R (R Z1442 u90 90) u124 124),(R (R Z1442 u90 90) u124 124)⟩⟩,⟨⟨Z546,Z2051,Z3158,Z546⟩,⟨Z917,(R u106 Z2356 106),Z3948,Z917⟩,⟨Z1215,Z2648,Z4148,Z1215⟩,⟨Z1566,Z2890,Z1566,Z1566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z1583,Z2906,(R u65 Z62 65)⟩,⟨Z574,(R Z2058 u103 103),(R u94 Z3188 94),Z574⟩,⟨Z947,Z2369,Z3956,Z947⟩,⟨(R u86 Z1222 86),(R u60 Z2655 60),Z4157,(R u86 Z1222 86)⟩⟩,⟨⟨Z185,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u121 Z2936 121),Z185⟩,⟨(R u14 Z653 14),(R u106 Z2165 106),Z3262,(R u14 Z653 14)⟩,⟨Z1012,(R (R Z2460 u64 64) u176 176),Z4035,Z1012⟩,⟨(R u26 Z1296 26),Z2689,(R u26 Z1296 26),(R u26 Z1296 26)⟩⟩,⟨⟨(R u71 Z365 71),(R (R (R Z1813 u67 67) u97 97) u103 103),(R u60 (R u57 Z3002 57) 60),(R u71 Z365 71)⟩,⟨(R u14 Z771 14),Z2222,Z3384,(R u14 Z771 14)⟩,⟨(R u94 (R u86 Z1119 86) 94),(R u121 Z2529 121),Z4067,(R u94 (R u86 Z1119 86) 94)⟩,⟨Z1387,Z2790,Z1387,Z1387⟩⟩,⟨⟨Z503,(R u101 Z1933 101),(R u57 Z3112 57),Z503⟩,⟨Z859,(R u106 Z2262 106),Z3823,Z859⟩,⟨(R u71 Z1175 71),Z2594,Z4108,(R u71 Z1175 71)⟩,⟨(R u94 (R u86 Z1528 86) 94),Z2839,(R u94 (R u86 Z1528 86) 94),(R u94 (R u86 Z1528 86) 94)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1588,Z2910,(R u65 Z68 65)⟩,⟨Z581,(R u121 (R u106 Z2096 106) 121),Z3205,Z581⟩,⟨Z954,Z2388,Z3983,Z954⟩,⟨Z1226,(R u60 Z2661 60),Z4164,Z1226⟩⟩,⟨⟨(R Z190 u67 67),(R u94 Z1644 94),(R u121 Z2940 121),(R Z190 u67 67)⟩,⟨(R u71 Z733 71),(R u106 Z2169 106),Z3298,(R u71 Z733 71)⟩,⟨Z1019,Z2470,Z4043,Z1019⟩,⟨(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),(R Z2698 u124 124),(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154)⟩⟩,⟨⟨(R u71 Z370 71),(R (R (R Z1842 u34 34) u35 35) u164 164),(R u57 Z3012 57),(R u71 Z370 71)⟩,⟨Z777,(R u60 Z2231 60),Z3489,Z777⟩,⟨(R u7 Z1135 7),(R (R (R (R Z2562 u34 34) u49 49) u58 58) u178 178),Z4075,(R u7 Z1135 7)⟩,⟨Z1391,(R u86 Z2794 86),Z1391,Z1391⟩⟩,⟨⟨Z523,(R u101 Z1938 101),(R u121 Z3137 121),Z523⟩,⟨(R u86 Z891 86),(R u101 Z2310 101),Z3866,(R u86 Z891 86)⟩,⟨Z1199,Z2630,Z4140,Z1199⟩,⟨Z1553,(R Z2855 u103 103),Z1553,Z1553⟩⟩⟩,⟨⟨⟨Z141,Z1597,(R u57 Z2925 57),Z141⟩,⟨Z595,(R u121 Z2109 121),Z3240,Z595⟩,⟨Z970,Z2414,Z3991,Z970⟩,⟨(R u57 (R u26 Z1239 26) 57),Z2674,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩⟩,⟨⟨(R u71 Z320 71),Z1750,(R u121 Z2944 121),(R u71 Z320 71)⟩,⟨(R u71 Z745 71),(R (R Z2195 u35 35) u171 171),Z3305,(R u71 Z745 71)⟩,⟨Z1023,Z2484,Z4048,Z1023⟩,⟨(R (R Z1364 u28 28) u155 155),Z2764,(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩⟩,⟨⟨(R u65 Z427 65),Z1868,(R u121 Z3036 121),(R u65 Z427 65)⟩,⟨Z794,(R u60 Z2242 60),Z3506,Z794⟩,⟨(R u7 Z1148 7),Z2578,(R u33 Z4087 33),(R u7 Z1148 7)⟩,⟨Z1426,(R u86 Z2798 86),Z1426,Z1426⟩⟩,⟨⟨Z535,Z2028,(R u121 Z3144 121),Z535⟩,⟨(R u86 Z903 86),Z2325,Z3944,(R u86 Z903 86)⟩,⟨(R u86 Z1210 86),Z2644,Z4145,(R u86 Z1210 86)⟩,⟨Z1558,Z2859,Z1558,Z1558⟩⟩⟩,⟨⟨⟨Z178,Z1605,(R u121 Z2932 121),Z178⟩,⟨Z637,(R u106 Z2154 106),Z3258,Z637⟩,⟨Z999,(R Z2432 u103 103),Z3995,Z999⟩,⟨(R u121 Z1276 121),Z2680,(R u121 Z1276 121),(R u121 Z1276 121)⟩⟩,⟨⟨(R u7 Z340 7),(R u106 Z1756 106),(R u121 (R u106 Z2980 106) 121),(R u7 Z340 7)⟩,⟨Z758,Z2218,(R Z3313 u124 124),Z758⟩,⟨(R u86 Z1058 86),(R u121 Z2516 121),Z4057,(R u86 Z1058 86)⟩,⟨Z1378,(R u86 Z2783 86),Z1378,Z1378⟩⟩,⟨⟨(R u106 Z470 106),(R u101 Z1892 101),(R u121 Z3040 121),(R u106 Z470 106)⟩,⟨Z804,(R u106 Z2253 106),Z3694,Z804⟩,⟨(R u71 Z1165 71),Z2590,(R u33 Z4095 33),(R u71 Z1165 71)⟩,⟨(R (R Z1446 u90 90) u124 124),(R (R Z2830 u39 39) u53 53),(R (R Z1446 u90 90) u124 124),(R (R Z1446 u90 90) u124 124)⟩⟩,⟨⟨(R (R Z569 u28 28) u140 140),Z2052,Z3166,(R (R Z569 u28 28) u140 140)⟩,⟨Z926,Z2358,Z3952,Z926⟩,⟨Z1217,(R u60 Z2649 60),Z4152,Z1217⟩,⟨Z1579,Z2891,Z1579,Z1579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z1584,Z2907,(R u65 Z63 65)⟩,⟨Z576,(R Z2059 u103 103),Z3192,Z576⟩,⟨Z948,(R u106 Z2372 106),Z3958,Z948⟩,⟨(R u86 Z1223 86),(R u60 Z2656 60),Z4158,(R u86 Z1223 86)⟩⟩,⟨⟨Z186,(R u94 Z1634 94),(R u121 Z2937 121),Z186⟩,⟨(R u7 Z713 7),(R u106 Z2166 106),Z3263,(R u7 Z713 7)⟩,⟨Z1016,(R (R Z2461 u64 64) u176 176),(R u33 Z4036 33),Z1016⟩,⟨(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),Z2692,(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154)⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z1814 u67 67) u97 97) u103 103),(R u60 (R u57 Z3003 57) 60),(R u71 Z366 71)⟩,⟨(R u14 Z772 14),Z2223,Z3385,(R u14 Z772 14)⟩,⟨(R u94 (R u86 Z1120 86) 94),(R u121 Z2532 121),Z4071,(R u94 (R u86 Z1120 86) 94)⟩,⟨Z1388,Z2791,Z1388,Z1388⟩⟩,⟨⟨Z512,(R u101 Z1934 101),(R u57 Z3118 57),Z512⟩,⟨Z864,(R u106 Z2264 106),Z3824,Z864⟩,⟨Z1177,(R (R (R Z2615 u35 35) u49 49) u179 179),Z4110,Z1177⟩,⟨(R u94 Z1530 94),Z2841,(R u94 Z1530 94),(R u94 Z1530 94)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1589,Z2911,(R u65 Z69 65)⟩,⟨Z587,(R u121 (R u106 Z2100 106) 121),Z3211,Z587⟩,⟨Z958,(R (R Z2408 u39 39) u45 45),Z3984,Z958⟩,⟨Z1227,(R u60 Z2662 60),Z4167,Z1227⟩⟩,⟨⟨(R u86 Z285 86),(R u94 Z1647 94),(R u121 Z2941 121),(R u86 Z285 86)⟩,⟨(R u71 Z736 71),Z2170,Z3299,(R u71 Z736 71)⟩,⟨Z1020,Z2478,Z4044,Z1020⟩,⟨Z1341,(R u101 Z2729 101),Z1341,Z1341⟩⟩,⟨⟨Z386,Z1851,(R u57 Z3013 57),Z386⟩,⟨Z778,(R u60 Z2233 60),Z3495,Z778⟩,⟨(R u7 Z1137 7),(R (R (R Z2563 u49 49) u58 58) u178 178),Z4077,(R u7 Z1137 7)⟩,⟨Z1392,(R u86 Z2795 86),Z1392,Z1392⟩⟩,⟨⟨Z525,(R u101 Z1939 101),(R u121 Z3138 121),Z525⟩,⟨Z894,(R u101 Z2317 101),Z3868,Z894⟩,⟨Z1200,Z2641,Z4141,Z1200⟩,⟨Z1554,(R Z2856 u103 103),Z1554,Z1554⟩⟩⟩,⟨⟨⟨Z159,Z1598,(R (R (R u57 (R (R Z2929 u41 41) u49 49) 57) u58 58) u185 185),Z159⟩,⟨Z596,(R u106 Z2148 106),Z3247,Z596⟩,⟨Z971,Z2418,Z3992,Z971⟩,⟨(R u57 (R u26 Z1242 26) 57),Z2676,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩⟩,⟨⟨(R u71 Z321 71),(R u106 Z1752 106),(R u121 Z2945 121),(R u71 Z321 71)⟩,⟨(R u71 Z748 71),Z2201,Z3306,(R u71 Z748 71)⟩,⟨(R u86 Z1050 86),Z2485,Z4049,(R u86 Z1050 86)⟩,⟨(R (R Z1365 u28 28) u155 155),(R (R (R Z2776 u22 22) u38 38) u53 53),(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩⟩,⟨⟨Z436,Z1869,(R u121 Z3037 121),Z436⟩,⟨Z801,(R u60 Z2243 60),Z3545,Z801⟩,⟨(R u7 Z1149 7),Z2579,(R u33 Z4089 33),(R u7 Z1149 7)⟩,⟨Z1428,(R u86 Z2799 86),Z1428,Z1428⟩⟩,⟨⟨(R Z541 u67 67),Z2029,(R u121 Z3149 121),(R Z541 u67 67)⟩,⟨Z906,Z2329,Z3945,Z906⟩,⟨(R u86 Z1212 86),Z2645,Z4146,(R u86 Z1212 86)⟩,⟨Z1559,Z2862,Z1559,Z1559⟩⟩⟩,⟨⟨⟨Z179,Z1606,(R u121 Z2933 121),Z179⟩,⟨Z638,(R u106 Z2158 106),Z3259,Z638⟩,⟨Z1002,(R Z2434 u103 103),Z3997,Z1002⟩,⟨(R u121 Z1277 121),Z2683,(R u121 Z1277 121),(R u121 Z1277 121)⟩⟩,⟨⟨(R u7 Z341 7),(R u106 Z1758 106),Z2999,(R u7 Z341 7)⟩,⟨(R u14 Z761 14),Z2219,(R Z3315 u124 124),(R u14 Z761 14)⟩,⟨Z1062,(R u121 Z2519 121),Z4063,Z1062⟩,⟨Z1379,Z2784,Z1379,Z1379⟩⟩,⟨⟨(R u106 Z481 106),(R u101 Z1901 101),(R u121 Z3041 121),(R u106 Z481 106)⟩,⟨(R Z805 u78 78),Z2256,Z3754,(R Z805 u78 78)⟩,⟨(R u71 Z1167 71),Z2591,(R u33 Z4099 33),(R u71 Z1167 71)⟩,⟨(R (R Z1469 u30 30) u157 157),Z2833,(R (R Z1469 u30 30) u157 157),(R (R Z1469 u30 30) u157 157)⟩⟩,⟨⟨(R (R Z571 u28 28) u140 140),Z2053,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190),(R (R Z571 u28 28) u140 140)⟩,⟨(R (R Z938 u3 3) u17 17),(R u106 Z2361 106),Z3953,(R (R Z938 u3 3) u17 17)⟩,⟨(R u86 Z1219 86),Z2650,Z4153,(R u86 Z1219 86)⟩,⟨Z1580,Z2896,Z1580,Z1580⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2470909 ok2470909)
