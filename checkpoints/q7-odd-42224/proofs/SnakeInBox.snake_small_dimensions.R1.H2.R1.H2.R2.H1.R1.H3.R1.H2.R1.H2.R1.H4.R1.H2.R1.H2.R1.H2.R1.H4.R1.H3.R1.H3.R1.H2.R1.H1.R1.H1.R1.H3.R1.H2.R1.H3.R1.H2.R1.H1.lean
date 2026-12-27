import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1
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
private def s1570340 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 139103053717709) (lf 3473789) (lf 141839281831940)) (node (lf 127005875314855) (lf 15638241449) (lf 127005875314855) (lf 127005875314855)) (node (lf 16980074653) (lf 15638143161) (lf 16980074653) (lf 16980074653)) (node (lf 1712209) (lf 3473719) (lf 1712209) (lf 1712209))) (node (node (lf 14027202705) (lf 6510338129) (lf 1523770) (lf 14027202705)) (node (lf 1351139265060642858) (lf 16980484269) (lf 1351139265060642858) (lf 1351139265060642858)) (node (lf 106115691405495) (lf 17114816731) (lf 106115691405495) (lf 106115691405495)) (node (lf 1531274456747122770) (lf 3539273) (lf 1531274456747122770) (lf 1531274456747122770))) (node (node (lf 4228112407) (lf 15504023779) (lf 4228112407) (lf 4228112407)) (node (lf 11879686289) (lf 16040927441) (lf 11879686289) (lf 11879686289)) (node (lf 12953575609) (lf 8523849825) (lf 12953575609) (lf 12953575609)) (node (lf 6510288981) (lf 3539287) (lf 6510288981) (lf 6510288981))) (node (node (lf 106113677893777) (lf 1071984270166999206) (lf 106113677893777) (lf 106113677893777)) (node (lf 105015777091751) (lf 2056371) (lf 105015777091751) (lf 105015777091751)) (node (lf 12101532535098593296392) (lf 3326223) (lf 12101532535098593296392) (lf 12101532535098593296392)) (node (lf 68725718605909) (lf 3506535) (lf 68725718605909) (lf 68725718605909)))) (node (node (node (lf 2751668233) (lf 1826911) (lf 1245208) (lf 2751668233)) (node (lf 1384489) (lf 1941613) (lf 1384489) (lf 1384489)) (node (lf 105565599924380) (lf 134155989614776) (lf 105565599924380) (lf 105565599924380)) (node (lf 15101206673) (lf 3391803) (lf 15101206673) (lf 15101206673))) (node (node (lf 3691192343) (lf 123710025212113) (lf 1867876) (lf 3691192343)) (node (lf 12819226791) (lf 1957999) (lf 12819226791) (lf 12819226791)) (node (lf 140200686117047) (lf 16980484317) (lf 140200686117047) (lf 140200686117047)) (node (lf 9003002018649834406084) (lf 3342667) (lf 9003002018649834406084) (lf 9003002018649834406084))) (node (node (lf 14966841503) (lf 1876069) (lf 14966841503) (lf 14966841503)) (node (lf 1466419) (lf 130857723101360) (lf 1466419) (lf 1466419)) (node (lf 5704884293) (lf 3195139) (lf 5704884293) (lf 5704884293)) (node (lf 15101272277) (lf 3342687) (lf 15101272277) (lf 15101272277))) (node (node (lf 123708011454609) (lf 7047274597) (lf 123708011454609) (lf 123708011454609)) (node (lf 12953526455) (lf 2007253) (lf 12953526455) (lf 12953526455)) (node (lf 1925325) (lf 3473689) (lf 1925325) (lf 1925325)) (node (lf 68725987057693) (lf 3309935) (lf 68725987057693) (lf 68725987057693)))) (node (node (node (lf 112711552868493) (lf 12913288357932669026334) (lf 100066832859176) (lf 112711552868493)) (node (lf 10920940892388331929608) (lf 68726792429613) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 69823350956091) (lf 8523833403) (lf 69823350956091) (lf 69823350956091)) (node (lf 6107603027) (lf 3506497) (lf 6107603027) (lf 6107603027))) (node (node (lf 1261056276323049494) (lf 1013431976714764448) (lf 116560447045686) (lf 1261056276323049494)) (node (lf 35737416605737) (lf 17114718443) (lf 35737416605737) (lf 35737416605737)) (node (lf 140200551866527) (lf 69826438225983) (lf 140200551866527) (lf 140200551866527)) (node (lf 12618104422856315682838) (lf 3424597) (lf 12618104422856315682838) (lf 12618104422856315682838))) (node (node (lf 53328528777241) (lf 1603340847951945796) (lf 53328528777241) (lf 53328528777241)) (node (lf 12550856883) (lf 811091) (lf 12550856883) (lf 12550856883)) (node (lf 55531042086981) (lf 3482023) (lf 55531042086981) (lf 55531042086981)) (node (lf 1794139) (lf 3391845) (lf 1794139) (lf 1794139))) (node (node (lf 15235080355) (lf 15638257893) (lf 15235080355) (lf 15235080355)) (node (lf 12953526425) (lf 8523800679) (lf 12953526425) (lf 12953526425)) (node (lf 6241755205) (lf 3408169) (lf 6241755205) (lf 6241755205)) (node (lf 123709890977949) (lf 3539315) (lf 123709890977949) (lf 123709890977949)))) (node (node (node (lf 11678236816) (lf 139652943790238) (lf 1409068) (lf 11678236816)) (node (lf 58827831877675) (lf 16980484325) (lf 58827831877675) (lf 58827831877675)) (node (lf 69823350956063) (lf 16980599019) (lf 69823350956063) (lf 69823350956063)) (node (lf 14698586323) (lf 3408201) (lf 14698586323) (lf 14698586323))) (node (node (lf 14564139161) (lf 1859683) (lf 14564139161) (lf 14564139161)) (node (lf 11879702697) (lf 140203773452463) (lf 11879702697) (lf 11879702697)) (node (lf 1581121) (lf 140204511707358) (lf 1581121) (lf 1581121)) (node (lf 5973385241) (lf 3408215) (lf 5973385241) (lf 5973385241))) (node (node (lf 106113677910173) (lf 108203214782563847118798886) (lf 106113677910173) (lf 106113677910173)) (node (lf 11437512784544503578662) (lf 2056437) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15302492357) (lf 3162383) (lf 15302492357) (lf 15302492357)) (node (lf 14967087323) (lf 3539301) (lf 14967087323) (lf 14967087323))) (node (node (lf 56628003282983) (lf 15638257833) (lf 56628003282983) (lf 56628003282983)) (node (lf 11585104751532957909018) (lf 7986798647) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 14832738501) (lf 3522857) (lf 14832738501) (lf 14832738501)) (node (lf 139103322218709) (lf 3219847) (lf 139103322218709) (lf 139103322218709))))) (node (node (node (node (lf 1335443) (lf 139103053717661) (lf 3383707) (lf 1335443)) (node (lf 127005875298467) (lf 1908905) (lf 127005875298467) (lf 127005875298467)) (node (lf 12953428125) (lf 16376463576) (lf 12953428125) (lf 12953428125)) (node (lf 6510223377) (lf 3506487) (lf 6510223377) (lf 6510223377))) (node (node (lf 7674638256168252833928) (lf 6510223393) (lf 1572928) (lf 7674638256168252833928)) (node (lf 1450157) (lf 15906480301) (lf 1450157) (lf 1450157)) (node (lf 140200686117051) (lf 17114816699) (lf 140200686117051) (lf 140200686117051)) (node (lf 1531272257522516036) (lf 3195211) (lf 1531272257522516036) (lf 1531272257522516036))) (node (node (lf 10805829783) (lf 15772459235) (lf 10805829783) (lf 10805829783)) (node (lf 12953460905) (lf 16040927409) (lf 12953460905) (lf 12953460905)) (node (lf 12953526449) (lf 8523849793) (lf 12953526449) (lf 12953526449)) (node (lf 53332287332377) (lf 3359067) (lf 53332287332377) (lf 53332287332377))) (node (node (lf 123705863938193) (lf 127558852821158) (lf 123705863938193) (lf 123705863938193)) (node (lf 855785096552530070) (lf 1126034062429536434) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 12101532535098593280008) (lf 3375385) (lf 12101532535098593280008) (lf 12101532535098593280008)) (node (lf 51133398294557) (lf 3539303) (lf 51133398294557) (lf 51133398294557)))) (node (node (node (lf 11275534473) (lf 6510338139) (lf 92369446043676) (lf 11275534473)) (node (lf 1333122667527872550) (lf 68726792478821) (lf 1333122667527872550) (lf 1333122667527872550)) (node (lf 138551351410844) (lf 15571026104) (lf 138551351410844) (lf 138551351410844)) (node (lf 123159329734800) (lf 3277119) (lf 123159329734800) (lf 123159329734800))) (node (node (lf 3691175955) (lf 123709890961617) (lf 1884262) (lf 3691175955)) (node (lf 16040452263) (lf 69826438291503) (lf 16040452263) (lf 16040452263)) (node (lf 140200686117039) (lf 1139548161054703836) (lf 140200686117039) (lf 140200686117039)) (node (lf 12618104422856315781190) (lf 3178833) (lf 12618104422856315781190) (lf 12618104422856315781190))) (node (node (lf 1318945) (lf 13134568226422340206660) (lf 1318945) (lf 1318945)) (node (lf 3959873587) (lf 130857454665904) (lf 3959873587) (lf 3959873587)) (node (lf 6778626117) (lf 3227907) (lf 6778626117) (lf 6778626117)) (node (lf 14564368537) (lf 3490145) (lf 14564368537) (lf 14564368537))) (node (node (lf 10699552943005631823907) (lf 57731273498665) (lf 10699552943005631823907) (lf 10699552943005631823907)) (node (lf 12416639145) (lf 16980549861) (lf 12416639145) (lf 12416639145)) (node (lf 1925339) (lf 3522841) (lf 1925339) (lf 1925339)) (node (lf 68725718556701) (lf 3482023) (lf 68725718556701) (lf 68725718556701)))) (node (node (node (lf 148437157003280) (lf 140202833862875) (lf 116559507521576) (lf 148437157003280)) (node (lf 1333122667527872520) (lf 13429788191944845393964) (lf 1333122667527872520) (lf 1333122667527872520)) (node (lf 35738356211759) (lf 8255266875) (lf 35738356211759) (lf 35738356211759)) (node (lf 5704933395) (lf 3522881) (lf 5704933395) (lf 5704933395))) (node (node (lf 1261056275853262856) (lf 1013431976714698912) (lf 123157516910646) (lf 1261056275853262856)) (node (lf 35737416605713) (lf 17114718439) (lf 35737416605713) (lf 35737416605713)) (node (lf 140200551833775) (lf 115457101795695841518534718) (lf 140200551833775) (lf 140200551833775)) (node (lf 1777753) (lf 3473749) (lf 1777753) (lf 1777753))) (node (node (lf 53330676293661) (lf 9003074085041039229124) (lf 53330676293661) (lf 53330676293661)) (node (lf 12282388643) (lf 811059) (lf 12282388643) (lf 12282388643)) (node (lf 55531042021381) (lf 3514795) (lf 55531042021381) (lf 55531042021381)) (node (lf 6376104027) (lf 3424613) (lf 6376104027) (lf 6376104027))) (node (node (lf 11544101026) (lf 15638257893) (lf 11544101026) (lf 11544101026)) (node (lf 12416524441) (lf 1040503) (lf 12416524441) (lf 12416524441)) (node (lf 14027432133) (lf 3424553) (lf 14027432133) (lf 14027432133)) (node (lf 139103053766869) (lf 3252619) (lf 139103053766869) (lf 139103053766869)))) (node (node (node (lf 1187857) (lf 1843297) (lf 125355869110316) (lf 1187857)) (node (lf 32438747488291) (lf 15906676941) (lf 32438747488291) (lf 32438747488291)) (node (lf 69823216705591) (lf 16980599003) (lf 69823216705591) (lf 69823216705591)) (node (lf 119860996235410) (lf 3424585) (lf 119860996235410) (lf 119860996235410))) (node (node (lf 50031738724379) (lf 6913040483) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953460911) (lf 1144045712696983726) (lf 12953460911) (lf 12953460911)) (node (lf 4362592289) (lf 140204511707326) (lf 4362592289) (lf 4362592289)) (node (lf 794713) (lf 3424599) (lf 794713) (lf 794713))) (node (node (lf 123705863954589) (lf 108203214755541699262988326) (lf 123705863954589) (lf 123705863954589)) (node (lf 11437512784544503578646) (lf 2007267) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 843847) (lf 3211535) (lf 843847) (lf 843847)) (node (lf 16846135515) (lf 3359079) (lf 16846135515) (lf 16846135515))) (node (node (lf 56628540153895) (lf 15638257833) (lf 56628540153895) (lf 56628540153895)) (node (lf 12953542829) (lf 974903) (lf 12953542829) (lf 12953542829)) (node (lf 15906480325) (lf 3391789) (lf 15906480325) (lf 15906480325)) (node (lf 139103322218701) (lf 3391869) (lf 139103322218701) (lf 139103322218701))))) (node (node (node (node (lf 1327250) (lf 139103053652125) (lf 3441023) (lf 1327250)) (node (lf 819750800968704162) (lf 7315742763) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 16980123805) (lf 16376463544) (lf 16980123805) (lf 16980123805)) (node (lf 1513262256791060496) (lf 3522871) (lf 1513262256791060496) (lf 1513262256791060496))) (node (node (lf 1237015) (lf 106389051217826615441096736) (lf 1736788) (lf 1237015)) (node (lf 12819243183) (lf 139104127590605) (lf 12819243183) (lf 12819243183)) (node (lf 106115691372719) (lf 2072701) (lf 106115691372719) (lf 106115691372719)) (node (lf 1531274456747122756) (lf 3244363) (lf 1531274456747122756) (lf 1531274456747122756))) (node (node (lf 14966595743) (lf 15772475619) (lf 14966595743) (lf 14966595743)) (node (lf 11879653521) (lf 130857723298000) (lf 11879653521) (lf 11879653521)) (node (lf 869299194036617376) (lf 8523620417) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 5973385241) (lf 3211615) (lf 5973385241) (lf 5973385241))) (node (node (lf 123708011454621) (lf 130857454854310) (lf 123708011454621) (lf 123708011454621)) (node (lf 828762948696850582) (lf 2072821) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 181426532859980) (lf 3408153) (lf 181426532859980) (lf 181426532859980)) (node (lf 68725987057749) (lf 3309933) (lf 68725987057749) (lf 68725987057749)))) (node (node (node (lf 95118293082253) (lf 8523620447) (lf 1277980) (lf 95118293082253)) (node (lf 10920940892388331929608) (lf 59930565189677) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 1564735) (lf 8523849851) (lf 1564735) (lf 1564735)) (node (lf 1728595) (lf 3375425) (lf 1728595) (lf 1728595))) (node (node (lf 1253401) (lf 123709622460577) (lf 2064508) (lf 1253401)) (node (lf 1450033) (lf 1648386740300103726) (lf 1450033) (lf 1450033)) (node (lf 140200551866551) (lf 2089087) (lf 140200551866551) (lf 140200551866551)) (node (lf 12618104422856315781142) (lf 3375445) (lf 12618104422856315781142) (lf 12618104422856315781142))) (node (node (lf 35736342749209) (lf 1603340847951945826) (lf 35736342749209) (lf 35736342749209)) (node (lf 3691405347) (lf 129757943038128) (lf 3691405347) (lf 3691405347)) (node (lf 6778691653) (lf 3252619) (lf 6778691653) (lf 6778691653)) (node (lf 15101272217) (lf 3514795) (lf 15101272217) (lf 15101272217))) (node (node (lf 1368227) (lf 7047274537) (lf 1368227) (lf 1368227)) (node (lf 12416639129) (lf 16980549845) (lf 12416639129) (lf 12416639129)) (node (lf 15705260236) (lf 3522851) (lf 15705260236) (lf 15705260236)) (node (lf 123709890978005) (lf 3359091) (lf 123709890978005) (lf 123709890978005)))) (node (node (node (lf 1302673) (lf 140202833862815) (lf 123156577386536) (lf 1302673)) (node (lf 12416524455) (lf 16980484331) (lf 12416524455) (lf 12416524455)) (node (lf 69823350956087) (lf 8255135803) (lf 69823350956087) (lf 69823350956087)) (node (lf 745555) (lf 3547567) (lf 745555) (lf 745555))) (node (node (lf 10330573015638421454856) (lf 1013431976446263456) (lf 126456051843126) (lf 10330573015638421454856)) (node (lf 35737416572945) (lf 16040911023) (lf 35737416572945) (lf 35737416572945)) (node (lf 140200551833759) (lf 140204578824415) (lf 140200551833759) (lf 140200551833759)) (node (lf 6510288981) (lf 3490133) (lf 6510288981) (lf 6510288981))) (node (node (lf 35736342700049) (lf 1892455) (lf 35736342700049) (lf 35736342700049)) (node (lf 12282388627) (lf 679987) (lf 12282388627) (lf 12282388627)) (node (lf 125908377247941) (lf 3547567) (lf 125908377247941) (lf 125908377247941)) (node (lf 6376087579) (lf 3457381) (lf 6376087579) (lf 6376087579))) (node (node (lf 1368103) (lf 128108608659625) (lf 1368103) (lf 1368103)) (node (lf 864792845495894168) (lf 8523800631) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 14832771277) (lf 3457321) (lf 14832771277) (lf 14832771277)) (node (lf 139103053766813) (lf 3449251) (lf 139103053766813) (lf 139103053766813)))) (node (node (node (lf 14026940553) (lf 53332690051153) (lf 138550008840236) (lf 14026940553)) (node (lf 58827831861283) (lf 15906676909) (lf 58827831861283) (lf 58827831861283)) (node (lf 69823216705583) (lf 16980598971) (lf 69823216705583) (lf 69823216705583)) (node (lf 1744981) (lf 3457353) (lf 1744981) (lf 1744981))) (node (node (lf 1286173) (lf 7181475939) (lf 1286173) (lf 1286173)) (node (lf 11879686313) (lf 16040960233) (lf 11879686313) (lf 11879686313)) (node (lf 4362477601) (lf 140204511576254) (lf 4362477601) (lf 4362477601)) (node (lf 6510288921) (lf 3473751) (lf 6510288921) (lf 6510288921))) (node (node (lf 123705863954585) (lf 108203214782563847118569510) (lf 123705863954585) (lf 123705863954585)) (node (lf 11437512780695877238806) (lf 2056419) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 12101532535098593296452) (lf 3260687) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 14967070931) (lf 3408231) (lf 14967070931) (lf 14967070931))) (node (node (lf 56628540203047) (lf 1908965) (lf 56628540203047) (lf 56628540203047)) (node (lf 12953542813) (lf 16443580633) (lf 12953542813) (lf 12953542813)) (node (lf 15906611405) (lf 3359031) (lf 15906611405) (lf 15906611405)) (node (lf 123709890863261) (lf 3416479) (lf 123709890863261) (lf 123709890863261))))) (node (node (node (node (lf 1677860873) (lf 8265136760400524181660) (lf 3473791) (lf 1677860873)) (node (lf 1035923583082487970) (lf 7181459499) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 16979959965) (lf 16376332472) (lf 16979959965) (lf 16979959965)) (node (lf 15101206733) (lf 3359035) (lf 15101206733) (lf 15101206733))) (node (node (lf 2080579607) (lf 123710025212121) (lf 1835104) (lf 2080579607)) (node (lf 16040468655) (lf 9298226494919463764140) (lf 16040468655) (lf 16040468655)) (node (lf 106115691372703) (lf 1711436586065690716) (lf 106115691372703) (lf 106115691372703)) (node (lf 121510599237829) (lf 3293515) (lf 121510599237829) (lf 121510599237829))) (node (node (lf 14966579351) (lf 15504007331) (lf 14966579351) (lf 14966579351)) (node (lf 12953460881) (lf 130857723297968) (lf 12953460881) (lf 12953460881)) (node (lf 1613893) (lf 8389402689) (lf 1613893) (lf 1613893)) (node (lf 6510288921) (lf 3318163) (lf 6510288921) (lf 6510288921))) (node (node (lf 123705863905425) (lf 1908841) (lf 123705863905425) (lf 123705863905425)) (node (lf 855784546461073558) (lf 2007269) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1794253) (lf 3424537) (lf 1794253) (lf 1794253)) (node (lf 53332555767837) (lf 3285391) (lf 53332555767837) (lf 53332555767837)))) (node (node (node (lf 112710479126669) (lf 6510338079) (lf 1376296) (lf 112710479126669)) (node (lf 1333122667058085896) (lf 68726792429645) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 35738356244535) (lf 8389615675) (lf 35738356244535) (lf 35738356244535)) (node (lf 696403) (lf 3440961) (lf 696403) (lf 696403))) (node (node (lf 10330573015638421454856) (lf 1013431976714764496) (lf 2080894) (lf 10330573015638421454856)) (node (lf 35737416622125) (lf 16040943847) (lf 35737416622125) (lf 35737416622125)) (node (lf 140200551866543) (lf 8523800639) (lf 140200551866543) (lf 140200551866543)) (node (lf 12618104419557378146326) (lf 3391829) (lf 12618104419557378146326) (lf 12618104419557378146326))) (node (node (lf 35736342732825) (lf 1603338648727339076) (lf 35736342732825) (lf 35736342732825)) (node (lf 3691405331) (lf 974899) (lf 3691405331) (lf 3691405331)) (node (lf 6778560517) (lf 3350935) (lf 6778560517) (lf 6778560517)) (node (lf 123159866671256) (lf 3375461) (lf 123159866671256) (lf 123159866671256))) (node (node (lf 1859747) (lf 7047258153) (lf 1859747) (lf 1859747)) (node (lf 12953526441) (lf 16443547861) (lf 12953526441) (lf 12953526441)) (node (lf 7315529805) (lf 3375401) (lf 7315529805) (lf 7315529805)) (node (lf 139103322218715) (lf 3473779) (lf 139103322218715) (lf 139103322218715)))) (node (node (node (lf 1433745) (lf 123160269373598) (lf 126455112319016) (lf 1433745)) (node (lf 8560118009301034123400) (lf 15906726061) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 69823350956079) (lf 17114833147) (lf 69823350956079) (lf 69823350956079)) (node (lf 679955) (lf 3375433) (lf 679955) (lf 679955))) (node (node (lf 1261056276323049480) (lf 1013430876934635680) (lf 138553901154406) (lf 1261056276323049480)) (node (lf 11879702701) (lf 17114718383) (lf 11879702701) (lf 11879702701)) (node (lf 7084410014100092207262) (lf 140203773386943) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 729173) (lf 3359063) (lf 729173) (lf 729173))) (node (node (lf 53330676293657) (lf 108203214782563847118798918) (lf 53330676293657) (lf 53330676293657)) (node (lf 11437260579116744491030) (lf 13651140118577370775602) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 14228750533) (lf 3383707) (lf 14228750533) (lf 14228750533)) (node (lf 104576584825608357357961242) (lf 3506533) (lf 104576584825608357357961242) (lf 104576584825608357357961242))) (node (node (lf 30239321546787) (lf 1908967) (lf 30239321546787) (lf 30239321546787)) (node (lf 11585104751532957909034) (lf 974951) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 15906513101) (lf 3506473) (lf 15906513101) (lf 15906513101)) (node (lf 123709890928845) (lf 3187075) (lf 123709890928845) (lf 123709890928845)))) (node (node (node (lf 14027071633) (lf 6510338141) (lf 1490998) (lf 14027071633)) (node (lf 1417261) (lf 16980484301) (lf 1417261) (lf 1417261)) (node (lf 96114251522628260181950494) (lf 17114816747) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 12544200349672429731908) (lf 3490121) (lf 12544200349672429731908) (lf 12544200349672429731908))) (node (node (lf 6375596059) (lf 6778806307) (lf 6375596059) (lf 6375596059)) (node (lf 12953460909) (lf 16040960209) (lf 12953460909) (lf 12953460909)) (node (lf 1441187619047604256) (lf 140203706269886) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 729113) (lf 3490135) (lf 729113) (lf 729113))) (node (node (lf 123708011454623) (lf 130857454854370) (lf 123708011454623) (lf 123708011454623)) (node (lf 11437512784544503480342) (lf 2056403) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 12101532535097922191368) (lf 3293455) (lf 12101532535097922191368) (lf 12101532535097922191368)) (node (lf 1810525) (lf 3457383) (lf 1810525) (lf 1810525))) (node (node (lf 127005338443943) (lf 15638241449) (lf 127005338443943) (lf 127005338443943)) (node (lf 16980074669) (lf 16443449529) (lf 16980074669) (lf 16980074669)) (node (lf 8707854109071898083468) (lf 3408183) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139103322218653) (lf 3441021) (lf 139103322218653) (lf 139103322218653))))))
set_option maxRecDepth 524288 in
private def p1570340 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xae4095833a84830bb421d406184e20904175825280b3018402c8018898f0acc19c80490675131615b833a89870ba421f448385d2120a260c28306050b4e077843e84b7056c0d840dd85f200a40df815b05a606bc16a82d101ba0ff412d42d385f20f041de8385073a0374169825a897f09dc05444bd829a071425b8378811f023c1f140a98566115c24a8265048e02a404244bb85aa06ba1bcc2f90052056c15a408f86f2023a244c48909290c26174830885870f740bdc1ef033d038e1bc808a808f03ac21f4045825202ec1618453067e0b84023817a8087010c02280e285030a04182408181d609ec04084b888c305341348460893b09ec13243b38766058a071c49d01c5129e25381b089130b6c18142bb82ae094a064c0c9091105ce0c781aa82bb057412b83db072d029e13e825302e60b3416280a7057501b613b824100da098a25bc269047612da25cc27b060912de1dc84b587a2093a259c2e5060d06860c781a1035607bc1dc44b183920c0a257c451033d12b602781a1076b0ed401844ab85ca0c12254c0510061129e1d383e088fb0e3c09f4093812611f401a434d869a02421c1c24104c502ae05480ab067503162428383069102e606280b8894b03a418343f785ee063c0ad83a502c206ac0ef83f68243034409043fd873a0e02146c28d07f9128e0ca819707e508e6136815b05ee057c0b081470302094c16282390552095a1dbc009076d0936148824c8937068c1da803288eb092c168819e88db013c2364383874e0e0a1d9c36d07650e960dc849a86970ac418f8338847f0e9411f834a82a70f440f7815308e9128620c810308190f96065846882cb05941f241918322067a23bc00902bd0fe601a83f90121106e175829906550e560c3823283c70a6421441d78532106a0b8c395034205c40d1403b832200ec0f181d303ad11be2068465820e10620e9c19103a60682203c1a302a60002201c407073a095a1fec23d049905460a8844a87f301d401280e687df03a418240d5838a0fba069c26f012500de0f3803706ca07bc237400581aa034c002406d84be02ac036808487770eec0d543f78412060411943f585f201ec13583f18476096a1f7c26f08ed0fae082840c87430de41d0438784de0e1a1efc27706090f36172842c878f0e0c1d381ae80ef01dc04743c385ca0efe13b830281b30bd406c43a383120b321a4c2fb069105961e3816480270f1c009439587f20e8a000c3f900010d661fb835880d70e540354379872a0de21cdc3f507350e261fe8388874f0f341df439f879a0e7a1cec3eb07bd0db61f5839c83af100c0eb42d787de0b5a1afc3f105ad075e1e181d682cb0e9c0b2406b86da01aa009c35f00250d661ac8012869306e41a442df83ee0b7a13cc0cb08c9098613c8260890f03bc243427385ce09ca12cc23b04b1127e09481448693063c01481ac80030d240004387829a057a1b0c403070d03062018360816f030405b8018893b0b8419e41db83b6076419e417d82ea05f416444578566115c24a449b831e0682092c127024a006224cc133026a006215ac18f035d098616d807f056a0982040c2db0101082e0ca820b0355125e01281ae892b0acc12f4493853e0caa248c2890599123e1ed836e891b0a0c18543a987520592245c23b04d60f9c23d824c8307060c0b04443821e032c09f844309090ebe1d7815f07fa0e62244c07501c911e60a68478890f0b6421f448580520bec06d440182b6096a1eac40107a9120e0e4830686cf0fd41b3436b845e011410c435586aa0daa1adc35b00250df617d837d01b5111e0788446890303cc2234375828e057a16fc2df05b208dc0b981a886a30d441ba437387ea0dca1a6c34d06e511fe127845103450e961d2816488fb0dd41f58368876b0ed41d7447b87a20dc223cc23b049511de0a68475849e0b440d14473862e10ba238c1e708df07042374037838600da227c14d089d11be0a681a4806f014401b446d838a00de004803688d703b40e68306802f0bac16e8243002e0caa234c2f900f603621f3c26b00f6022a1dbc07b04da023a1c5c2e704fa0c121aec403076d047e009811f06ba0f9c1c542af85620a541624245855e091412f40b981720062233c24304a50206040826288af0b7419d40c7862e115a05dc0c7017600621d8c3f50761119617a811b01b50e8e1d18164826304bc098801888c70c6418d816c88c308ec12741218242038a22fc2e50605117614481df0655116e05e82a1059905ee09a80e282f305ec0bc832a88b30c5c19544558532115222bc2b30675115618b82eb065510061f5840088a704a419d445187aa0fac1d943d187fa0f42227c18f03450dee1fe837a87a70fd41e9444d862e0ce21bec03106fa100c1b1444b802605941ad83f90745101613e830284e709cc18243cb879a0f2a184c1cb06110d5e0d683b706ae0fb61b18030870b0d541c243bb880a0fd41dd43b587fa0d921b0c3ed05ad0d3e009834f06c10d4e1a983b487f70ff41fd444981da111e0e582e9060d11160c4823287b7100c1ed4443871a1106201837c887f0a0c182434d87ea0e3a1a5c001069a0d2a1c9c355072510f60f9820102d907be1fe83ae802f07bc0fd816c802b005400b813687e700040b2834b07e60e9221dc1f9065510e60c480c50595016e031805b0031) (ReplayFast.packedGroup 6 0x972041c3bd092a0db41ce80de801f0e9419e833b04120acc15881b9085605b417b800f081a07ac0ad81a0801f06e401e80d507720ef41e8836d001e0a2414d84790851003e19d82b30856056c04183a5056205b4206800f03fa062405c817f081e051c136847680830104087841e8083096407181c50081038e089841e80830434210832306760acc0ac833d041204ec01d80e30106063c1ab801b0081038e086833b0566056419e8209031e00a41ab40b9867a085404180b905060e8a068c18703fa034206fc29b04fa08e2069c26b049a038c1ec40d1867e08cc15b805a816b016c0fe844481070cf419d821505390186030823d049d01860f0819080ab002406f403b89ae08fc01d811909bd00ee26f8055065a00ec212808304fa0f0c0308245034e055418d841a81070a6413e82e505de020c195843d034e119a041c2dd06320c6c1f8816c80ab015426f8083065a00ec05a84130496086c0e481f90222034205ac4d7001200ec05a8425039207e40df8109009604f411b818108520a4c137815b0742034a084c32d007610940e4800903f204e421480df08ca0424150824102230c6c231818706d60b7a06fc0b108fa034a05ac23f09ae0c7405a406f853e0a540b6405589be045406f808309be04442108055047e0c74172827d080a0a6420d80ff034e01bc1294055822a015401d82e5068a045c08c80470865046617281c90981045e023843081bf107c07584aa80ab0d14197805481a3105405ac1c903f2090404b829f052a05e202ac03b022a107c2078429084a109c068805503ae10aa02ac117023204340ad81bf001209bc06f836306de0e5c0af81610296061405a805507f106161ac83ab0309037e086815b04760d741ed80c904ae01d419880df01cd042e09c810a84ab00a4220835d04a909661a3842684ab12ec242424b868a10520ebc2e903920efa06cc0dd083d0206040841e8107102411f8083065a04e417481d70809020e204823f085212041968139068610b40eb829302720cb40418449081e107c03d824b084203641c0839d02ad092e18e84d3048202c4144848a847f00ec21241d7839a020a0ddc23b06be11a20dac28f0495069613484ae82d30be40b44165836a05920b9c2fb08fd025e176809682df0bdc0dd416984d609620b2c2f302e5055e17d84d481ab0bdc26e40c985ee0ffa04ac24903ad00c60278030807700ec06a80c90856025413940c984aa00ec06a824909ae0cb40ce84df03c6032400b83f102ad035621484d709be0b9401d84a9008e102420f81c5005203042068101084209e413f837e8183071402783b5089d029e07984088147063c227809f07590206040842a813f056c1ae8497018101ce02684da8077103c26b84df065a0674039816f09be10a417280a3084204441888325013e119401d840c813f002405880d306e207bc1e880d4807705341378009038a04e401e846d02120d8c1b28369013e0d840f783d106da068c01d823f02c60b540b2828501ed028e0a6826f038a0c74080840d08da0d940f783d1034a117411f407385ca09f414c801704a6055c0b48187014e0b3403680a300e505be26b84df05ca10240e6840509be135c0e683c30856135c1f3842904da01ec0a6823b04be106407f842102de03621f3c2e508d6107a12fc23b0162097c1f344df868610b21f8c169014d07ee0fd832a85d706dc227427f83de113a064c2eb04fe0a6400b825281830f6c11d83f10192030226ec18f036e046a26dc05506b5136605880d289af0d1421344b5873a0da216bc23b05ad05be25a837e82cb05bc0b24293878610aa12cc07b04b105960b2829289ab01ec1ff44a781da0c1a0ddc3ff0376056c25344d381fe1062126c23b04d60932255c28309550b5e1ce82d6895f08ec0a684af049d13461a0842c892b10942148247829a12da0b9c20d02e5020e2138423068a10ba039c073048e020a21ac0f10715107613b84aa87d30b9c20242c5862e0cea010c2c500420b1a041c08304c50bbe1728404854b0bac0fd82a482ab05540b642cf85de0804152c2a508b10a7615b8018850309dc24a4275857a114a132c07505660992121c2fb0821025604a82748353069c129824302d905e60cc816c81c3115c15980e104c9056617d82f708690106020811e812f06a40bc8158803b0074010809684f709ec181427181d20e2a12fc47b049d075e0eb829d083906ae07782808237056c0d540df804a06c206cc0cb01b1035e06f82cf01ad036608d80d882ef0b2c0bb82c68027004c1f4406f80de01ca042c26504be0b74123845304e2021223ec37308f912b6086810f067a0c8c21044a9839a0f4e079848c86f311cc17681f30655029e14d82e7014d0c560df83d280770c5401d4135836e0de2021c135008511e61348478891309dc2444061853201820ebc2a103ad11fe242835f870a0d7a23ac1eb09590e861d08160880306dc0c7823b04d2053423f43d5805206f4254438387aa0c9a06ec07b04da037213ac27507050ece1d9819e87e309a41f843ff84d208ec20043f38296053c1f943d385f2056c01484a704ad0ec619383ff07620f4c23a44cf8092085a140c2e70501133618282d90679132e080840c899304ac262443b85d210921d2c21306420cf215cc1eb074908fe0d182d1049508f611e823e84e3)) (q (ReplayFast.packedGroup 6 0x17c213410b83da109a084c22d084d041e0c4842681f308a421340f7842a109a07ac213084d03ce0c3842681d707dc21340e7844e109a071c1f9084d03860e6842681730724213406580ca109a055c1cd04b102a605580a8812302e404840df817a036e16d80b481a30dc41e8824c819f020c19d40cd831e0b5c0ab404f83d6013a052c0890019008619d8339058e00840248131014a126409b40c7824a0512062c0f3087d028e07780a280970c4408e82ab0095001e003818281830adc095833e817b0f7c215405b80b610aa05cc0db085502d6140842a81670efc215406d80da10aa057c41d085502ae070842a815302a421540a3897210aa04ac4c70855024625f842a811f1224215408784c210aa042c2630855020e159842a80ff09dc215407d81de1232039c17d02d901c60788308809f013c126404b80960ccc16883ba80c7111c212405b84ee0acc042405582b6020a027c291070501360cb819509460fcc0da404b88060cca023c26d011e032201fc18f007d0106172827d00a900fe0f281a4806308340d8402382ce05ac153401588a20baa009c10f07c9003e00982ac801b000c006800f002a104c1728317065a0a8422c824106f208040b682b10696133c1624015801e003400a82e5065a0a8414180bd08b20de41638201056205b200ac2e5020e04e41508283008e130407f845908b605d41158207031600540ed400f881e10b4018800f04b1003620780310096008c01f840b009e10441218029037e12fc20b815b07da00a41ae800d03620824256403f809a008c206841f007e0a0c22f81b300820d8c1ea4041805211041ae805b0082099406b405b85f6043425680c70412096c215405588be0b3c196829908aa0de40d4404d8216008e20780230062012e07584c28047107c01180310202108410184550196043c207804b084e015c01481bd06f9012e1728317039209ec04b8159085606340148485037e056c1e3402380460d1c21640418856056c0064023800604e40168023007f109c007803180061092011c413082a03d4241400f85060ba42584003800600c2005c1ef05d5000e00583cd04b2002c16d82810856002c173842903720b640078003083e04b4210830f04d2008c207815b05d6053400483ae80470bdc07580a28007002c173842903720b64007821b000600ec011803f008210342108209026204bc1a580b500c601c40b6404185f600a40dc818f00060d24062835707820ee406780cd070a07bc20380d700fa01ca00bc01902621312005c017008200b40ce800b008e073c1f4804a8083005c0ce8139005a010407a81cf060d01060168017033a0a0c0684017838a010406d80410016011c00b804b881e11b41b281ef05d610a200bc041033a09f40258299054a005a025c27d008e002c207804f000611b4004836306ca0da41b383db03de0db41c7813f01620ae421b80950471010601d804b08e6002c0ce8041009a0a6413e8017802e0aea026c41f00520304214404b801610b4011841e80830a7c0fd4023831e00a423a400b8082008c21381c300ae10340058003010e011c237840f016204fc1c883cb0096077c0fa816d069608241128181055e09f402a84288097011c207800308b201540f14041801610340438023084e00ec239813908de0404210804103ea0ca40b682b106960cec0248015026e02940c582c88083107c065803b00ae11cc001845903c60a540b6804b0566110c05780b30081012e19c8209018901060e8841f0196070c215823b031e1214062817306fe087c107831303de05440cf4023801610340ff8459010e0a540b68213089a0adc15f805b0465003617d8254801710b412c8041008e036c10d8003081a103c21580b9038a00240c7826d02b60bdc099849900b6006c0c4800b001a04fc055838d071e01e41ae839b035e009c03f400d82b609b400481c5043600ec026800d03de008c03c809106de0ddc1ae839f0095008e0ad81c500fe0d3c1cb83c906ba03540e98210801b09b41b88399012201e403f400b881e00b405680b108320034005802281b709dc070830480ff057c0b08149030901060208259027212fc14182b30502115c24e843905ba01fc09884c7026d010612c80030076107c10d840d0856037401f840f08420a0c191800f025e04c402d8041066e10e2055c34d027d012e02583f6807f0bec01f408388d20ff41fa403f861e06e40c780290196036c062817306fe0e240f780f7007e03e2020c04100e307c4222403f83aa00fc143821102e20f12020c339056205b40fe83948007000c018c03b085d000e06f803b08e606e40c7810d067a0824038842700ae031c001842b004a0bdc1ab400381be00b40ce8031083e01c4041810d007611cc02083cd018e000a043c29f040a1162041c0eb039e12ca038c0df0062107c086803b08e60cf41048041079a01c2001c005067a000c0734071874a0b140dc819d018e011c158842b081e05b406a8009010500c606f810d021e1084014803b08e606e419e820906920f041aa80310995000e0558087000601c417181dd0335037e21680418076010421740d1839e0c0a020c2590082043405cc19d074a003c16e82e105b20c7c023816d0502103c0e2842b001209b417b815b0106035415a8209004a034419f80e7081a0aa403a846d096a) (ReplayFast.packedGroup 6 0x3401c842301be0e2c2148269047606cc024803f0812014c21d8425060a10fc05c840f01ba002417b815b083e01140a2804302720aa415b825700b200641f183dd07c2103400d83d107f60e7c1d381e9049a057c0b08419029e052c07d8421061e0c9c110828b0236025416a804d00f2026c0354053833a00fc0248039084600340958053081e121c06184c900d1014e0ce803f0256003401c842301be0e2c214814d0812037425b841f01aa055c10480c100bd00fe006838b01be10a40d981cb01c200fc2124049801a0e2c01c842301be10a40948123083e108418780cb009210240708063006e017421f840e809300e42118129083e003406f8049087610fc06e840e809300e42118129083e048c21080cb061e0434006838b01be10a411d818f02e500e6006838b085200e42048003084a02e41a3800e807302ac009400d801a00e4204400d8092108c001800d084a008405c804f868e108a024c0f1081203a420f82ff05a60104207401f81120244078801e8023102400882ff01720c0402484250152103c00180dd084603a420f401188120044207800d00fa108a008c08f081200440018423003f03a420f80dd08110046004826f0876109418180b3047606fc06e815b05ee107c2528423009e1064008831f064205b40798115054603dc19a813a8023014c02a801f02da03ac0798115016e03dc19d82a9056e095c00c83e100220e7c1ba817e803f03d4085801f09320cf202ac2b1027a0262029c2bd067203d4151829702d9013e06884d8804310b418b80210492003c02784250172038c04b806e809f000c21180e9083e010604480dd00b5008618b842903c609f41f4804108aa109400184230282050c082833d03b60b3407381750259004e1e68013018a103a009c42d062e013c21180550852078c13e83e907160104041802101c203b421282a9083e0bdc136815b00f609741f183e107260e141d3801301aa108410484d3020212b4058840d00a604fa02ac0890492005c01681b30396109402a807f0152037a02ac18f029a09bc11d815b05ee0552027c42d088e03c4212838b015e06dc0c78429005a041420681e70349003e21683cd0092103c00784250006108c02d846107ae0d4c23883ea80930b4c023c0a50845003e2168317079a003c21180470092080424940478112024418b832d06f2037420f827507dd003e1e68089012208ec004826f038e10b418b832d00ae013c024837905120a8420c80dd05ee056c05884d906de0dc41bb83730126011c1ed837b073e0e3c013807904ae0284003813f001e047a024c04902d9013e01d842f04020a7c22c402d81c2005e00b84a7002e10a40a4843a802f10a4016841f00aa108c07880bb061610ec0a683cd00fa01fc2078067002e03ec07e842f08321034186804e80cf107c185807f00fa103c210830f0196017617c80cc80ab10ec1e6803b085e0154210830f0196043c06d818f02660f4c207405580aa00ec217843b029a005e21d82d905b6017410480f7002e063c0db80b5020e019c08d81110772077c0bd405d85b20cf4097813100ba042202ac347079900b6016841f085202cc039842f06061304183840f01e2108c04580a70842032c0878054814f0c8c19d82c1056e0ac4191842d014e0d1c08e40a786760aa40b483e1074e0cf4104842d03b605b406a8425068e03aa045c42f0982103c1818429016609a416282a9057a0ac40b4845907c6076c1c2816d00260804210842509a6053412f40738076034a016c42900e610b4181841f021a099c25980f1084600b4053840f016601ec02a80cb084203fc20c80b1011501ce03980d382a2108a039c10d083e10a401d842f01661304181840f00f60d1c069841900e602dc0838166816f044c04c80f7066e03d40b682a3027501ce05b807281a702c406940b7858203cc07c833906960c840b640738132046407b81d9066e02dc0394119821a0464033816782621084065805481330a5c04c415d88120b9c214843b001207140a68147831e00a424d40cf873207bc1e8815300c2068a01bc0bb01de103c01b840d01e21024074841f079a0b9c21482d90282033c0818147083105660ac83cc81770f3405d8159868210ba05dc3cd01be10ec1738429038200fa01bc2e7085210ec0788037081102560ad811b03620654013844a80930ac4024834a8107025404182c70176008208ec05d0221012619d8049023901861688193036a0182036c0dd00d9055e0748129093e011405d80f70999055612380d504120ce4154815d04ae0874161415181e20c1a0a4c0ed0616100403f409783e60c6c0cc8096827304a42298139067d04de24883b080d301a409b814480d301a40a240238046086202ec06700ba0062015c197005606b20a3c24d08f60eda071c2ed01c60caa09ec33b020e126204cc2b1069603dc09d400f8132003a045c08b091e032209dc0b70591017e02f8069003104260838118818f041c08480c682730c8408e413780be006208ac0f301d6044a00fc115003e044a04fc2f7013d04ce17c81ba80970bdc0254007838e001a08dc2f7023500c61798030825b086c103412b8436073a092c21b0315047610d8216823308d421341178466109a08ac231084d044e1178426822308dc213406780ce109a034c069084d017602e842680bf))) (q (q (ReplayFast.packedGroup 5 0x1282000c00b000610bc01d8423001e0a0c20780110812000400284250172129406c4005801a10042144001802210240e3800f0506103c004800d085208ec1348003085e0bc401d8423041a03740ad841f01d2004c08d820b00620b540cb8025004e001409080c908420f8c1f0804b073e001c0af834f06b6053c0a583a9000202740354013800610bc01d8423002210240078283081e037420f800d08520ef41ce80c902b609a407480050012071c1b6816107820d54111802e8023000c217800d085200b400b81cb0021003e0068429000610bc01d8423001e10240168071002310940ad824702c9003e0058003085e00ec21183ef083e0034214800f01ba103c03e80b9097a1092007c00b000610bc01d842307de107c0068429047609a410680dd00520c54207816f055203bc0618075059605dc00e8124801b000c217803b084606ac001842f0076108c006843508110036001842f0076108c138840f00da107a002c02500ea0014072400b801e1024001842f079a0c34173842908760b6c01d842300220034009840f0506030c005840d05720eb422080150102021c042802900d201d408680d6802b0d740c781c5026a027c20f400b8876000c217803b0846004c2078011031e003c061800d081207141e6830d05ce10a401e80fd00ca10840a284a1021a0a44005841f0102027c1e784788017032c242800b06fd004e0088003085e00ec21183cd0876004c0f5840d00ca077c00c82fd001a003c173842905ca00540a2810302ba107c09380c7022e008c166401584de053405f8419052200541284013800610bc00c82fd001e102400482e7085209bc21d81c5029a0f3418682db0036004c0c0837107320e1c0ad808500ea04dc056808c8033003c204800905ce10a40068003085e00ec2118011087607141e6830b0032004c1cc838702b601fa006c003085e00ec211843b001e10240e282e7085203bc074840f001a107a009c26f038a05340f783d102a6004a00dc00904de07140a683b302c60e640f783d102a6018200cc00904de07140a681df03d6103403281110302033c0b1401380c2067a008c00302b1003e1738003085e00ec21180f1017600b2006c14d0052063c004849a800700341f480170812000c03e8046800700341f480170812103c007830706160b6421d807f0006108c01b84c900be055c06c400f801e00341f48017081210a40088013087600dc0018422802700341f48017001e10a4008840f003e013a007c00d07d2005c204842d079a12cc2608021081d0036006838b085200e42118019085a004c18b84ab08121324207800f00be01040ab841e8033) (ReplayFast.packedGroup 2 0x10a421280b9041a00a4002803304de0d8c1b2836906ba0f441a8802b035a01dc1688195051a0fcc12740058016000c217803b0846000403f83ef083e02f40788409016600a405c80a3081e00240d98419000a00d41b1844104f2108407f84d0800b002c00080b30172000c217803b084602f4078840900a2)) (q (ReplayFast.packedGroup 1 0x28c20780bd01e21024004807f07de107c05981b3028d00160058003085e00ec21180010146103c05e80f10812002403f83ef083e0bd405981b3001a) (ReplayFast.packedGroup 0 0xd085200140a6800b000610bc01d84230002))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1570340 : (runProg 5 (evenMask 217) (s1570340,get4 s1570340 0) p1570340).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  intro h26 h28 h36 h43 h58 h60 h64 h74 h82 h94 h100 h107 h120 h123
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u18 := (R u82 Z864 82)
  have u90 := (R u94 (R u82 (R u74 Z1331 74) 82) 94)
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3903 u26 26) u90 90)
  have u67 := (R (R Z3904 u26 26) u90 90)
  have u33 := (R (R Z4020 u26 26) u90 90)
  have u97 := (R (R Z4021 u26 26) u90 90)
  have u39 := (R (R Z4023 u26 26) u90 90)
  have u103 := (R (R Z4024 u26 26) u90 90)
  have u124 := (R (R (R Z4031 u26 26) u60 60) u90 90)
  have u99 := (R (R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103) u107 107)
  have good : Claims4 f s1570340 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z2372,Z3877,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,⟨Z952,(R u124 Z2688 124),Z952,Z952⟩,⟨(R u94 Z1536 94),(R u124 Z3098 124),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨Z2011,Z3577,Z2011,Z2011⟩⟩,⟨⟨(R u71 Z370 71),(R u64 Z2443 64),(R (R Z4018 u26 26) u90 90),(R u71 Z370 71)⟩,⟨(R (R Z1098 u18 18) u30 30),(R u120 Z2794 120),(R (R Z1098 u18 18) u30 30),(R (R Z1098 u18 18) u30 30)⟩,⟨Z1580,(R u121 Z3143 121),Z1580,Z1580⟩,⟨(R (R Z2140 u10 10) u58 58),Z3660,(R (R Z2140 u10 10) u58 58),(R (R Z2140 u10 10) u58 58)⟩⟩,⟨⟨(R u7 Z722 7),(R u121 Z2516 121),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u120 Z1224 120),(R u120 Z2891 120),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u94 Z1633 94),(R u64 Z3267 64),(R u94 Z1633 94),(R u94 Z1633 94)⟩,⟨(R u36 Z2234 36),Z3724,(R u36 Z2234 36),(R u36 Z2234 36)⟩⟩,⟨⟨Z798,(R Z2642 u123 123),Z798,Z798⟩,⟨Z1372,(R u121 Z2941 121),Z1372,Z1372⟩,⟨(R u36 Z1843 36),Z3390,(R u36 Z1843 36),(R u36 Z1843 36)⟩,⟨Z2335,Z3791,Z2335,Z2335⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z2382,(R (R Z3942 u26 26) u90 90),(R u36 Z161 36)⟩,⟨Z970,Z2753,Z970,Z970⟩,⟨(R u94 (R Z1547 u90 90) 94),(R u124 (R Z3102 u123 123) 124),(R u94 (R Z1547 u90 90) 94),(R u94 (R Z1547 u90 90) 94)⟩,⟨(R u120 Z2057 120),Z3591,(R u120 Z2057 120),(R u120 Z2057 120)⟩⟩,⟨⟨(R u43 Z503 43),Z2463,(R (R Z4028 u26 26) u90 90),(R u43 Z503 43)⟩,⟨(R u71 Z1172 71),Z2806,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1586,(R u94 Z3204 94),Z1586,Z1586⟩,⟨Z2164,Z3670,Z2164,Z2164⟩⟩,⟨⟨(R u71 Z751 71),Z2541,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1235,(R (R u120 Z2909 120) u128 128),Z1235,Z1235⟩,⟨(R u36 Z1723 36),Z3319,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u124 Z2261 124),Z3757,(R u124 Z2261 124),(R u124 Z2261 124)⟩⟩,⟨⟨Z804,(R u36 Z2650 36),Z804,Z804⟩,⟨(R u124 Z1427 124),(R u124 (R u121 Z2975 121) 124),(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨(R u101 Z1892 101),Z3436,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2345,Z3824,Z2345,Z2345⟩⟩⟩,⟨⟨⟨Z289,(R Z2406 u39 39),Z3982,Z289⟩,⟨(R Z995 u28 28),Z2771,(R Z995 u28 28),(R Z995 u28 28)⟩,⟨Z1557,(R u57 Z3118 57),Z1557,Z1557⟩,⟨(R u57 Z2070 57),Z3618,(R u57 Z2070 57),(R u57 Z2070 57)⟩⟩,⟨⟨(R (R Z569 u10 10) u28 28),(R Z2484 u128 128),Z4041,(R (R Z569 u10 10) u28 28)⟩,⟨Z1193,(R u120 Z2834 120),Z1193,Z1193⟩,⟨Z1595,Z3231,Z1595,Z1595⟩,⟨(R u43 Z2195 43),Z3710,(R u43 Z2195 43),(R u43 Z2195 43)⟩⟩,⟨⟨Z771,(R (R Z2567 u18 18) u58 58),Z771,Z771⟩,⟨(R u121 Z1274 121),(R u57 Z2926 57),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z1729,Z3335,Z1729,Z1729⟩,⟨Z2276,Z3776,Z2276,Z2276⟩⟩,⟨⟨(R u65 Z853 65),(R u120 Z2674 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u124 Z1439 124),(R u57 Z3010 57),(R u124 Z1439 124),(R u124 Z1439 124)⟩,⟨(R u37 Z1910 37),Z3509,(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨Z2359,Z3841,Z2359,Z2359⟩⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R Z2434 u103 103) u107 107),(R (R Z3999 u26 26) u90 90),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨Z1032,(R u120 Z2790 120),Z1032,Z1032⟩,⟨Z1563,(R u121 Z3136 121),Z1563,Z1563⟩,⟨(R u121 Z2096 121),Z3653,(R u121 Z2096 121),(R u121 Z2096 121)⟩⟩,⟨⟨(R u74 Z588 74),Z2488,(R u74 Z588 74),(R u74 Z588 74)⟩,⟨(R u120 Z1215 120),Z2850,(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨Z1606,(R (R Z3258 u123 123) u128 128),Z1606,Z1606⟩,⟨(R u43 Z2227 43),Z3718,(R u43 Z2227 43),(R u43 Z2227 43)⟩⟩,⟨⟨Z787,Z2616,Z787,Z787⟩,⟨(R Z1363 u28 28),(R u121 Z2931 121),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R (R Z1761 u66 66) u97 97) u100 100),Z3382,(R (R (R Z1761 u66 66) u97 97) u100 100),(R (R (R Z1761 u66 66) u97 97) u100 100)⟩,⟨(R u101 Z2304 101),Z3783,(R u101 Z2304 101),(R u101 Z2304 101)⟩⟩,⟨⟨Z924,(R u120 Z2680 120),Z924,Z924⟩,⟨(R Z1470 u30 30),(R u57 Z3014 57),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u101 Z1936 101),Z3515,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2367,Z3868,Z2367,Z2367⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2374,Z3881,(R u65 Z31 65)⟩,⟨Z958,(R u124 (R u120 Z2691 120) 124),Z958,Z958⟩,⟨(R u94 Z1540 94),(R (R u124 (R Z3099 u123 123) 124) u128 128),(R u94 Z1540 94),(R u94 Z1540 94)⟩,⟨(R u36 Z2029 36),Z3578,(R u36 Z2029 36),(R u36 Z2029 36)⟩⟩,⟨⟨Z386,(R u64 Z2455 64),(R (R Z4019 u26 26) u90 90),Z386⟩,⟨(R u94 (R u82 Z1113 82) 94),(R u120 Z2795 120),(R u94 (R u82 Z1113 82) 94),(R u94 (R u82 Z1113 82) 94)⟩,⟨Z1583,(R u121 Z3144 121),Z1583,Z1583⟩,⟨(R (R Z2141 u10 10) u58 58),Z3663,(R (R Z2141 u10 10) u58 58),(R (R Z2141 u10 10) u58 58)⟩⟩,⟨⟨(R u71 Z736 71),(R u121 Z2519 121),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u120 Z1226 120),(R u120 Z2892 120),(R u120 Z1226 120),(R u120 Z1226 120)⟩,⟨(R u94 Z1643 94),(R u64 Z3268 64),(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨Z2236,Z3733,Z2236,Z2236⟩⟩,⟨⟨Z799,(R (R Z2644 u99 99) u123 123),Z799,Z799⟩,⟨(R Z1390 u123 123),(R (R u121 Z2945 121) u123 123),(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨(R u36 Z1844 36),Z3432,(R u36 Z1844 36),(R u36 Z1844 36)⟩,⟨Z2336,Z3792,Z2336,Z2336⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u100 100),(R u43 Z2383 43),Z3960,(R (R (R Z191 u66 66) u67 67) u100 100)⟩,⟨(R (R Z992 u18 18) u28 28),Z2758,(R (R Z992 u18 18) u28 28),(R (R Z992 u18 18) u28 28)⟩,⟨(R u94 (R Z1552 u90 90) 94),(R (R u124 (R Z3103 u123 123) 124) u128 128),(R u94 (R Z1552 u90 90) 94),(R u94 (R Z1552 u90 90) 94)⟩,⟨(R (R Z2059 u100 100) u103 103),Z3610,(R (R Z2059 u100 100) u103 103),(R (R Z2059 u100 100) u103 103)⟩⟩,⟨⟨(R u43 Z509 43),Z2472,(R (R Z4029 u26 26) u90 90),(R u43 Z509 43)⟩,⟨(R u71 Z1174 71),Z2824,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1588,(R Z3205 u128 128),Z1588,Z1588⟩,⟨(R u43 Z2191 43),Z3689,(R u43 Z2191 43),(R u43 Z2191 43)⟩⟩,⟨⟨Z758,(R Z2562 u58 58),Z758,Z758⟩,⟨(R u57 Z1248 57),(R (R u120 Z2910 120) u128 128),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u36 Z1724 36),Z3321,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R u124 Z2265 124),Z3762,(R u124 Z2265 124),(R u124 Z2265 124)⟩⟩,⟨⟨(R Z833 u18 18),Z2651,(R Z833 u18 18),(R Z833 u18 18)⟩,⟨(R u124 Z1429 124),(R u121 Z2977 121),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R u101 Z1901 101),Z3439,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2348,Z3830,Z2348,Z2348⟩⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z2411,Z3990,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨(R (R Z996 u18 18) u28 28),(R Z2777 u56 56),(R (R Z996 u18 18) u28 28),(R (R Z996 u18 18) u28 28)⟩,⟨Z1558,(R u57 Z3123 57),Z1558,Z1558⟩,⟨(R u57 Z2074 57),Z3619,(R u57 Z2074 57),(R u57 Z2074 57)⟩⟩,⟨⟨(R (R Z570 u10 10) u28 28),(R Z2485 u128 128),Z4043,(R (R Z570 u10 10) u28 28)⟩,⟨Z1196,(R u120 Z2837 120),Z1196,Z1196⟩,⟨Z1597,Z3237,Z1597,Z1597⟩,⟨Z2223,Z3712,Z2223,Z2223⟩⟩,⟨⟨Z774,Z2588,Z774,Z774⟩,⟨(R u121 Z1276 121),(R u57 Z2927 57),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z1732,Z3337,Z1732,Z1732⟩,⟨(R u37 Z2278 37),Z3778,(R u37 Z2278 37),(R u37 Z2278 37)⟩⟩,⟨⟨(R (R u82 (R Z911 u66 66) 82) u90 90),(R u124 Z2675 124),(R (R u82 (R Z911 u66 66) 82) u90 90),(R (R u82 (R Z911 u66 66) 82) u90 90)⟩,⟨(R u124 Z1440 124),(R u57 (R u43 Z3011 43) 57),(R u124 Z1440 124),(R u124 Z1440 124)⟩,⟨(R u101 Z1932 101),Z3510,(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨Z2361,Z3854,Z2361,Z2361⟩⟩⟩,⟨⟨⟨Z334,Z2435,Z4011,Z334⟩,⟨Z1034,(R u120 Z2791 120),Z1034,Z1034⟩,⟨Z1566,(R u121 Z3137 121),Z1566,Z1566⟩,⟨(R (R Z2112 u97 97) u107 107),Z3654,(R (R Z2112 u97 97) u107 107),(R (R Z2112 u97 97) u107 107)⟩⟩,⟨⟨Z609,(R u57 Z2490 57),Z609,Z609⟩,⟨(R u120 Z1217 120),(R Z2858 u103 103),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u64 Z1616 64),(R (R Z3259 u123 123) u128 128),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R u43 (R u36 Z2228 36) 43),Z3719,(R u43 (R u36 Z2228 36) 43),(R u43 (R u36 Z2228 36) 43)⟩⟩,⟨⟨Z788,Z2618,Z788,Z788⟩,⟨(R Z1364 u28 28),(R u121 Z2932 121),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u43 (R u36 Z1773 36) 43),Z3384,(R u43 (R u36 Z1773 36) 43),(R u43 (R u36 Z1773 36) 43)⟩,⟨(R u101 Z2310 101),Z3784,(R u101 Z2310 101),(R u101 Z2310 101)⟩⟩,⟨⟨Z926,(R u124 Z2682 124),Z926,Z926⟩,⟨(R u94 Z1528 94),(R u57 (R u43 Z3015 43) 57),(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨(R u101 Z1937 101),Z3528,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2369,Z3874,Z2369,Z2369⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97),Z2375,Z3883,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97)⟩,⟨(R Z964 u67 67),(R u37 Z2710 37),(R Z964 u67 67),(R Z964 u67 67)⟩,⟨(R u94 Z1542 94),(R (R u124 (R Z3100 u123 123) 124) u128 128),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R (R Z2035 u39 39) u56 56),Z3579,(R (R Z2035 u39 39) u56 56),(R (R Z2035 u39 39) u56 56)⟩⟩,⟨⟨Z493,Z2457,(R (R Z4025 u26 26) u90 90),Z493⟩,⟨(R u71 Z1163 71),Z2796,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1584,Z3158,Z1584,Z1584⟩,⟨(R (R Z2143 u10 10) u58 58),Z3665,(R (R Z2143 u10 10) u58 58),(R (R Z2143 u10 10) u58 58)⟩⟩,⟨⟨(R u71 Z740 71),(R u121 Z2525 121),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u120 Z1227 120),(R (R u120 Z2906 120) u128 128),(R u120 Z1227 120),(R u120 Z1227 120)⟩,⟨(R Z1657 u128 128),(R u64 Z3274 64),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u36 Z2238 36),Z3752,(R u36 Z2238 36),(R u36 Z2238 36)⟩⟩,⟨⟨Z800,(R (R Z2645 u99 99) u123 123),Z800,Z800⟩,⟨(R Z1391 u123 123),(R u124 (R u121 Z2973 121) 124),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3433,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39)⟩,⟨Z2341,Z3816,Z2341,Z2341⟩⟩⟩,⟨⟨⟨Z287,(R u43 Z2388 43),(R (R Z3962 u26 26) u90 90),Z287⟩,⟨(R Z993 u18 18),Z2760,(R Z993 u18 18),(R Z993 u18 18)⟩,⟨Z1553,(R u57 Z3106 57),Z1553,Z1553⟩,⟨Z2064,Z3614,Z2064,Z2064⟩⟩,⟨⟨Z546,Z2479,(R (R Z4032 u26 26) u90 90),Z546⟩,⟨Z1182,(R (R Z2830 u39 39) u56 56),Z1182,Z1182⟩,⟨Z1592,Z3211,Z1592,Z1592⟩,⟨(R u43 Z2193 43),Z3707,(R u43 Z2193 43),(R u43 Z2193 43)⟩⟩,⟨⟨Z764,(R (R Z2563 u18 18) u58 58),Z764,Z764⟩,⟨(R u57 Z1250 57),(R (R u120 Z2911 120) u128 128),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u36 Z1726 36),Z3322,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u124 Z2268 124),Z3763,(R u124 Z2268 124),(R u124 Z2268 124)⟩⟩,⟨⟨(R u82 (R u65 Z840 65) 82),(R u36 Z2657 36),(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨(R u124 Z1430 124),(R u121 Z2978 121),(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3486,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103)⟩,⟨Z2356,Z3833,Z2356,Z2356⟩⟩⟩,⟨⟨⟨(R u71 Z320 71),Z2418,Z3992,(R u71 Z320 71)⟩,⟨(R u82 Z998 82),(R u120 Z2781 120),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z1560,(R u57 Z3124 57),Z1560,Z1560⟩,⟨(R u57 (R u43 Z2076 43) 57),Z3620,(R u57 (R u43 Z2076 43) 57),(R u57 (R u43 Z2076 43) 57)⟩⟩,⟨⟨(R Z571 u28 28),(R Z2486 u128 128),Z4045,(R Z571 u28 28)⟩,⟨Z1199,(R u120 Z2839 120),Z1199,Z1199⟩,⟨Z1598,Z3251,Z1598,Z1598⟩,⟨(R u43 Z2224 43),Z3713,(R u43 Z2224 43),(R u43 Z2224 43)⟩⟩,⟨⟨Z775,Z2594,Z775,Z775⟩,⟨(R u121 Z1277 121),(R u57 Z2928 57),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z1755,Z3339,Z1755,Z1755⟩,⟨(R u37 Z2291 37),Z3780,(R u37 Z2291 37),(R u37 Z2291 37)⟩⟩,⟨⟨Z917,Z2677,Z917,Z917⟩,⟨(R Z1441 u90 90),(R u57 Z3012 57),(R Z1441 u90 90),(R Z1441 u90 90)⟩,⟨(R u101 Z1933 101),Z3512,(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨Z2365,Z3861,Z2365,Z2365⟩⟩⟩,⟨⟨⟨(R u71 Z367 71),Z2437,Z4015,(R u71 Z367 71)⟩,⟨Z1041,(R u120 Z2792 120),Z1041,Z1041⟩,⟨Z1568,(R u121 Z3138 121),Z1568,Z1568⟩,⟨Z2117,Z3656,Z2117,Z2117⟩⟩,⟨⟨Z652,(R u57 Z2493 57),Z652,Z652⟩,⟨(R u120 Z1221 120),(R u120 Z2886 120),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨(R u64 Z1626 64),(R (R Z3260 u123 123) u128 128),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u43 Z2230 43),Z3721,(R u43 Z2230 43),(R u43 Z2230 43)⟩⟩,⟨⟨Z791,Z2619,Z791,Z791⟩,⟨(R Z1365 u28 28),(R u121 Z2939 121),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u36 Z1839 36),Z3386,(R u36 Z1839 36),(R u36 Z1839 36)⟩,⟨(R u101 Z2313 101),Z3786,(R u101 Z2313 101),(R u101 Z2313 101)⟩⟩,⟨⟨Z935,(R u124 (R u120 Z2684 120) 124),Z935,Z935⟩,⟨(R u94 Z1529 94),(R u124 Z3092 124),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u101 Z1939 101),Z3572,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2370,Z3875,Z2370,Z2370⟩⟩⟩⟩,⟨⟨⟨⟨(R u36 Z159 36),Z2377,Z3884,(R u36 Z159 36)⟩,⟨(R Z966 u67 67),(R u37 Z2719 37),(R Z966 u67 67),(R Z966 u67 67)⟩,⟨(R u94 Z1546 94),(R (R u124 (R Z3101 u123 123) 124) u128 128),(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨(R u120 Z2051 120),Z3589,(R u120 Z2051 120),(R u120 Z2051 120)⟩⟩,⟨⟨(R u43 Z500 43),Z2462,(R (R Z4027 u26 26) u90 90),(R u43 Z500 43)⟩,⟨(R u71 Z1165 71),Z2804,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1585,(R (R Z3183 u30 30) u58 58),Z1585,Z1585⟩,⟨Z2154,Z3668,Z2154,Z2154⟩⟩,⟨⟨(R u71 Z749 71),(R u121 Z2529 121),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u120 Z1228 120),(R (R u120 Z2907 120) u128 128),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z1712,(R u64 Z3280 64),Z1712,Z1712⟩,⟨(R u36 Z2241 36),Z3756,(R u36 Z2241 36),(R u36 Z2241 36)⟩⟩,⟨⟨Z802,Z2647,Z802,Z802⟩,⟨(R Z1393 u123 123),(R u124 (R u121 Z2974 121) 124),(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨(R u101 Z1891 101),Z3434,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2342,Z3823,Z2342,Z2342⟩⟩⟩,⟨⟨⟨Z288,(R u43 Z2389 43),(R (R Z3981 u26 26) u90 90),Z288⟩,⟨(R (R Z994 u18 18) u28 28),Z2770,(R (R Z994 u18 18) u28 28),(R (R Z994 u18 18) u28 28)⟩,⟨Z1554,(R u57 Z3112 57),Z1554,Z1554⟩,⟨(R u57 (R u43 Z2067 43) 57),Z3616,(R u57 (R u43 Z2067 43) 57),(R u57 (R u43 Z2067 43) 57)⟩⟩,⟨⟨(R Z568 u10 10),(R Z2482 u128 128),(R (R Z4033 u26 26) u90 90),(R Z568 u10 10)⟩,⟨Z1184,(R u120 Z2833 120),Z1184,Z1184⟩,⟨Z1594,(R u64 Z3218 64),Z1594,Z1594⟩,⟨(R u43 Z2194 43),Z3708,(R u43 Z2194 43),(R u43 Z2194 43)⟩⟩,⟨⟨Z770,(R (R Z2565 u18 18) u58 58),Z770,Z770⟩,⟨(R u57 Z1251 57),(R u57 Z2922 57),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u36 Z1728 36),Z3328,(R u36 Z1728 36),(R u36 Z1728 36)⟩,⟨(R (R Z2271 u100 100) u107 107),Z3775,(R (R Z2271 u100 100) u107 107),(R (R Z2271 u100 100) u107 107)⟩⟩,⟨⟨(R u82 (R u65 Z847 65) 82),(R u36 Z2663 36),(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨(R u124 Z1438 124),(R u121 Z2980 121),(R u124 Z1438 124),(R u124 Z1438 124)⟩,⟨(R u37 Z1908 37),Z3508,(R u37 Z1908 37),(R u37 Z1908 37)⟩,⟨Z2358,Z3839,Z2358,Z2358⟩⟩⟩,⟨⟨⟨(R u71 Z321 71),(R (R Z2430 u103 103) u107 107),Z3994,(R u71 Z321 71)⟩,⟨Z1021,(R u120 Z2783 120),Z1021,Z1021⟩,⟨Z1562,(R u121 Z3132 121),Z1562,Z1562⟩,⟨(R u57 (R u43 Z2080 43) 57),Z3652,(R u57 (R u43 Z2080 43) 57),(R u57 (R u43 Z2080 43) 57)⟩⟩,⟨⟨(R (R Z572 u10 10) u28 28),(R Z2487 u128 128),Z4160,(R (R Z572 u10 10) u28 28)⟩,⟨(R u120 Z1212 120),(R u120 Z2841 120),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z1600,Z3257,Z1600,Z1600⟩,⟨(R u43 (R u36 Z2225 36) 43),Z3716,(R u43 (R u36 Z2225 36) 43),(R u43 (R u36 Z2225 36) 43)⟩⟩,⟨⟨Z777,Z2615,Z777,Z777⟩,⟨(R Z1362 u28 28),(R (R u57 Z2929 57) u58 58),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R (R (R Z1760 u66 66) u97 97) u100 100),Z3341,(R (R (R Z1760 u66 66) u97 97) u100 100),(R (R (R Z1760 u66 66) u97 97) u100 100)⟩,⟨Z2299,Z3782,Z2299,Z2299⟩⟩,⟨⟨Z919,(R u124 (R u120 Z2678 120) 124),Z919,Z919⟩,⟨(R Z1469 u30 30),(R u57 (R u43 Z3013 43) 57),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u101 Z1934 101),Z3514,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨Z2366,Z3866,Z2366,Z2366⟩⟩⟩,⟨⟨⟨(R u71 Z369 71),(R u64 Z2438 64),(R (R Z4017 u26 26) u90 90),(R u71 Z369 71)⟩,⟨Z1076,(R u120 Z2793 120),Z1076,Z1076⟩,⟨Z1579,(R u121 Z3142 121),Z1579,Z1579⟩,⟨(R Z2138 u58 58),Z3658,(R Z2138 u58 58),(R Z2138 u58 58)⟩⟩,⟨⟨(R u7 Z720 7),(R u57 Z2497 57),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u120 Z1223 120),(R u120 Z2888 120),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R (R Z1627 u28 28) u30 30),(R (R Z3262 u123 123) u128 128),(R (R Z1627 u28 28) u30 30),(R (R Z1627 u28 28) u30 30)⟩,⟨(R u43 (R u36 Z2232 36) 43),Z3722,(R u43 (R u36 Z2232 36) 43),(R u43 (R u36 Z2232 36) 43)⟩⟩,⟨⟨Z794,(R (R Z2641 u99 99) u123 123),Z794,Z794⟩,⟨(R Z1366 u28 28),(R u121 Z2940 121),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u36 Z1842 36),Z3388,(R u36 Z1842 36),(R u36 Z1842 36)⟩,⟨Z2329,Z3789,Z2329,Z2329⟩⟩,⟨⟨Z950,(R u120 Z2686 120),Z950,Z950⟩,⟨(R u94 Z1535 94),(R u124 Z3094 124),(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨Z1957,Z3574,Z1957,Z1957⟩,⟨Z2371,Z3876,Z2371,Z2371⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1570340 ok1570340)
