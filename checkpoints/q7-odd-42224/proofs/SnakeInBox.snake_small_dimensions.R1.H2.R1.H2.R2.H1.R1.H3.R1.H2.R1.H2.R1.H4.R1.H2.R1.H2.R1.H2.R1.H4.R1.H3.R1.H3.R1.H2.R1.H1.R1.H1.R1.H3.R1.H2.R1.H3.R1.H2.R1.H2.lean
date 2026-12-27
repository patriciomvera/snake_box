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
private def s2486715 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 12885549120) (lf 286725) (lf 286725)) (lf 10994736874783114616866) (lf 745555) (lf 2007251)) (node (lf 14026940553) (lf 12550856883) (lf 68725718605853) (lf 140203773386943)) (node (lf 18143888236557) (lf 35738356211759) (lf 1013431976446263456) (lf 3211631)) (node (lf 1368227) (lf 843847) (lf 9224444023324234498218) (lf 10469531676))) (node (node (node (lf 1122439) (lf 15436636262) (lf 1122439) (lf 1122439)) (lf 1941677) (lf 14832836821) (lf 1040503)) (node (lf 14295474329) (lf 105015642742935) (lf 139103053766869) (lf 3285391)) (node (lf 6375858207) (lf 106115691405487) (lf 8634112179769926238370) (lf 11543085063)) (node (lf 15302230184) (lf 1679555) (lf 16980484325) (lf 11274936360))) (node (node (node (lf 92369178402950) (lf 2031823) (lf 92369178402950) (lf 92369178402950)) (lf 16040452263) (lf 53332287332377) (lf 8389615675)) (node (lf 100615582834835) (lf 864792845495894168) (lf 6510338139) (lf 3326235)) (node (lf 53330676293663) (lf 4362592305) (lf 4353900032388126785574) (lf 15301640199)) (node (lf 127005338443943) (lf 7315496973) (lf 17114718443) (lf 125355869110316))) (node (node (node (lf 1302663) (lf 126459138850916) (lf 1302663) (lf 1302663)) (lf 12953460911) (lf 14967087323) (lf 8389501021)) (node (lf 12416458905) (lf 16980074669) (lf 6510338141) (lf 3195211)) (node (lf 123708011454623) (lf 1728707) (lf 16712016103) (lf 10201096216)) (node (lf 11342766217) (lf 1827023) (lf 130857723297968) (lf 138550679928886)))) (node (node (node (node (lf 1335443) (lf 125357211287616) (lf 1335443) (lf 1335443)) (lf 1053937981860438178) (lf 14698569875) (lf 2056371)) (node (lf 7674638256168252833928) (lf 837769598262853778) (lf 68725987057741) (lf 140203706269886)) (node (lf 50579682598938) (lf 69823350956063) (lf 7181475939) (lf 3252619)) (node (lf 11476983971) (lf 7047012361) (lf 68726792478765) (lf 123155772080156))) (node (node (node (lf 1122313) (lf 16913031292) (lf 1122313) (lf 1122313)) (lf 7449485359) (lf 531476438982475846) (lf 974903)) (node (lf 14228357272) (lf 855785096552431766) (lf 123709890928797) (lf 3178765)) (node (lf 14966595743) (lf 106115691372703) (lf 59380608049250) (lf 12482723847)) (node (lf 30239724216359) (lf 1925327) (lf 16980484269) (lf 125355600674856))) (node (node (node (lf 42333143932933) (lf 17047347326) (lf 42333143932933) (lf 42333143932933)) (lf 26941189365801) (lf 123709622493337) (lf 17114833147)) (node (lf 819742003734659206) (lf 67624193450027) (lf 69825498701855) (lf 3309863)) (node (lf 53328528777233) (lf 12953575609) (lf 1071984270166999206) (lf 2031623)) (node (lf 6715398561535624495238) (lf 15906513101) (lf 140203773485287) (lf 139649520484396))) (node (node (node (lf 1695919) (lf 16644882534) (lf 1695919) (lf 1695919)) (lf 106114751733905) (lf 14967070931) (lf 16980549869)) (node (lf 7969822190145161576584) (lf 16980123805) (lf 6510321697) (lf 3342667)) (node (lf 123705863938193) (lf 6778626117) (lf 15638241449) (lf 116558433779736)) (node (lf 12416589993) (lf 53331750395921) (lf 1007735) (lf 13087752250)))) (node (node (node (node (lf 872488965) (lf 139650862661696) (lf 872488965) (lf 872488965)) (lf 59926672416781) (lf 414379549934633028) (lf 1126034062429536434)) (node (lf 1237139) (lf 531458844581576742) (lf 51132995575837) (lf 8389402689)) (node (lf 1286285) (lf 69823216705583) (lf 7181459491) (lf 3244417)) (node (lf 15235113123) (lf 468422745127436356) (lf 68726792233005) (lf 138548935098396))) (node (node (node (lf 2751537157) (lf 14228774996) (lf 2751537157) (lf 2751537157)) (lf 7449468967) (lf 1777753) (lf 136905574121688)) (node (lf 1677910035) (lf 136902151184567) (lf 139103053717709) (lf 3244303)) (node (lf 12819095703) (lf 140200551866551) (lf 130307766132963) (lf 1105987)) (node (lf 56628540203047) (lf 1053962173398220994) (lf 139104127393965) (lf 139649252048936))) (node (node (node (lf 95118293082253) (lf 16644735060) (lf 95118293082253) (lf 95118293082253)) (lf 26941055115281) (lf 123159866671256) (lf 17114816747)) (node (lf 48380189523976) (lf 4501284809600976371738) (lf 105785658228184424664121374) (lf 3309867)) (node (lf 53330676293657) (lf 12953526433) (lf 1908841) (lf 17046683655)) (node (lf 57727112241161) (lf 14832738445) (lf 16040960233) (lf 13087719478))) (node (node (node (lf 2214731789) (lf 17047683198) (lf 2214731789) (lf 2214731789)) (lf 7084346957107568115856) (lf 16846119067) (lf 8523800639)) (node (lf 32437539397651) (lf 138551351525532) (lf 123710025179345) (lf 3211615)) (node (lf 123708011454617) (lf 6778560517) (lf 1925227) (lf 16644243480)) (node (lf 8560118009301034123400) (lf 123709085556881) (lf 1007715) (lf 123157785346106)))) (node (node (node (node (lf 73735) (lf 15033983072) (lf 73735) (lf 73735)) (lf 59376849494028) (lf 50583441154116) (lf 16980549861)) (node (lf 14161240211) (lf 101717107957927) (lf 105181121531399715726917660) (lf 3195139)) (node (lf 4228128799) (lf 96114251527134608856825886) (lf 15369789603) (lf 10469212167)) (node (lf 15369347241) (lf 468422745127419912) (lf 16980484331) (lf 102265856147496))) (node (node (node (lf 2751668233) (lf 15302516836) (lf 2751668233) (lf 2751668233)) (lf 16040468655) (lf 794713) (lf 136904768684216)) (node (lf 2080563219) (lf 106115288604825) (lf 9298167940976811344028) (lf 3227927)) (node (lf 1318945) (lf 140200551833759) (lf 57731273252903) (lf 14227767303)) (node (lf 88859811120685952352403462) (lf 6241755205) (lf 69826438291503) (lf 13087637548))) (node (node (node (lf 1187975) (lf 126458870415456) (lf 1187975) (lf 1187975)) (lf 11215908654132681342992) (lf 6376104027) (lf 16846119099)) (node (lf 10268893321) (lf 12953542829) (lf 140202699612319) (lf 3277119)) (node (lf 106113677910173) (lf 680003) (lf 7047258153) (lf 94568200896536)) (node (lf 468400752277372936) (lf 778319) (lf 16040927409) (lf 123157516910646))) (node (node (lf 3288604689) (lf 417827) (lf 68725987057755) (lf 4686022498755334094910)) (node (lf 10404369013426501148690) (lf 35738356244535) (lf 123709622460577) (lf 3342687)) (node (lf 2886000675) (lf 125908377247941) (lf 7181459499) (lf 94568469331996)) (node (lf 32438613270563) (lf 1728595) (lf 679987) (lf 138550948364346))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 13893107776) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 129204361732267) (lf 679955) (lf 2007219)) (node (lf 11879587985) (lf 12282388643) (lf 53332555767885) (lf 140204511707358)) (node (lf 51129505521691) (lf 35738356211743) (lf 1013430876934635680) (lf 3285391)) (node (lf 1400995) (lf 113263053914246) (lf 1941613) (lf 13087506460))) (node (node (node (lf 1237127) (lf 2031683) (lf 1237127) (lf 1237127)) (lf 3288719403) (lf 14564368581) (lf 8523800631)) (node (lf 10470228114) (lf 855785096552530086) (lf 139103053766813) (lf 3293443)) (node (lf 3468267126628559306774) (lf 106115691405471) (lf 1876069) (lf 11543830572)) (node (lf 1368103) (lf 1794253) (lf 15906676941) (lf 13892911144))) (node (node (node (lf 15944059559941) (lf 16912449615) (lf 15944059559941) (lf 15944059559941)) (lf 16040583343) (lf 5973385241) (lf 8523833403)) (node (lf 100615985504407) (lf 1116994424628641944) (lf 69825498701915) (lf 3178785)) (node (lf 18143888220177) (lf 4362592289) (lf 4353927054535982366758) (lf 15301927012)) (node (lf 127005875314855) (lf 3984911095072614285324) (lf 17114718439) (lf 126455380754476))) (node (node (node (lf 1433735) (lf 16644866148) (lf 1433735) (lf 1433735)) (lf 11879686313) (lf 14832853203) (lf 68727664902236)) (node (lf 14563877001) (lf 16980074653) (lf 53332690051105) (lf 3244363)) (node (lf 106113677893785) (lf 1859779) (lf 15638257833) (lf 13087473688)) (node (lf 15637749927) (lf 1958095) (lf 130857723101360) (lf 139650191573046)))) (node (node (node (node (lf 1597587) (lf 126456722931776) (lf 1597587) (lf 1597587)) (lf 1417261) (lf 981901281160872082) (lf 1859795)) (node (lf 1204243) (lf 1499191) (lf 53332555702301) (lf 8523849825)) (node (lf 50579481247756) (lf 34638576148527) (lf 6778806307) (lf 3187075)) (node (lf 12013854883) (lf 7047159877) (lf 68726792429645) (lf 125354795368476))) (node (node (node (lf 22541129293829) (lf 17046683715) (lf 22541129293829) (lf 22541129293829)) (lf 3154468903) (lf 531476438982475798) (lf 136905641238713)) (node (lf 1237015) (lf 855784546461073558) (lf 139103322218701) (lf 3195149)) (node (lf 10671579287) (lf 140200686117047) (lf 57181383442500) (lf 12483354682)) (node (lf 56628003282983) (lf 1794243) (lf 15906480301) (lf 126455112319016))) (node (node (node (lf 42334217805837) (lf 123159530176596) (lf 42334217805837) (lf 42334217805837)) (lf 35737416622125) (lf 136903762026649) (lf 16980599019)) (node (lf 1253401) (lf 549473243359494186) (lf 8523604059) (lf 3326247)) (node (lf 53330676293661) (lf 12953575601) (lf 1044962122311188646) (lf 2031751)) (node (lf 8486285992611741450374) (lf 14832738501) (lf 140203773485231) (lf 102266795671606))) (node (node (node (lf 927837191354318982) (lf 138553901154406) (lf 927837191354318982) (lf 927837191354318982)) (lf 12953460905) (lf 16846151899) (lf 16980484317)) (node (lf 1269787) (lf 16979959965) (lf 3579091739248066953248) (lf 3178833)) (node (lf 123708011454621) (lf 5167947781) (lf 136904835899561) (lf 123155503644696)) (node (lf 15637815465) (lf 6510223377) (lf 974947) (lf 12482895930)))) (node (node (node (node (lf 4630585349) (lf 14227767363) (lf 4630585349) (lf 4630585349)) (lf 59376849494058) (lf 50583441154130) (lf 16980582645)) (node (lf 1466515) (lf 531458844581576726) (lf 68725718556701) (lf 211114689036352)) (node (lf 1810589) (lf 69823216705567) (lf 106993846205060452603936802) (lf 3277185)) (node (lf 11611218083) (lf 396360752371892232) (lf 13429720636300764741676) (lf 139648446742556))) (node (node (node (lf 22541666230281) (lf 15033172047) (lf 22541666230281) (lf 22541666230281)) (lf 7449600047) (lf 6510288981) (lf 136905574121656)) (node (lf 30238650343447) (lf 101717107875993) (lf 139103053717661) (lf 3260687)) (node (lf 14966579351) (lf 140200551866543) (lf 15638241477) (lf 1597575)) (node (lf 88858040197222780681601030) (lf 1679437) (lf 9298226494919463764140) (lf 100067101294636))) (node (node (node (lf 112710479126669) (lf 138552693194836) (lf 112710479126669) (lf 112710479126669)) (lf 35737416605713) (lf 136354006204568) (lf 17114816731)) (node (lf 396334361072549896) (lf 12819325099) (lf 140202833862875) (lf 3178801)) (node (lf 53330676293649) (lf 869299194036617376) (lf 7047274597) (lf 17046757502)) (node (lf 26391030841352) (lf 8707854109071898083468) (lf 16040960209) (lf 12214460470))) (node (node (node (lf 3288473613) (lf 139654889193596) (lf 3288473613) (lf 3288473613)) (lf 1466419) (lf 9224371956933029675162) (lf 8523735135)) (node (lf 50029725442067) (lf 138550948757660) (lf 123710025179297) (lf 3244383)) (node (lf 123708011454609) (lf 55531042086981) (lf 7449976939) (lf 138548666662936)) (node (lf 1400875) (lf 14027432081) (lf 1007699) (lf 125356808634426)))) (node (node (node (node (lf 188423) (lf 15301640259) (lf 188423) (lf 188423)) (lf 1417387) (lf 14564368595) (lf 16980549845)) (node (lf 10537345171) (lf 105015777091751) (lf 123709890978005) (lf 3227907)) (node (lf 2080595991) (lf 96114251527134608588390430) (lf 15772475619) (lf 10470088732)) (node (lf 11544101026) (lf 745549) (lf 15906726061) (lf 105564391079976))) (node (node (node (lf 92919001391241) (lf 15435874383) (lf 92919001391241) (lf 92919001391241)) (lf 11745452199) (lf 6510288921) (lf 2056315)) (node (lf 3691175955) (lf 136902151184553) (lf 9298154428528259072156) (lf 3277079)) (node (lf 18144022470681) (lf 7084410014100092207262) (lf 65427854647335) (lf 14228185172)) (node (lf 100616656707747) (lf 7315497029) (lf 13503516619794991923246) (lf 13892943916))) (node (node (node (lf 1302673) (lf 16644833376) (lf 1302673) (lf 1302673)) (lf 11879702701) (lf 6241869851) (lf 2072701)) (node (lf 14563877015) (lf 12953542813) (lf 1008928926708908190) (lf 3309887)) (node (lf 123705863954589) (lf 811075) (lf 15638257893) (lf 100065759117336)) (node (lf 57177826205704) (lf 909391) (lf 15906709713) (lf 125356540198966))) (node (node (lf 5436088337) (lf 417811) (lf 53332555816989) (lf 140204578824415)) (node (lf 120407194820755) (lf 35738356244527) (lf 1013431976714764496) (lf 3228003)) (node (lf 6644097059) (lf 116561924366530) (lf 16040960235) (lf 100066027552796)) (node (lf 58826892337187) (lf 696403) (lf 549504032302579762) (lf 139650460008506))))) (node (node (node (node (node (lf 1204359) (lf 116561118134336) (lf 1204359) (lf 1204359)) (lf 129204227498147) (lf 14698586323) (lf 2056419)) (node (lf 14027071633) (lf 12282388627) (lf 68725987057749) (lf 140204511707326)) (node (lf 51129505521677) (lf 69823350956087) (lf 1859683) (lf 3309935)) (node (lf 1466531) (lf 7047012421) (lf 68726792478821) (lf 13892812828))) (node (node (node (lf 1368199) (lf 2031811) (lf 1368199) (lf 1368199)) (lf 3288719399) (lf 9003002018649834406084) (lf 974951)) (node (lf 14228324498) (lf 855785096552530070) (lf 123709890928845) (lf 3326211)) (node (lf 10805829783) (lf 140200686117051) (lf 59930162520133) (lf 12214255623)) (node (lf 30239321546787) (lf 1925325) (lf 15906676909) (lf 116559507521576))) (node (node (node (lf 24740957921293) (lf 16913129596) (lf 24740957921293) (lf 24740957921293)) (lf 8781505959783715651750) (lf 6510288921) (lf 8255266875)) (node (lf 100615985488019) (lf 1116998273120665752) (lf 8523620447) (lf 3211559)) (node (lf 35736342732825) (lf 4362477601) (lf 131407277777063) (lf 15435874311)) (node (lf 127005875298467) (lf 14027432133) (lf 16040911023) (lf 16644407340))) (node (node (node (lf 1433759) (lf 138553766936676) (lf 1433759) (lf 1433759)) (lf 12953460909) (lf 16846135515) (lf 16980599021)) (node (lf 14564139161) (lf 12953428125) (lf 6510338129) (lf 3260747)) (node (lf 123705863938201) (lf 1613893) (lf 136904835915945) (lf 10201194520)) (node (lf 101716705222823) (lf 1712209) (lf 130857454665904) (lf 105565599039546)))) (node (node (node (node (lf 1597603) (lf 16644571200) (lf 1597603) (lf 1597603)) (lf 26941055131661) (lf 1744981) (lf 1859763)) (node (lf 1812127763) (lf 34638307581975) (lf 68725987057693) (lf 8523849793)) (node (lf 50579682598924) (lf 34638576148511) (lf 7181492323) (lf 3219847)) (node (lf 15235080355) (lf 5973254153) (lf 68726792429613) (lf 126454307012636))) (node (node (node (lf 1140924421) (lf 17047249022) (lf 1140924421) (lf 1140924421)) (lf 4228243499) (lf 531473140044840982) (lf 136905641107641)) (node (lf 17044108140563) (lf 106115288719529) (lf 123709890863261) (lf 3162383)) (node (lf 12819095707) (lf 140200686117039) (lf 59380406698052) (lf 12885426183)) (node (lf 56628540153895) (lf 1925315) (lf 139104127590605) (lf 16644374568))) (node (node (node (lf 9887797112474236461060) (lf 125358553464916) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 35737416622121) (lf 136904298930329) (lf 16980599003)) (node (lf 17593863946248) (lf 549473243359494170) (lf 6376087583) (lf 3195179)) (node (lf 35736342700049) (lf 12953575585) (lf 1071984270166769830) (lf 16912449543)) (node (lf 8486322024707295297670) (lf 15906480325) (lf 140203773452463) (lf 105565330604086))) (node (node (node (lf 1187857) (lf 139653412798566) (lf 1187857) (lf 1187857)) (lf 11879653521) (lf 14967070875) (lf 1139548161054703836)) (node (lf 17044376608787) (lf 105565599924380) (lf 123710025212121) (lf 3277149)) (node (lf 106113677861009) (lf 6778691653) (lf 16712016041) (lf 125354526933016)) (node (lf 12416524425) (lf 12396644407632502292496) (lf 974931) (lf 13893058618)))) (node (node (node (node (lf 37384200716293) (lf 14228676692) (lf 37384200716293) (lf 37384200716293)) (lf 486415151055323148) (lf 48384216547396) (lf 16712114405)) (node (lf 1728659) (lf 531454995955236886) (lf 68725718491165) (lf 211114554818624)) (node (lf 2214846491) (lf 69823216672815) (lf 15504023779) (lf 10200743943)) (node (lf 15369314467) (lf 468422744456331272) (lf 13429788191944845393964) (lf 94569274638376))) (node (node (node (lf 1677860873) (lf 15034081376) (lf 1677860873) (lf 1677860873)) (lf 4058562945784431853606) (lf 729173) (lf 136905573990584)) (node (lf 2080579607) (lf 136901614297257) (lf 139103053652125) (lf 3293455)) (node (lf 14966841503) (lf 140200551866527) (lf 9003074085041039229124) (lf 1105999)) (node (lf 88859811084653856798556166) (lf 5436448837) (lf 1957999) (lf 105564659515436))) (node (node (node (lf 112161730035853) (lf 139652204838996) (lf 112161730035853) (lf 112161730035853)) (lf 35737416572945) (lf 136354476007576) (lf 17114816699)) (node (lf 48380659310600) (lf 12819325083) (lf 123710025195679) (lf 3309873)) (node (lf 87046200935750735069642768) (lf 565315) (lf 57731273498665) (lf 85772107743256)) (node (lf 57177826205734) (lf 663631) (lf 16040960177) (lf 13893025846))) (node (node (lf 2214731785) (lf 450611) (lf 1810525) (lf 8523604031)) (node (lf 50031738724379) (lf 138551351410844) (lf 123710025113761) (lf 3277151)) (node (lf 8264866511433774596240) (lf 46734412128261) (lf 7315742763) (lf 139648178307096)) (node (lf 32438747504683) (lf 15101206673) (lf 811091) (lf 126456320278586)))) (node (node (node (node (lf 319495) (lf 15302418532) (lf 319495) (lf 319495)) (lf 1450157) (lf 14832804051) (lf 16443547861)) (node (lf 14295441555) (lf 101717107859607) (lf 139103322218715) (lf 3252619)) (node (lf 4228112407) (lf 96114251522628260181950494) (lf 15504007331) (lf 11274616839)) (node (lf 15302197410) (lf 12175328519692063703106) (lf 139104127639781) (lf 11274838056))) (node (node (node (lf 83572548509830) (lf 15436734566) (lf 83572548509830) (lf 83572548509830)) (lf 12819226795) (lf 729113) (lf 8523849851)) (node (lf 3691241495) (lf 136902151184537) (lf 9298167940976408625308) (lf 3195163)) (node (lf 35736342749209) (lf 9371806279240076607646) (lf 4353927054535982596166) (lf 15033171975)) (node (lf 127004935774371) (lf 5167947789) (lf 13503584176538449985582) (lf 116559775957036))) (node (node (node (lf 1433745) (lf 138553498501216) (lf 1433745) (lf 1433745)) (lf 106114751783081) (lf 8255168603) (lf 8389615709)) (node (lf 119307817394327) (lf 16980123835) (lf 1144036915530023070) (lf 3350935)) (node (lf 106113677910169) (lf 1614019) (lf 136904835916005) (lf 102264782405656)) (node (lf 11879653543) (lf 1712335) (lf 15638077617) (lf 126456051843126))) (node (node (lf 2951695242168969035784) (lf 3959873587) (lf 68725718605909) (lf 140204578824383)) (node (lf 120409073901723) (lf 35738356244511) (lf 1013431976714764448) (lf 3260771)) (node (lf 6644129827) (lf 125358017388738) (lf 16846266603) (lf 102265050841116)) (node (lf 58827831877675) (lf 6107603027) (lf 2056437) (lf 12885450816))))) (node (node (node (node (node (lf 1335431) (lf 123158187999296) (lf 1335431) (lf 1335431)) (lf 837765199746654370) (lf 14295916691) (lf 2056403)) (node (lf 14027202705) (lf 12550824083) (lf 53332555767837) (lf 140204511576254)) (node (lf 17594132414476) (lf 69823350956079) (lf 6913040483) (lf 3342703)) (node (lf 1859747) (lf 4765294601) (lf 59930565189677) (lf 116558702215196))) (node (node (node (lf 1630343) (lf 16912449603) (lf 1630343) (lf 1630343)) (lf 4228259887) (lf 7986683927) (lf 7986798647)) (node (lf 14228357266) (lf 828762948696850582) (lf 139103322218709) (lf 3350935)) (node (lf 12819112095) (lf 106115691372719) (lf 486445941139456068) (lf 12214919222)) (node (lf 56627600613411) (lf 1794255) (lf 16980484301) (lf 123156577386536))) (node (node (node (lf 24740957888517) (lf 17046683727) (lf 24740957888517) (lf 24740957888517)) (lf 1450033) (lf 136904298930389) (lf 8255135803)) (node (lf 711652314142883974) (lf 1531963) (lf 6510338079) (lf 3227943)) (node (lf 53328528777241) (lf 35738289045536) (lf 1071984270166999238) (lf 15436144742)) (node (lf 127005875364007) (lf 14832771277) (lf 17114718383) (lf 138550008840236))) (node (node (node (lf 1695903) (lf 139653278580836) (lf 1695903) (lf 1695903)) (lf 11879686289) (lf 14832853147) (lf 16980599005)) (node (lf 119307817394313) (lf 16980123821) (lf 6510338081) (lf 3293515)) (node (lf 106113677893777) (lf 5704884293) (lf 16712016101) (lf 13892780056)) (node (lf 128105521160359) (lf 6510223437) (lf 129757943038128) (lf 12482797626)))) (node (node (node (node (lf 106663500726406) (lf 138551351017536) (lf 106663500726406) (lf 106663500726406)) (lf 59926672416811) (lf 48933972369477) (lf 1728691)) (node (lf 369322658980085779) (lf 65424633159703) (lf 68725718556749) (lf 8523620417)) (node (lf 1319069) (lf 69823216705591) (lf 6913024035) (lf 3211649)) (node (lf 12013887651) (lf 7046995977) (lf 59930162339885) (lf 16644276252))) (node (node (node (lf 1677795333) (lf 14227767375) (lf 1677795333) (lf 1677795333)) (lf 4228243495) (lf 531476438982377494) (lf 136904835801273)) (node (lf 30238247673875) (lf 106115288719513) (lf 139103322218653) (lf 3211535)) (node (lf 14966579355) (lf 140200686117023) (lf 59380608049220) (lf 12886007872)) (node (lf 56628540137507) (lf 1925339) (lf 139104127590573) (lf 138549740404776))) (node (node (node (lf 9887797121270329483268) (lf 126458065109076) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 35737416605737) (lf 136354476007636) (lf 16980598971)) (node (lf 48380659310614) (lf 549471593488007194) (lf 8523603999) (lf 3244331)) (node (lf 53328528744465) (lf 12953526449) (lf 1071983720075411622) (lf 16912539772)) (node (lf 1384489) (lf 15906611405) (lf 9372022478413690945710) (lf 12214362166))) (node (node (node (lf 1140957193) (lf 16913465468) (lf 1140957193) (lf 1140957193)) (lf 12953460881) (lf 14698569883) (lf 2089087)) (node (lf 32437673631771) (lf 138551351525548) (lf 123710025212113) (lf 3342685)) (node (lf 123705863905425) (lf 5704818693) (lf 1117020816129425576) (lf 126454038577176)) (node (lf 15637881001) (lf 15101206733) (lf 974899) (lf 116560715481146)))) (node (node (node (node (lf 1105927) (lf 15033172035) (lf 1105927) (lf 1105927)) (lf 59376648142860) (lf 50583239802948) (lf 16712114389)) (node (lf 10403111059) (lf 105015777091763) (lf 105180088500219139439820828) (lf 3187075)) (node (lf 2214846487) (lf 69823216672799) (lf 15772459235) (lf 10201653272)) (node (lf 15369347235) (lf 468422745127436296) (lf 15906726117) (lf 100066832859176))) (node (node (node (lf 2751602697) (lf 15301640271) (lf 2751602697) (lf 2751602697)) (lf 12819243183) (lf 5973385241) (lf 1121530463204868280)) (node (lf 3691192343) (lf 136901614297241) (lf 8265136760400524181660) (lf 3326223)) (node (lf 8191210140627843104918) (lf 140200551833775) (lf 1892455) (lf 1695879)) (node (lf 88859811120685952419553286) (lf 7315529805) (lf 69826438324327) (lf 11543273516))) (node (node (node (lf 9961593105864873607174) (lf 125359358771296) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11215841098488869093392) (lf 1794139) (lf 16846250171)) (node (lf 10805780631) (lf 9224227823600260169882) (lf 140202833862815) (lf 3211583)) (node (lf 87046201075363972919820304) (lf 581699) (lf 7047274537) (lf 92369177608216)) (node (lf 57177356419080) (lf 647239) (lf 16040927441) (lf 116560447045686))) (node (node (lf 3288473609) (lf 483379) (lf 53332555817045) (lf 69826438225983)) (node (lf 10404368998033204142098) (lf 1564735) (lf 123709890961617) (lf 3318163)) (node (lf 1335331) (lf 55531042021381) (lf 7449960491) (lf 92369446043676)) (node (lf 58827026571307) (lf 1008921229322190992) (lf 811059) (lf 16644522042)))) (node (node (node (node (lf 581639) (lf 15435874371) (lf 581639) (lf 581639)) (lf 1417357) (lf 121510599237829) (lf 8523800679)) (node (lf 14295474323) (lf 105015642841255) (lf 123709890977949) (lf 3260675)) (node (lf 6375596055) (lf 106115691405495) (lf 15772442787) (lf 11275395112)) (node (lf 15302230178) (lf 1695949) (lf 139104127639725) (lf 13087604776))) (node (node (node (lf 92368641532038) (lf 2031695) (lf 92368641532038) (lf 92368641532038)) (lf 12819226791) (lf 6510288981) (lf 8389615723)) (node (lf 84022336846697872777953286) (lf 136901614182553) (lf 1826911) (lf 3277083)) (node (lf 53328528793625) (lf 1581121) (lf 4353927054535982596134) (lf 15033491552)) (node (lf 100617059377319) (lf 7315628109) (lf 16040943847) (lf 123156845821996))) (node (node (node (lf 1695889) (lf 139653010145376) (lf 1695889) (lf 1695889)) (lf 11879702697) (lf 4501428942933745877018) (lf 68727732019293)) (node (lf 119307280507017) (lf 12550774941) (lf 1843297) (lf 3162443)) (node (lf 123705863954585) (lf 1630403) (lf 128108608659625) (lf 105563317338136)) (node (lf 12416524455) (lf 1695943) (lf 130857723298000) (lf 16644489270))) (node (node (lf 10805715081) (lf 3959840803) (lf 51133398294557) (lf 140204578693311)) (node (lf 1286173) (lf 69823350956091) (lf 1013431976714698912) (lf 3309933)) (node (lf 441380254091886627) (lf 1630279) (lf 16040943787) (lf 105563585773596)) (node (lf 58827831894059) (lf 5704933395) (lf 2007267) (lf 13087801408))))))
set_option maxRecDepth 524288 in
private def p2486715 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd7c1ef894093c30b6c3bd48ad8f3e22b43bb493f920a24fa469c26911a5277e19b833900d5277601d808890ff0e9443f49db87c60f742f249d98c060a9a4ebc3fb085912f628a8546897312f41d184b893ab14544e249d384d60d4a43dc72b00d51fa632a87e910f5274628a85170b9d273e2ff81c10b8a1522497c5ff125d273620084c10851272e17b8290939302dc06849c7815610b24e2c5c30a8d270e28e86109383182414b8684937f169c33648d9855a23624dec5830bcd26ee31487e2937315b431c46e98dd20e724dbc3fb135126d622080d49367068c15549b1894211ca4d7c3eb072d26b61fd8435130526ae286850f110526a62428412934f02cc057869c934b068c15349a186da26124c9c5fd111d262e1c0854092ff111c31a4907888a25aa445c649105a21244ae88550bfa25fc42f864b1116241c3268607131610944c683c509f604a426e498b8c9225fc42f895d132621524bfc64910e225fc3d8856d13411abe357805692ff19244bf87751316268e22289649343192443885fd0c6625fc3ba864f0ff60ad415d87e31022267e13e899d85f2266e05b8629052525fe324895d10aa25fc408899710e126661c085070a79265e15e889892ff193c32487fb04ee257442a85fd132e1ec4438889908960adc31887e305f222744bf49978c92257442a8871131f0afc44c498b8c92257442a898b131e1dd444c8870932b0bdc1a9498f8c92257442a882d1092241c325888b0272263c42f898d1327111c438498b82721924424864b105a257442a888b120e262c3d88871057e0aec3ba881102a2217c223898c931f051c0a889610f25262e324898b0fc6263c1588870931f19244168849120e257442a864b111604e44c587e3131e1dd40e7881102a2217c4c684470589263630385fd1319263e15b88709317073c09c86491092192c416895d10aa222c483828b13161dd44c7885f13261e4c0a58811057a21c24c9c64912ba028442a49918c0e17f40728424931f181c2fe84491319262e09c86491092192c416895d10aa222c48386070bfa032c4c58793028e217c1618447131b140c1e2842493170ba4160498983860a8a4c3c03903b51b8e371839c930b141c293498386da1052271c4e3019d2576332895c930311040a880ce92eb0db44b4c52b0bea10524aec64910e225a443389750bfa2574318836d0aa214ac283897f8ac221b24bec48712f710fc4b74979888225aa4bbc3ef0a052576317895c92eb17f431a8973886225c61b688ce92df0db420c496d878a179a4b5c14712c925a632488710ace25762fe863112ba10c446749678886259601c80d492c70adc226863492c30ba4408495d8c0a17f41b2836d12b9257e13585e692bb14d4433495b83760a8a372c6ed0d430e7435086e492b306a41858290910f18643028517110e19b24abc6630be214a2454c15f115125562a8852e92a7006c00e829492a315544a7c1ad03a925360d6855703ad252e30a85670c6525260b6826905720d4a4a3c057063a1b6635987030db12516094808300d5250e1bc84249283170c1c18546927f135c344493d8b8224ee2cc85de927316fc28d8546926f030c035493589a61a0a12fc25f00d524ce2cb89318a2e14d2497c1c30a9524b630286849257170c46d48eb8c9223aa494c26f04c201aa493c3f50a012496195890e9247020c11c806a8dbf17cc20946978d2e1b7c1ce49218c860b2a48fc5f10a5524762e3825f0bc9246e0b18165100d2466120823903e1245e311830f0525245634887a6922708fc0f849118dc20e72487c6490d0d2436199833500d50c8e2d0880886430c84191490b8d2221ba484c3310549241e325864d07612416196832f00d5240e283852a920306040f848ff863e0a9247ec1bf00d523ee309863091f3097c0f848f781421e3a47ac5150a6923ce13185a90bcd23c619c82a491df0f341e5866c91db192433648e98b4223a2475c5c30d0923a632486190cd9239e30a863691cb00240cf48e385f20d1a470c65505ad237e0dd8283054d23760b8844d01d1236e195868486470c8c03548d9837e0c9c15448d7846e049c03548d584ba06fc0f848d384ba01aa468c1f10302067a467c3fb08291af638686bc8d9b1c343664815902a003a466c73b106201aa465c7e90e56003a464c1710a05231e13585e0918b09ac0f848c38c921a0a460c55d0c6122fe17c8890917b015c1ce86af0e1a1b8245dc2a3054e04c406348b98ace18c245bc55d0c6522d62258636916714542af85489163101430848af835a14fa456c4ad093e0ec2455c5d309fd22a60b7806a914f09d444e487d865621f235bc26b02ba0d4a353c0570d4e1ada452c0eb026d228e2c1866290fb0ae4197826b00d600ec43e489d8c4e2272450c3650829227e13a889d835a0a4244dc2b71133112c30b8634912f0fd427f489588121842449c5070a5122461278346911f15b4319488d821a042402380f101de1a7600180570d321c34357469b80061a7434d488b894212c41d8488986560cc41764887893a12ac1d8488580b6017419d488380060e7434d87090dc52206253866c90ff0ebc25d487d83e206040e646d387ea09b42f2425780ae095c356870b0da521ee3288653076121e60b4815b00d521de2b181c303e121d63f987ef06da10421d6c3ad001d) (ReplayFast.packedGroup 6 0x2b2e166808d05960b342ba80f70d821ba2564c14512cd2b1e2ae85150a96151c2e68a48958b1efc561c2e50f11233e21b88ce86af110c1ab835507292b0621b89e8957f03bc09d8108957b0c3418586a295770ffc20a4ab9844a1b5255bc2310452075255ac11701a12ace11486e095631424293495984fa2562548c27d01662a42557c5f50a812ab62e086510d052aae371850b0d351b3636686ae95530ddc4b44aa784fa227236ac05704b31b5412c45938b261bfe1ce86fe954b1af407b46e5827e02cc06944978dca125a551c32b05492a8608d82cc85a3047408d82d092a7254c3924a9f8a1614a254ec30914ea22f254dc83710361d0445e4a99806a035254bc29114220a4a54ac14d0d452a4e117829495230c34149478390621e0a547c6190b4219b2517c5a1145d2a3612881da95170fbc27f4a898066050c06a4a2f9072169c0068a2e950f16843e04a858b421e2a541c2f70d092a0618b83150d5d29fe019814d01a929f653c8a7694f70d841b1861094f3104c1dc841494ef1a84376849888bf0ff407a847f14e2117a53ac35906aa1052539c13d023e033a538c3fd08b2104a0abc6c302ad29be1ac835b0bf529b63d1800d00161b9a535c36d120529a64c187a894cf05e41674a658012031a531c5090a51298605580ce94bf0ff423b8412815b28c410c82130096011c05646978432084c02681fd0d2e1aa2056c27703f207d40fe86e30dd21a6c35383ff01e2023e056808e94bb1ed43d98a5b856218ca513c803144d29662ac81da94af0fbc2f34309803600640684307860e0c243514a5586da0e52529c0ab01a1294615182a70262293e04880c6949b05440a287888e171f54006800b0e15292e2a38241149306040e44a4786da14aa522c47709061ba2521c4bf07ca13fa520c0b7147f00e406844e3816e0fec22084e2947b141c2a044e38e76138c2094a3b8ab225d251cc1870c2128de30c886289930b9c3e244c38986132445e4a358066053c06a4a3383f2143c0bf4a3184a2011410c4a2f80161bea516c3ff082528ae1b68a298ab214ba513c00d00161c22512c78f05d61f12511c00314431b441004a1f8ac218ca50ec00b001a1b7250dc30f0c4609f448b8a110521232e006800b11952866006800b0df91e0e0068782942306a45084a1793361cec17b84bf0d0d21f6185887c942b0034005870c942707d434e4a11834a269a506c36f083126c62c185289223184c1f5c5610c6101f602283eb00f92386311829090fb09f40d481f5052217a4165482d8b92151a414c7a10f3a1a72412c81710661cf434e482187ea140a40ec3f50bcd1be635386f89033172428d8580902b196423947ff8c3a145c30847d185020cc4470427b84f209ec34d47b984ea0a4a3cfc27505211e0e005871a8ec70cb443e473b8c522832007c73f001d1cde3a787828e471c5c3b1470d8e961c32385c7270e151c2639787088e371cec40a47038e8e1c0a37ec71b0df91bee3a186fa8def1d4c37b46e78e3e1b9a36ec7230db91cce32689b087631cdc1d8435f804e0d7a1c1c3df07050ec639983b0801b00341d8400b80160ec2007c819001d1e0e414800e8ec71d8c007470d904a003a385c7d1001d1c263ff800e8e07208400746fd8f06003a37dc81d001d1bde416800e8dcf1e7c00746dd8f72003a1d5c3ab001d0d7e1af800e86c30d8400743a18742003a1aec35d001d0d8e1b1800e8d4b1b7435246cb8dba1b2a360c6dd0d810e7637b839c80af1bdc02b40038dee000a358c7030d611a7e381869e8a271c2428946c78e121b1a35cc7090d711ad638689108d331c3434c46ab8e1a1aaa356c70b0d59144e37d85128d631bf4289439d8dce0e7202bc6b500ad1ab635680568d471ac402b40038d46000a34fc69f00051a96352800291fb0acc47e49a78036269a370c3db0dc126ae1ad89aa941f15544494a0d886e281a4c6c4a51319221e1b188868d6f0ae435b48ad8f4622b24d8c4051361245e13e891691ab0ab446a48dd857a23720dcc01d037106ce00e81b2817f006c05f41b5803a06d20dbc01d036d144e1ad85128b7b0f6c2de45bb87b616ea268c3d909a10fb61ea83ec939f158c4e749d187c627424c9c2bb1325248e1f18922928b0f844a248c18c2a23021bdc35d06f500fe010803e807b008401e43f787ba0fda063c023018d032601180c8839700940e541c9804a07220e6c0250399102e1b0840a86fb0d741be452186c6148226ec3e109b9136e1f084da87070d7c1c145cf87c6173a45bc615116d010601080409417141c29f4a0986560d4a503c3fb016e10aa359c6b300ad1a6634c800291af135409b40838106235a12dc26704b601aa380c1a305291b861ce85bb0dc21c343804a058c121a1a501c46508c21a1a500c5c70bc521ee3f6887a8c17182c303858093ff170434249fd878e0f3c2f149fb87ea178a0c5c18b0c211b0e02b86ad0e161b0a19ec05d00b60cf24fcc5c90d0927de1f083dd0a0127d600280a68db30e7c1d384ba86330c6436c80568d671c0c359492d8b8624b44e249f38fe213143fd49f18b56178a4f7c0ff097527b62e0859b0bc5272e0d189ca91fb0a9415180c311f927ae4ee83d100a9058e0b18171097127a61fd841293cf0ca4193806a93cb0bdc44e49e38b1a255a4a0c5c30ab614542a489c5004a)) (q (ReplayFast.packedGroup 6 0x1fbc263c10f0ff21214465894b0fe5130626384c11179232e2918b028fdb12fc5694729890a2c0a2a2c10f0ff215143f2872916591fa60a889648e531fb43f48139056a1e6439487ef11362d143ae47ed8e521fbc30b8635088e1fb23f4c2b50f322d0431787e88fdb232c3f847e98e521fbc44d875d007215143f287ed0e5610f45a1877d168a05443f887e9095220844ef4b45807210f406a4b43828a03525a0c7290fde15143f28617021e1fe43188447167b1a443f84ae7856a223a465c5450fca043c34887f88fd31fb4223897715ce1fa44ff88ca8a8b151439487ef0c2e0ac452d87ed0e562cf43fd832b06a62cfe19589290bb223c646d86890c1204cc4784545967a1fec1958544967b1ca43f7861715da111c3f8810f0d161fe2502c6890ca6136a2a2c2b1140a151439487ef0c2e2bb4223810f0fda1cac179816700d62cf430486530546136c1208688967b0ac44cb8aef149e0aa22a2c7290fde185c57684470562265c52d834d05ca2cf4502817500ba2cfc46d8a4f054a0aa41418544967f182432982a50546136c0638689001215162a2856d03952816092812914092cf622387f1021e1fe434587fa962b185415a89738ad618ca497c2b50aca24bc58e472992e610c4206810f0ff21ca43ae82b7089a1fc41fd8485129621d23f5c36d0aa6240a3f3c68b138a1fea394c10f0ff21cac58a88cf06da1fcc30a8a5b0c661f9415a868d0f321fec39487f507062752394cb1512e610c408787f90e521f9c3f5855712ea1fcc30a8a5b0fca1a4434683fb1582233c1c08a7908fa19741b7862507f6275c21480b5016213444d586f304f617ea58ac56d162925ce59e82b5056e1e643ae8b3f0c6218544b94b3f967a0adc3ae82b5162b1e644b48b14967b18e42b086350c2a1fcc31c855114d61fd259dc5650a992ce60d18542940b28141524b37850607141554b358a922cce2ff8630965b1a343fd46a986f614d2026c6ad0d5201324d2c3650a6909ce13989a496570fec2144b11885217d429e4af1850a0a0c1af489f85ee0d1a087c613113e18d4087889f0c2618cc44785610f321fd45968b2b0ff5043e58887e5021e1fc4347888a913f2bc415a87cb16221f9408787f1113e1d740a88b2788762c82578cb2d11161fec593879916221f9408787f1113e1d740a886130e562ccc3fa8b3712ce1fbc59a85d10b822bc43364b378c2618c4595c89f021e184c2288b350b822bc45954b35821e184c3428683026a136c2508b2a966715842e1868505360e0c2a64b318ace14d41e28b2f8bce177c11c85ce93a3179c2ef823913a12cb658887e5021e1a3c3f84b2b951e19b43f98b298b06283a593cb11113e0b02592c5c30d0a1a0c2a4813515de0cea591c275060a227244fc6130e56227c3fa8561122218cc218844b057e0adc1c187ef0f32292c51d87f29497158428a89f39496152a44fc9f30fde226430989f30fde112c58887e5057e0adc3cc87cb0aae189c0d686310ace1fcc2838b23113d27ce30989f30fe6159c3198b25057e1e62592c61313e61fcc2b3840d0b4218cc15b87cb16221f942ab8b250a0a17dc29a837b11de2274182888a964b2c443f282b70f96189c0d68275113a2c8e29f82f7060a16d43fd888b0d0927ce2a98507021e1fc421f862507020fec21484bf13e619245694b21816e033a58fc3810a792c762b28632963702841764b1196361d74588810f0fe20ba43be856d120e1e6258dc10f0fe22c64218844b0fde0fec174877d090e104a58cc2bd162f184c31a4b158ace1fca589c03912992c46309863305761e6415e875d0c6210c452d8a410f952c3e24389e8961b02dc2174533857618ca087c6130a66043c3f78b0b888e18c24b9c7f312d315641b68968821f043c4d687f2821f16840874533821e14cc3f789ad0b421fca299c5330c2625fa299c10f0b4214cc3f787f3021e160c1b689548a6718bc0878533056a0afc2b287cb0eba1fd44b983cd06f925ce31384a70c2610941fc80b7087a0e042164533821e08840d0410f8c261fb429989730fde111c253866d0c9a192c318863511962634070810f014600240f7819c92d3110c4b44b0989f62c1e09484dc913f0afc44f879892e7184c29987f3160e25cc3184b078fe615441b6852b160b141c2b087f496070fec206843510e92c061b6841715fb17d429545338a662bf43f74aff816e2ba2299c613088e129c3368607084a14cc3184afd8c261fb444385670a6a0d941fd86310862105257dc6130c652be60cb82ec95e31fb42508af095ef051c0674ad395a61a0a57ac5150a952bce4458a8e95e312c446549a9888226a24dac15113692bbe11f82410d09004e06a8013082922c630b88b084bf09b412f4aed856218d2575c02f0d392ba613a83050525290e31283fb07022b041cb842908ea290a47fc28111fd25de252897695cf126c26984fc926f0abc4f382a3054a071c49b4ae58b0e298a571c4010806220a168c1f905a11336216842f08061a6c2664ae185060a141ae44cd8dc613343514adf816a02c434e4add8c4e06b42a049f184ce0fcc4f846578cae0cc44ff4adb8b961a1256cc4fd097e10a256bc1ad03b12b562ab83810c4a0e541cb836507ca14d42ef850515a716d429e4ad1887e106452f836711792b3e1588a5b0c060a92566c58d0a51) (ReplayFast.packedGroup 6 0x308c41e83a7075230945174c2784ea0c144cd4c258b062ee2611c56317093086127821296d32da44014c1f8ad209ac4ed4b698d1a212432a8b68983b04740674c1b8bee17ac1484c198f62305e5c08774982b09d44cd49af806e26ba609c30f11c1304630c866d0b5e0bb2607c4a109621c2a606c6990d8a06e2605c5e507921782604c5970b82178a603c48517ed3016242841893a3159c30a89d10a69300e2e086889803015c3824bff8c0a1a1a5e7c2bd179d2ff62c6866293ff19444ff4bfb8aa217825fcc18703352fde2c68bf58c82198a5f9c5990e152fc643383050fb52fbe16f878697db185c2238aec96c715342a386050a3a236c5b181c88d870abc15241558d8605525f5c2f705f21a1c32a87f695bb155456e4ae98c462ba25f4c85312d22192129c253134d2b762838adc97cf121c1fd843308252f9622682bf13712f8e31886350ada0b025f0c61514b52f7e445861b17bb12843364b318b462cc25acc03516b12f6e01280270a992e161ef83e30a992b465c28ad0974b18a414a4b8796d22e1a598c61516612d6622289ae965b0d545d244c187b21302571c01d16592b7e00d8ade88bf191c22f44c387b2130a062c005018905261ac8ae280fb052403e48298e3a20a24dbc441136d0b4613f82d0946709fc51949a18aa62682394c5610e512a1e2d08b58943b16a454348198ca22062416c51b10591eee3dd8a1c942b210450a4bd98312072a3f9c4370fe52f5e249841297ab14045e9c46109b92f4604880e8979f113431c4bcd8fd6219a5e5c5870b792f2617c87b8978f01742e74af7816e10ec57b4bc5835a2f0e2ab81d48d3b00dc018869c8193016c01d80c901d12f061b8852a977f10f40674bbd9092003400586f69777184c4394bb98a0e154c2944bb7813e1e3a5dac1bb0e192ece1538bb185060a1438644c9899221ba5d7c1930e19157e2af8af496e7157c5b94bad90ca0ba43c548d585c602a245dcb91117500f602e803d11a92eae0d1854a975314740de8548974f092c5c14a3d8aa628f24c5c5530a0e262a5d2c36906e2220a5d1c2a702620a8a5d0cb75125d26162a98984973f17842f283c9010a0fda5cec65506621a125cdc133149d2e663138b1e972f1dec17287b287070e0c4e24b958d0a1a0c5c9c13509b525ce30a89729723008c01282a692b70a0c4ad4aaf955e10b2095c6330bfa1a1a04bc09702552e3e14182850e6d2e3616d810e9717008401281f0971309dc2fd4799865a1e62062c28513ce03140354b8780d624141a981290d0d031606282a4970b0d641aa841697071acc35f88bd01ee19141664b8182a2268a095c12b018d2dfe01780d483ff1b8c0ff86a296fb134c5bdc6530d0d2de628d85bf0a9d00fe01f80e896ef124c560419d801206725bac02707052dce28a819506be152a50cc86712fa21523c2c78514312dc613b864105992dbe42085a70b322852144c00d05112db600580a28513002c1d8828914f52dae3248b6987c60f843414aab8a122aaa5b3c2b904d209744f3806b16cb030c1544b638b9a0cb43424b618566030c0744b5f884a0d942954b5d8d8e1a8a5adc107021a116c07c48818c362202114c229044a14fa5acc55b169f14540b3c6190a6905660b38158969716fc28d854882b3056403549d58ab62752599c5c30d0604d434247f7821e1fda49fcaaf08511e662e386848bb309bc49485d9127d131e13185e0821f043c3f284c70fde2ccc3cc82bb0a8b185c447410f821e1fe434887f1169e131e5a584c70a8a1f2c31480b7086e0fec4eb8b57870e10525a7cb4f0fdd2d56242897a92ff185c4bf4b4b9696131c2a287cb16a710dc4e44b4b8fde2d2c5a94b4f8c2e2d3a5a9c7ef0c2e1fc45a7c447169d2d4605b87b8969f2ccc3cc8b4d8ada18c25a5c61716661e6408787f90d221f945a4c2bb111d2d1e15d8638967b1bc42684b33898e10f401c854513921f2a596c1a9034a1a72592c2650b4a14d42f383c506f52c161b284249607189c05b843d070222d2569c56111cf170c49689c50a9a147411f81c8916b0a542fcc5f9085921d60a889668fe7189c05b87e78702275a394cb331389149630b88b4898f1d742638799057e1ca430a856d0a4a18e2395c56b11cd1ca615f86330ad618d4292c10f0ff2113422587f10e521fba263c75d098e0af43f2872b0a4a1fcc43a87f50aae1f9a43ac10f0ff223042268b3c8fcf15143e58275057a1f940d6889d0cbf0d040ea45258a8a1f2c13a810f0ff215643f3844b15a6197c4ab852510ea189c0d6894d070e150232fcad306ca15143e5810f0ff211d421283f90c6218a458285290cbe17ea569c52b0a0e21d61f587f48fcf148c08787f90fde0db429585f50a0e1fd42b086310862113443a84850fe11cae3f28545021e1fe42ff85fd0c2e185431587ef0fe615641b6852b0a0e1fd45928b2c898f1d7426387f50e561df62b086388e571cac1c1810f0ff211343f885610c6617fc3f344c7821e1fe426387e50efa2b4c59e4ad986de0d9c4d54ad3889a226431a87ef0c2a2c0a3bec3810aae043c3fc847511321fbc24284930fe21df42268165086a18d4281861507ca1fcc465c36d0721131e26388990fdd131e56983810a8a1f2c31483fb086a131c3f88171119611d456c48cb91961fcc5a0c6150c692b4e22687f10896))) (q (q (ReplayFast.packedGroup 6 0x16946178c21043208ac0264c6390b2155c01c8c610f7e169463181da98cf31942f68431082611d43108af3134931960668c4e98c7091c2f383e50a77155c1cb853b03ad318612781da98bf315c3178be3107131762e18548851f034414781d698b721ac31387e098b31f5c313884e98af18c406685ed18ae1e942b38b5d0f51315e31880cd0ac2159c6278c5392d230ea627c625109d304e3de82eb0f0d03360668c4f056a0aec6094c4f819a20e4627862f16ea30b4626803918a6311c2ac81d7034631562e1854c98a725046264c5190c2189c3ed4c4f87d60334626cc4b056230a2625c625101531262538844988f20241588c42986b201c15887d8985b1e6c1588c198c521e5a066cc2d019a0ad43488c18819b20e406684310c5e111c61a8c3d02a2259461f4c35867e032c1608be396ea30ca066c33f0196033415a8be2819b18c42a883eb187e00e40ed83450199109e312878c819b00e4066842701a9077e0ef855e985b0cfc41c8621019617ac61682b5183205445f184310c5e2f0c3128649186a30dc2e18b3317b6097c2f0858301aa310c622c52d071e14a2621c6290fb530b619f883901960b04616862f088e2dd46198c3f170230f2620c5590aa61eaa618c41f0a6a061c306851700160ec453d4c2d9072188419f80cb058230c432486311882244461686850d060cdc61e84a71102134c2ed85990b52169c28183b110f22222620c62110720cfc06582c11862137c45c8649185a1a14341833909b612842028844987f18943d54c3d8c4a216261dc62510c130e62028a6c986f18a43ee4c3596ea2bcc4ea85a10962128420f81950a6a145c607800b0c4e1c0a618cc310c5e2dd4312886b186724b42e1829b0a9930c63188561134930be31287c2985b18c432485c10ba219b45ef84b109662db260ccc190c621594614c6290c4a1f7260cc4470c521f624d2c62510d520e631088390f92269442f8c290f6218a43f182b11022093c4c385510c62111c5ba88550c4a25a401c886d10ce074c28a8baa934b188461486211832269440848398c4220e4614c2b5137520e63108839134b0ac44dd48398c421ec44088839134a188444588d391a621ca41cc62110221ec441c8873185226964d28c2b8c4a21b24d2c6210bda0fac218862f088e21544b488670a2a10542d289a498531884469c69110bd017e02f88d296cf017c5b34b6d80be2db2144c05f0511031602f80c4967f017c59f45d980be17620acc05f02b124de02f893684bf017c12f400b80be002a006c05f0019279e02f89e68107017c04149df80be277a486c05f1219241602f890491fb017c47e425b80be096a494c05f1251221e02f88869153017c454432180be0c823b1c05f0ec501ae02f806a90f3017c43c4c11823a251a41cc62110221ec4614886d05c20bac3c98c1910be20e44338a0f0b0622045648854907318842d78c11110211d441c8854983318840658c18985318841758793028a24442188964982718a43e64bc38c521f825dbc68b10dd2d76221898295731a344374a5585d2028a50ec68f1019212625084b11429211621288ef06f9210634687e0907b1a2c3f048398bda110c20948358102021c0f846d58aca18e203cc0d101aa045c03c86d49063156401c85eb146a034406a81db03ae2b3408b8ab8900711ac30847d5976e1c323d1c13901a91e16325864d142909c610e82708ecf0ac44a546d985d221aa31bca1d0b4a1f1a1f1c6bf01ed0f863f087d709661dea1efc8510f1e12cc43743dd8ada21a21d4c2b50c6d0e9e15d8972873f2d740dc418985b61fda034c1890391019e16e87f680bf0f741f1805f10822f0c41c806700d21d9c15f82b70f461f541ef883d0bc6091c4a840699082017c1ee83e30bbe178c2a8856d048e261c3d1406790820f844018069106a0e7c3b3844d00cd0e7e42083e307ba017c1f088030bbe158441e8069106a0e042b687a3178620e42a88039162610f43ea8bed14aa20c2034c6d90ece0f8440183dd00be0f8c42085df0ac220f42b687a316261f5403488490d16211436c884107c60f7402f83e11006177c2b687a30ece00e422283a707520e7c174878516d7051c06a46d990820f8c1ee805f0bbe158441e86d9108a2dac424861f0c26226431a88310862308a36cc84107c60f7402f85df0ada1e8c5e188390bc6158441e82470db225443ea46d987c2200c034868b10910f86420805f07ba0f8c1f0856d0bbd0f8642087a307c22114309863518261b6441a4c2387f6131460fc3810851304e4208bc3107225fc226883112d21d9a36ccb6b0d1e21221efc8410ac20f7a1f0c65b0f461a4441a884107ba2f0c41c83e112fe20c44b48767089a140427d81650db12f0e02f83dd07c621042b385de970b03041534b69835607624fbc24f12a1276e13e8c12897b091c0ed406987c20f8c5b4405f80be2102033c17113ed017e03383dd07c62e1441c85a50ace12f441e805f0faa06b42f282471785017e2b38615039e01a402f8a5b04e2276a5c2c0670442148c0e781a087bf0f7c03483e30a8e2e1428e81c880cf1e8c0338263108215b44ed4b6986561a22033c7a31082019c2b681dd13b512f61ef83e30979238613a830511c1019e1d4839f184621142d98c1f1082200c034806707c20f8c5b48b1506761a3434488489847) (ReplayFast.packedGroup 6 0x22dc2f589bb191e226c6618cbd198a11345ba8cbf125e1a2c433885519221ec2662c0cd10721df2661c0cd107233062b08afa997f188442f4cbd8c4221ca41cc2bd0562328a2e6c5cd107231ea263c563098d32ee3e285ab0b36285264ec5a30b2e2852640cc810f1d23de0ca870c91a723dc42848398b9a30a464e85cd1072234a65cc00b0e4520e60668be3057e20e458e4c9d8b9a32744694cb78c2a22e2657c00b001a1bea001c0030e092bd62ae8af4993b30a45ba8ad297c718a43ad49fb8c921a122e6c8d317c617344fd4bb38d22216a2e6c0cd0ee20acc3a58c631766030c2e6803b18cb097c43b4bb398c6070c1598bb28b9b070c15988fd00d618342e68c8298bf177c043c0870bc127ee5f1880d0f5a234c6318c6510c6317c437869110b632743d680cd0ee21d2c2f584490ab232bc566852906ca1f142c189fb0bfa181c3288653084a32c62528a1493f7170c599868504b627ec4ef4c5f8f5a319443186491962216c62f8c9c996319243d68c6510c6318c066877109be170c4758b330d06136c6588c9c996b0d1c2748412996319bc5ef85a901422222616c1c50a9523f65c889df11f92f8e5f180cd185a32cc15b844d113618d431c8c4f0c2a15446584c2d985a234a625c44d162d30b62b08b75186627142ff863297c72f8c6164c3d8c2622e2616cc4b187a30b40668cb3056e184c44d8633189e15442b38cb1996230ea659c6250edd2f8e2b08be299630db4657c5eb0a552f8e46980cd17c61d7c15b8cad8b8618cc5ed85ff07052f8e4698be3107317fc41c4be397c6033431982b70ed632ae348877297c7184c5f1863291a7234c4dd4ca98bda0db421f8410994f0bac3e44ca58d1e1f624ddc6211375328e3ba86230eb5328615a863491a7234c2134c9f81361c3264ec8510bd6324264dc68f10b532662428851091a23da649c85b143a21c2648c559148d234e4698c9b192632642268c910c7132660668c989937324c06682b719331dd43af8c978d1a1dca649c8d3019a324c58b844d191d324e06682b7191f18843ba48d3991e324c31088d2992b1a444394c938c422042647c613191e18cc648c5611855323e06682b70eea1d7c646c68f0ed530ae3108c2a99171dd430f876e99130db44284c8796fa2852642c0910e19320e5ba854e98ab158c62a4c81894612d450a4c7f8b462852633c09f0e192bc630681c315e2152a534c2ad17620a8a4d8c6910fb124ae2588c7690630cc414082aa86ff06fc03540cd819a318c53480cd06fe158c2e186290fbe070c5ba854c86ff03343d6837f14d220c419580cd18f520c64188a6906fe319c0668863019a18a43ef862510d21d2c5be85eb0b8624ac344865109ae285449483ef1816178c2a889b098fb170c3444c7b8c521f7a63ccbb10555310e30c84ab188531de005800d001d31d62d28c73801a066a638c47517e931be1bc83b1001600341ae4c6d85ca1f0a635c5c10e07002c006870298d318742588c438b5a23b25bcc5190c2120c6066885b0e9220fc310887106fe0cfc312843b10d22de44378b7513aa20c44314b798c420334438837f0c521f7c195862510d210ec17382e90f1e051c06780ab166e066a484c28112110dfe21e80cd0f5a319c621886314d217ac63180390ab2170c0ed81d70a52091c0d185830bc60f941f7839706fe153c5bc8605126a28524a0c557128221a2633ca69019a31964a08c638c4a21a262fc5eb1102160c2ac852898af195462b4b8f971e1f8262bc2810c213136348880c9887310c06687ac988703344068b8110b530fe34285e304b62222534c0cd084f188443840cd884e033430b86150bda315a4d2c5c700d517be4b487c0884f033430b86150bda109c5d08c4316ba17ba213c0cd0bfe109c41cc56116ea2712213c0cd0c2e18543108ac6819b033431a8621084e20e46158a69189630a46268c4f065610c42f68b5d187625cc61f803901a202ac15282a90c12318a213c0cd1072109c4478c3e884f20e462f89a514d2312c0668635086218cc2a885eb00722dac21382e5185e2b344a58c3a986f008c61b4c5f819a223c62f4c6385062bbc0e54c5f98be20e40668635086230fc01c8b6b05d2109a62fc83914d2312a61bc02505512b1e3d88ac710cd29a606685ed186e20e46268a6918af313c5ae8c3a98a7212c5ae8856989b25fc61e4c4790ae268442c4c37986e03344474c379072033431a84310c66154461f80391686109c6308c2f05d630b634889a4958f25a442a4a69819a252a41cc0cd143d14ee08e80d2819b033415a853b0bda2dd43128b5d186e077c621453b819a0ad4534428f8d22214a066c0cb0a760b0419f8c2d019a20e4065853b05820cfc4b48c46819b20e429d8c57086203343eb884d007215641474839819614ec160833f1072313253ac8590c4e1f6241cc53b10722dd45634a69819a17be31487d68bd30d24343453b98ae10c406685ed0a7617a453487a48bd3317c29d8c5318c914ee62f8c3f18be315c626862f086220e42f68c6508260c2453f8a75082a29e41b28c67090a124c23e8c630072259c1b780d1027a17a4123824f185e169429a85e7103a061c30283e509e214ec3438703000a277a2f4c0ab007217a42f781db03a6155c0d1883b016231a429a860d05560bdc19887f7170608ac1654c698b06)) (q (ReplayFast.packedGroup 6 0x17ea471c5570f591f961fd8435183d0e361c684168d7f19bc19f840d02f51a962b4886289cb069c352404d94fa1b7a008c01100990d561ad83550a5a206a129c24f14b105ee0bd880704a632a2191c22f0a7d094e129845902f6201c3af8805088213943cd86bf0c262b9c3e6830f0fca193c62d8cef0ada184c403841912f60d944048323151e2a1c29a89d1078e145c0f483f7178e178235fca1d100d13960bd8459100e20143af8ac109c313a44d1425382f6201422c875f100e11043fe880114be094c274848709c2033c3bf82e30fca190c13b8921059a19e42bb811b011a33ca129c45915821d7a0bdc17b0d1e31ea0bdc4e51936184c22c868f0ed605ec17582e1149a1fc417f82530f4e2b9c5a887d884a7259c3b5417b8ed6184c3df82530f12293417682c70c9e05ec18287d915ce259c3d3417b8c2622443d3856d15ce1f6413a87b90c620a441a3824b086202cc057873d102e20cc06a8b7f006a269c35981af02f61afc42c872b10ae314c1b683fd0a5a03e410881068e572a3c65c8a8684a71dac39e8817106603fc171893f0fe2190c17f827712420b340fc81f50e561f643dc8a91187a10c4129814d134e1acc1b786bf14321052129c8e316fe094a395c65b0e7a20cc3098ae7187a1e9c218824f14fe0d1c09e86ef8d4e1acc37786bf14321cac2094a1987fa0ffc07b493f81fe0b8c3f882ff0c861dac42b8613127e25a43d3493f84ee215c40b883315ce1f643dc8c5306da17d41fe852d0b1e2b2a395ca7908b6126236acce90f110dce1b984188b7712d42518b9a89cb1a3c425435986b20d5420a881287730ee4673445988b2217c2728c951021139627284591022217c49f85bb194e112c3f187b1122232dc4368c8f10cd16ee22c893f09ca217c42a85bb14320afc39586390daa219c2a88a6b10d9286642f8cb505d61e4c65b8a18996b1ec43f188110f9232d465b8866996b093c4a8891110d916ee40885bb194f0afc66945bb8fc621545f38793086216ec3d8885517ce1e4c65383fb049e32d2670c03715c524fe22c88708b770be46704459927e201c63d8cf50b76116267ac85b127f24fc3478ca899e703dc3608a44927f116450e85bb857e316a22cc5bb08b22174346880688b324fc2dd88070f4e13943ec830508b233b648888a710b124fe42d85bb8d1e16ec65446e18872155c1c0893e8b771a3c6768a1d0c2e1e6c27287cd08b222e44888809191e202a1f4c5bb0dc21c1c1f486a699e312846374ced89ca1a3c3e6880519da0c3c3f2868b101e0b8c5f3877e99df121c171877e99db1a3c654868f09ca287422c891110161e6c45387cc86ef0ddc20a4895850e2252611cb751495282e0d68a0a8dff06b44ed45958dfe165222cc4590896308c42d492b894224aa647c1ad1315308e22c844b1439116627280e51846201c22c8c7b0fb21e9c5918cc110b11166611885a877f0efc22c8aaa98472874072868f100a10c46478c23101533ae2ab886899d30bac3df4ce7877e14ba672c291052602ec5714ce386da1f0266fc1a90dc1334618282ff0f9513064d784c0977719045c444e589ca334442f881119be0adc3488bbb0c69338617187fa99bf33444384cdb8ada097c0f84cd199b6201c6688c7a99bb145c2c04cdb8d1e33446544cd9856e18d2668ccd109ca0adc58b4cd788de102a66ac2e30f0d3146283855515992c3e327861b0c2113962728b0f10be3144159881119a71a444398c5b8ada2bea628c871161f13941598cd1161e201c2b6868d15f62172587ccd108961394159843101b6237c347880518a22c3c3bf4c5198a227a42b68afb090a316a668ca1d10b506ce34c86c50365324604e870c86ff30dc1bf82a889cb324421884e5101a2044403880b0896308c40244e589ca216c225884b07f60adc2188983199f252c42b44e589ca33363478c9489cb3244218868f10e21ec443682b70896184c42a83fb0702155c319856710ce0db41c884e508512f6611d8bd88d771aec05f4ccb896a2ef2664c3810f191b363668200998f0b7c3f84cc584aa00dc0ed4cc3898a2caa65fc01b003e275a65cc3cb192532b60508c5099270dec5434c9199260adc6488c8e99531a2c4074c9188960adc2188c9110aa0fec4c188b710cd324622582b708621a3c42583fb130622dc42b4c8f9022201c3458cc1101d31ee346885c98c7082c0cd4c5b81361cda628c09b0e35313e616819a95972a845654c2d8a3a30b2624c69110d530ee30d8c48985712c45cdc00d19712d9e3288653001927e63ec85eb8d221f821cfc01d073d03362f580cd18c526ee0e18b668b9b19444fc40cd819a17ac63d40cd8b9a2e6c06685eb0ee20abc4dd4b9b8bd6109a4ddc32b137603045c8cbb10e1a071415149bb855e2ec4152483982da057403545eb8b9a20e461589bb0bd630a42ecc2bd089a18d43018171179e28245c885d88bd717345cd8839137630ac4cb8c4f18520cac62885510bd631645238c3a98b30af44a54c5198520af4567802317c70374061892906a52e6e4dd82bd107230ac4cb8b170c6a18e430185fd0c2a2e6c6288c5914ea316c2428ca897370cac5c886c311b60a8c061824100d605b459f83529377033465988398ac226ec15e8cad107126ee2b080cd10722f8c158832b159e2e6c095492f8d161dca41cc0cd1072) (ReplayFast.packedGroup 6 0x1fdc267c64f0933129c4228881080a2dba1bdcb9110d10c1e28a855b0a6a30b41ae40bf92ee1a344378ca7019a19bc19f877108b2168405f8569127e0dec1d283ef0bce2cbc0ee8b750abd02fe4bb8771019a19bc19f84590d1a21bc65385a1110e1eb418380bf0fbe229c434855b16ea27ca05fc30712ee1dc4066866f067e1164428868d10de329c2d086190a46137c41f8823051632e42fb85f1198611d4336864b0c9a193c50a87f707660b34165843508b615e40be86e30d421ae428986ed0fca0e0424c84cf13ae03c405f4cc390a217d441f8749086a28b4208836506ce0dbc54388690fca132c4d54cb992ee2144346886f194e168430c8cb908ea19b432787f707f62ba265cc97710a20ffe1fd838d886a104a183c97710a21a344378ca7107e1d2441182ff0fee0b8432787c50e562a3c127886919d611d40ed81d5006200dc0d383070d360ffc1c68a2c8d7709dc3fb469f8d3e1aea65ac977157101be0378868994f25dc627c86317e326b44284ae98c8625ea4bbcae9189e2fc44bb4c9798de1092646c24f03a92fc6337833f0c2e29be59188b892ef0cfc3378ae916461a344bb886514de1ea4582c2bf162d29be4bb8ae90cde0cfc3468865164629bc488886094df2ba462789770cde226c3ed8bf1114d25de5748977019a19bc19f8be508b125de5748c4f0d1a19bc19f8b2312ee226c53787af12221eaa537c33f0cde2c8c066866f067e116430b8b050fee3344321827712a60b3416583eb10d61f7425386bf0f3e023408d8559034a03344ac861707d620ec13b8a6f191e142458d81db0d9b093c12a86cc963700c46704b05819a19bc19f84590c2e0fac435883b103e1f7432782e3060a09d4440878d0b0616a43e1879f1462093c05e8219008e282a4bbc68d15d2313c066866f067e116430b8b230a0e226c64687af160a25dc44085a9163525de325864d12fe29b40708976991f25ec1fc8b5e960b129c32788810b06169c2cc8a6d080a2c142964c8d867e141c066866f08b2185c5918555191e155428388a70fc2323425387f716be190c1fc897a97e7169c5f94c8f8c2e0c146688c8d8fc2193c253888116be169c2cc84050e15313e57480cd03be0cfc3378b23189e1f5c22c868d10a632345f287a4991b0c1406681df114e24444274c4f819a077c337833f08b20adc6258b518d1a214a591c44d019a1162574cae916462d443ab4bc98c2e18c25a8c0cd03be1da4598c61716992c8e574868d0ee6323406681df0ed2185c3188551117203340ef87690c2e129c59189110edd2c8e3b6850716be181c57fcb290cd92ba606681df0ed2111c646401f803e00742a04aab893e2852290c0ff015106460c885208133026466b4a7b801a29ea0dac27d0c8606d44ed437586ea106200cc0cd1775004600c801093171a3c669492b8c4e262a219c4331255282e3148ce487d30f6c1f446e18c4a1b824bdc0cd1711211630d884480df0acc4bd401180de00424e3c35b1555262e2aa8a0a9257188466148fd8c52323a460c2b311f921060668bc88fcb18943f247b98c4a262a3cfc0cd0f711afe066879e8c6f129c495423b8a4618da034c23b00d10dde23a8416809b17cc02641df86ee23040ef86bf06ee230430a8ae71082271a35fc6bf06ee23045f288410ede077e45b8b7503bd210646083770d7e19bc20685371082168457448418d7e0ddc5f28c9715fe0ddc460861515ce2102574c93f110e32a41bd48c186ee1afc4608613135a2ba44308be515ce1db43f987da95d326b4460861306ee19bc58e82bf056a1db43ed8bf116a1271e57f87dc91832304346886491831a3435f88c106ed238661387e091832f9454a877284e70e044e3827286ef1afc337840d11820efc1bb87a911c22a56221897091c30ddc35f88c10eae11343d489110f56141c6208a4686ef1afc46083770cde1034221896900720efc06a81450f160bac1bb86bf118200e42218969081a19bc1df88e1021e09dc06a83450c860bfc16588370e821f0465381d303ea07e42ab8a950d8e266c0dc48e185c61b3e5a1878a86ef1afc46086130cde10341df8377089a258c48884df16461d1441d881f10c21f742ac836d123e0c1413a852b0bea142c2848ae911c214bc0d48b310d9e1f0a598c36d049e29642c78347006e045c0aa8cb511792c8e5918557157729ac3ed4377881a19bc35f88c106ee0efe30985670b42221c5ba853506f60e941f78b310bce308c10e8c4e86ef1d943b0871511821db42ac836d123e14bc29585050bea141c3b789110ac210c45ba8abb08220ddc2a58547077e068c2da81d5068219e2367c2e1021e0b2c1668201011a1b3c34d843506ed32d623f841691831a3446087730f5e10345f485670c2a00e44b48b75196a14542a581a3119e074c1b2824f0c6e23d265ac86b0aae329e01c896717570d140ed48c18d7e1a343d7844d194e1f841828bab10ca2304453886a97571a3435f87af194e1f841828b750ab20db429585050a0e21ac3cf85611755329e65382b71296158443287eb10d532a61d28b30994f113415b863898f70b7c3e14c5396261f6a5e3cc1b0a812a5609e8a94836b0b2c0bc81b494fb17942f385990b9d28765b78a1513a312ac336497b83861d2c5d882a717460364632493f8c3215a42d088870a6909ce2838a3d04e6)))) (q (q (q (ReplayFast.packedGroup 6 0x68c3dc473b817e0bf406683fb086e281c34888470ea20c0405b841308fa1cec06784d1029a1be260ec4510c6130461a1896692ef27144a343f387e6099c4bb4bf98ace0ea217ec2fd05ee0cfc06580cd06862fe4304863b0caa1fdc1fd8437161e2b044678b89002629e406a80cf08fa02ac05882a50556304415a8b6d086e033c0588b0f1356307463e84bf070e2caa60ec9670f55304641f82c51356070c4344bf985ee1a1c25f80cd068610dc5abc3fb01aa2d5c5954b6d87b224c2587c437197d281e0908b6c938b046460e4095812a102a288c56113890bf617b8a070c820bec17e82f90fa61f3c39289b1019a2df41a18b0f0ca21c2c1d9844316fe033c06a83fb158200d45c4847d117a144456f4a07940e26c43fb8655142f09d450b4b6d823a10aa587c6850b861a1c25f87e50fb92c264118749107e28541d988bc944b10dc5904a078fee19545128443140d289617b86850b86170434384d716fa0d0419f80cb045e08b418087df0e4e1c2c3ee83ef144a295c160894b0f721f6a52bc25f0ada179a512c5830b56084c3d94a0785ee1fdc32a86850b8630a434384bf017e281c3e987250e4e22c41fd842b00da3042503c2f70d0a170c6148687097e281a4d3c4d70cf6096c2f149a587de12b434484ff0b8e21e249fc879095a225a029c053011124c61eb8b2a91631a1c34284d713491a860658a4e84ff09fc0fc89208b2b271c295442794ae1aa21e9c0050e450bfe1488293036206bc4d34223832a319a083c073021903e607c810682f7088c12b40bf82f61a3c42d817b0b2a0bfc05f84270f8a16bc175878f028a1a8425388810c96193450a8c6f07de087c1e946a182f602fc21e86a101aa00e43d648a1806a2b7a213c4270b2a0bfc0bd80bf019619bc19f820b05da12bc2d08a8f0c96193450a83ef1142114c27d8b070a052286637811107a51a860bd82ff017e10f42ca885107f6228449f442782f6326c0bd80bf0b2a193c17f843d0b422a3c440847513d2214217fc17b193616540bd80bf10c622c43fb8a9510a2190c17f86a10cde109c49882630b522204325864d142a0fbc47985e30aa2158c1ee85b5133124c643187f7152a214413b8b75107e1d2419f87c505da266c16587df03fa07e449888690ac630b463349318a0e154c5dc897b1782163c0a448b182f6218c45888510b2a193c05f817b087a0b8c3c781451686033c05b87df050222042c18b6f080a2c3c2828c4491632a5405f46a18b2a05ec05f87ad0072218c21e8a591686093c512430595be13320bdc17b060a165405f86a10c262b9c34786d5982a1f62350c6a102f630e42ca46a182f6165406681df017e184c6138b508753215c4b4884a82f716540bd83a88c6f184c338417b96ea19bc19f80cd0d4205ec36a868f0c6d1b562b38911150e24e420f8c6f0c9a2a3a31bc5a10ace184c61e86d50cda18dc20f89308dab1814325864d195231da350c6130cde1a82356c6070c96193464b46a1877e19c622388b887530c142ca80bf07521fdc33780cd03be19c43d286a109be111c25386eb0c9619343568a6c8ce300e4338843d0d1e215c52c8b43049e1b520bdc66f02f519c601c80cd03be190c3388447094e17dc21e8b4502720d1428183e514b221842ab8381072d1ab61f78b09131919c601c884d105e204c13b8559087a0b2c0ed81d7044609541a2817916fe2b7c06945318ef62c4c3c643a9875214c41718a4d087a1a3c4b287a68a63193c065844705c6220461d84050b4e16645b643a9819a077c35643058b2a02fc17b82ff060a1fdc33888b1019a077c5fc83a9194a193c2538a8e875303340ef8bf90ad6193c30980cb056a0a0417183a9054a14c4526843114c12fe658a87d6916302fc2ca82ff0fee19c40668ca10c9e184c2b388b90b422a3c170841f17f214d2298c613088e220431885ad0b3a14c44588b6c994319bc19f83bf02f519c61828671019a077c309868f16a230e457387d89873184c2238b4c96a32b9c3eb4ab9856a316a4c3c559130d19c6347867103be0d0c32786ad168a1bae3d38447094e220442285a70b3230e2356c7a5007210f45a18cd48d1b16442c486e88b2b165455c43ed8d5a1bac1f645958d1a2d443468ca110a6111c65b8594994319bc65e81de991f168c29a4b918da601aa57cc33f05e917e605b85f891c303340bd45958d1a2d443468af90f5e165405f88e1088e185c6504af98d1a21942ca8af916a31a3c42e4af98ab202fc01c843d16861e442548af905be111c30b87f70c8617dc4358b2f8a0e323a57cc2530f8d25de2d585e68ddb185c2fb8ae70f551ae604f800e8bf317e44cd46a18d1e1e9a2fbc617088e0faa2f8c0ff0145165606681df16a1133e24d8cb08933068c35f40bf899e25dc3b880bf013a23dc2678cb5017e25dc3b8866f067e033422c8449013a1264050864f0e1a064c17644cf92ee1dc405f833f013a133c386859501422be22cac9770ee202fc066866f067e116465a84a7099e193c54744cf92ee1eb405f80cd0cde0cfc3b88459196a129c30d865b089220fc41188630ab217c426787f70c8609dc64785090932028417686070c961934166878f0416109450a80f506ca0ecc2ca852e899f32d44bb80bf019a19bc19f877108b2112426745f192ee02fc066866f067e1dc422c844905fe) (ReplayFast.packedGroup 6 0xb0422886348f97032c1a0840d072615b460e434188860d02352cb750da50d061a08393009a2b9c35286f395921bbe54a87a88d4b0e4c1a0840d0ace1bbc2d08c430d491bbe1c98ae7009a2b241fd8bd70f5d0d0605f834112ba0e4c20683550c8e16842b386a5910e1aa2323c6f3002230521a0c04d00222ddc1a04393809a0e4c42d8487158113664ef88b08727228402680ff09b2191c02680ff114202fc4ae83550e962dbc50e83930b82016c1fa8c3e8c8f12745be88ed0b52222226cc04d16ee21ba25ac6570662321a1e0c10d0782198a257c59910310d562d389d083ff0fec5eb418d8b061634352881c809b07fc25a8355009a1e2452680110f1e110405f895d15ce1ddc44887790b5223ba026c1ff096a0b8c1aa865b081a032c0c6810f18720bac206843706b203345b68cbf04ee00440268151130226d452f834700ee0fec05880b514f22e0c125824d0f290136206835900221efc3d38a7f112204f4026418d86aa07fc17182eb0fee06340668b6d081a0d64184827700221f1442d8151136a260452f83fb068e01dc05880b514f22e9a1aac355096a07fc206878f15ce1ddc4b48a850f16221c62185670d51013613b804d05960b340fa86ee86ab07fc05f801109b20b8c0878277095e23b42c184df019a196c57983fb086e2b041aa8a7916da01342fd82cb059a15e422d8a76809b1914323804c89b312bc476840d01962dbc26988c30ba6114c27d44b5802212d460a877a896b02fc0ff895d00220cfc1ab87cb096a128c26c85c1155a2e4c34247cb802207fc05f8af3182a1bce467836d0fb50dce241837289b330543854357895e23b41718c3b0b320d5c144815b09a62df4461824306750e1613a82770f950d5e25788ed05c630ec2cc828909a622ac461423583ea08d21a2c6290bf1049e093833a83ff07fc1a2885d06ae1f844378ae710ea1eba1abc4e310b90d161a2886f019a1d340088b7515ce1b4c3d7886b06ae093c379889086af103457387af17d2159c01c843704762b521a2c011068330543f041ff868207fc5d9840d0d222b9c3d38bf90c62032c228422989b21a1a0ffc34104f62b9c5ba86d3019a2c3c1ab822912ce0d14379878d16ea1b4c0668b0f068a1bcc41d814d027a04e401c843707f6004406880b1070a0cc408782770c822e24209847d091e0b2c20a817d03fe0dbc34d438596ea1b4c01c80cd086e0fec5be8415104a12fc214838503b520960568aad0e051bce0a6843716da0762114cb750da62b9c3d087ab045204e437986f9897e1f92379c71f0eee02b455688ad14da225c4ef8b7c84530334587843709be004405f8229068d07661c080390886137c09e855703b206ac29c46f1808202221abc81f0f3a155c01c83568da7158461986328a730e541cb836707d909ee13d83fb16ea27545ae886284f710dc411827b027a02d4067427b819a2c3c21b83fb09be02fc41f827b10d10e4e3a58a1513be1944458434191420d041c98011182a26c21c9c33f16ea2b4c2b685c30a222f6c4968b3b0da618140e0890d16660cea1a0c0110a7226c4221869114ea216440b88330e7a09d43cf80b3015e0d0435f80d5035e06c40a6882506de0e4a29cc011017e137c61486f9027a30543e787250fa61f7422183fb04f70e043f289d7119e29e453884d101620dbc4d586f30de209ec35a863f0bf50e4e20c848f07da0e6429c83928df330a40088a250fba0d1c22187d30e4a137c05f8229845229cc3f2422987020fec22187e513ae2dfc06a88cf14f229c40588035071e26ac26882290df12286008882b982a1f7a1a0c035005e0bfa18ec13914850bf619882a2845b28542cd87c4842b0fbc2d589a6831b110442d40ad895a2a2a008c0bf05fa06344398b4f002203fc05f82fd031a21cc19f8977015a0b1c17685af002502b605f818d0022051451287e307f610dc0668a0712ee160c4a382fd10e61fec17087c9068202b410a87b0815b05145128437017e06344238751184202b4116847f145a0c7210ac0bf031a2c54009ca9510cd00460c680bf0f2625dc2c1843707f60bf4439882b108e033450382e305d61fec3e482fb14f20d0c1a080d50026033c008821503f222824bbc18d017e10dc1fd82fd10e625743368475082502b605f818d1056211c3a880ad18422d0c116803312ed2d3e3098870928f063405f887091df19b436bc47513d10c7618e89470dae011435e8b5a858b23bc2d68b4e831b0d0c21b80cd017e06344ae82f70d0e12fc5ab41e7854a0aac0f382c4971f0a9415582c503ce07942f3418d85fa31f40c686090e760be43f08343086e0bf417b80cf01560a9415a8c96831b063417e8a17171d325e4b387ae831b0bdc17e8c7d086e103450b87e107f603343438685097e16d42e1842b10d602ac15282ab056a068c3d7818d0c2a219428385550a7d31f617e886e988b1fc417c87d89877169c25a88ec98730ad42288b16831b1a1c0c682aa938f0ec44e3418d95de072c004818d0c2211a42054c118ba219b253dc3fd0825271e0058a7a8ff3069c519473b8c9219543fc42fd817e0bf43a88847019a1cec32082f90fc621c41fd843715822e2453c847d0686004c06780b1138e219c4b38b150f611cee05f82fd0ff61cec3f1828105ee21c461c8c110f6130e615a8ba1162a0a8c4368867184f)) (q (ReplayFast.packedGroup 6 0x27b455683e5097e1114275409581f21eb40bf886f067e032c1318095028a1a4442d817b0c12194c3288a150b560fbc21e85e30cfa06da0bdc86f041a1a4442d80f902fe02540a280ff107e1d2c3a4820b09b2064403683310fee190413b82cb059a0d1c077817a841b032c07c817f10de02540a280ff067e0bdc348885b16fa06443048651142a10f42d583ef036f29845c74191867e0bc414086870e960cfc06584d909ae12d41fa85ab0d422e3a04ac0f90f5a05fc0088851067e032c3c78bb304c61d2c04a86530ca228542d5821507de178c33e89a4812b12a4131874b012a13640b483f5112e27b434084d313e2285204acb7d0e961a1434384d90b82135c6338a15149e0a0c04a418d85be03e20bfc7df0f5a03e405b8b750332218c3cf82f705f205fc3fb85510ac60f7432a8507053505fe17b82f9125a1fdc4348655025f141c2a9829a81f305fc0c680f904460cfc0db8777028a06443d7812f0f52192430b86eb16ea10ec36980cf0f56222417680ab0f720a044d9412f8c920cfc4748c69094e1284536888905da27ec343857f09b604bc3e8419181f205fc0c681b70d22064422387a6836f05fc0c683e101f106463ca8617196e1ea42c686a4831b00440bf80f90f4a0a2c0c6861316a10636008817f01f21e943de8b15109a17ac177417f81f2088c0bf801110a20cfc30d86490cde222417686870d0a23ac2e0884911da2bcc5b7840508da315c0c887d082ff21bc3e287ad01f21a4442d801110a21d2c5ba820d10d209c426c817f04da10140c681b7049509c630285fd0ca6194450a85390a26079e6378c8e82ff1d2c26c826d07ea06340bf81e704972ee4431420d838631520f3c74b09b215a40db86f309a611cc17b833101d62dc43fb41b787ea09b42b48c090c8d05fe23a84cf0cae30243fb8bf710c503e607c87ad0f2e30645ba843d15a61eac1c080b7068a10bc25f8bea81f30d0440e8223002221e407c87b315ee09c207cc1450c2619bc324801106861f5c3e787250fa6079c2b68b4d09be033421888ab0fb62d0c0178035019e02c405a88d705ee0d1c1258adf0d4e1abc02b82790a161c1c35e86c911de1f740db85c3166605fc34184db03f2083422b80f891df154c1c08bb9179614f246bc9fb11d616d43ee88cf8a0e154c58f48ad91f622ae63486490cde16844748bdf186121e6309877b169a10c406680b7182a0bdc5f588eb097e3324217481d844620743c74875851a28f240ec14510390d0e0a2875085370a6c342434195f2088e008834304460d0455c87a5096623a40d046a597721a943d54341868200441a182230f2a0f843de434184460d0c1a087af122a21d43d4858d00221e945dc86ec90eb00443d2873b8ace02b448a434184460d0c00882b506822c542a285eb90a6163442643418686088c1a083e1856a15121a0c2230686004458a884d05df00445d08bb9109d088e1a182230022214417783410966032c324861b0cda2dbc202845510890d0600888510c922204324874b09b22dbc2cc805d09a60d02177c01110a212cc47442238f8a1eb43a5886f05de088c3298651142a1a4442d853907de247443c84ff09ae19ec5c842ef802221442548bb284470d0c1118863067e0bbc3e2886f0b1a0cc434285c3177221a2111c2230f590d0e00882990c9217ac309865b01fe0cfc1a1879707c20b8c336858311d21f6c5ba8bb90fba23ac2e18b33067608fc59d434386860a622f5c2990fbe0d0e171899f0fed0a6614c85eb05320d0c34887af182a033400888530c2e2d3421880b705f21cec17b8beb0d0a12fc2e1842f070221aa1a1c90b0533004419f80cb10ea22ac14c801103ce0d0c60a48ab90ea0d0c41542238022088c4284875903a004419f80cb053200443a881e6903b1f7c3a8c0b7177d1bce3a5868516fa22c42e0826d0c8f31fc40e45398ac615a4434851390c611ae2c68bb8853716d45cc42998f4a1e9c160897e84e31ef40ec87be83cf1f5c3ec81d98ada02b630b8b0a8133141c5cc409583ce0fca026c5d709f5004605f804d10e2025442f801110ea1ec2008c0bf009a21c404a885f00220ad44c54095809a02fc04a86150025025602680bf0022103419f8ae716ea1ec456385671296259c09c81450f26076443685151272151c2a585c505320a6c14e80950c22026402d8271112e02b424f8bbc84e311ac26e40998ace2dd428a85470b8a24e43a9806b013202b409b8471177902662b38b750a2a151c2e2875300d624e426a8bbd0b4609c421340958ea602540358099112e02b42318bbc813311a426e40958132235c04a41d9829a04f401c843709be02fc42387510aae0e040ec824d0a71004602680bf002230543f1417d90421362026c17d009a09ee4d6882482fb01340be8bb30c2a2a54379417d84f6191c4d6804d0c2a03342fe8011103620dc3a183fb086e13644558331021e190413b8bbb082611d423e8493091e1e2c165816902fa15e444b86e3097e1f9428948ab809a18542fe86870d0a12fc2e187e510c1191e026827b0c2a191a450c9690f2d22462c189a0910f30543ed4825904a184c51b482590de185443247cb8fbe184c3f046f38d22215a1c9c1a702fd0d063a58879127e2aac44b404d86821f2c065840d072601345738451196e1bca3e5c3410726103419f80cb0f96) (ReplayFast.packedGroup 6 0x20322ecc56315e226222bfc643059a248407780f11425058e15e857f132e058c4a5884c82c70af40b188550bf20cac61b85d90cae2cfc504815d10721e642e38a048caf0af461b863917c62b3a323c5610b862d8a2fcc7a50fae09d45ba889d15a6213a0b1c7a502c61f5c2fc8561114e213a2fcc275057a2f3c425889d0bd7213c66084b98d16214a0b1c7a5057a058c3098cc118962bb44258431098a12e4173884f0b6e212c26287a50e7220bc3de82dd07261fba25cc0cd0cf2190c16e87ee872709dc1c085070ab2033429d81f90725058e15e885302c61ef4345884b089a1df4628884e82c7214c337826502c60b9415e868b109611340b888c906a627d41fa89e682c7099415e816306a60b9419383290972233422683f517a915fe2bf8997057a09ac2b68be516ea17ac60585e50bc20fdc02e88350076068c48082210bf221342d987b91272213a2fcc8b7162a07322f5cbe5109617ac15e856d04d62e2c4c987990b8620e43b183528bd7214c34588548aff0af462d453b8a560da41b88149085114e616c87f68a33194456d451387620034005835d06c21092285c011012a21543f188710f620ad44bf898b10bd0ef62c78219077a14ba275c24f130d08f6342823d0b01136632085fa899f170c5ce44b58c26159c456446d8702155c06681ad04ea2e9405e85410a8626bc55b83e78a1a0642182c50700720e042ab80cd147a14f44d7839717722f040d381ab0ae60f9c18242f18702155c0d68275019a227414a8541129a0c5c18a80bb0a1e1a72052c09305e101e604980791012159c30a80a5196e039431940a588da1f340528807100a138c3af446d814a01e440485670c2a252c31882b708a101e603c89ad1009109e17b84988837068c34282f70d7d0f961b6852f0a5617d43308416814b024c40280a5135a20221a1c381087a00e406685530a0e035429e80d1072a0e5c05a836900f62adc1f640a5814a024c4024341887a02dc18ec5f90cea10ba052c61509be1cb4400840d07f610d40528be515ce03343af80a90f9a02dc07f827516a62c8460a8035140e2a4c0ab40a58f362dd405287cd1496202c589875f043b113465b40a5881a159c30a8963014a002418e85150336169410e8426863b18544b1875f0f36202c2ab8039086a0c744b342f191c22042177c00901450a66262842e84f32394051419f83e2098c0cf4271894230aa125c653126907be26988c2830b02543b8414f817e21540088774813f0b4c11e820681272034049809f00f220242b38271030a203c13c814f0c9619346378a86829f09e430286490c9619346548a26813f01e4404844b196d01e613880930a4606840ce80790f35024e04f81ef012625fc4064093813e07bc0498193100e053c05082f5101a08362258b16829f024c0ca8809001209c40a7880c813f2034138809f1616201a04fc093013e00240ca880904e2053a04fc2bf0a49024e384809f101a024c40782f5033208741108809013a09c4066856d04961a2c40385e10bee16d4467880a8127203438482710532027c3bf809d0ebe024c0f181ef162e111c528820c8533027c3bf809d0ebe18c43198447056a083213cc5a10cda108445c42718c2e203203cc07901462034225889b07d61f3447e880a80f3082c396880101421d7c2ac803903b6075c112843d00f1095e2b18c5c829f092c3af870902ee2b9c3e68275019a1cb440087fd0876131405b8c1508560a5406780d1045e0c5c201814f15d5092e3af856d019a1cb44008811015a2d34573880708621f345ba8275016e305414a8af7019e0bdc11789c50efe053c4968057013e202c38287090a0e23bc0c987b4841b201c57b87cc830b1e6c3af81850ce2201a0c2c9070efe027c3848519030a1a2c4088cb70846106c29a85a3041908c61d183af0b65088e2ac8acc842b0be4553420d96ce28e20ecc125018d06de08f879e8233046429d419187b630042de418d8b46179a04ac01101f2025407b818d0f4a184c324866f0b5223b44408bdf096229b42e08aad172627ea0c6c0f701f202543098ae7031a0b8430986490cde16a42b6826311da2f7c2f084b10b820a220c6c61305d60cfc2d4856d15ce2d3417088ed11e60f1c27b84b707ee05fe4428a0281ef05fc3d7818d0eee051406682990e3a1e8404a80f70c2e03e41058b75087a1b4c06a80cf0f5600d434880ab016a0e043d3844712fe18c445c85510f52141c3dc853d034616d411889c104ae227c155418d82fe1ebc48a817f03221ea407b84a9031a1fdc04a80f7088e185c318855102fe1ebc14c8641165e1bb20c8c0f7012a111c30b88b8831b05fc14c818d0f52033419886550d0a16d42e187ab188226620c6c17f0f5e03dc39d809482ff025407b83e102f705fc4fc817b070a26743fb417f812a076407b417b831a03dc04a817b088e10c44fc8a4d164105ee04a8b3101ef0044429817b002202543d280f9019a204c39c882f17422c54427884d0aa60e04283817f028a04f40a6878705be1fdc32082771776100c20087b90a7a2f0411886af0d7a1a6407b8a6682ff004404a87a5056a2c544268ba1109e0a2c5df80ab0f722d440d189d882f703e400887d7016e21043fb8751002205145f740958f5a03e404a801110a21924175878f028a186c2d4826311da220423a884910b6))) (q (q (ReplayFast.packedGroup 6 0x15262a480f28a97152c07945478a8e03ca2e1c5c301e5146e28d80f28a2b145407945cf8a6e173a2b0c87701e5156e2ad80f287cb158407943d3916e03ca1dfc007000a1c6c008872f0e960aec38f83bf07c900963a58027004a2bd21dfc74b009a0a2c01381cf1626292c3a3419f800e00141df819f0e1202fc3a9419f8e9600940108007000a073c2b683bf0e12025438b82bf1296067a1dfc74b0ada009401082bb11890ec647e804c86ab0aec4dc43058b2e177a16bc26b0ad2179a10ec47d14f508262da868882fb0b5c16c8208809b08740be8727004e001c002804d0e360c1400783550e121a3c008874b0dee1c5c30986d3056e03cc57d894b0aa21d0c1abc3fb06da141c48f897a86ab001c002804d0e360874393874b0c260ac452d894b198215443a18a6b01e50c1610e83050c261d2a182c007000a013438d872706aa1bdc182874a86ab013410e87270cde1d2c00380050e36184c4b18ae707a60efc3664305804a001c011896307a6004439782b106560aa2026c21d0e4e001c002861b0e960c1439f844717da18c438480bf0dee222c253861b11da111c1aa804d0b320ec2182c0070e4e1d2c44d83d3043a001418287090d1e1bdc1f084b50e3e1d0c2758039088a1b745a182eb0df90c1600387270e96226c1e9821d0c361cc439a801705622bb42188cc107c2252c079871f060a1d0a10ec72700c6018402c874f043a1cbc1ab86d9119a1d2c0128007004600141588bed0552003c195868b0ea50d5e012802100460abc154832b0ea61a2c1ab874a8db31d2c00383d3004a001415888bb0c06296c2b6894b0d9b1c7c1f2c9690e850d5e46e873e843b08743a5424b8ae614f210ec05900c60184003821d07a60044466874f0e4e1cd400b86170d221cfc22383e10bee22e438f80f306861d0a10ec74f0e4e00940038023000a1d2c15b82a70c06258c0f7c691001d05f6393806300c2016443d8023004a20c43a98007000a0a04155831f017e1c22079c17d01e6202c43486d9043a1bb2079c0f3043a2182079c1ef10d605f4079885910d22f94125884f18820f92125c24b0fea05f4079885903de21ac4348be50f56190413b80cd1076207c3a280ad113615443ee82f90f3e1afc4ac82cb017602f40d28b1b14b209543668ae30a122f02125c6f302fa03cc42c824b17ca21a2125c65501e621640be824b02ca07bc4358747043a2184434844d188231ec4f1847510422434458421d82fa03cc42c821d10d1092e1ab833f03de0bd40be80f310b21d1c43480bf089a21b419a890d01e621640be816f0e8e096c1fa824b104227b434084d313fa1c0a1abc17d01e621643a38869017e11345f28cb710da1eac430865511622df4342816f0b82208438184a5109e10d451d424b82de249a026c49b0496134c02641ef8de61bac079885906ae193c440861b02fa03cc42c874706aa16640f787028dd705f407986eb10b11c1605f888a8de702fc43641ef893a134c0f785c70ba622a427f43578de6082c19f817d01e6216443480bf0c26258c436888b06ae0bb2379c0bf10da192407988590f8605f42d488810dd7213c434844d196e1bb234ec2430b9d05f6434817d0f561dbc34e880b057603cc42c86eb12fe213a375c17d0f561dbc34e880b057625cc376417d82fa1dbc079885900721bac4278bed0de61f72375c76f0dd605f2379c6a10edd1bae4b4803910c2159c5f08b530fb91a8621e89c882fb1dbc079885910160044427817d09521e340a2c145168905f60be8139168a1dba0bec76f1016004442780f310b202fc0e7897f0582111c436874702fa03cc42c898d0d411b9605b89168b1301d41cb43dd857e25ca113c83901ba2362079c869044e0f743d585890f1a03cc405890712fa1dbc36cc997109d162643480f310161b64372884f0b121fd411380f31016190424286630b1a31b2372c0f310160ba443585890fea1904079880b18da089c1ee87ab01e6202c2c6866309d2265c4d1876e8b1303cc40582db01e6202c3c682dd05b221ac3e182270b1a12341ee8c4112ad0f7643480f310160aec1138c5b111e21ac30b8b55109d089e43080f31016033441d881f07ba1e34375884f05d221ac24286f30ede110451688690c2a159c52d86330fba0aec13a89a90f5617cc1fe8a350832198c01c8a0d06ce1b9454b8ae303a60b9411387c30b122a72379c0f31016316443446eb87ba1e34050886110d2159c079880b0c3a296c3ee876f074e111452087aa8d3309dc16743dd90c203cc40583dd0f560e9c43443dd87ba2f9c42743dd90d203cc4058567077a241c3b743bd857a1492079c869017e21b4375884f01e6218425a8c4881e7137c43480bf10da1bac42786990f560f743c6814b13461dbc44d87dd1882185c41d881f0e8a03cc3e186f3189103ce0a5824f077a2b940ed81d5068e00dc018822f06062b8c45e847b01e60422379c86d0c9216a44768bdf096231ac5ca46eb87ba2f9c3c643dd98920f74375884f10d202fc43686130c9230ec3768a8f0b421aa425185170e051bb64d6886087bb1bac42788690ace0f7443087ab087e28ea375c0a110d202fc43686990f562e043b746c982a2035234cc1cf131e1a6235ec0b30276033a352c02d00291a8632986510e051a7605f809510d91a6604a876e8ce324645cf45f980f2) (ReplayFast.packedGroup 6 0xa9c0148a5285c3176401d819e83bf067c1a9412f855e282207cc0f91096217430980cd025e077c008885f0ed61bcc3df86d50f4e0ddc42b85af05c21b9c47684750e360adc58b8743886227a238dc7d9188a229a1bbc0cd03be217c309836d0ab214bc29585830bea0ddc47646d587ba1b52379c0f9109604bc008876b10ba184c37988570e361e9c39bc2bf111d1c6e008876b019a077c42f871b056e2bec58b855108620fec1b6891f04e60f9238dc1cf0fb227dc384cb750e3d1bce42580110ed61b9c1ee87a7049e252c15b8bc50fb11b9e28a83d30aba2dd415b82bf105904be07c884b10ba201c09782bd0996333a097c85d01f204bc42f876b1116201c4258613142e1f642288aec825f212c09786d5935a215a265c2bd07271fac40c412f900e019c42586d5100e184c265876b05ce0ba433587bf0f1204bc28a83928997212c15e83d308ea1cf4419843507f6190c13b80cd0bf61f942088a2d09962b6236aca8f100e184c16e810f0c0a19343258c7705ce16b417487bf0f120e4e403839318b21daa1c9c807074e1e9c40b8833088600e40978a8907a6157461a853514360d94023801481f3217407c80bf100e1b544cb83930ed51b5605f880705ba043c4cb876b017e20643728c348d3b229c18780668d1f0aec3944393817e201c097885707261e9c15d8c5a87271cf44198342825f201c1d387a70072253461a894a81f3217442f868f0ed603e417582e7100e02545268b4481f3217c42e868f0d3a043c3b5888b0f7e04bc40380f9049e261c25a8856825f1dac09786d50d0d04be25f86130ed61b5439e8833096a215c0978a5b15da15442188ae70f4e2b941c9872e825f184c3ec86e70f4e0aec09787288dcf27ec2da892b0e5d1b5617b832b0da91a7616e880710be1a3c3b5809505c212d43df84eb10ad1a3e4cb844b131e226c40387a70fb21a3c3df824f187a1b744a888568d1f226c3ec898f0f4e265c403844b05c2311467645b98c860c442dc8678844f09a44ee4005800a089a289c00514ad0c1e002830688db001466d43bf800a202a1d8c00510710eb6002878c80bf001402f4383800a0e0a1d5c005170d0e860028b3e82b300140ac4363800a2b821b0c0050de5097e002825e86bb00141ae4321800a0d8a12dc005075507be0028360833f00144f34083800a020a07bc00513bd03ce002890c81470014482406b800a096a031c00512450186002892880b300144a2404d800a0c82013c0050d1d0096002806a804706040e5400f80221c6c00787370c36032c05f86f7004612cc051400f8cb6004438d870d017e1bdc07b8027001e0014008871b0e1a185c06583a107560eb40124027800a004438d870d0c2e032c1d083ab075a10c4012c513014612a40f74023800a0e841d583ad0e1a008c3848011012a1c6c2898431001f111c3f4800e8047032c52a40218b8e0cb434440178926001e36f8662800b067c003800500461b9c026828b0e96009c00b873700421bdc25a80250e3d0086003800500461d2c05f87090042265c391402587022b7437d4021800e001401286e71482013200bc005000e0084007868b000a001c01286e70042003c026828b0e96009c00b80f30ded00960038005004210e4007402380b2018c03088cd000a001c01287230e96008c02682bd019a008422c8709017e1b9c007828b004e005c21f80f388da1c7a011c023000e00143848007000a02fc37b86e7009a0a2c3a580270e3e1d2c00380050762252c37d4023800e0014010800f00b2018c03088cd087e01640318061119a001c00283fb0042003c20989f5090a008a012c007000a01640318061119a1b9c01289690df5009600280070e961b9c026828b004e207c01c894d0099008e174873680431d2c003800500421134391805900c6018422388cd07f601345ae87f3004900860cf8007000a03cc3a580230042237439186e7009a2c4c2fb83bf0ef903ce00380050dce001c0028709017e1bdc3a58027196e1c5c1d886fa804b1d0c01280f28a6f14dc34e44cf899e03ca430ca1f01e517662ec80f284af095c07946478c8e03ca42ccc5d01e512be25780f2858b0b1407946d38da603ca298c5370a61144628880f2909f24e407943eb87d603ca420c53714f91df63be80f28bef17dc0794307860e03ca41dcba901e51cae39580f2906314dc675482d93e603ca410cc2301e5207e52580f2903b324c0794819998203ca405c9bb01e51fd645980f28fbb14dc62347d18a6e31023e1c53719651eae29b8c2e8f372bc407944c7898e03ca3c6cc6501e51dfe29b8c8a8b9b1734079476f91ea03ca3b1cc3301e51d4e61680f28ea3320c079474f8a6e2f622afc55f01e51d1e5b980f287070e0c0794745974203ca39fc8e701e51cee49680f28e6b2cdc0794731969603ca397c8eb01e51cb654380f28e532c740794727966603ca38fcad301e51c5e39480f28e0f2cd407947038a6e32a237ec9d501e51bce49b80f28ddb206407946eb905a03ca36ec91101e51b664e780f28d9b270c07941c7838e03ca0e0c1c101e506f60de80f2838b071407945c58b8a03ca2e4c5c901e516fe2df80f28a3b147407941c3838603ca2aec55d01e51a3e29b87628ac7158c07945658aca03ca2b7c5370add072e29b81ca839b14dc0e6454f8a9e03ca2a6c54d01e5)) (q (ReplayFast.packedGroup 6 0x5ae2238028815b05ac01440a58b7e24ea04cc83f015a1d9405287a101320f644008039077a0b041eb83d5083620dc2ac843d072d106e05f88470aba2dd43b143db8bee00a21ecc3bd056202b43b287d307b20f5c066843d16190ef60568765014a1e8404c83d3106e0ef4319861712d220ba1dec09907c902b604c83d707aa02b41de884315f615442ae8b17106e226421888cb105d0ef6056809907ca0d0c42380bf10022f3c345802886872dd438043418aba18ca0bdc3e507d6170c2fe841b0e0d02b615e8801017e211c15b80a501321c22052c0990aca02944218afb057e1d940e782bb100202fc04a8846814b073c32d80a5057e0aec15a8765100202fc0bd8846814b02642b280cd0c721ca4218861716da20ba04cc83f013202b43d080a507ba20da052c83f013202b43d082bf014a15b41a08801068618e21a0cbe5005215b41de8439068220ba056c557013220fc1ed83d7019a107c15b80ac883f20fc05280990a1620041a18b41019a107a285c83f0132033415e8997105e142c31a8615083f107c41b450b857a10c41a0894b106d0d0e22683428133029404c80290a161a44400450b813200a43b283d707aa142c3d084450ac1142e41f856d0a1620bc30b85328a1700a4222883f05760d044b9883681331d9441f850b0132185c30a882f106e110c1a0450b907e0f6422387e5105d026641f850b15da1f4c1ed85bd168e15ac2a88099106d16f63b28b130f41142e3b28801017e211c04a843d0b790296052850b087a1d92285c0a5086220fc42186130c62210c41f80a50862142c58287a08a17142c421855107ae03341ed883f0c26258c056450b814a10e4014434187ae0f542a988ca814b02941a0882e883f141c2a9841e86830f640668930815b1f4c0d68542814b210c05280ad07b20f6c1eb80cd0aae2c42056c83f108e184c3d0898f0eca02545a48800814b210c056883f07ae033433780a50a16112c3b285bd0f420f841a087d28b7b0f5c1ea85618072155c1cb450b907e184c57687d308b21a743d040ad907e033405686370aa220dc283841e88b30aec58b441f87ae0f6c29e43578f8a32dc3e043438d2200a2148c61711722bcc2b384b10942107c4998bbc814b029405f8029019a11643ba8291088a054459080bf0a150a4605280bf0052033422c8c1681f31d8c39f402990b600a407c82910f4e185c1f2863307d610c40728b750ed600e406a80d1016e1f6461a87530d722932014c34310b6159c07c861d0052169414887a706ae10c4225876b00722b521abc343196e216a1a1c85705221e9c07c88330e7a23f43ec885b11360d0c3b540f990b616f407c8789109600a41ab8cc68707141c2ab8a4686af158440382910f4e0b1c1c18357056e1c6a1abc2910f4e252c42b855706ad0e0e014820b158a0334148845907061b4e3848b750da50e0e1f285ff070516f607c884b0052082c3b580110b7903e642580f90926216c3a182910f4e32dc42b85590e8632dc58088568b7b2b144034561958600a2170c2e10ac10a462de880710b60aec148843113711516249896e8523216c07c85bd100e0aec148878903fe151442542298ca608a2148c0290b7a0b9440341f384fa0a4416581a303e609122dec0290332215c3ee885a8007000c2de47f1818224223eec0cd067e21a43b58459057e223c2b6898f0bfe212c3f583828f7f180c46046d5850a2e1226cc1cb05450ea613e84d88053216c1d480290fb21b543df470190c217fc28846d59136212c07c82b71296215c2c6836d17721d1451487a6875300a43df87d910b61dac1d48b1512961e9c61a80bf049e217c5ba80390dfa155c0ed43a98fb2216c36a80f910ae163442d876b07521e9c5dc87448753215c42d80390752185c52d8253100d1b5607c856710ae15b41f28c510f4d00a63df87dd10b603e436a87a700521c042b383e518a2215a014c6d50f4e00a417b828b019a201c22c8c45049e19545e288768e0303e436a87a700520bdc13a80cd067e0af41de8639109610c45ba83fb17ae1e2448d82db06a61fc41238641061e21ec2fd885f10ae141428385108dab00a42b682bf0c72112c36a884a80531dac01485670e0221a41d388068e0309d406687a70ed600e44a6851516ea02dc380854a80531dac17b80f910ae163401487a718a20f942ac822300722dd428281d70ce3068c2a5402981f221a42b68807057609ac31c8353086204e4442884b002e03543c480290ce20562442c6171772218243dc615100e0af431983d30aa2253a43cc799004921662ad851510b11f7613a828b0f7e216c43c80bf10be1f743d3889d0e111f7607c88690ada1dac1ee82bf1132215c319884b0b1a17fc3ee838290f31efc07c880710f2215c2c688851772216c40382bb0d7e068c2b2887a910b1efc43c885701f21e9c628885b07ca1afc0d18c150ed6220615e887b8c6617fc3be487990b621e43d38275113a157430a8633057a30543b54879874e216a43bc5c30d0921b6061803e90d7124c5fe4869817e217c42ec1cf012920e62e18682902f158c2a64229814608a4012480b8c3619b23f4c56304d616642df85e08aff09fc2bf478d80be0d4a3becb750a951d2e30d864d17b903e607c885a8de7170c2b185d98d0a1a0c2f08c5f026a03cc11b80f706750dde0e1879b0ac2) (ReplayFast.packedGroup 6 0x1464419c06500421e64400c65309b5146628c81390762268c3b4451989be0d4c3eb82f7114d08c611886530ca21e0c1f78801106620fc3de82650a32178c0b9867b0cfa00a431783529067200411886530ca21e0c1f789930f4a17f452d86330bbe1f5c15e88430b85200611889930f4a194c32887830c0a160c2d1884d16ea283c28842318f32215c118844d106e1ef441f884a84631e6442b86870d0620cc05185d3046205cc400485790ae1a1c41c82f701460cbc195816307ea1f5c3b4851316261e9242bc4a700c200940b983f509be178c28987d70b861a043d28353057a210a425c7990416160c1188833094e0184012817307ea17942e185c10d021e0c1a985a30576213450787a490671a1c556868301461e0c2e98173079e13ca118c833046211343b3894b074e20e43eb8847857a1e94421cb130ed120ce324883305ce169c2cc87bd0f0620fc22685e915f520fe41f88530c9220cc2e885a70b321a0c2268782907f159c426846b07c920ce309864911da107c24e87830b822ab434284a90696178a400c4f3093a214c23a858317ea200224fc0ad093e13ca28cc0a310660b643f782e710a6190428c8025094e210c279883f08ea228a421c0a30a3200942538c0307de2dec3c1483f8146146401284a704ca20cc1a985e7005218bc428451984ca171c010844d106e178c1f785190f0520de2d5859b0f0520ce1328161004a171c010844d095627b42f185ab0f0520be2538681100f097c2f24803877a18e2400c2d90fdd1cae06d872a8ffb016c43644fb82e6058427d47058e0a0a4443384eb0072184c40887fd05d210c40b58b6b0f251c164458039019621540a789691022219c3b387050e551ff64088aed07d61c164a687e2860b16fc18246c18892126c385466582d618c2327c69b0d450d0606682771522138c4cd8a2516a60c2c0b3c07502ad036e30c865b0c0a18ec327864b0c9a222c06d86650afe02fc087834103320e9c2b585b9100a1ff43da816715f609dc1d98365056a0afc31887cd0ebe10c4176830f0f3e03fc05982cb059a105420c81fd07fa286440086c10f410d062bf888b017e01e417383408e071c543b0855d85e21d6a1a0c64b0c9a31cc38286650afe192430286190e060d042ae8167078a0d3c2f347058afe222c05f80788aff17dc382880c813302642bf42f181320bc21cfc099073d200604c8a768d1b026434647dd8132220a1f6c09907d9165604c859485ff026417f47d981322c6a3e9c0991415055604c81548f4f026459647a1813229123c4c09917051dae04c8aca829302640a444cd8132133218cc09906311d9604c8ad08ec7026456f474381322af20abc09902ad1cfe04c8a968e7b0264540471b813222f22c9c0990b25125e04c84968d2f026434b470781322a721cec09907391ad604c86b48dd3026437446a781321a9a359c0990d651abe04c86ae80af026402b46e38132284235cc0990dc51a8e04c86a28d3f026450d4667813226aa31bc099111917de2fb81cf01b6222c326864b0c9e18ec17482e718e60ecc3fb88510f8a1e3c13b86670fbe0c3c16680f10c6d199e17385f7039e066c33286190cce0c1e5ba830687e3016c1f884dd09e5199e06d82e90f1e2144325864d0bee073c1738c730cce1a7c5f387e502e212fc356c3ef09e51a7e06d82e90f1e21442fb833f0cb61dc404c87491062259c01c89790d2a04ec0a181d70e2606ac359462187de13b22fbc5f70f59066e004819a8bef18842fb463781321d2441182cd059609fc07780f503ea07f45848883008a0dbc35246218cca18142b4826b12da059a2fbc6650c9a192c302861900160034536835d0ad214d22dec6c301820dea2d7c01b02361a7a2b2c9db052a02dc3ae40db8aca222c05f80db101915962b385af0c96193463785648b7302fc51345af8c96193463786050ad219940b340db8c32192c3268c6f0c0a148c51785350ad2036c06582e90b5d036e325864d18de159406d855a8b5f0b9c177819a81b719343258c6f0aca159c3b8864b0c9a31bc445864f0c12186417386670d5a264406d819b03020a9c3ef87f70dfe1eb22b2c64d0c9618140b385ad0b5e31ca238c469100511be23784710c2115863ac80110f6914ee0b080248a670cbc25386888a171124276450387de1124277450187ea028a27fc4f1010a13ba27ec5d30d0504a627784ed025205cc27dc02500c217142f244f9813214ea139c62504e50dde2b1837685ff189c17f41b5861e06d227bc6250b7106ce00e81b283cf0e8c0f344b58c4a2c42148c4b505210b8615c82e089eb189460f42998c420a6226fc2b11411089e0b68226889f137c227417589be05d225bc4df096d115626f845488a3137c22843f789be0fda26dc4df09b500a6280802889e713fc01444f189fa00a2277c4fb005113b6281802882df05bc014417382e600a20adc15b0051057e0af802882c30584014449f893e00a224ec49d0051126e24d802882e305c401444d789e600a226ac4f10051134e27b8028895b13e401443f187e200a21fac3f5005112ae27a8028895313bc01444a789ae00a2252c4d500511136269802887df0fbc0144449894a00a2223c4ad0051107e2558028883712a4014416582ca00a20b4c16900510f66276802887af112401443d5894e00a21dec44d0051))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e3c1df8be702bd0eb60048bae86ff113424e84f2843f170c3a8415f843e05bc0af82b3004a06fc0c980bf075a0dfc07b86d50ded087e159821f017e0eb407483bd10e22ec446043ad8182064c38686f70f7e07aa10fc21f077a0acc1d681c30daa2eba1d6c3bd0566064c0cc88630e1a309c36a421f83320acc02d83ad0566087c06081930e1a0acc10f80c103261bec159821f0182064c3f58cad07a107860b781e08d971b2c374452794f229c4236c6b516790b8607a80ef0e35087e01d816f01d107ae1de8cd883bb0fd427640df8d161e4206cc32916c9035e1b4858f0a4d001617081dd0156030c02f80d70862001406c862507021f9c42883d7025e0a6443840d983ba035c06f800501860acc02f846d05420d4a06bc1dd01b2035c0f540d981b207720f5c1eb033e22b20f5c21f03d50f4644d80a6843f0acc0ee80c300be04bc4dc82e103ba02ac21c887107020a620f5c2b303ba030c02f80c1115a0a840f8856d07ea2ebc0f0c4ed022627aa0eec2b311b20ec40f080e911b20ec415981eb055207741a941eb83d622341598bb11546067c13488d907620acc0ef89dd043e04441e8488d83d60acc22788df192107ae0f081eb0779078615981e10076067c15441eb91b20ec40f582b305c209ac3b3856d18b607c40d1888d0f72219a446c7b909bf1a2c43241eb8656137c0f58ace87a301541e8888c915b0acc1a98b6100bd22ae23084da877f3244428432192fa1e42170c3bf05c1061e0c383209153160c3b746eb96ea1baa1c8c3bb076e0e4244fc16f02be00920f7c40703dd0bd610582f4824f1a0c34380f701e6090c093489788a613c2446c3a307de13cc09a84dc910b13ec279488384a2055a12dca490a9906f60de825a90f7036c547486d82e20d4a434c25515ad059e067816701a120460b5887311160f5430d8523102218c42ed866c902305ac1ea884509da13bc2028b06851b0d54408422f851a08bc35e80d1019e01d418c485f82e6058401287f58b8a07043fa47058e0a222c43886130cda12cc17488551022053c59188b90c621b74433855114d51c162cc870510d21ec2382c85f10e2222c17587c915e6219c30987050cda1dd417485831646283c1f5486985c625843fd827710d2215443883e1131e1f8c4ce877490d30cfc008877510e20afc3098b230c69217e2518cca90b7070447c48578c360f54336484f858a0f5440e47ef8fde214c44588568fdf215442787ef0caa215e3eb88551256229c2da8a82909f19042838a0f0b1616144bd85550a0e1ce45e0884b8f72069c0a4402b8056076a421c68507ea03da41fc5c1155a129c256483384160bb23c1c16900491ade29a83c50bbd17ae22688388aff127420f87828acb03c407a87dc89732dd42a344ad80d6178a120c16102e600920bec57f151d00f601e82bd05620aec3b487d70f4a2c4c01e82b105761e9415e876902fa32dc42680390ab2075c01e82b105760af43b4817d07ca18c42ff823183461df20bec7d70f4a03762188a40812f09d45d2403d819a08c442a803d07ca0f4c430884d0bfe180c2fe80dd10062dd43b4884f0a96151c0d18241095a1fbc04b87d704ea02dc14a4097863e23fc3a9809702f912b63b480cd058e09dc2b287d70e8a1e9401c855903ad037611888550bd600f61188855007a058c17b80dd0fae0c3c3f784ad06a60b7425c8170895b00f406e87d7095a1e942ab8247129d037601e84ad02c60bdc06e806104c2030c361851985520a0c0e540dd807a1d9c426816305ee08c442a835302e21a2c429861315da037461382a8895b058c17b826b0ada252435b83530c72200c01280e71232302c1fb85e4807b00f425685190f4912b617b823110aa09ac2b683530c7204e425687d716a22b3c3018613024a0a8c42981bf004a1a2c0b944ad88622c843b4403d8a321e942b6826b0ed208c460a87d7007a12b42f285e70af6173a256c56d0c7209ac22881df87ea12b40ef45198ed200e428c878705d20b9442987bd129a1f5c3b3846b109914663b480390aae204c1c08b13087a1f5c3b3884d072a1ee406a83710356069c0a1876301a108c642187a510660cac3eb82310b6a170c495884d0692252a118c833014609bc036884b0ed2146411885e10b06215c309883f10a5215e28c884b10ae08c2419c84b0a3208c441985fd10af1144318483390ae20cc43b48579096210c3d285190c66252c09586030bfa21343cc88770d0a16d449587d7159e0a8c0998a650395212e42187a50a320af40b183430c7218cc17b8557086217f40958685097e16d4423c3810969210e13582bb13261e641d588430ed2058c17b89489087146415d8afb10a618e4218826b13261e641d5823110861ef41728787091a051c423832b16421f5a423c05b057609ac1a982d9010a1fbc289858317e9210e13589930f320aec1d5806d0a322bec42983a7109a08c4105858d107e0d4c03f88d0907f033439c881305ee0c9419587ef0fae0e143208a9105261afc1658663015e08ac246847909121e22419c2b10fae0aec42345198ada0f943d28519057a0ac43b48b130fad14662b3884d0ada1e941f288330a320ec40b182f706a60e8447e87d68a3314643de8567109a15b43d283e50462114458b8c5110a520de1d08a08906720cc11845198ada1e941f2823104ca) (ReplayFast.packedGroup 6 0x8ee062823b0f290d5e06283570f290f46589881e818b1f1430b8099018a2d243da435781820264159c43b147d08ee0608099087600e436487b482f706b404b40dd813205ec3da80c50f2a02fc3e287c9019615843de8613018200e4222829116861de425980dd11d9063e1f28b7501f105ee1748779013203040a3817b13461e520bdc7c50c2605ec57387b282f70f4404c8af701831f14060817b0f2a0aec135856d0c7210c40b587bd07f6063c1e98ce30829063e3e280c10c7205ac3de8431013218941c089d70fe602ac3d98acf03be0cac134417b8f8a030419f809902f61f0430a85670ece29740e78b13104105ee3e2809902f61ecc0c789690f7a07ae30b8664831f02643e28b1307c905ee3e280c1013225a43de861702d62bb20a6c2b1065628241d08061094e04aa060c09901961f143db87b50ac203143de87950c2e05ac318855101820f9401c87ab070210f45a187b9072a1de40d581a706ca0dc420d842507f203540a68763085903063e28099019615843de816b06ad026615987bd0132030421f81ea8183063c3e487c502f6184c32d8475018208ec47641eb856627a43de418f83d61f140bd8759031e02fc3da8c590c260af43d98795080e21820f5c0990f8a05ec30982b30f7a1d6415b863303d60f921e8c2e90ef103060bd87c90f8a184c3ac818f0f2a11d406088ec83d7184c15b86330aa21eac1c081eb0f9225744a587c10a0e0a863f687e483d70e0421940998eb21f140bd861305661ef40c7879505421f244ae81eb0f820e0c060866d0132127420f87ba83d70acc3de87590f8a0ef40bd87c9162e0af43da861303d61ecc0c787950dce229c37c8bea85431d643e283bd02f602fc58c87b482f70acc3de87c70eb21f140bd83d10f660adc4a587c107ba0ef415b894b0f822dd431985ff0fd6144415043d18f8a1d640bd87c705661ef41de848516ea10c40c787950e420a2c1e881ad0702155c208836f06ce18a455789cd0a8202ec333441187f61042203c8fd0f810f463ac818f0f8a1c7c150417b85661ef43ac818f0f2a1f141e886150f82101c3d9844f07ca18e415e87b5017e05ec3e4444f8c2a0e0c3e04407856e18e41eec7eb07c90f463e283eb05661ef43188cb706ae1544671890285671d643e2861708960acc1f585670f821f1444d87b3031e23f43ca43ad89421934202884485671f142258bc8831f1f142b6818e8377091c4ca418f8f8a0afc57d87c5057e06ec3e3818f05431a2c3e441bb90061f120c7c2bf06860f743e0898f0fd61ef206ec66901821e5406e8c250f8103763e287290d1e0afc3da8759018b02fc42e87c881831f143348583018a063c19f80c10eb20f9431880dd14b903063e082bd0182255457d418f8f8a1f042c187b5017e1f240c785590a5e338c3de844b0db9063e3e085830eb2156401c852903ae14140d1821e818b2ca43e040c1857a226467187bc813319ac32583af0b9a17243768683026a027c0c780090d9a22ac1ea840a8123011c022827d013101be3d6806f05420304048805b149e0ab415940918f5a0a8404881bb037e0ab406242b397622a8a074c32b11b6200434440c18f5a01bc0e180c1054202441598851037e0ab443880e90ad20eb417783d1176e05f442084b107ed0f4615682ef0ad221c45db8353010a21021d6c2b301d221440dd829f033e1c3420383ad01b605f43ff8848875b0eb4437404b808e012a159c40d037e0ab41598a0902b202a20f1c1e3137a005a159c87107a221bc0df868b055a09041a9819f056611ba1e8c40d05d202a2177c3d10a760d4a048c7ad01820a840e1809110a22ec422784e7033e0ab4177846e89cf0cac0cf886f075a11be3f58862889f0ab4151404b8096159212eca6b10c502463d682a10182070c048825d14d10f460b9835284bb21bc156874910460bdc0cf832b063e01b443887f705d21e3c17387c504ba218c177c5690b4220d42f3425d84ee141c2a98bc1013102463d682a10182070c03780910f8a0bbc194819f06560c9c1e8825d02e60fd427984dd075e173c11084ac87a30cac43884210d160cac0cf8329093605cc1fa84dd00510bbe15680910f8a0aa417282ef1909024623588630122067c19583ad90e21a2c159c56907ea09a62f285e70af614da048c2ad08d6218c154809111ed09763458870818301bc3b880c10f5a017c19482ad12b609a412e80c5818a1c32150c06f0ee20306060880c84db11bc23941c38f5a070c03787710ac6030440682ad0f3629420afc643019a19e427380d2818302fc04a887080df1eb403787ad02be0eb40608863184e2ec43d682b3000a203405f887102be09b421c83ad0182218c31287c5054e0a8c05587e710a22ee42c1858d10de186c47684b3111109b61d680c10c4a001440680bf10e20acc0748bb111820a9c13683f50156078421883d70fce2142074c1a30f72218a060c0e901822ec407481bf113e15a40ca8005101a02fc43888c1007609b41fa85e70112327c2d1805481d30acc36a88f6818315a40ca87f7000a203405f887105662ec446080c1007609b415080e91922113a074cc9f0f1e03a404283bf0bce121c2c185a117ea21ba060c2b3054a030447b43ad9762001440680bf10e20acc3f88bb505f9057e3d683ad000a203405f88710e1a0a14460803b193e)) (q (ReplayFast.packedGroup 6 0xbce10582f28b37166c04c45ab8b5602622d4c5a90131088611080988437086c04c426384c60262339c3810fca19cc2a1403380662a3211acab7049206ac19182348dd702ac45245d18fd61d122ddc493083106de0d68626824304840db41938326026227ec0b70ea9116644f8620881f0ec41a9425980ae09621f9c2410f32008425580dc85cf068c2a640a98ee202a430982e705622182173c77101520fcc309875f017e1b4c3ba40a98ee202a43af82e70132029430983f305622c5c52d82eb0efe1dd43b3876d0a0e154421887570e2a0e0426284290f72069c06b840f0b0e283a207c149000213e2175c649124a236c09988ab182102a6054876d017e222c3ba83f30eae1dc430982eb173a1704176827115fd0bb63f5876885d702a43b683f30eae155428380bf11160cfc3b88613141e160c336852b05d60bb425987a085d702fc3ba82eb13f617043f340a9817e222c3ba833f0ee2159c2d0829115e617642e085bb01510fce55c877082eb0174032817484f317d4207852a814b095c3ba80bf0ebe0b743ae80a50c2609e415882bb0eb61d5c18783f3114e0faa1f9c757017e1d7c0b58769135a0fcc410876c84f3095c3ba80bf0ebe029416e875d04f210c40b58769129625c43b642798c26218422c8aed09fa1d5a052c2570eea02fc3af80a505ce05f41748278814b1dc42e887c90b320f543b482570eea02fc3af82dd0eba02941f987570a2615b4135806510810fce27e876707e502961f280a48ba3095c3ba80bf0ebe134c3b884590c260b741f5875715da1d7427ec6ff0eb50f262b486a884af095c1e487c9127a12a455643c98c922a3c3b683c90b4e16645cd844d1072160c27e84ef0ee205ac4d0876889fb169c2cc8b9b089a192427e43c991da184c3b842578ee2095c324861311da169c2cc85d117361134341425787aa1f243b484350ee20f9455687c3070212fc59541e58b86158c1e48839155a18143298b9b04ae079460543c98ac619fc417844d0de60f243758b9a85d703dc19c86490b520bac1fa88570df212b43b485c307e623a43e4c49d0f910fce3f5876c85d71dc41f9876d0b521924337861311da0bac3aa897d0ed209c45ef84108fcf09c43d0c36d0ed10fce07b866f11d20bac3aa87710ace0a441f987690f4212da35bc5a30d6d1f2620f8b9a8f8f091c12785e70b4b169404c47c587f6104c5eb8475151e1dca3d0c0db17ce1274547456b829e02fc2b580db0b422bcc2ec82ed0b8216ea383c7a114be0dd438347c193ae047c29347b78c3612c4476479b82fa1cb4678872a83a3073c14581ad0f6e1f04410879b03a215645a9884c8f831edc30b879b0aa218c421880b703a203423dfc867017e20223cdc7b70f361efc03c80bf0eea2c8c65b855910cd1efe0d181ad0aa21edc440877d0a2a15643b647b78f6e1ef62ac88628f7718f45fe44fb89f6179c27984a500c11ede0d681a30aa214543be47b58c3a32743b7873118dd1ece1758098832f065c04c435f801a002c1af479b835a068c42c85590f351eae64f878e8f3706b414581cf0e12218a3a6cb750c8d0b7e16f80988db300443b6427384e61ebc1e8c7e1017e203c30b84450db21e6a139c20b0f5e02fc407861705622bb434783d104e6241c3c843d1817e203c5ba87af0ece0f443f042738132112c3b980390862185c3a688650ab21b643cd87e110c20b6c1c087b9021e0e540d3864306e20da450782730b0e05223cdcb1310c11b6601c82b113921f8213dc56d098a2dd415d827b178609ac1aa88610db217fc30b854710a611442da83b106a60bdc33c86430fee0b6c5f3879081932f44064427b8ada18cc1f0827b10a51e5630a8be88333066404c47838b6a1de62f28c0b0eb30fdc41a805d0102073648081cc8e5302543ab472180721e5a2c4c2b910d901ee03d858884fb09f418789208c4f189c2a185410b6a2a0c60d42a18c4a0e0415041338656019409985198a322a8a38fc68910021a1229cc539013102c6058869b016a1a8c12681da84cb099404c471796ea1c5a386c44d093613fc37dc0f70d0d1be62e088430da91bde25889be8ddb10f421542d985b2026236fc05b02ba04cc01f406b894e1184340806b13fa12ea36ac59b107d1b3607b82a28d930fcc04c4237846e1a12172c2e501311a3e30b816b0c69199e17380988ccb2eb4404445d880217ec22e84f48bdf1a6c05e86a28b73215c325864d0b72222a2e4c5870b1e1ad2191c233064510462e084111559070e0e187de8ac3190c166827f0ac9056e0ad8782810f021c1fb41c58a3a07143a8409381260ba4402409385d2024a29dc4450ee1139e03787de88df0c3c3b58916889f0c0c14944118d0a04d426d440782da09bc04443b7824a00921ccc3f509e50d5e1dd83b707310aa61418b788477008412084f281bb19ec25380610bc50316258866c8183195443b40998f8a026406580c50ac208ec3ca82bb0182110406e87c71296338c602423b818a026406080dd0f8e121422080cb0ac21f1411d82b10f660aa401c89690f82159c60286df06ca2534451876e85531f1404c80c50c2a17ba11dc099018a1f144a585ee818b1ef4060809908761f1430b87b7018a1e5401c8357015602dc3d9823b14b61d9c158855107ca1f041c087b9072a068c0d381ab06e20aa43b1806d033d) (ReplayFast.packedGroup 6 0x1ac2238cae80a3180c0658011012a1b6401c8b13087a094c5a187b90f861e1c0d186cd00a205a41fa82670de101fe347894b019a002c03c8431077a2dd436c87010a0e01fc42e8011012a1f4439c881300720e041ca87b906d20dc40d381ab141e261c12a87630496133203fcb750e021a3c4a5800b077a009e17686d880170334013812b057604cc03f8615196e159c218814d0e9a155c00583a30b46302c2f385b5078a0fbc29a8505115e1e82005c027026601fc2b3861502560aec0ce85c101d218143298b6703c6002c1ae85a50a6903a60ce85c1004e04cc03f85670c2a04ac15d80e9138e002c006860d06ba31d429a40e982560ac415d8133004e01fc3a6814d0c2a0af419f81cd06921a1c50188ed01d107360a6812b05620aec099802700fe1d3415e833f0b4217a4074c66f097e113439180e9035a1b820cec12b05620aec099802700fe1d340a68567196e0af42f285e10b42165c2d281cd09aa078c342819d0e45078e329877e839b1a2434182f70ca60566453870a829b04ac15d874d02560d2409582bb004e04cc03f85670c2a05344ff868717fe194c53685a30bce0f1429a414d82560aec1588797057a1d5c013813300fe32dc21880cd097e0e045864133869e04ae013894b068601fc123826f00c209ac05187a90aae05343438133025505364a5807f04d61ea412383430bfa18cc1d0812b929e1f6a013cb75004e073c323812b132e1fb2095c14d039a056401381cf0eb604ac34789ad007905360e6815916ea009c0e78647019625a401e868f025605320e6cb75004e073c1d34159804e2dd40e7864711fa0af41588b75004e073c323875b029b0e042ac843d00720e541b887b90356069c3e780d501a201ec3b140dd839a07c2013c0dd04d60aec4c9888f06aa15b41a187990756185c01e814d004e103a0a6c05b08a20fd44d085830a2503765ba864701ba1e5c158815902561a3c0a6803d11220fca0acc0dd0f2e0cac15881590742195a06ecb750c8e1f44283838101ba1d5c4cb8159007a09bc1fd84350146082206ec381087a037417b834481bb2a5401e8617087a1f44283838113fe0a6c30386550ca608243fb8a6d0806078c0b5850307de15ac06e41e38fa209d405b8ba5036206bc283838116b230541868bc1105105665ba86470fa2265c15e840f007a056431a83bd033a1ebc324862482b31f442fe862480ff01fc3d4851909b2056441288650e5e078c175c7db16261db20f1c6490f321cbc1588a5b05d60bba0acc519067e19bc0ac81e301d21f6c1588aed05de17f43cc41e380fe1ea428c89ff09b21db40ac81e3007a1c7c6578b130e41078e3b6861715da314c1f5415980fe1ea426c876d067e19bc0ac861702d6021436941598a3227fc26c876d007a056438f81e3195d056619f866f01d21f6c158814d02b2135c01041e38e42136403f81e30ed91c862e183e518151c7e5bd89b70899078e58987a882b3136403f87a90a321db419f866f06860bbc042cb1301d101fe28c82bb1326223c1aa856d06a61e641d588250c2e10c40ac807f010a00f43c581e303e1146626c876d05ee0cac44344d9857a0d0c20782f709b20cac3d484e3914e1f6a26cc2bd068615b4013440f857a08a443680650b8e1c7a114c2bd081d0676337833f01d20bdc3a688a705ee19bc19f80e9033a1ea44a582bd0451067619682f70cde0cfc0748523182a1d5c26c858d033913664cb82bd076200f41a98485064a2fd43fb419d8d2217e4345819d01d10e9e47e8646833b0b940ce83a709b21db21d3c28b09c62c9c01e81470c2e0e9c36944d98eae1d545f3803d0c2e23f436943a78a621dda114cc150ead06761728997033907661d787c8833b067405340e98bf208a41d382b10e421f9c19580e90256171c32b83b1106d04ae19582b116ea03a432385c709b214640ec80c7141204cc1d0812a8a330cac28c44d980120a1426c47e78f62219c3e6c2b10fce21841f28617007a12144b487750cae0c7c3fd864117fa2f9c3e647e785621f9c3ba88990fdb1fac01e47e7888a00e45b5879318a20b92390c5f90e420e9a3e6c2e50f251c861f08355000a11421d3c2290bf21f6c1d382bb111e185c5aa803c874f08a43ed87e30bf21c8401e89970eb611141d3472191421d6c15e87eb06850e9e3cb85f90c2e265c369875b0e42283c5b5858d172d08a62fc894b196e1d9c1d384310f2e1f8c3a687a10ca61e64114805b0f9a16d41c0855706921a1c25f84b48f9b17e41a4871e8f431e843e4c65108211e863b383a70f2e252c15e875b0e42159c30a870b0b462b52159c0b7056503a619588f101d115e613b80cd0bf615e434c426984d20d4a28fc00d0f41081628f82050b0116b630c85ad083e23b23e1c7cd0fae00443ad46d98db221323d0c00b001d1c8e3f08b130ee514c62988754801f003c39146258a0e0a82104c625085212fc104853c8db31b6440446f98d1e18d41de814e8ad70f341e784248417082c2b540998df20262035c06b0131078610581e0895b12b404c46d58daa02623bfc20b18e5066e105819a898f131c04c409f8416027a3afcb2501311d7647980988de7082c468405180a20262101c2030131099e133809880ab082c02a4205840a02622cfc59f013116ce10585b2840f082c10345b18b6202620d0c20b0341))) (q (q (ReplayFast.packedGroup 6 0xadc2678281184e0bf2029c2df021d009e007800b00f2014c007800b00f232ac3378027052203340318bdf0b0603cc5ba80a90eb61db413a8bb90b860f9439789cb0a9903ce005807900a6003a031c00b00f2009c03180830b4e147a031c6490822003a013c02711aa043a013c613001e002c03c802715ce02a400880630f4a111401c80f308a232da079c0110db213ac5a18c1280c7184c0138ae7001601e40548729001e0764041800b00f2184c03186d2810719bc5ef87b70a3d018e2d4855700723182013c2c70c261924007800b00f219bc013829103b22dd403185c307ca1cbc39386d30a9a070419d406380c60be445380950eda09c461288ec80c71d6c029c15100a3268c04a402780a2002c03c87c305f20b1c0138769114e0252028c00f08a21b72013c00b00f2009c39482c10706252c36c4027801601e4309800f0ada009c2d4875d11da1ecc1e384b702fe0fda013c01104161fac36c4023801e002c3488078801f002c03c8027001e073c02882c100c6008c07b833707ea020c65b80530db21db401c843d0d9e106c0ad84ec80a7002c007805100c601e4507805309d602942c6877280a7002c03c800f00a2018c0118027039e0b0419c80f707ea020c0798a0f0b061b5425680530d021c34281851e81e7283c2c18507019a1fac3b484eb095a16d40744083804e002c00781cf00a20b04031802301ee0fd414b80790c5e18b40b5808301e6033409286d90a0e283c07485830b6a1762092c2f7019a1f1c09285b50b821a0407489c70a0a184423184f302720d1a092c6830bb211342cb851e81e7003c031800b00a205ac04180270c5a18bc0e782c1004603dc14b80cd0d9203cc07485b50bb2160c2d18a0f0db103ce1d185050c22066c20540e98aae2c7a041c16b004e18bc005800f039e01441608063004603dc03c86510ca619f4029851f18be168c36c4063801e073c0c780268047020c4ff8051001e002c03c80e90ca6147c1f78023196e1db436c8039087a11243d184ec8047002c03c805113fe194c28f83ef0bfa18243028083004e003c0e782c10c5e05ac36c85a30a6a179c2ef83cb0472008c33d84f30556049403140e98106003c34286870b6a12fc074843101c103a6028800f196e1db421e80e18aae211a041c00f019a141c2aa80530d0a16d458f40538a0e18ec32a87f7141e25ec2aa85070a560eec0668bc1003f141c2aa801f07021ee429e81a70ae60522028c00f004e002c03c82b7077a1c5c2ab80530106141c028863b0c9219543fb8215141e25ec3e787250fc216142c5840108061ee43748bc109c901464ff86850d0e16d42e3844d094e227c01283f509da0144495870a80a3112449580508107014c00783bd0e2e155c65b8027056e03343ed81ad01061a142da83810a85020e01382b7077a32dc3ed800f0e2e002c03c865500d708543fb4053877a1c5c65b8027056e003c17b80e10ca2194c33f867d00a632bc1f7806b09de020c4fe405380a6229c27783ef0e15038617b800f077a1c5c65b8027056e002c07980e1074a04cc45380e90a0e155c50785830b1a0a843f085b90fad03a6007800b004e0adc1de8cb70e2e03cc07081330a0e2ab425385c10aae1b542cd83f509521764012862b0406182c5af80e88267155c3ed812b870206da079c2f7089a1a0c2e3889f09e2126c27180e98aae19bc28382a10fdd038617b83bd0e2e009c15b800f01c20fbc0ac40e1877a1c5c65b8027056e003c005807900d604e444f808304860ccc2f285e30fee18ac2c18289141e16ac45f87da80d70bdc27684e300a7229c3608051935a1f5a007c06b004e002c03c809500a2003c07482b7057e0ef402987d10f2e1e9465b86170c6203cc4ff80e10d0a1a1c09985c7089a227c2858a6c81c3194c53683ef0892038427640f381e604ac32886530cfe140c536412b85ee04ac099814d0d0600a42e3889e829b11343408a6d089215ac27680830bc504ce2eb83ef0d061134536412b8f3a04ca079c2f70f3a181c20280f30d0204ac53681338ae2000e1c082750a0e0334337852b06e2189c149853d035e06c405d800282570fbc22484ed0106178c0d085aa81e71014303860f155a140c4e340e98ed21d5c30b816b169901ae013800b00f202541f28717077a2dd43ab81e50e75003e2068027001601e43f58053012a1d5c15a87c30ec219bc03f812b086a0fec007863f0fca04842934053857e0ef465b87a8801f19bc0058079004e02543f5807f025601ac08780e9086a0fec20680cd0db21d5c30a82b503d206540f687c3001e09d43e282870eaa17ec3f28505097e184455686830d0e10242e380f3138e056c1fa805280d71904035412b904a18c41de80a50ee503a6337863b0caa01ac3fb407f8ace15b43d4406b886a0fec1c080cd12f60d6c28687c10fc9014638a82bf0e39009e4a5868f00fe18e438b856d004e1e943f587a8804f002c4a5868f00fe2c5c38b86390ada18d403c8051004e15442fe860300d621344298381036e1f5c3dc81a305461b345d1816f07ea283c01485830b1a1a04256406b801601e44a5868f00fe2c5c38b86390ada18d402880270aa217f430180cd070210d43f581b70fb601ac64681a3054e02ac4eb406b813201ac577889f0ffa00941fa86d709d901ae15186cd02de0fd4276802908c2) (ReplayFast.packedGroup 6 0x5ac01e843112e2252c4128635007e008c03c882510c22194174878b00d6155c007876d0072002c433861f086205ac01e83fb07020b743fb864313ae104c06a80b5092211fc08181430af22a6c0d5867280d7008c03c8861001e1db43d4835515ce05ac3ed87f3007900fe01f807f129601ac62d87a880d700fc035407f807e252c432406b8046003c4a5876d120e199201fc03f00d601fc07280e7004601e401e80f90c2e21843e88381021e0b743fb843b0702131427b86430e3a1e7430f85070cce035c2148bc1080610043dc84b503660a645ac85b705a21c6a087c43b016e0a6207cc02300f2185c430800f001615b4135899307c20ba437b875904d205d442040e7804601e4072803d0c2e2184283806b0f5e15b413583e10fc2154c3c18b9881cb01fc035803f004601e41c987af0ada18cc07285d10f9503961b68827088209d45ae897d14be0dcc2f985f50f220b6c3fb846f0a5901fe035800f0ee6316c3ab406b807e003c0358773103202a4381406b807e008c03c8969007a185c430806b0172241c03f40b980460b9403c407f804601e4333879080d7141c4b48559007211140e782730126241c38c84c50702035c1ca83710702033450784290b0e212a01fc00f00161dd44398c5b162e1c143d8843112d61e4a011c00b017e003c0a786170046223c3d84023807e1a44011403f8016003c0a786170df1008e00580bf001e053c19f894b0f7e1dd401c88731022111400580bf0e0a1e4c0078b6b0ee9003e0058023001e1854537402398b2003e007856d057e008c145800b007e02fc03c835504d60ef4345806b045201fc40c827a80ff0ec413580dd04d200ec1fb83a50a6e302a035c00f06aa0ef4135856d057e008c145806b06a6039c42d89190ef101ae0078355077a09ac2b682bf00460a2c11f82430ef2220201fc00f0ada0afc005886718b614944398855007e0a34401843100c712144b7403f8016003c15f856d067e01fa013c0bd089d003e035803f0016003c05c87f700d6018c01f8023001603e407282e50d161e4c4be802681f3002c3d7887311fa0c3c1f28499110103962c68641004e121433140b980d6018c01f800b05b60b6405c803d01ca219c43980f90f25039607284de81f310fc2c6801681cb1a2c19040b9932e018a035c063132e008c03182bd103200fc01e806b0f5206b4005886717ce276c5c6878a80d7018c265803c80c700fc011800b00f21efc05f87b10ab2018c382879300d621541b6843f090e2bf4209406b889623f436e406380f2002c666403f8046002c1de803f00f21efc05f87b10ab223f41f283eb0bfe185c42a836d0a5608c432f8c1a807f0ef4011828b00160af40b8863907ca01ac4368997007e0fd419e802909da0b6c16e846110fe12ec29b89fc807f0af41de863900d621b417b8171004600fc055879e8047008c1de8063057a0d5431c855107ca01ac43682f702c6039401183bd00c60af40b883550c7201ac43680b900160fd40148bd309d903960cf8aba8173016c098803e80d705c403085dd0dbe00a2031c00b00f21efc05f87e300c60f7405c40238016008c0358079017e1f8c15b8819192902e615b807f964618e2035c02307ca002c15e886110322dd42ff80cd0a8e16d403580050cae0bdc18f87f7001e01fc3d887cd10e501fe32184c50cf101ae00587e30d161f2a011c02300c7002c0138079017e1f8c44d8854804f265c01e402380160e042198bcc801f137c433400b801e002c01187eb00c5008e5ba802706860f9415f80f8801f009c65b80e51295002e0058079001e018c011869110ca0b8c5f3878a8047018c0078741001601e43fb81d900d6008c432807f0f522f9c3c58c3b195e02e425186450f6623b41278583184207d416483470282054c274876481731fdc0078063001601e4035807f0f522f9c3c5802310ca0fec5ba8277087e206c066841308ea120c23b88ed0f6617ec2c1824f0a0a1054288836f0702155c4d7869680ff1cdc013406b801601e400786911049018e013800b00f2018c30b844b113632dc31883eb017201fc3ed806b00c6185c013844b07d618c405c807f196e226c3ed82750caa22740318617004e112c1f58631017232dc44d87db0aa2003c005807905ee2fac34284bf0b6a10e442340b980c6185c013844b07d61ee400781d9004e185c22583eb113602e408781ad1772160c2c287e1181e23b2087c0270c2e112c1f5810f0b0e2ee2087c027131e112c65b800f001601e408786910f5d043e2d483ad0f6e29b205cc027131e226c30b844b07d6043c0798381001e10e428380cd0c6215445e080b9080604943cb80bb085904960078617004e112c1f586310aa203344c7889b01e6043c283843907022f0405c8403003a06ac50784f507221302087c79d035a1f3a05ccbb9003a0e0421c89cd017103ce0d781a70f2d02e61c887dc80c7009c007800b00f2018c15f8c5b051d018e06688130e72009c007800b00f219bc3d280630fee09dc087884d0ab2331407982b7068610e42838a0f0f720e0422e80e90a562f041c88573034e06ac3d384cd01720642079c7a5021e213433780f2821f018c3fb800b00f21e94013894b0dce0adc10a87d680c71e94013865500c6252c37382b70aae04ac3eb40638f4a19bc426806301e71fbc3844063804e)) (q (ReplayFast.packedGroup 6 0x1fc159877480ff004c345803d000e103419f8093001e008c158801900260f443b9405381fe1d6c3f18b9705d21a2c139403d807a003c01182b10032004c02989070eb5014e5ba8019019a004c007800b120e1dd438a87610172131416e87f705e2190c18783e50cf21afc2da82e6807b003c01182b10032004c00587550ef61e4c27e843b0a622dd41f28039012e068c2a685b50d161e4416e87f7061e057a003c00b00a600f43c9800700260b7406f403d85b6001e3fb800b001e008c00982b1003200f4029806300fe033400387550f261c643c08441061e1e7c05780b312b2276c51a8a5f0f121b8c2418374800f033417482e512a6001c05cc92f0ee9001e43e80cd08822a4451a83590d4e001c439869f04fa07f4383400794be1214346800680ff1f8c3bd82e91079018e13a89e10709014e00785208033008c15d82b1001e002c3d887570f2e00640a087ae807f1b943fb401980460aec009800b0d161ec2009c0630026003c01180530562045c01f8567104218540878103007a1d7c28282d90fee0fec00c406380c600fe01f805300fe00f408b86ef007e014c03f803d12d200fc0118053056201fc092803c80ff008c02982b1022e003c1ed807f0fa20bac3d4407f8046014c158811707b6185c0b580cd007e002c03f87a90f2e1c74283843d07022c0c05b80f3085a0fe42008403010a126c2248a6d0ae21e9c2954085810a109203fc00f0046014c158811707b6004c3338103019a00fc1758507017211d420d853111fa1c943e786c112ae1ee421e83810ae2162c0d581a71782052403f40b980260f6c283803f02d6185c0118053056203340078b5f07f20b9429888fd0f9e1ee421e83810356069c5e0807f885a2a243b140538026045c01f800f001601e405f814f01ca1ec4433861702d60f6c2aa85070072204421e838116860e543c98365083610941fc801900a5004e007800b017201fc00980790f7e02fc408814e8027004c08b8023056201fc01f800f0016040c09581310f2e050605b82dd0267245c3fb4131801e008c1588117002601fc08180b90c26008c158803f001e155c01c82eb087a0e045898969072a00f41b2816b07aa0eb42128bf30c0e215a095c7e316261ec2009c0b9007e002c1ed803d00262dd41ed803d004600fc05c83e5056201fc21b83fb02560b743fb8ae90a0a152c0d189db13061f6a095ca9510c903e6353868c80ff03e401f8023022e02e41ed800b001e053c03c803d056201fc3d481258fb600e45a940f981f2045e011800f001615b415d807903d6053a07cc0b9007e008c00580f9056201e43df80bf09d61ec207cc0b9007e003c00580f918a20baa05cc023001e039403c82b10576208408780b90205043e2b380e500f2008c06d85a1151e0d3c2f384d3196d040e39187ae8173008c072807905760ac401f800b017203e63cb87b1087a0e0405b80cd06390396007800b00c6053a05cc02305620cfc066803f0aae00e44a68725087a0e04031803d12ce275c08b807b16ee075c035c1ab02ad018e2b381ea807f003c01f87690c2e05ac1f5802300161dd405f807905761d5c1588702807f003c01f80630ed900fe005800f0eea02fc03c803f04ca103401182b105761d5c65186150ace20842d285e10ebe16d41c085570a0a14f2031c00b001e1dd405f8079007e018c172875480c7003c05287730046002c3ba80bf00f20aec3ab849306da156451d8279082d00fe0078063007e1db2031c00f0046002c3ba80bf00f20aec3ab82b10eb61d8438a82f1104100fe00780a50ee6008c0058775017e01e415d87570b1a28aa011c063007e1a2c035800f00461a3c3b4402380d6003c07287570ec21c54031802300f210d405c89ad0eda1d9c2ae40b9801e01ac01f83d30eda0db42ac80f9017216ec3aa40f986da00fc2c6852e81cb003c0358b7500c600fc01180790ada0d54135868b02d600f41fd80e50eaa02b41a982f701f221843a285ff0eb612642a540f9804601e4035800f007e018c345835502d600f41fd80e50eaa02e407c894b0ed903e61b6858d130903960118079007e018c345835502d600f42188bd680d7018c01f868b004601e4035868f007902161be83a307de140c58384ec80ff16341b68b5d0bea14b2035c9ad129601ac05c8443007e07fc3c5406b804601e4035863916ea110c005807f12961d04042878b05b602b43fb83410fb6296c2ff80e70f5209ac072874481cf00e42ab80d50a96068c0e980d104a2092408b815680ff252c042802300f201ac31c8b75007e002c3a0878b05b602b43fb83410fb6296c2ff844300fe09ac1bb80e583be09a203fc81b0e82110c3d4803903ae01fc338408596ee00fa035c443007e008c2a885670ada0f941ee87a90e82206c01c806b00ff0354068821d03ae00cc08b81ab0d4e055c346801680d715b42b383dd0f5200e440d8551088600fc031802300f2099403580b905b21e2c3fb849317ae03545fa83fd02720d5c2c983530aea0bdc4904063804601e4031868f007a002c4a58867001e2a543ba40638016008c03c800f0eea00fc031803d0c2e21845a480850f61018e005800f0eea111401f894b00c6219a035c02300f20b6435d403f807e008c03c800f00d60d5431c83e500fe1dcc3d7872315da1a3c3ca407f962e01ae0118079007e) (ReplayFast.packedGroup 6 0x1fdc00c830f10561dc415c87ad0f3e1afc4ac8921059a046c04681a50fb2288c07a8371002a010c024871a8043000c003853301320fbc1fa80250146008422689ff14290266001853300c219bc19f800700b221bc41185e30bca160c2a8809905ee0c943fb80f701820ecc2d58b710d26255c22d870f15ca1ad2060c007018208b207bc00700b221bc2268c7104750306003805910de160c001833f0a46208c2d98b710ae21a4c4ab845b0e1e0ee435a4099800614cc03085e50aa2178c2c180070d12113404c8a151126173204cc007000614cc03085e30bca1a2422680990aa2160c337833f00b221bc41183b313fa16ac349870f12ae2b9429486b50a0e120403c806106a6016400380c10ac604ac17982c3149e1cd46334099800e15442c1866f00060164437817110da162409787ad0fbe03dc4ab8a0f142a11d443b83cd0a5e264464440038272049c00381250126000c50a80990fbe01bc08085c3038a05440a985830229054e2e183ef000e016443784ad0b1a04520a8c4a706721a2208ac5590a5e0db41df4101800e02643ef806f039e049c0018a1507de148c2b781010b6a2ca42ef41018a0e03a606680e8813302640938007000628541f780cd00b221bc23585ab0aa60e04283800711fa14f43d685b504c6178a04cc007101a049404985c301321afc0d1821f0a0a1afc0d180cd04ea001c013882316ea153440b85510f5a2f0466287d28133001c0928093101a0bdc17c80c10fed000e00381250126170404c87df01ee1eb400185630a3612e2001c007024a024c4ff82f70e9202643ef86510ae2208c2a9800281ef024c4ff82f70d7e229c0d1851b043d02660038125012619442e0813901960164437880d0e9201bc5ce809913fe1fdc2c6824f05ee03dc320827716e201b41658219068e07d408a810102a904e60038771087a20340928093030a00e406a855900722eaa093c007024a024c2268653135a214424d813907ae049a09cc007024a024c05289ad10a2126c2268653101a1dc40c2843d00722c4c06a87df02720e6437d40a58ca617aa042c5c50bc101660038085093a05f46278007010a12740be805907ae0eb202cc14f010a193416e82e90032215c2c1849d0cce001c0be80590126029443187f7000e10f45dc81510f5a00e44b28a891482156452c81d702762a7c124839e82a3001c0e786e50385053e0038059024a024a0a6c1f903fa1f72042c0590126001c042812482930a8c15281c7076d027e1eb8458810b001c042855116de027c13585e707de28543c287e910ae154c0a48862813f001c04287ad013e1ef40428551000e05f430c85f7109d027e0038830810b0ba4042801881070c4c0414085810a16643258857000e214404f87ad0fd209740a4c599074a145c30c83c8813f03fc2cc864b10ae073c333819b014d02160038b6f142a107c0be8863010a05c4310843107ae25d44284085800e107c0be886305ba1fdc13b866705d200641d987491046016404980a515ca021442884431552117c2b086b5061e0c4418987df0d5e2a24037408585ba1fdc1748019083e199c003817d07660cfc02c88570c36181c04f84310109027e052809f025b050c54c409f800e05f4431827715ca016404986430e92208c32d80830626190c04183110d661c4c34a408385960b340fa82e080b3001c0418059089a2dba02cc09f00b208ec280890e813f19ac041c14900b204b40b88007013e0dfc0a68059010604b43248007151e08ec2538061004a178c2f385c30d0225242b7414980b20fd40518649029104b602c8649025a0fd40518149921e129c43c412d80b2001c3248857013e020c120837f029a04ae00380128107098450040598c92001c0418149025a107c2d683ef0c42053c095815100b2170c44f85e704ae15bc0e78095101904b6096809f000e28520a8c5c7046e178a0a7c0830c92049a096c0830c9204b20a4c0830c92001c5b7812d889a1274093c4f109fe049a041c007010611345b7808307b223b432d8825000e192442b8bf08107027c324800701060fbc1fa84d3121e1a0c2e985c711da0094300812d08e62852041c6490d0e17e40a4809f000e020c00880a502de13cc1bf814c8107052404f808307ae05bc2bf84f28107027c003814f010621420a7c14900ba027c00385a70b52147c1bf815b1066214416a87328293027c0038149093a053620f8a148293192409384f2813f19242e086830c9216642e08007094e052449e85e304be027c25785810a2e15ba04fc4a70b8216640a48649095a1a140c1809e8293129c2cc864909520fd447680250bfe08f2098c183040d04ae2d3841f0bc6188411b8058824b02fc406411f800e1eb208bc06110d903e632082cb059a198c0fa80f501de03e2087c1cf0341040e1ce86d081e7059400c40c980760322072c1890031037e172801881730b6c00c40a18142006204dc09b003102be1718018815b0ba400c4093800e21c203fc7b3003101e6056801880a70fd4256403d849a2da2011c11f08d90066003878e8027114c276400f8b7e231a005c3ef0319001e005800f0046004c0038079017e1dd400c8793007a1ec415a8af70fc500f6005800700f202fc009800f182d0066005800700f202fc38288730d22004a003c0130046003c00582b105760064003803d00a6)))) (q (q (q (ReplayFast.packedGroup 6 0x92071c86f0f76218a044c563012607642548135100d02060b88059033e0fd40148461022627bc1eb8171031a067c19483f503c600a203ec60502ea05bc1af8546808301f40bf888b03b206cc049805909b602042b1807d111605fc0ec834d015a199c0d98061033a00940438093031a001c1d1846108d22dd4071800900aa07242a785ff0cda176c0448041013a313a071c3a31116016400380a7108a2f7c22a85db01c60154203408180fa222c0bf81d90692199c0d98061033a0094043818d031e024c2f08c0b0bca16643348081051211a45ba854d01d61bcc0e4408584c20212075c51d031502465f3885080fb021c104861b00b2001c06688230e92218c16e8667015a1fdc13b807d0aa204543d681c30fd22124087864d0cda160c22b830f0c8609f4166809104fe07f40fa80eb01e203bc10c87a70e6612fc33c8ab307d2122c1e1410f800e1fa416e87f7061e09ac13b86430cce02b43a48823019a01640a28a150bc20ecc2da827d059a024413f867903fa07d407880f50aca130c3d386a480fb021c00388630cce01f408781c280fb0b743fb82770cce02b4003874910460164016c30f0c8609f4166827f15ca07d407880ef01ea1e9c297858f041e1654101802d00f9021e02c80db02d216842ad81630b7e021a105c56312bd08260038851000e1cac103c9ad10c5080e357871b0b922ac2100c381087a0e520f9c17703b107c62a184bf0b6a07320f6c44300722ad44b34167862a059a0f5c1850bc507a606684f881ff03fc17a41e781fe20ca053c0ff014d015607f80548033111c00c411182220062089c1130031079633785ce83c719bc26e40938d06024a0efc687012507663428092839b1a2404941c7894e024a0e2c5cb012506de19a809283670cbc049419d865a024a0cdc3370125063e1928092831b0cac04941898b8e024a0c2c5c1012505fe2e1809282fb1a0404941778662024a0bac653012505be328809282d7195404941678612059a00fc5ed003d00460088340804f18a40134169800e1e6a0b2c08d0b5d058e30c82c482bf196444a41598c361bda062c64b018905560038cba829f001c64e40d9855e03620a2c00716dd03162ce8cdc812b00dc434403d867e00f40a7801101ee00f40a284b3017e024c47480bf012600f4062809509d6054e0038862828b02fc0498095120e006201ec03d026d04f624a83c08273093417d83468163001c3a4403d800e02fc0498095007a051400c403d802203dc63381770d221d2404180bf01260254065833f0272218c00b8b75007210f437e80d501a229fc1c0803d016204f41ca839706d60fb209bc00710dd04be2268092818b004407b80cb0c92014602884a10b52202a028c61b00a2147c2d880c480a31ecc00c859f017e024c42b814b00a2042600387708107001c41140478212011c086404b84ee0334003861b00b2208c3a48771028e1fe4025817d10c615542838ae5141e163c01982350b0618dc476866d08f6024c31d80830e35012e411874908ea2124084810d0ae2012a023c0470ac9040e07f82f2802f250400b401d8c3a0e940f3401b8036007404b872481ef001c4284087810e177a052c093014a32ea073c05b01260fd425685e70ade170a00bc115000e04bc29188250c06054c3ef88310a2a040c42880f7101a024c2a8801702b204dc3b8803908861a2c005815b069e057a00bc12f0126148c412868b025e169429188251062054c3ef8515020621442a880170ee205545ba8753193d005e2c1810310a203dc3a485510886005c073413790a205643b8803908861a2c0ad815f06a20d3c2f385e107ea17142df8025142a12940b1813708ce225a0b1c29d0ef9057e52982a482b7067c1a583f50bcd05661b0826f0bce1a2c1fa412f9062040c2a8812f10de036c162881c82ab00642c18435002d04be2a88103106203dc40681530fbe024c42881cf025e1dc40aa801905ca1a2c0ac819b060d05661578515193a2dd42a3854b0b8a17542e982ef093e0a7c2384155812618f424988a30a2a024c3b786a906c60f2c1d183610d1605b41f8412f8aa2040c4188851088605542498017025e10620aac551020620c407b880d0126214422185150ebe1a2c3a480e796ea039a0a9c1d101ee2034049815300320b6c4ed87f682a7040c0e8885101ee203404989db0fee0b74437815189260ffa097c3651151049e5d883608207024c08a810301ee15440e780070bf220c4093868b0a2a04ac2f0826518c606042a4412b8c3a1dbc2e285bf048231bc24d84fb07ea0094252842309e101a60348580824f0454003883101ee17e4081855116ea001c64e85150c3a024c0e785470ba620b45d884050c2211c4232868b1109045600387bc82071544003883110de016439685a10f360de42df80870609040624380ac81ef02fc04940c18c3a11244a140a385761e3204cc2cb059a080407a81028043000c13285e1000e28542b882d90fee02641a98021055e1dc415685510a461eb42b7851b0072075c0d1875080430fd400387df0086008204cc00304ca0fd42918007048212ac1018021048a1f7c0df856f038d00860018265000e01644378021012618f41878275019a07cc3cf82cd04821bac0124043800e1f7c13a800304ca01644378021012618f40668749104612ac1a982d905ca) (ReplayFast.packedGroup 6 0x13c132806702fe01440c681490335019e033805e80cb01dc0618065033603240e64067822a013c01a826500ce000c2468153039e255c0288583018615bc2f0406d821200ec02782bd055e017c028c7df006a013c29c8115009e00d40a980670006123413a8823019a0cfc32089590cc616142c5801b034606b40d2817f01320bdc0ad86050ea100ee02f8109009e019c01a80030076054a023c193192100ee0238007023e139c037826505b21fdc01d816d076205741a68189039a01442c185e307ee0e8c26d40518c821234331403b85b21fdc13a82650162020c246835305ee03ac036803b00a2158c5fa85850b16190416680f501de1c6c0d887b880a3014411081c4808f011c3ab82bb0ee1019e09b80350cce013a02fc03501be013a01ac00700ce00d402f886f000612340a9858d022a255a01ac04f02a6000c01a8067014a01f4003886f019e1fdc0b5818f02b5033e3b8858d0c821384331407d800e01f2064c17509b501f602780e5014a21bc0a98003180e234a033c11f000e017c2738035009e158c0bf826b1816178403e85b30226109c0ad405f806a0104027404785720af43d6403582a600d4023800718a221ba025c27701c9011e01a805f009e000c0a980a5000e222c2aa80cd0a0e1d243b8803315ca14a42c780c900a6066c2da853f034e019c3b881470e92208c025804702022142064c8a7125605ec119811d032100d60a980c900be000c0a980a5019a141c00380830212139c29d85531782051c13a8b6b0a56033c01a838710ea0bfa02fc15300be032600380c6812709841a9405f82a6017c02780071116073c05882dd0fee024c3ef80c30335024e453892b129a283c119830d006e161c0c8405f82a6013c001811f000e154c064805f10de1634246895680bf054c001804f04d603244be88511116186c5dc858300be19b42108092819302b4063c46b10dd030e0c48077855e06341d8816300ee0092052c0ad009d024e002816d0191013e02785f880bf222c33684b110920fdc0f5405192260372027c03d0212013c0a9800300a2029407f897d01ee017c0f380930ac605fc41d8c908127017c30d888b1772160c3368849030a076404981b7115502962fc803d0212054c02880a101ee001c3f5856302fe20ec3d5405f857e0832028c1a1009f013c02f80f70bf2222c028804f01ee186c44585a90e9619b42588007014728540c282051921017e001815312fa01fc0274053800e1f7a027c003000e242c2fc400380b2000a008c7f70fbe0044428402195822142001c1370186014c0518021039e054c00384e70e92000c05287f7182a0c2c0668a910d42017c01a802f0d5e1acc35586f509a20e6c24080f517ee013c0854003800601e40518053000e077c0ba816f142a006435640c38146008400180070ee20ae40b889d2814b05ac0ef40a38042073c00384e705ee305400180eb02e600840e78153000e01bc3b882b9014a030c0a9800301be16345dc81b280a7054c0108053000e073c27384bf00bf18a405b843d0d4210ac2178389070e2bf2029c1c70042000c02980a302e20422029c0030042071c06380eb031e1fdc3208053021205cc0a9858d00be03241eb83bd09aa21444ee866309260442052c173086203243b882bb0149032615c80c8818f063406380a2818703241eb83bd0a8a2142052c1730862032405240538006071c02f812f02aa042415c886d01d605f402940a58ee2072421a87688147017c051835305721dc203bc0c301b2072c14186c280871124310401b8516006c35f81d503ae0c3403b40218042001c437821502a616343d68003067e04541134021800e000c0a980430fbe0634052858304ca00840a985070f5a15bc2f085b501d102963d680030fbe06340a98a0f014a0086132815b02fe05d42f183ef0041010e10a800710de03343d6874900060cfc0a9828b0452160c2c280430a0e06b4453855502f6254419181d7023a01de03b82588087000c132815302fe178c07380eb00860732114c7ad02a6000c19f8a0f044e0294132817f17f5089e04189570a521a4c24084950a121ad43874215844e0854001833f02a6001c3d6886f0b1a08a40508771022a00e434987110d8e075c52c8c51153e08940dc42298e921eb40668003067e08a405c87f712b22a443498713022a00cc359422981421dc210fc21f02a5089e10a8153000e1eb44378851043f16340a9811506da14ba10ac0df000508260b78a14802303345878010838b05fc26340e3838a038a0f9c18901c506fe2fc803d021105860b581f28007000c0a9404d87ae0132063c18d055a00140b08241037e23641518285018d080e15781170206030c47f41e1855e21b20d9c26b0ac606ca0e4c2bb0d1d00a601484ec838705f427941b382fe179460583f5031506760038124833706340ec418b82fe03ac03e815a82d306142c0416384de0d4a0adc17f03b105261a9860902da0522014c0890052178c23081e302f905160ad8352826b0abc06c8116809b21b4081804d07ea0782089c5630e610156436810300aa01341fa822681c7066c0ec408981c60164003886f0226053c43183cf142a15ec2be858308ea255c2a9855901121eb2071c059000e044c0a7815508ea038a089c007093621441fd84750719043e12181e501ba00ec075c1b3033a)) (q (ReplayFast.packedGroup 6 0x6940e8827d059a15d407880f5004a02645118367009200c400a402581f21644107802b0299004e06b808f00f2005c05880130032285404185bf0e6217f40344013824a01e404780d7010a18f43ef862316ea096c2da85bf142a0fbc44284bf0cf1000e007801710a2054409287df0fee0c3c22b801710a2188c1fd80df04fa2dc41d481f903fa245c00180bd01760f8a007c01710a204940a880b880170494009856300f209ac0058a1501ae003a009c12500261fdc03c80470ac6009402a809b00cd00963ef830f182a1dc2009c01700f2011c2b180870ee2004c23a80208027036c03c8563008e021c059801700fa004c30083f50049021e02a80b8804b196401280b9094a11cc07e810280ab0ae4135800b00a900fe1b7803e810302c40bf84b880f3000403c407d8162057c06440798fbe02c45db817f011e01e40d186bf05ee056c2fe80bf006901e6058817f0ea101d60bf808f044209942f04067837a01e200bc0070002005a02dc2af176216f200bc017005b05fc04780b109710076097849b09e1005e0ce801d002e0abc437868b07ae02740b8812706f600a602d83f504de00a200ec8230059005e003801d0516139c3b880170162023c01c823103ad0076033801d0002209a00ec0010039019e411865b003b00b406687df007a1dc413a80b7052a068c00e8b75014900f63b8803d101900b60ce802d10dd00ee03e8c90805b00ec345808f07ae05c4016804b16ea318c0c080cf0a9a126c07285d309d9012e04e80c8807721bc043863d0e921f7c3b8803b0d16019c2c180d70cc6115c24a8c15087a1a8459085f1062a0c5c03a802f020a022c38d804b042d019e04780e9011e0214058804f00ce01b4463820b019207bc2df83f50102009424d84a501f62054081403b8fbe09d419f868b016e10f401d899a81d31eb40728017007212f42f040e780da1f52043c86f0d1600b2000c08700010306060800081cb04ac00040c5818a000200bc0170001037616b800081b71fd4000400b8016000206bc14f0001033e3da8000819323dc00040c785520002061c0db000102fe35b80008167217c00040b18a2a0002052c55f0001023e2ad800081071aa4000408198de000203ec197000101e63a3800080e721ec000400380061ac2036c1950001019e29a800080c7145c000405f8ad20002029c5a10001013e30e8000809b000430e8175025e126c202826c808f0664000400d82de0032016c0010ab61694132812b0bc1007600085150ab600740bf818b0a92017452440038a460006001819d000200b402f403f80620e52016c04f007e00b407b403f800e081a016c003033a000406f804d02e20f5c0008265008600b41578046805b054c01f8001009a265c26483d702e2014c13a80030c7a03344118115005a018c23a89570b0a0b643fb830f04fa276c4ac81790131018e13a80030c7a033400084f1097e0b643fb830f04fa276c4ac867902f215dc04c402d8b1600b2026c00101be054c01f81150006018c31e833f0002020c05881090072076c0eb8225009a0a2c16c87f700ce1254240806d0a0e2ee40d38bc10b0a15941ce8a210d3101b6240849502a619842948a9f0a121b2c0dc4067957e09640a18106809b00fc0a9811500c6042401c81db03ae08940588083019a000c31e833f0002014c13a81a5009a1fdc1878a9104b2050c039813d021a02643308a6280c7000402fc0070991014605d85ee809b000416c403f807e047a023c86d033e02040ee403f80060674003803f0002011a01fc00709ce1dc4000800305b200fa025c1f703f6193a01dc9c502cd00b624a8662803f078c2794001800e000c000863d02a6163401d80b10106007c02f802d021228c43318481092a045401c8a9f15ca14bc0eb8a590f4e1ae412486c70e3606e409d8317024202cc0768122805b000c05f85f90076000400f804f00be18f432d80b10106054c0b8804100a621ac42883d7022a00b2020c203063e040a016c0030c7a054c2c680cd12ae11d4240849509e228c457284bf0d6a1cf435f8cdf0cf1007e001800102a6163432d80bf0bf2047c273802d003e042434587bb08ea012c2fa80410a51012e2b180cd00060134094804b07de09040e080850e6216ca026c0cd0862305405b86750855012e27884bf016e1bb2020c52d071e0e2c4e4401f82a600ec00080030c7a21ac42880bf0bf2007c08f402d82a6000432d80c6803f09ac32d82b9009e0132000c007026e054c06680b1000602fc2fc80590082141c0168555087213141c080d70852012c2c381e90002007a025ca0f02a500b609b8003017e17e416e87f70006139c05f85f904ee054c0208059007602c40418553005900ee003806700a2054c01d80b10106000c05f85f910a2013c03c811501420424031828b18a2012c2c68957007214bc1b883690066075c52c822315ca2a7c12485f5092e0e7c606845b011d018e0848039039e1634066808300a6018c161852f06e200cc52c81bb0e7d019e028821f0075017e628815280a3000c05f85f9015a04da01dc003017e17e400384e7007604dc0728003061e054c3dd846b04fa2dc422d81f5036a245c362808d02362a92027c68b000500ee00180bf015a17e201ac1750411000e01a805f0006241c003806f15ee014a01ac03b00da0424003805f006a) (ReplayFast.packedGroup 5 0xe0421e80d50276050c100839703ae0ed40d583ec804b1dc4005800100de00e44188749067e0e0421e80d501a201ec0eb80b500d500863ef877110461d240108001019a0e0405b843d182a1a8445a842d0d7a04b418a802f035e100c32740218fbe1dc405b80b90265005e0b8805f0572274c13580168037196c19f80b7182a025c08182c7045d005e07583f501ba179404481c2802b016402f80548017002c00d801500de00ac00b80a8802b0004005801b05ba1fdc3ef80210ee200543d688e304ee03340204021803601cc23a800b00a6005c3d6805f04d617840c288490041006e000800b067e1d24411886f006600ac3ef802504ea1eb447181ad007a123400d894d129e00c401b824902f6227408e83190d461904519869b0cc603c4108810a803700040058033005600943d688e30fbe06b4066833f05b21fdc4ac801a808300044f28001035a1b841c081f0807b000401587df035a09d4411874901be02e44a6894f0fee00c401b8641146605ec44e87430d3632640468663041e0b3a019c771007a01bc48380010ee200f4037803910620a2c29d886f10461d24005833f01be02e43fb82770c8200cc0ed824900821a9c02b86db06360b2c0fe820f0cc6122423c86e8808304fc08c8aa101a500f63b8853b0fbe00440a38b20802300043ef877100261dc405c80e7002100ae000818d000a0192012c0010572017c13580250ef206241d8402580020ae402f826b06a61de40c2810e8017002c5db8be70159005615c8024801721440008bb700160054002843911c60e04262807305ba199c424802b0b6a12d2016c0e1000100ae00080c302b2014c00280c50e9e036403085e307ee01740984015976e002c1458771002e139a005c001176e0054015800b0fbd00ae0258850804b000402f805300e609ac2f383c70eb1005e48380ac802b2edc3b881410fbd004e58987ac80171a743d64003800206341578005012601da000c00700020094009886f0016000c00a804110de002c00980150006023c5ba87530f55005619f800300de005c42888230e921dc4221803912ce07b4068821d0156023c040863d16ee005401681d305ee0c7c01587f70b2209dc3b5402d800601bc3a4801503a6068c63c402b84260864115807102ad00561248882802721bc345802c80170094009800300161dc400b8851088621bc0ff80de802721bc626801300062edc00a4013802621ba012c125005900560c6805a802700f43458074801f086c2c0400b82e20abc047822104ca0512001c02d00f20164437800b0006003c3fb87ad0fbe0c3c13a863d002e214441187490026124c4ed8bf50352))) (q (q (ReplayFast.packedGroup 4 0xe0440680cd0e9206b45e383010606150c2a0809507cd0036004800b07ae0304027804d001a031a005c003000e002c43780c3033a1034039805307be212403181850b02003c0f382d303b1003e0018007001621bc0ce80731092014c0618063030a003a005c0031899002600181be800b0674001c00700160014004817100060024002800b000200443ef80cd10461d2400b87ad11c601640d6886f02a203dc009894f129a0e041288249006205ec2a0850f00a1004e110817107ae007402180350145004600087df10461d2419f80170f5a238c0d680df129e25341288249006205ec453811d063228cc0284009804a1dc43ef80090022002c02c886f000a1d2421e801a801300043ef8771008e004a002c001004200541578005001605c402c802b003e040c18f81e1026a045c13081cb0ffa00241eb80a6803f000402c8171044209940f083270652067c1fa8029095a0f5c0f283a5075e27bc00f402b80020e0402c886f0c7a01bc418828b0196033441180a101be02e442887f7086a09dc3fc87e513ae00fc0b282cd05ee19dc59c8134802b0004005802100561f7c4118749005e005417887ac805f1f7c02387ad0a721bfc000402b80561eb403687aa805700043ef80b90dfe1fda010c021004b00040128771001601bc01c88310e92) (ReplayFast.packedGroup 3 0x9e003803110de1f7c00b80130052000c002801704ea001c0668823003a006c32e8027005e11b401085fa8063001c43786910005002e00580908007000c2fc400981e60022000c7f9000100361ff800c805f00043f2800c80572f9c006402988260032012c9e9001900862868000803f121c006401d891e003200dc47d0019005e1fd800c802b10fc0064013886a0032008c3810001003e249800d81ee002e0018009013a061c0038c91033a002c0088013001e1f7c5d8800d009a181c20e80d7030605a43bf81f3013d003e00080070026238c00787ac80270024003804a80230024003803a801f000c0008007033a)) (q (ReplayFast.packedGroup 2 0x140088013002e000406680071046007400d85fb005e10b401080228003000c003801500de208c3a480250fee002c00080270296007c0868139008a18da013c0050016009401880c3002a001c03980531902018c071813102d1002e003800b00fe00c2012c02b015e00c200ac02700e611d402c80150049) (q (ReplayFast.packedGroup 1 0x1c0008009002a01bc0b5817702c2077c2da8185097e04bc50a80190c4210c4016400b8002001c02c886f001e0032001c7f70c8209dc00b80130052) (ReplayFast.packedGroup 0 0x58001000e01644378003000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2486715 : (runProg 6 (evenMask 217) (s2486715,get4 s2486715 0) p2486715).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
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
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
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
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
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
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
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
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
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
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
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
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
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
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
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
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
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
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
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
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h28 h36 h43 h58 h60 h64 h74 h82 h94 h100 h107 h120 h123
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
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
  have u90 := (R u26 Z1288 26)
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u154 := (R (R (R (R u26 (R (R Z1314 u10 10) u18 18) 26) u28 28) u30 30) u58 58)
  have u206 := (R u154 Z3563 154)
  have u207 := (R u154 Z3564 154)
  have u209 := (R u154 Z3566 154)
  have u212 := (R u154 Z3568 154)
  have u215 := (R u154 Z3570 154)
  have u216 := (R u215 Z3620 215)
  have u164 := (R Z3660 u216 216)
  have u166 := (R Z3679 u216 216)
  have u170 := (R Z3715 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u176 := (R Z3764 u216 216)
  have u178 := (R Z3783 u216 216)
  have u179 := (R Z3792 u216 216)
  have u211 := (R u212 Z3830 212)
  have u185 := (R Z3841 u216 216)
  have u210 := (R u209 Z3861 209)
  have u208 := (R u207 Z3875 207)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u130 := (R Z3334 u211 211)
  have u136 := (R Z3393 u208 208)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3454 u210 210)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3509 u208 208)
  have u150 := (R Z3530 u210 210)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have good : Claims4 f s2486715 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4068,(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z1046 u5 5),(R u57 (R u43 Z2076 43) 57),(R u121 Z2933 121)⟩,⟨(R u71 Z367 71),(R u121 Z1274 121),Z2339,Z3257⟩,⟨Z654,Z1558,(R Z2486 u128 128),Z3820⟩,⟨(R u82 (R u65 Z840 65) 82),(R u43 (R u36 Z1773 36) 43),Z2748,Z3966⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4094,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u94 (R u82 Z1120 82) 94),(R u74 Z2156 74),(R u57 (R u43 Z3011 43) 57)⟩,⟨(R u74 Z479 74),Z1384,Z2361,Z3324⟩,⟨(R u7 Z725 7),Z1581,Z2537,Z3901⟩,⟨(R (R u82 (R Z916 u66 66) 82) u90 90),(R u101 Z1890 101),(R u120 Z2790 120),Z3988⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u100 100),(R Z4127 u60 60),(R (R Z191 u66 66) u100 100),(R (R Z191 u66 66) u100 100)⟩,(R u71 Z1174 71),Z2236,(R u57 Z3112 57)⟩,⟨Z522,(R Z1441 u90 90),(R u43 Z2383 43),Z3449⟩,⟨Z768,(R u64 Z1615 64),(R Z2618 u179 179),Z3927⟩,⟨Z950,(R u37 Z1915 37),(R u120 Z2834 120),Z4011⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4153,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u120 Z1217 120),(R u101 Z2304 101),(R u64 Z3172 64)⟩,⟨(R u74 Z584 74),(R u94 Z1535 94),(R u64 Z2438 64),Z3663⟩,⟨Z794,(R u101 (R u65 Z1703 65) 101),(R u120 Z2678 120),Z3946⟩,⟨(R u82 Z999 82),(R u101 (R u71 Z1999 71) 101),(R (R u120 Z2907 120) u128 128),Z4048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4073,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1072 u69 69),(R u121 Z2109 121),(R u121 Z2941 121)⟩,⟨Z386,(R Z1282 u90 90),Z2343,(R (R Z3262 u123 123) u128 128)⟩,⟨(R (R (R Z675 u10 10) u30 30) u142 142),Z1563,(R u57 Z2493 57),Z3854⟩,⟨(R u65 Z849 65),(R u36 Z1828 36),Z2762,Z3973⟩⟩,⟨⟨⟨Z141,Z4100,Z141,Z141⟩,(R u7 Z1139 7),(R (R u43 Z2191 43) u171 171),(R u57 (R u43 Z3015 43) 57)⟩,⟨(R (R u74 (R Z492 u66 66) 74) u90 90),(R Z1392 u123 123),Z2368,Z3372⟩,⟨(R u71 Z740 71),Z1585,(R (R (R Z2563 u18 18) u58 58) u178 178),Z3907⟩,⟨Z922,(R u101 Z1896 101),(R u120 Z2794 120),Z3993⟩⟩,⟨⟨⟨Z265,Z4131,Z265,Z265⟩,Z1183,Z2262,(R u121 Z3132 121)⟩,⟨(R Z545 u107 107),Z1462,Z2392,Z3505⟩,⟨Z773,(R u94 Z1633 94),(R Z2642 u123 123),(R Z3933 u60 60)⟩,⟨Z964,(R u101 Z1934 101),Z2843,Z4016⟩⟩,⟨⟨⟨(R u71 Z332 71),(R Z4159 u60 60),(R u71 Z332 71),(R u71 Z332 71)⟩,Z1225,(R u101 Z2313 101),(R u94 Z3202 94)⟩,⟨Z597,(R u94 Z1542 94),(R u64 Z2451 64),Z3670⟩,⟨Z799,(R u36 Z1724 36),(R u120 Z2686 120),Z3951⟩,⟨(R u82 Z1007 82),Z2026,(R u57 Z2919 57),Z4052⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4078,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1092,(R (R Z2138 u58 58) u170 170),(R (R u121 Z2945 121) u123 123)⟩,⟨(R u74 (R u65 Z415 65) 74),(R (R Z1363 u28 28) u155 155),Z2347,(R u64 Z3280 64)⟩,⟨(R u94 (R u74 Z695 74) 94),Z1568,(R u57 Z2506 57),Z3889⟩,⟨(R u65 Z856 65),(R (R u36 Z1839 36) u164 164),Z2773,Z3978⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4115,(R u36 Z157 36),(R u36 Z157 36)⟩,(R u7 Z1148 7),Z2223,(R (R Z3099 u123 123) u128 128)⟩,⟨(R u43 Z497 43),Z1427,Z2372,Z3385⟩,⟨(R u71 Z748 71),Z1592,Z2568,Z3913⟩,⟨Z935,(R u101 (R Z1904 u69 69) 101),Z2799,Z3998⟩⟩,⟨⟨⟨Z287,(R Z4137 u60 60),Z287,Z287⟩,Z1194,(R (R Z2271 u100 100) u107 107),(R u121 Z3142 121)⟩,⟨(R (R (R Z570 u10 10) u28 28) u140 140),(R Z1473 u157 157),Z2406,Z3524⟩,⟨Z777,(R u94 Z1644 94),Z2647,Z3937⟩,⟨Z980,(R u101 Z1940 101),(R u120 Z2886 120),Z4037⟩⟩,⟨⟨⟨(R u7 Z336 7),(R Z4166 u60 60),(R u7 Z336 7),(R u7 Z336 7)⟩,Z1229,(R u101 Z2322 101),(R u64 Z3218 64)⟩,⟨Z605,(R u94 (R Z1549 u90 90) 94),Z2466,Z3752⟩,⟨Z803,(R u36 Z1728 36),Z2700,(R Z3957 u60 60)⟩,⟨Z1021,Z2052,(R u57 Z2923 57),Z4058⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4090,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R (R Z1102 u18 18) u30 30) u150 150),(R (R (R Z2143 u10 10) u58 58) u170 170),(R u121 Z2977 121)⟩,⟨(R u65 Z431 65),Z1369,Z2353,Z3319⟩,⟨(R u7 Z713 7),Z1577,(R u121 Z2523 121),Z3897⟩,⟨(R u82 Z903 82),(R (R u36 Z1844 36) u164 164),(R u120 Z2781 120),Z3983⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4121,(R u36 Z161 36),(R u36 Z161 36)⟩,(R u71 Z1165 71),(R u43 (R u36 Z2228 36) 43),(R (R Z3103 u123 123) u128 128)⟩,⟨(R u43 Z506 43),Z1437,Z2378,Z3425⟩,⟨Z758,Z1598,Z2604,Z3921⟩,⟨Z943,(R u37 Z1910 37),Z2824,Z4004⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4148,(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z1206 u56 56),(R u37 Z2278 37),(R u121 Z3150 121)⟩,⟨(R u74 Z574 74),(R u94 Z1528 94),Z2424,Z3610⟩,⟨Z787,(R u37 (R u1 Z1677 1) 37),(R u36 Z2663 36),Z3941⟩,⟨(R (R Z995 u28 28) u148 148),(R u37 (R u7 Z1973 7) 37),(R u120 Z2892 120),Z4043⟩⟩,⟨⟨(R u7 Z342 7),(R u57 (R u26 Z1244 26) 57),Z2332,(R Z3237 u191 191)⟩,⟨(R Z625 u5 5),Z1554,Z2479,Z3757⟩,⟨(R u1 Z823 1),Z1755,(R u37 Z2719 37),Z3961⟩,⟨Z1028,Z2064,(R u57 Z2928 57),Z4063⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4069,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1053,(R u57 (R u43 Z2080 43) 57),(R u121 Z2934 121)⟩,⟨(R u71 Z368 71),(R u121 Z1276 121),Z2340,(R (R Z3258 u123 123) u128 128)⟩,⟨Z656,Z1559,(R Z2487 u128 128),Z3823⟩,⟨(R u82 (R u65 Z843 65) 82),(R (R Z1813 u100 100) u107 107),Z2753,Z3967⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4097 u60 60),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u7 Z1132 7),(R u74 Z2158 74),(R u57 Z3012 57)⟩,⟨(R (R u74 (R Z487 u66 66) 74) u90 90),(R Z1389 u123 123),Z2365,Z3325⟩,⟨(R Z728 u143 143),Z1582,Z2541,Z3902⟩,⟨Z917,(R u101 Z1891 101),(R u120 Z2791 120),Z3989⟩⟩,⟨⟨⟨Z258,Z4128,Z258,Z258⟩,(R u71 Z1175 71),(R u36 Z2238 36),(R u57 Z3118 57)⟩,⟨Z525,(R Z1444 u90 90),Z2385,Z3469⟩,⟨Z769,(R u64 Z1616 64),(R Z2619 u179 179),Z3928⟩,⟨Z952,(R Z1931 u166 166),(R u120 Z2837 120),Z4012⟩⟩,⟨⟨⟨(R u71 Z328 71),(R Z4155 u60 60),(R u71 Z328 71),(R u71 Z328 71)⟩,(R u120 Z1221 120),(R u101 Z2307 101),(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨(R u74 Z587 74),(R u94 Z1536 94),Z2439,Z3665⟩,⟨Z796,(R u101 (R u65 Z1704 65) 101),(R u120 Z2680 120),Z3947⟩,⟨(R u82 Z1000 82),(R u101 (R u71 Z2000 71) 101),(R (R u120 Z2909 120) u128 128),Z4049⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4074,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1076,(R Z2112 u107 107),(R u121 Z2942 121)⟩,⟨Z387,Z1341,Z2344,(R u64 Z3267 64)⟩,⟨(R (R (R Z677 u10 10) u30 30) u142 142),Z1564,(R u57 Z2497 57),Z3866⟩,⟨(R u65 Z851 65),(R u36 Z1832 36),Z2770,Z3974⟩⟩,⟨⟨⟨Z153,Z4101,Z153,Z153⟩,(R u7 Z1141 7),(R (R u43 Z2193 43) u171 171),Z3093⟩,⟨Z493,(R Z1393 u123 123),Z2369,Z3373⟩,⟨(R u71 Z742 71),Z1586,(R (R (R Z2565 u18 18) u58 58) u178 178),Z3908⟩,⟨Z924,(R u101 Z1898 101),(R u120 Z2795 120),Z3994⟩⟩,⟨⟨⟨Z267,Z4133,Z267,Z267⟩,Z1184,Z2265,(R u121 Z3136 121)⟩,⟨Z546,(R (R Z1469 u30 30) u157 157),(R u43 Z2394 43),Z3506⟩,⟨Z774,(R u94 Z1634 94),(R Z2644 u123 123),(R Z3934 u60 60)⟩,⟨Z966,(R u101 Z1936 101),Z2847,Z4034⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4160,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u120 Z1226 120),(R u101 Z2316 101),(R u94 Z3204 94)⟩,⟨Z599,(R u94 Z1546 94),(R Z2457 u176 176),Z3689⟩,⟨Z800,(R u36 Z1725 36),Z2688,Z3953⟩,⟨(R u82 Z1009 82),(R u36 Z2029 36),(R u57 Z2920 57),Z4054⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4085,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R (R Z1098 u18 18) u30 30) u150 150),(R (R (R Z2140 u10 10) u58 58) u170 170),(R u121 Z2973 121)⟩,⟨(R u74 (R u65 Z421 65) 74),(R (R Z1364 u28 28) u155 155),Z2348,(R u64 (R (R Z3289 u56 56) u60 60) 64)⟩,⟨(R u94 (R u74 Z697 74) 94),Z1569,Z2511,Z3890⟩,⟨(R u82 Z891 82),(R (R u36 Z1840 36) u164 164),(R Z2776 u56 56),Z3979⟩⟩,⟨⟨⟨Z158,Z4118,Z158,Z158⟩,(R u7 Z1149 7),(R u43 Z2224 43),(R (R Z3100 u123 123) u128 128)⟩,⟨Z499,Z1428,Z2374,Z3386⟩,⟨(R u71 Z749 71),Z1594,(R u82 Z2583 82),Z3914⟩,⟨Z938,Z1905,Z2804,Z4000⟩⟩,⟨⟨⟨Z288,Z4138,Z288,Z288⟩,Z1196,(R (R Z2273 u100 100) u107 107),(R u121 Z3143 121)⟩,⟨(R (R Z571 u28 28) u140 140),(R u94 Z1475 94),Z2411,Z3545⟩,⟨Z778,(R Z1657 u128 128),(R u36 Z2650 36),Z3938⟩,⟨(R (R (R Z991 u18 18) u28 28) u148 148),Z1957,(R u120 Z2888 120),Z4039⟩⟩,⟨⟨⟨(R u7 Z337 7),Z4167,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1235,Z2325,(R u64 Z3219 64)⟩,⟨Z606,(R u94 (R Z1551 u90 90) 94),Z2468,Z3753⟩,⟨Z804,Z1729,(R u37 Z2703 37),Z3958⟩,⟨Z1023,(R u120 Z2053 120),(R u57 Z2924 57),Z4059⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4091,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u94 (R u82 Z1107 82) 94),(R u74 Z2147 74),(R u121 Z2978 121)⟩,⟨(R u74 Z467 74),Z1372,Z2356,Z3321⟩,⟨(R u7 Z716 7),Z1578,(R u121 Z2525 121),Z3898⟩,⟨(R (R u82 (R Z911 u66 66) 82) u90 90),(R u37 Z1875 37),(R u120 Z2783 120),Z3984⟩⟩,⟨⟨⟨Z184,Z4122,Z184,Z184⟩,(R u71 Z1167 71),(R u43 Z2230 43),Z3105⟩,⟨(R u43 Z509 43),Z1438,Z2380,Z3427⟩,⟨Z759,Z1600,Z2614,Z3922⟩,⟨Z945,(R u37 Z1911 37),(R Z2829 u56 56),Z4007⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z4150 u60 60),(R u71 Z320 71),(R u71 Z320 71)⟩,(R u120 Z1212 120),(R u37 Z2285 37),Z3158⟩,⟨(R u74 Z576 74),(R u94 Z1529 94),(R Z2430 u107 107),Z3611⟩,⟨Z788,(R u37 (R u1 Z1678 1) 37),(R u120 Z2674 120),Z3943⟩,⟨(R (R (R Z996 u18 18) u28 28) u148 148),(R u37 (R u7 Z1974 7) 37),(R u120 Z2897 120),Z4044⟩⟩,⟨⟨(R u7 Z343 7),(R u57 (R u26 Z1245 26) 57),Z2333,Z3251⟩,⟨Z638,Z1555,(R Z2482 u128 128),Z3769⟩,⟨(R u1 Z827 1),(R (R Z1760 u66 66) u100 100),(R u101 Z2729 101),Z3963⟩,⟨Z1030,(R u57 (R u43 Z2067 43) 57),(R (R (R u57 Z2929 57) u58 58) u185 185),Z4064⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4070,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1056,(R u121 Z2096 121),(R u121 Z2939 121)⟩,⟨(R u71 Z369 71),(R u121 Z1277 121),Z2341,(R (R Z3259 u123 123) u128 128)⟩,⟨Z667,Z1560,Z2488,Z3824⟩,⟨(R u82 (R u65 Z845 65) 82),(R u36 Z1821 36),Z2758,Z3970⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4098 u60 60),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u7 Z1135 7),Z2164,(R u57 (R u43 Z3013 43) 57)⟩,⟨(R (R u74 (R Z490 u66 66) 74) u90 90),(R Z1390 u123 123),Z2366,Z3327⟩,⟨(R u71 Z736 71),Z1583,Z2547,Z3905⟩,⟨Z919,(R u101 Z1892 101),(R u120 Z2792 120),Z3990⟩⟩,⟨⟨⟨Z261,Z4129,Z261,Z261⟩,Z1177,(R u36 Z2241 36),(R u57 Z3123 57)⟩,⟨Z531,(R Z1446 u90 90),(R u43 Z2388 43),Z3500⟩,⟨Z770,(R u64 Z1626 64),Z2627,Z3929⟩,⟨Z958,(R u101 Z1932 101),(R u120 Z2839 120),(R Z4014 u60 60)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4156,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u120 Z1223 120),(R u101 Z2310 101),(R u94 Z3193 94)⟩,⟨(R u74 Z588 74),(R u94 Z1540 94),(R u64 Z2443 64),Z3666⟩,⟨Z797,Z1712,Z2682,Z3949⟩,⟨Z1001,Z2011,(R (R u120 Z2910 120) u128 128),Z4050⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4076 u60 60),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1079,Z2117,(R u121 Z2943 121)⟩,⟨(R u1 Z398 1),Z1358,Z2345,(R u64 Z3268 64)⟩,⟨(R (R (R Z678 u10 10) u30 30) u142 142),Z1565,(R u57 Z2499 57),Z3868⟩,⟨(R u65 Z853 65),(R u36 Z1833 36),Z2771,Z3975⟩⟩,⟨⟨⟨(R u36 Z154 36),Z4102,(R u36 Z154 36),(R u36 Z154 36)⟩,(R u7 Z1143 7),(R (R u43 Z2194 43) u171 171),Z3094⟩,⟨Z494,Z1425,Z2370,Z3382⟩,⟨(R u71 Z745 71),Z1588,(R (R (R Z2566 u18 18) u58 58) u178 178),Z3909⟩,⟨Z926,(R u101 Z1899 101),Z2796,(R Z3996 u60 60)⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4134,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1187,Z2268,(R u121 Z3137 121)⟩,⟨(R (R (R Z567 u10 10) u28 28) u140 140),(R (R Z1470 u30 30) u157 157),(R u43 Z2395 43),Z3519⟩,⟨Z775,(R u94 Z1635 94),(R Z2645 u123 123),Z3935⟩,⟨Z969,(R u101 Z1937 101),Z2850,Z4035⟩⟩,⟨⟨⟨Z334,Z4161,Z334,Z334⟩,(R u120 Z1227 120),(R u101 Z2317 101),(R Z3205 u128 128)⟩,⟨Z600,(R u94 (R Z1547 u90 90) 94),Z2462,Z3746⟩,⟨Z801,(R u36 Z1726 36),(R u120 Z2691 120),Z3954⟩,⟨(R u82 Z1010 82),(R Z2035 u56 56),(R u57 Z2921 57),Z4055⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z61 u10 10) u18 18) u130 130),Z4086,(R (R (R Z61 u10 10) u18 18) u130 130),(R (R (R Z61 u10 10) u18 18) u130 130)⟩,(R (R Z1100 u30 30) u150 150),(R (R (R Z2141 u10 10) u58 58) u170 170),(R u121 Z2974 121)⟩,⟨(R u74 (R u65 Z422 65) 74),(R (R Z1365 u28 28) u155 155),Z2349,(R u64 (R (R Z3290 u56 56) u60 60) 64)⟩,⟨(R u7 Z707 7),Z1571,(R u121 Z2516 121),Z3895⟩,⟨(R u82 Z894 82),(R (R u36 Z1842 36) u164 164),(R Z2777 u56 56),Z3980⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4119,(R u36 Z159 36),(R u36 Z159 36)⟩,(R Z1151 u151 151),(R u43 (R u36 Z2225 36) 43),(R (R Z3101 u123 123) u128 128)⟩,⟨(R u43 Z500 43),Z1429,Z2375,Z3388⟩,⟨(R u71 Z751 71),Z1595,Z2588,Z3919⟩,⟨Z940,(R u37 Z1906 37),Z2806,Z4002⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4139,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,Z1199,(R (R Z2274 u100 100) u107 107),(R u121 Z3144 121)⟩,⟨(R (R (R Z572 u10 10) u28 28) u140 140),(R u94 Z1476 94),Z2412,Z3550⟩,⟨Z780,(R u37 (R u1 Z1666 1) 37),Z2651,Z3939⟩,⟨(R (R (R Z992 u18 18) u28 28) u148 148),(R u37 (R u7 Z1962 7) 37),(R u120 Z2889 120),Z4040⟩⟩,⟨⟨(R u7 Z339 7),(R u57 (R u26 Z1239 26) 57),Z2329,(R u64 Z3221 64)⟩,⟨Z609,(R u94 (R Z1552 u90 90) 94),Z2470,Z3754⟩,⟨Z806,Z1730,(R u37 Z2710 37),Z3959⟩,⟨Z1025,(R u120 Z2057 120),(R u57 Z2926 57),Z4060⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4092,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u94 (R u82 Z1113 82) 94),(R u74 Z2150 74),(R u121 Z2980 121)⟩,⟨(R u74 Z470 74),Z1375,Z2358,Z3322⟩,⟨(R u7 Z722 7),Z1579,(R u121 Z2529 121),Z3899⟩,⟨(R (R u82 (R Z914 u66 66) 82) u90 90),(R u37 (R Z1888 u5 5) 37),Z2784,Z3985⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u100 100),Z4123,(R (R Z189 u66 66) u100 100),(R (R Z189 u66 66) u100 100)⟩,(R u71 Z1169 71),(R u43 (R u36 Z2232 36) 43),(R u57 Z3106 57)⟩,⟨(R u43 Z512 43),Z1439,Z2381,Z3443⟩,⟨Z764,Z1605,(R Z2615 u179 179),Z3925⟩,⟨Z947,(R u37 Z1912 37),(R Z2830 u56 56),Z4008⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4151,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1213,(R u37 Z2290 37),(R u64 Z3161 64)⟩,⟨Z579,(R u94 Z1530 94),(R Z2434 u107 107),Z3613⟩,⟨Z790,(R u101 (R u65 Z1692 65) 101),Z2675,Z3944⟩,⟨(R u82 Z997 82),(R u101 (R u71 Z1988 71) 101),(R u120 Z2904 120),Z4045⟩⟩,⟨⟨(R Z360 u136 136),(R u57 Z1248 57),Z2335,Z3252⟩,⟨Z641,Z1556,(R Z2484 u128 128),Z3771⟩,⟨(R u1 Z830 1),(R (R Z1761 u66 66) u100 100),(R u101 Z2734 101),Z3964⟩,⟨Z1032,(R u57 Z2070 57),(R u121 Z2931 121),Z4065⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4072,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1070 u69 69),(R u121 Z2100 121),(R u121 Z2940 121)⟩,⟨(R u71 Z370 71),(R u121 Z1280 121),Z2342,(R (R Z3260 u123 123) u128 128)⟩,⟨(R (R (R Z673 u10 10) u30 30) u142 142),Z1562,(R u57 Z2490 57),Z3825⟩,⟨(R u82 (R u65 Z847 65) 82),(R u36 Z1822 36),Z2760,Z3971⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4099,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1137 7),(R u43 Z2180 43),(R u57 Z3014 57)⟩,⟨(R (R u74 (R Z491 u66 66) 74) u90 90),(R Z1391 u123 123),Z2367,Z3328⟩,⟨(R u71 Z739 71),Z1584,(R (R Z2562 u58 58) u178 178),Z3906⟩,⟨Z921,(R u101 Z1895 101),(R u120 Z2793 120),Z3992⟩⟩,⟨⟨⟨Z264,Z4130,Z264,Z264⟩,Z1182,Z2261,(R u57 Z3124 57)⟩,⟨(R Z541 u107 107),Z1447,(R u43 Z2389 43),Z3501⟩,⟨Z771,(R (R (R Z1627 u28 28) u30 30) u160 160),(R Z2641 u123 123),Z3930⟩,⟨Z961,(R u101 Z1933 101),(R u120 Z2841 120),Z4015⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4157,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u120 Z1224 120),(R u101 Z2311 101),(R u94 Z3194 94)⟩,⟨Z590,(R u94 Z1541 94),(R u64 Z2445 64),Z3668⟩,⟨Z798,(R u36 Z1723 36),(R u120 Z2684 120),Z3950⟩,⟨Z1005,(R u36 Z2022 36),(R (R u120 Z2911 120) u128 128),Z4051⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z4077,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,Z1080,Z2119,(R u121 Z2944 121)⟩,⟨(R (R Z410 u10 10) u137 137),Z1361,Z2346,(R u64 Z3274 64)⟩,⟨(R u94 (R u74 Z690 74) 94),Z1566,(R u57 Z2503 57),Z3888⟩,⟨(R u65 Z854 65),(R u36 Z1834 36),Z2772,(R Z3977 u60 60)⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4114,(R u36 Z156 36),(R u36 Z156 36)⟩,(R u7 Z1146 7),(R (R u43 Z2195 43) u171 171),Z3098⟩,⟨Z496,Z1426,Z2371,Z3384⟩,⟨(R u71 Z746 71),Z1589,(R (R (R Z2567 u18 18) u58 58) u178 178),Z3910⟩,⟨Z932,(R u101 Z1901 101),Z2797,Z3997⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4135,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1193,(R (R Z2270 u100 100) u107 107),(R u121 Z3138 121)⟩,⟨(R (R (R Z569 u10 10) u28 28) u140 140),(R (R Z1472 u30 30) u157 157),(R u43 Z2401 43),Z3521⟩,⟨Z776,(R u94 Z1643 94),(R Z2646 u123 123),Z3936⟩,⟨Z970,(R u101 Z1939 101),Z2858,Z4036⟩⟩,⟨⟨⟨(R u7 Z335 7),(R Z4165 u60 60),(R u7 Z335 7),(R u7 Z335 7)⟩,(R u120 Z1228 120),(R u101 Z2320 101),Z3211⟩,⟨Z602,(R u94 (R Z1548 u90 90) 94),Z2463,Z3749⟩,⟨Z802,(R u36 Z1727 36),(R Z2697 u100 100),Z3955⟩,⟨(R u82 Z1011 82),(R u120 Z2051 120),(R u57 Z2922 57),Z4056⟩⟩⟩,⟨⟨⟨⟨Z88,Z4089,Z88,Z88⟩,(R (R (R Z1101 u18 18) u30 30) u150 150),(R (R (R Z2142 u10 10) u58 58) u170 170),(R u121 Z2975 121)⟩,⟨(R u65 Z424 65),Z1368,Z2351,Z3318⟩,⟨(R u7 Z710 7),Z1572,(R u121 Z2519 121),Z3896⟩,⟨(R u82 Z897 82),(R (R u36 Z1843 36) u164 164),(R u120 Z2780 120),Z3982⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4120,(R u36 Z160 36),(R u36 Z160 36)⟩,(R u71 Z1163 71),(R u43 Z2227 43),(R Z3102 u123 123)⟩,⟨(R u43 Z503 43),Z1430,Z2377,Z3390⟩,⟨Z754,Z1597,Z2594,Z3920⟩,⟨Z942,(R u37 Z1908 37),Z2817,Z4003⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4147,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z1205 u56 56),Z2276,(R u121 Z3149 121)⟩,⟨(R u74 Z573 74),Z1499,Z2418,Z3608⟩,⟨Z782,(R u37 (R u1 Z1672 1) 37),(R u36 Z2657 36),Z3940⟩,⟨(R (R (R Z994 u18 18) u28 28) u148 148),(R u37 (R u7 Z1971 7) 37),(R u120 Z2891 120),Z4041⟩⟩,⟨⟨(R u7 Z340 7),(R u57 (R u26 Z1242 26) 57),Z2330,Z3231⟩,⟨(R Z621 u5 5),Z1553,Z2472,Z3756⟩,⟨Z811,Z1732,(R u37 Z2716 37),Z3960⟩,⟨Z1027,(R Z2059 u100 100),(R u57 Z2927 57),(R Z4062 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4093,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u94 (R u82 Z1119 82) 94),Z2154,(R u57 Z3010 57)⟩,⟨(R u74 Z473 74),Z1378,Z2359,Z3323⟩,⟨(R u7 Z723 7),Z1580,(R u121 Z2532 121),Z3900⟩,⟨(R (R u82 (R Z915 u66 66) 82) u90 90),(R u101 Z1889 101),Z2788,Z3986⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u100 100),(R Z4126 u60 60),(R (R Z190 u66 66) u100 100),(R (R Z190 u66 66) u100 100)⟩,(R u71 Z1172 71),(R u36 Z2234 36),(R u57 Z3110 57)⟩,⟨Z514,Z1440,Z2382,Z3446⟩,⟨Z765,Z1606,(R Z2616 u179 179),Z3926⟩,⟨Z948,(R u37 Z1913 37),(R u120 Z2833 120),Z4010⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4152,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u120 Z1215 120),(R Z2299 u173 173),Z3166⟩,⟨Z581,(R u94 Z1534 94),Z2435,Z3661⟩,⟨Z791,(R u101 (R u65 Z1698 65) 101),Z2677,Z3945⟩,⟨(R u82 Z998 82),(R u101 (R u71 Z1997 71) 101),(R (R u120 Z2906 120) u128 128),(R Z4047 u60 60)⟩⟩,⟨⟨(R u71 Z365 71),(R u57 Z1253 57),Z2336,Z3253⟩,⟨Z652,Z1557,(R Z2485 u128 128),Z3816⟩,⟨(R (R Z833 u18 18) u145 145),Z1765,(R u101 Z2742 101),Z3965⟩,⟨Z1038,(R u57 Z2074 57),(R u121 Z2932 121),Z4066⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2486715 ok2486715)
