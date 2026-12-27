import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1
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
private def s2475751 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 105565330604086) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 15906218125) (lf 999917878962077846) (lf 115457101795695841518534718)) (node (node (lf 10109185075051814371347) (lf 17047347326) (lf 10109185075051814371347) (lf 10109185075051814371347)) (lf 11437260579116744491030) (lf 123710025162911) (lf 3309867)) (node (lf 1286173) (lf 140200686117023) (lf 7047274597) (lf 3211631)) (node (lf 15235080355) (lf 1679437) (lf 130857723101360) (lf 116558433779736))) (node (node (node (lf 1237127) (lf 13893058618) (lf 1237127) (lf 1237127)) (lf 12819226791) (lf 14832853203) (lf 1729451534465105984)) (node (node (lf 17044108140563) (lf 126459138850916) (lf 17044108140563) (lf 17044108140563)) (lf 106115288719513) (lf 123709890896033) (lf 3440955)) (node (lf 4228112407) (lf 106115691389089) (lf 7449960547) (lf 3187075)) (node (lf 56628540153895) (lf 909391) (lf 2007251) (lf 125354795368476))) (node (node (node (lf 24740957888517) (lf 126456722931776) (lf 24740957888517) (lf 24740957888517)) (lf 11879686313) (lf 123709890978005) (lf 3195149)) (node (lf 118208171532435) (lf 16980074653) (lf 15772475619) (lf 3342667)) (node (lf 18143888220177) (lf 6778626117) (lf 15906726061) (lf 1105972)) (node (lf 1384489) (lf 14430150867) (lf 8523800663) (lf 125355600674856))) (node (node (node (lf 927837191354318982) (lf 16913031292) (lf 927837191354318982) (lf 927837191354318982)) (lf 3959840787) (lf 9298167940976811344076) (lf 3490073)) (node (lf 14563877001) (lf 69823216705591) (lf 108203214782563847118798918) (lf 3244383)) (node (lf 123705863905425) (lf 1477237857751449668) (lf 17114718443) (lf 15033491552)) (node (lf 32438747504683) (lf 14564368581) (lf 16980599003) (lf 139649520484396)))) (node (node (node (node (lf 1597587) (lf 13893025846) (lf 1597587) (lf 1597587)) (lf 3288719399) (lf 123709622509721) (lf 140203773386943)) (node (node (lf 10403111059) (lf 126458065109076) (lf 10403111059) (lf 10403111059)) (lf 11437512784544503480342) (lf 140202699579551) (lf 3375413)) (node (lf 1279072873855819788) (lf 140200551833775) (lf 7047274537) (lf 3342703)) (node (lf 15369347235) (lf 14832771277) (lf 974947) (lf 126454038577176))) (node (node (node (lf 1140924421) (lf 125356808634426) (lf 1140924421) (lf 1140924421)) (lf 26941189365801) (lf 14967070875) (lf 3252619)) (node (node (lf 47830836387863) (lf 139653412798566) (lf 47830836387863) (lf 47830836387863)) (lf 105565532782744) (lf 1013431976714698912) (lf 3375425)) (node (lf 12819112095) (lf 106115288670369) (lf 16040943787) (lf 3441021)) (node (lf 88858040197222780681601030) (lf 1958095) (lf 2056371) (lf 94569274638376))) (node (node (node (lf 112711552868493) (lf 1597519) (lf 112711552868493) (lf 112711552868493)) (lf 106114751733905) (lf 121510733455517) (lf 3244303)) (node (lf 7895918115861830975622) (lf 16979959965) (lf 57731139264581) (lf 3424597)) (node (lf 87046201075363972919820304) (lf 46734412128261) (lf 15906676941) (lf 12483354682)) (node (lf 1333122667058085896) (lf 14430134419) (lf 7986667575) (lf 11543150636))) (node (node (node (lf 3288473609) (lf 14228774996) (lf 3288473609) (lf 3288473609)) (lf 12550824099) (lf 9298154428528259072156) (lf 3391773)) (node (lf 1269787) (lf 69823216672799) (lf 108203214782563297027211302) (lf 3514795)) (node (lf 8264866511433774596240) (lf 745549) (lf 17114718383) (lf 16912539772)) (node (lf 10994736874783114616866) (lf 52232641470487) (lf 17114816699) (lf 548916)))) (node (node (node (node (lf 4630585349) (lf 125356540198966) (lf 4630585349) (lf 4630585349)) (lf 4228243495) (lf 123159866687640) (lf 140203706269886)) (node (node (lf 14295441555) (lf 125358687682646) (lf 14295441555) (lf 14295441555)) (lf 105015642742935) (lf 1843297) (lf 3506485)) (node (lf 1286285) (lf 9371806279240076607646) (lf 860201) (lf 3252619)) (node (lf 15302230178) (lf 15906611405) (lf 1007699) (lf 94568469331996))) (node (node (node (lf 22541666230281) (lf 12885450816) (lf 22541666230281) (lf 22541666230281)) (lf 11215908654132681342992) (lf 51133398294557) (lf 3391749)) (node (lf 84022336846697872777953286) (lf 11585104749883086422042) (lf 6913040483) (lf 3547567)) (node (lf 14966579355) (lf 680003) (lf 59930565189677) (lf 3383707)) (node (lf 100617059377319) (lf 123709085556881) (lf 16980549861) (lf 105564391079976))) (node (node (node (lf 1187975) (lf 14362894422) (lf 1187975) (lf 1187975)) (lf 7084346957107568115856) (lf 123709890928797) (lf 3490067)) (node (lf 153933305790472) (lf 138550948757660) (lf 1603338648727339076) (lf 3359063)) (node (lf 123705863954585) (lf 1630279) (lf 15906480301) (lf 1597575)) (node (lf 11342766217) (lf 1531274456545771588) (lf 8389615723) (lf 13087637548))) (node (node (node (lf 11879456905) (lf 15034081376) (lf 11879456905) (lf 11879456905)) (lf 20669964338) (lf 69825498701855) (lf 3359011)) (node (lf 10404368998033204142098) (lf 106115691405495) (lf 131407143297191) (lf 3457381)) (node (lf 2886000675) (lf 1794253) (lf 16040960233) (lf 94568200896536)) (node (lf 1417261) (lf 12618104422856248573974) (lf 1711436586065690716) (lf 14227767348)))) (node (node (node (node (lf 188423) (lf 105565599039546) (lf 188423) (lf 188423)) (lf 16040468655) (lf 6241869851) (lf 1040449)) (node (node (lf 14228324498) (lf 125359358771296) (lf 14228324498) (lf 14228324498)) (lf 828762948696850582) (lf 123710025212065) (lf 3473719)) (node (lf 2214846487) (lf 1441187619047604256) (lf 15638241449) (lf 3449251)) (node (lf 30239321546787) (lf 1695823) (lf 679987) (lf 13087506460))) (node (node (node (lf 83572548509830) (lf 116561118134336) (lf 83572548509830) (lf 83572548509830)) (lf 11879702697) (lf 68725987057693) (lf 3514795)) (node (lf 118207768879251) (lf 12953542829) (lf 106993846205060452603936802) (lf 3162443)) (node (lf 8191210140627843104918) (lf 1728707) (lf 68726792233005) (lf 10470088732)) (node (lf 127005875364007) (lf 1728595) (lf 1040503) (lf 13892911144))) (node (node (node (lf 1302663) (lf 15302418532) (lf 1302663) (lf 1302663)) (lf 3557187619) (lf 139103053717709) (lf 3326231)) (node (lf 10268893321) (lf 35738356211759) (lf 9003074085041039229124) (lf 3539287)) (node (lf 106113677893777) (lf 7047012421) (lf 1957999) (lf 14228185172)) (node (lf 15637815465) (lf 121510330785989) (lf 8255266875) (lf 123156845821996))) (node (node (node (lf 14027202705) (lf 15436734566) (lf 14027202705) (lf 14027202705)) (lf 2523189) (lf 123710025195735) (lf 3309863)) (node (lf 120407194820755) (lf 106115691372719) (lf 1071984270166769830) (lf 3424615)) (node (lf 1466531) (lf 1794243) (lf 16040730801) (lf 105563317338136)) (node (lf 1450157) (lf 122609976533143) (lf 1139548161054703836) (lf 15435874356))))) (node (node (node (node (node (lf 1204359) (lf 12214362166) (lf 1204359) (lf 1204359)) (lf 15906218125) (lf 999917328870719638) (lf 140204578824415)) (node (node (lf 1237139) (lf 117661971955796) (lf 1237139) (lf 1237139)) (lf 11437512784544503578662) (lf 140202833862815) (lf 3440941)) (node (lf 1279072873855819802) (lf 140200551866551) (lf 57731273498665) (lf 3244399)) (node (lf 12013887651) (lf 6241755205) (lf 130857454665904) (lf 117657945423896))) (node (node (node (lf 1368199) (lf 116560715481146) (lf 1368199) (lf 1368199)) (lf 16040452263) (lf 16846135515) (lf 3187075)) (node (node (lf 30238247673875) (lf 138553766936676) (lf 30238247673875) (lf 30238247673875)) (lf 101717107875993) (lf 123709622460577) (lf 3244351)) (node (lf 6375596055) (lf 12953526449) (lf 7181459499) (lf 3219847)) (node (lf 30239724199971) (lf 1712335) (lf 2007219) (lf 126454307012636))) (node (node (node (lf 42334217805837) (lf 138551351017536) (lf 42334217805837) (lf 42334217805837)) (lf 106114751766673) (lf 139103322218715) (lf 3244301)) (node (lf 118209782145171) (lf 12953428125) (lf 15504007331) (lf 3178833)) (node (lf 35736342732825) (lf 6778691653) (lf 139104127639781) (lf 12214255623)) (node (lf 57727649128457) (lf 14698586323) (lf 8523800631) (lf 126455112319016))) (node (node (node (lf 1187857) (lf 17046683715) (lf 1187857) (lf 1187857)) (lf 12550856883) (lf 8265136760400524181660) (lf 3522841)) (node (lf 119307817394313) (lf 69823216705583) (lf 108203214782563847118798886) (lf 3277151)) (node (lf 123708011454617) (lf 1477237857080344584) (lf 16040943791) (lf 15301927012)) (node (lf 32438613270563) (lf 14832804037) (lf 16980598971) (lf 12214255668)))) (node (node (node (node (lf 1597603) (lf 116560447045686) (lf 1597603) (lf 1597603)) (lf 7449485359) (lf 123709622493337) (lf 140204511707358)) (node (node (lf 12013723795) (lf 138552693194836) (lf 12013723795) (lf 12013723795)) (lf 105015777091751) (lf 8265145767599913156766) (lf 3391797)) (node (lf 10805813403) (lf 140200551833759) (lf 860261) (lf 3482023)) (node (lf 15369347241) (lf 15906513101) (lf 974931) (lf 138548666662936))) (node (node (node (lf 22541666164741) (lf 126456320278586) (lf 22541666164741) (lf 22541666164741)) (lf 35737416622125) (lf 9224371956933029675162) (lf 3260675)) (node (node (lf 47832447000599) (lf 139654889193596) (lf 47832447000599) (lf 47832447000599)) (lf 1531963) (lf 1013431976446263456) (lf 3408193)) (node (lf 14966595743) (lf 869299194036617376) (lf 9224444023324234498218) (lf 3473789)) (node (lf 88859811084653856798556166) (lf 1712209) (lf 1859763) (lf 11274715176))) (node (node (node (lf 94568470151309) (lf 14227767363) (lf 94568470151309) (lf 94568470151309)) (lf 12953460905) (lf 139103053766813) (lf 3260687)) (node (lf 7896026205551422750854) (lf 105565599924380) (lf 59930430971973) (lf 3473749)) (node (lf 106113677910173) (lf 125908377247941) (lf 15906676909) (lf 12885426183)) (node (lf 10920940892388331929608) (lf 14698569875) (lf 974953) (lf 100067101294636))) (node (node (node (lf 5435957257) (lf 14362001487) (lf 5435957257) (lf 5435957257)) (lf 12550824083) (lf 9298167940976408625308) (lf 3490077)) (node (lf 32437673631771) (lf 96114251527134608856825886) (lf 131407277777095) (lf 3228003)) (node (lf 8265006124671624773784) (lf 12175328519692063703106) (lf 140203773485287) (lf 17046683655)) (node (lf 129205167038635) (lf 12618104422856248672326) (lf 16846250171) (lf 1597492)))) (node (node (node (node (lf 1170973287317045253) (lf 126456051843126) (lf 1170973287317045253) (lf 1170973287317045253)) (lf 7449468967) (lf 123159866671256) (lf 1148555359906676926)) (node (node (lf 14295474323) (lf 126458199326806) (lf 14295474323) (lf 14295474323)) (lf 7010591510958326464662) (lf 53332690051105) (lf 3522869)) (node (lf 1810589) (lf 1581121) (lf 15638257893) (lf 3375481)) (node (lf 15302230184) (lf 14832738445) (lf 1007667) (lf 10469408796))) (node (node (node (lf 1677860873) (lf 13087801408) (lf 1677860873) (lf 1677860873)) (lf 106114751783085) (lf 68725718605853) (lf 3416479)) (node (lf 84023517438318590189256710) (lf 12819325099) (lf 7181475939) (lf 3457353)) (node (lf 12819095703) (lf 811075) (lf 68726792478765) (lf 3441023)) (node (lf 127005338443943) (lf 14027432081) (lf 16980549845) (lf 11274838056))) (node (node (node (lf 1302673) (lf 15033172035) (lf 1302673) (lf 1302673)) (lf 1466419) (lf 139103322218701) (lf 3211543)) (node (lf 1261025489527685128) (lf 138551351410844) (lf 1603340847951945796) (lf 3408215)) (node (lf 123708011454623) (lf 6912925767) (lf 139104127590605) (lf 1695751)) (node (lf 15637749927) (lf 186923151433810) (lf 8389615707) (lf 13892943916))) (node (node (node (lf 14026940553) (lf 15301640271) (lf 14026940553) (lf 14026940553)) (lf 20669964338) (lf 69825364418591) (lf 3457315)) (node (lf 10404369013426501148690) (lf 106115691405487) (lf 1071984270166999238) (lf 3506533)) (node (lf 10699552943005631823907) (lf 1925325) (lf 16040960209) (lf 10200973336)) (node (lf 1351139265060642858) (lf 119311441748167) (lf 16980599021) (lf 14362001460)))) (node (node (node (node (lf 319495) (lf 12482797626) (lf 319495) (lf 319495)) (lf 11745452199) (lf 6107586587) (lf 1024097)) (node (node (lf 14228357266) (lf 126458870415456) (lf 14228357266) (lf 14228357266)) (lf 855785096552431766) (lf 123710025179345) (lf 3506487)) (node (lf 4228128799) (lf 12953575609) (lf 128108541542568) (lf 3473785)) (node (lf 56627600613411) (lf 663631) (lf 13651140118577370775602) (lf 13892812828))) (node (node (node (lf 92368641532038) (lf 117660629778496) (lf 92368641532038) (lf 92368641532038)) (lf 12953460911) (lf 51132995575837) (lf 3522821)) (node (lf 100615985504407) (lf 12953542813) (lf 15504023779) (lf 3195211)) (node (lf 1318945) (lf 1859779) (lf 13429788191944845590604) (lf 11275395112)) (node (lf 6715398561535624495238) (lf 5839167571) (lf 974951) (lf 116559507521576))) (node (node (node (lf 1433735) (lf 15435874371) (lf 1433735) (lf 1433735)) (lf 3557187603) (lf 121510330736797) (lf 3375385)) (node (lf 14563877015) (lf 35738356211743) (lf 1892455) (lf 3359067)) (node (lf 123705863938193) (lf 4765294601) (lf 13503516619794991923246) (lf 14362001415)) (node (lf 8560118009301034123400) (lf 14832804051) (lf 8255135803) (lf 125355869110316))) (node (node (node (lf 7674638256168252833928) (lf 16912449615) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1499191) (lf 140202833862875) (lf 3326247)) (node (lf 120409073901723) (lf 106115691372703) (lf 1071983720075411622) (lf 3457383)) (node (lf 1859747) (lf 1925315) (lf 15906709713) (lf 13087473688)) (node (lf 11879686285) (lf 999917878962176198) (lf 2089087) (lf 16912449588))))) (node (node (node (node (node (lf 1335431) (lf 13087719478) (lf 1335431) (lf 1335431)) (lf 1433647) (lf 123709622509781) (lf 140204578824383)) (node (node (lf 1269907) (lf 123159530176596) (lf 1269907) (lf 1269907)) (lf 11437512784544503578646) (lf 140202699612375) (lf 3457325)) (node (lf 10478164982626875817996) (lf 140200551866543) (lf 860263) (lf 3285391)) (node (lf 11611218083) (lf 5167947789) (lf 129757943038128) (lf 123155503644696))) (node (node (node (lf 1630343) (lf 117660227125306) (lf 1630343) (lf 1630343)) (lf 16040583343) (lf 14967070931) (lf 3195139)) (node (node (lf 47830433718291) (lf 139653278580836) (lf 47830433718291) (lf 47830433718291)) (lf 106115288604825) (lf 1013431976714764496) (lf 3277119)) (node (lf 6375858207) (lf 12953526433) (lf 16040960235) (lf 3391869)) (node (lf 56628540137507) (lf 1695943) (lf 2056419) (lf 138548935098396))) (node (node (node (lf 9887797121270329483268) (lf 139650862661696) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12953460909) (lf 123709890977949) (lf 3162383)) (node (lf 118209782210711) (lf 16980123821) (lf 15772442787) (lf 3375445)) (node (lf 53328528777241) (lf 5704818693) (lf 130307900350637) (lf 12214919222)) (node (lf 1333091880732508168) (lf 14295916691) (lf 7986798679) (lf 138549740404776))) (node (node (node (lf 1140957193) (lf 17047249022) (lf 1140957193) (lf 1140957193)) (lf 12282388643) (lf 9298167940976811344028) (lf 3195163)) (node (lf 119309428007049) (lf 69823216705567) (lf 108203214755541699262988326) (lf 3293535)) (node (lf 123708011454609) (lf 1477237857751449608) (lf 17114718439) (lf 15436144742)) (node (lf 58827831877675) (lf 9003002018649834406084) (lf 17114816747) (lf 12482723892)))) (node (node (node (node (lf 106663500726406) (lf 117659958689846) (lf 106663500726406) (lf 106663500726406)) (lf 3154468903) (lf 123159866687700) (lf 140204511707326)) (node (node (lf 12013756563) (lf 139652204838996) (lf 12013756563) (lf 12013756563)) (lf 105015642841255) (lf 9371954918371161129118) (lf 3424565)) (node (lf 1286299) (lf 7084410014100092207262) (lf 7047258153) (lf 3359091)) (node (lf 11544101026) (lf 14832738501) (lf 974899) (lf 139648178307096))) (node (node (node (lf 1677795333) (lf 138550948364346) (lf 1677795333) (lf 1677795333)) (lf 35737416605737) (lf 1810525) (lf 3285391)) (node (lf 47832446984211) (lf 11585104751532957909034) (lf 1013430876934635680) (lf 3440961)) (node (lf 10671579287) (lf 1597507) (lf 1941613) (lf 3539325)) (node (lf 100616656707747) (lf 12396644407632502292496) (lf 1728691) (lf 100066832859176))) (node (node (node (lf 112161730035853) (lf 14228676692) (lf 112161730035853) (lf 112161730035853)) (lf 11879653521) (lf 123709890928845) (lf 3293455)) (node (lf 1253401) (lf 138551351525548) (lf 13134568226422340206660) (lf 3490133)) (node (lf 123705863954589) (lf 116561924366530) (lf 16980484301) (lf 12886007872)) (node (lf 1333122667527872520) (lf 8043744303020015894674) (lf 25233899624) (lf 102266124582956))) (node (node (node (lf 3288604689) (lf 14362992726) (lf 3288604689) (lf 3288604689)) (lf 837769598262853778) (lf 1826911) (lf 3522845)) (node (lf 32437539397651) (lf 96114251527134608588390430) (lf 131407277777063) (lf 3391845)) (node (lf 8265006124671490523280) (lf 1695949) (lf 140203773452463) (lf 17046757502)) (node (lf 837765199746654370) (lf 12618104422856248672278) (lf 16846119099) (lf 647220)))) (node (node (node (node (lf 1105927) (lf 138550679928886) (lf 1105927) (lf 1105927)) (lf 11879702695) (lf 1794139) (lf 1040509)) (node (node (lf 14295474329) (lf 138552827412566) (lf 14295474329) (lf 14295474329)) (lf 855785096552530086) (lf 123710025212121) (lf 3359031)) (node (lf 14832345229) (lf 4362592305) (lf 128108608659625) (lf 3408249)) (node (lf 1368103) (lf 15906480269) (lf 811091) (lf 100066027552796))) (node (node (node (lf 2751668233) (lf 12885549120) (lf 2751668233) (lf 2751668233)) (lf 11879702701) (lf 68725987057749) (lf 3449251)) (node (lf 84023517546408279781031942) (lf 12819325083) (lf 6778806307) (lf 3490121)) (node (lf 14966579351) (lf 1614019) (lf 68726792429613) (lf 3342721)) (node (lf 127005875314855) (lf 15101206673) (lf 16443547861) (lf 13087604776))) (node (node (node (lf 1433745) (lf 15033983072) (lf 1433745) (lf 1433745)) (lf 3691421747) (lf 123709890863261) (lf 3227927)) (node (lf 153933775577096) (lf 1564735) (lf 15906709733) (lf 3473751)) (node (lf 106113677893785) (lf 963883583311200390) (lf 130307497500845) (lf 1105999)) (node (lf 101716705222823) (lf 186922681647172) (lf 8389615675) (lf 116559775957036))) (node (node (node (lf 11879587985) (lf 15302516836) (lf 11879587985) (lf 11879587985)) (lf 20669964338) (lf 105784551419033653416149022) (lf 3522851)) (node (lf 120407194837147) (lf 106115691405471) (lf 1071984270166999206) (lf 3539301)) (node (lf 1368227) (lf 1794255) (lf 16040927441) (lf 100065759117336)) (node (lf 1351139265060642828) (lf 122610110881991) (lf 16980549869) (lf 15033172020)))) (node (node (node (node (lf 581639) (lf 13087752250) (lf 581639) (lf 581639)) (lf 12819226795) (lf 104576584825608357357961242) (lf 1024065)) (node (node (lf 14228357272) (lf 138553498501216) (lf 14228357272) (lf 14228357272)) (lf 855784546461073558) (lf 123710025113761) (lf 3522871)) (node (lf 2080595991) (lf 12953575601) (lf 1925227) (lf 3506553)) (node (lf 30239724216359) (lf 647239) (lf 2056437) (lf 117658213859356))) (node (node (node (lf 92369178402950) (lf 123158187999296) (lf 92369178402950) (lf 92369178402950)) (lf 106114751766697) (lf 68725718556701) (lf 3547567)) (node (lf 118208171548823) (lf 16980123835) (lf 15772459235) (lf 3244363)) (node (lf 18144022470681) (lf 1613893) (lf 15906726117) (lf 11543830572)) (node (lf 8486285992611741450374) (lf 6107603027) (lf 974935) (lf 117659019165736))) (node (node (node (lf 1433759) (lf 15436636262) (lf 1433759) (lf 1433759)) (lf 3959873587) (lf 139103053717661) (lf 3408153)) (node (lf 88520954929289) (lf 34638576148527) (lf 61029942616103) (lf 3277149)) (node (lf 123708011454621) (lf 7047012361) (lf 13503584176538449985582) (lf 14362402902)) (node (lf 1400875) (lf 134705007239381) (lf 17114833147) (lf 126455380754476))) (node (node (node (lf 1204243) (lf 16913129596) (lf 1204243) (lf 1204243)) (lf 30239992635415) (lf 123710025195679) (lf 3457321)) (node (lf 120409073868947) (lf 140200686117047) (lf 1908841) (lf 3539303)) (node (lf 11476983971) (lf 1925339) (lf 130857723298000) (lf 10201194520)) (node (lf 1417357) (lf 999917878962176150) (lf 8523735103) (lf 17046683700))))) (node (node (node (node (node (lf 1335443) (lf 12214460470) (lf 1335443) (lf 1335443)) (lf 3288719403) (lf 119311441764505) (lf 140204578693311)) (node (node (lf 1466515) (lf 125358553464916) (lf 1466515) (lf 1466515)) (lf 11437512780695877238806) (lf 140202699612319) (lf 3309873)) (node (lf 1279072873654468620) (lf 140200551866527) (lf 7047274537) (lf 3309935)) (node (lf 15369314467) (lf 14027432133) (lf 1007735) (lf 125354526933016))) (node (node (node (lf 1122313) (lf 123157785346106) (lf 1122313) (lf 1122313)) (lf 1450033) (lf 16846151899) (lf 3227907)) (node (node (lf 30238650343447) (lf 138553901154406) (lf 30238650343447) (lf 30238650343447)) (lf 101717040758936) (lf 1013431976714764448) (lf 3350935)) (node (lf 10805829783) (lf 12953460897) (lf 16846266603) (lf 3416479)) (node (lf 56628540203047) (lf 1827023) (lf 2056403) (lf 139648446742556))) (node (node (node (lf 112710479126669) (lf 1695811) (lf 112710479126669) (lf 112710479126669)) (lf 11879686289) (lf 139103053766869) (lf 3211535)) (node (lf 6715326495144419672198) (lf 16980123805) (lf 1876069) (lf 3391829)) (node (lf 53330676293657) (lf 6778560517) (lf 16980484325) (lf 12482723847)) (node (lf 1333122667527872550) (lf 14698602707) (lf 7986798647) (lf 139649252048936))) (node (node (node (lf 2214731785) (lf 14227767375) (lf 2214731785) (lf 2214731785)) (lf 12282388627) (lf 9298167940976811278492) (lf 3277083)) (node (lf 7969822190145161576584) (lf 69823216672815) (lf 108203214782563847118569510) (lf 3318163)) (node (lf 7084274890716363292816) (lf 1477237857751433224) (lf 16040911023) (lf 16912449543)) (node (lf 58827831894059) (lf 1761367) (lf 17114816731) (lf 12885426228)))) (node (node (node (node (lf 872488965) (lf 123157516910646) (lf 872488965) (lf 872488965)) (lf 4228243499) (lf 119311374647448) (lf 140204511576254)) (node (node (lf 10537345171) (lf 123159664394326) (lf 10537345171) (lf 10537345171)) (lf 105015642841239) (lf 9371950412022486253726) (lf 3473717)) (node (lf 1319069) (lf 9371810785588751483038) (lf 7047258153) (lf 3391859)) (node (lf 125355869667490) (lf 15906480325) (lf 1007715) (lf 92369446043676))) (node (node (node (lf 2751537157) (lf 139650460008506) (lf 2751537157) (lf 2751537157)) (lf 26941055115281) (lf 53332555817045) (lf 3350935)) (node (lf 47832447049751) (lf 11585104751532957909018) (lf 1859683) (lf 3522881)) (node (lf 12819095707) (lf 565315) (lf 68726792478821) (lf 3359103)) (node (lf 127004935774371) (lf 15101206733) (lf 1126034062429536434) (lf 102265856147496))) (node (node (node (lf 9961593105864873607174) (lf 14362001475) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12953460881) (lf 139103322218709) (lf 3326223)) (node (lf 153933775577110) (lf 138551351525532) (lf 1603340847951945826) (lf 3539285)) (node (lf 106113677910169) (lf 125358017388738) (lf 16980484269) (lf 1105987)) (node (lf 11879653543) (lf 1744981) (lf 2056315) (lf 105564659515436))) (node (node (node (lf 10805715085) (lf 15033172047) (lf 10805715085) (lf 10805715085)) (lf 20669964338) (lf 69825498701915) (lf 3178785)) (node (lf 50031738724379) (lf 96114251522628260181950494) (lf 128108608413863) (lf 3424613)) (node (lf 1335331) (lf 1679555) (lf 9372022478413690945710) (lf 92369177608216)) (node (lf 1053937981860438178) (lf 12618104419007622332438) (lf 2072701) (lf 1695796)))) (node (node (node (node (lf 73735) (lf 139650191573046) (lf 73735) (lf 73735)) (lf 12819243183) (lf 6376104027) (lf 1040481)) (node (node (lf 10470228114) (lf 139652339056726) (lf 10470228114) (lf 10470228114)) (lf 855785096552530070) (lf 123710025212113) (lf 3408183)) (node (lf 1302559) (lf 4362592289) (lf 15638257833) (lf 3424633)) (node (lf 25841275035683) (lf 8707854109071898083468) (lf 811059) (lf 105563585773596))) (node (node (node (lf 92919001391241) (lf 13893107776) (lf 92919001391241) (lf 92919001391241)) (lf 106114751783081) (lf 53332555767837) (lf 3482023)) (node (lf 100615582834835) (lf 9224227823600260169882) (lf 6913024035) (lf 3539273)) (node (lf 14966841503) (lf 1630403) (lf 59930162339885) (lf 10201653272)) (node (lf 127005875298467) (lf 1008921229322190992) (lf 138554908639444) (lf 11274936360))) (node (node (node (lf 1695889) (lf 15301640259) (lf 1695889) (lf 1695889)) (lf 3959857203) (lf 139103322218653) (lf 3277079)) (node (lf 10805780631) (lf 35738356244535) (lf 15906676933) (lf 3490135)) (node (lf 123705863938201) (lf 1035941177349128326) (lf 9298226494919463764140) (lf 1695879)) (node (lf 128105521160359) (lf 186923151433796) (lf 8523833403) (lf 117659287601196))) (node (node (node (lf 14027071633) (lf 15435874383) (lf 14027071633) (lf 14027071633)) (lf 20669964338) (lf 105785658228184424664121374) (lf 3227943)) (node (lf 120407060603027) (lf 140200686117051) (lf 1044962122311188646) (lf 3359079)) (node (lf 1400995) (lf 1925327) (lf 16040927409) (lf 102264782405656)) (node (lf 11879686315) (lf 122610110881943) (lf 16980484317) (lf 15301640244)))) (node (node (node (node (lf 1122439) (lf 12482895930) (lf 1122439) (lf 1122439)) (lf 16040452267) (lf 14967087323) (lf 794689)) (node (node (lf 1237015) (lf 139653010145376) (lf 1237015) (lf 1237015)) (lf 106115288719529) (lf 123709890961617) (lf 3359035)) (node (lf 4228112411) (lf 12953575585) (lf 7449976939) (lf 3539321)) (node (lf 56628003282983) (lf 778319) (lf 2007267) (lf 123155772080156))) (node (node (node (lf 24740957921293) (lf 125357211287616) (lf 24740957921293) (lf 24740957921293)) (lf 97318390276241) (lf 105181121531399715726917660) (lf 3383707)) (node (lf 118209782161559) (lf 16980074669) (lf 15369789603) (lf 3260747)) (node (lf 35736342749209) (lf 5704884293) (lf 16980484331) (lf 425991)) (node (lf 8486322024707295297670) (lf 5704933395) (lf 974903) (lf 123156577386536))) (node (node (node (lf 1695919) (lf 16912449603) (lf 1695919) (lf 1695919)) (lf 3959840803) (lf 139103053652125) (lf 3424537)) (node (lf 119307817394327) (lf 34638576148511) (lf 57731273252903) (lf 3211615)) (node (lf 106113677861009) (lf 7046995977) (lf 16040943847) (lf 15033171975)) (node (lf 25841543503907) (lf 14832836821) (lf 16980599019) (lf 138550008840236))) (node (node (node (lf 1812127763) (lf 17046683727) (lf 1812127763) (lf 1812127763)) (lf 34638307581975) (lf 140202833862871) (lf 3522857)) (node (lf 837756402579759250) (lf 140200686117039) (lf 7047274597) (lf 3178861)) (node (lf 12013854883) (lf 1053962173398220994) (lf 130857723297968) (lf 13892780056)) (node (lf 1941677) (lf 972895731106496662) (lf 8523604031) (lf 102266795671606))))))
set_option maxRecDepth 524288 in
private def p2475751 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18cc31c87150d9a284c4548a070b9a162c1ea833d068622942a9851309b1281e2ee8865110226842f185a50b3a13f42858511114a1f1c2a984d903160e1c50382ca942717743fe85e3105e284612b8a0f84e61a2c3198a0d8e2a282e2dd8a098a0a173231fc5dd10ca22044d0854d0bba178c41782570c7d281e12585848e1b264c1ea463f877616f42e785a50b3a09cc344868b0d2218fc31986390e1a1c54366859b0b9a253c26484fd067a136445246bf835a0a52316c36b0c5a1afa502c19d05ba0a0a501c0cf14031c74330c6e90cc123562d885a5097a23542fc48f191e2197a31ac68d0d1e18d431b87290de227fe2f8858f099d244e0a8891293fb02fc14c49fb8b8e068414149f98b7e17324fbc1a10a1207224fac7310da127ce0af8249054a0caa177c04f05de1a9632587050d4927ae095807500c127462d383e50bbe17841a5837e93971ce43cc879b139613f44e8879f0a0a1e8c28587a1097627ac1d789f10f4e14443c786190f2e185412587a50b62151c2bf855f11aa0dfc2f085f893e3159445c84f30c1611fc1aa49eb939614143d1850b0f4212ec4e8879f09fa1e6c3cc873913d61e5c30c87a70aca15f4279854906aa22e44f7c47f0c1527b605e83fc93d7272c28287a30a161e84288878f13a21e7c27e879b0e72092c4f485850f4e151c30a87a493d315942c189c90602279e241861093cb177425d856b0a8613d4306852b035e06cc17b818b03d927862b089e093c7054c0b2898693c314fc2be49df8abe130427949dd817601824edc47b0c15276611c806093af14f425e84d893a3274430f879693ab15940da84f493a3274430d87a493a7169430649d193a217744e949d1939627444e9c6170f4d27464e885650a0a1e8a4e8c60d09fa1e6c39c8301139215fc2a3850b0f41273e2b2896c939717342dc85bb0b7e1e9c3d1879513961e7c30f861b0f2e1e944e6c2fd130317744c049cb8b9a16fc3ca85bd0f3a16ec3d185b90f4e11fc2b2860b0c22177417e87a50c3a1e5a4e4c24f047601824e3c04d00f527161da84aa93870bf44d846b98b220f4a311c6230d720daa290c7230c4905b609780fe82d705ac029816c8a3f147c29084cc93830eec1f6406b86c601ac1b049bf84e616641ea49bd8bae0ab24ddc5690472160a4dcc2230432076a364c7190d9126de2e182e1050926d630d87be93671aec1b5466b8c7219aa4d8c5dd0c1d26be182830700c126b612b89929357151c41f49a988fe183a4d3c2e1108926962f185e91155259e30f880e8c5f18bc36042f385e6259a4d1c303052d26862ef85e106fd267e17f830100c126760ba81da93370bc414b4999836201824cbc91507a9265636686390d2209e24c9c91504ed264626886f10c6e1a3c13c498f89761362334c7270cd125164a28278931b14b421685f893170c2c14b4989871e0e342fc48e584aa23924c3c56900c126162a789838bba17e24bfc54712fd26062b2860c92ff17742d885f892fb001c0c8497b8c6e1c6a4bcc5e9056d25de47e83d492eb187c3fa4973835a0032395c70b0e5525c60d68265053125be25884ff09a125664ac86f092db0bf4306496b84ea25a647684d092cf0bd403049658de21c2c36549638362258617c829a852706b4132829292bf085c094806092bb095c472495b846e06c40ed495984ee255e31b868e8cdb18f433646858e161a1245ec8bd0dd9255611b806092a71c9c376495183b605d40c8494f87760f524a6c43707ad199639186648d071a3438c8682929725042e649498482092c3e74947800e026a4a2c8bb0d55250e1ea894191ae1c5249fc2a50fcd2136426800c8ddf1c64377493d903a1d24006493b82c612b249cc24b0afd24de2ee860a926b033c34ac6950e62196a499c04f06d6191c39186ba92630f041ff473387da1b4431f865b019d1a7631e869c8e5f1cc439746f98df21c6439947178e321c5a497c4bb0a2a13d2496c6f70e2524ae0968089018d24a60bc82670019249e1e083fc924b0684271492384e6248631e8692923f0f041fd491d8ae612a248dc0d112331a2c48bc7270cb9245647e869092270584030491184aa239a462c2fd1189243e386859a921b089c0e3490b8496053c195464f809e18bc327490982a6059403049078d26173431e871e918b0a94180824b00c200dc46249058d2a18fc4804903849a00dc0ed49018d1209c247fc2570be209cc461872891fb18e436647258e4e1c9247dc3b5095123e647a871291ef0f2c2d746f78e621bda47ac7310d2923ce38b88f18e321ab2477c1090206010407680eb0c87000402786250e46191a314c1090206011407686430c4f0004314862691db1a3c475c70b0de123a62e688e78e2a2396319868b04e1238e12b827091c30f1c20148df84aa09ca357c63d0d5d2376223845906fd236e04f828491b30bf418182ca91af1c9c36348d58886114c1bf48d380a6015418648d18962133a45fc8bf0b99233e000836b0c4e1c4435e48cd889e17e2465c5f10e4a18cc464c7150b99231e1be8468918b076c0ba81be918718d434648c1876a09342c148bf8e2a18cc37684ce917b1c9c38a48bb8e4e1a2a45cc5e50bce0dfa45bc15b029a018245ac517036a076a459c34307a10dee1bd800c916306842718597050522be225845f06fd22b61f685990509) (ReplayFast.packedGroup 6 0x2a1e27e88e8950b183c541c5e91172115416844a1849617bc1d183b509420ebc24b8a750ef61cdc45c899f0c1d29fe282894094eb0a9419582f714e926ee2358461085a0f3c2f78779100216fc12a8a8304e61a2c34887270dd21c5436689bb075e125c234842107a629fc1dd883a93771d3441b85cd07a613f41dd89bb1076244c2048a84918f0dcc4634a838b7e20dc419846b08aa11141bf88df0d161c9c38a8a830b992a1623f84aa95072a0c285883e950713f43a68837106612f44f8850510812a061d483a30b0529ee12582f70655197e1dd83ee8c6b18d432f446b8bde0f3c089846588d60dc42324a7582260b4232fc65f04ed29be2c6827088c329bc53a842d14ee186c13c842d0c2a227c438876110aa0f3c2f7868b0d1a1a4439387190dd21c5439486cd0b9a0f4c27e8591077617c4447852d08c229ec1c488b90c161594505889a94f713f42c2857d049615943df850711351186242848908c227241c4858494ef16342c58a2a94eb10b413c868b0d1a1a4439387190dd21c5439486cd07ae0f4c1dc858b0b220eec2e685f10c2a13f4296853514ee22043b6889714f6125c2408a7494f710b434886e90d9a0f4c1dd88970d161c9c38a858b0b9a13f41dc83d70cba14441af87c701a2092c04f8585093e0ff253bc4fd067a29dc27e8a7b14fe16142be824b049e08ec1d48565150200840128402950313f403083010c1e16942ce84d90f8214244504a7f87460ebc24f83fd07f6008419b8357117229f62b2860a94f713f444888510eba21b41aa8505112629e625d8a5e94ef0e9c24b847f09061d7453ac9c90b0929ce125832a94e31d24030481d8bd2207445c4a6f84f210b430d883d0e9a20dc419868b0d1a1a4439387190dd21c5439486cd07a6162c2c885cd0be2185427e852d0a6a211441f8505108212ec2b289f1075e15f2536c819108a20042f483030c1d29ae25d84bd0add29a629481ee94cf167c0d9856709e929962ca83ea94c702ac0684a61813e0fba376c7150e4e1bb42694a5f8aca13ca52ec4c30b5d296e2a685f892c70a7c4b14a598baa17c4296858494af0ffc20083c70919294e48a83d28d831b041b54a51923209ca525c255050d291616b86f093a3111c21549a185aa0a7232fc5930b2e17c432f84ce92af0eec1a183d512ca133246ec0a70146190a395c19505311b1e34586c704ea16641e9467d92ae19f2378c0ab0b920a12121c35309c908ce121823300c1197e39586f08c6f1c6432f46338bba22042ef88650c72223446e89a10bc620bc2d2859d148a227c31988a50aa60d2c4e884d9080a13f444b87fd0b7a2932319c5dd0c722234529888110ca169c2ce85df11ba0f9419e87fd0bc620bc12b8a4b04e61a2c34786330c6e1c543788a5094a717743fe85e3105e095c522889f0c7222342028897149616f447446638e3e035431ec63d0cc5191e323804e94932564267426f84de246406a4a458bba1ff42ee8a53114a142c52485dd148a1e342f1882f04ae09cc34586330cba035401387150b9a187c2dd85bf108a22a440b82c70f4e285c3e3829f049622d2529c5dd1102219431c888d1342178c41785a50b3a154c1a584d909fa1ff412b88e90b76144c4544a458bba22042ef88650c72223446e89a10bc620bc3fe8a4b14a622941a58a4494a7177443288810c7222342ef88dd1496178c41787fd04ae294a52ac4b109c129162d3859d07ca265c5224a538b4e1674138868f0c6e1bc447485890b7a134444b833d080e0f9251fc163147d29262ee87fd0bba292c2f1882f132e177443288810c7222342ef88dd14921e342ce85e3105e095c2d38a4507ca294c4e888a494a725645294a45880e2912529c33d14a313442c485cc949f0b541954a498bba1ff42ee8639111a219444089a10bbe237409d85e31492227c51e8a4b080a225c2de8a4d105d292e2ee8639111a219444089a10a16292c1a588a4949b095c4744a4b8bba219444089a10b4a167427e850b114a153426c4a49828a051c50987a6948f0b1c3d34a45912e16f42e64a3d8b4e167451e4a43908a290630f889e947f169c2ce840b147b12b41c383e492f725ec33e4a3b8c6e19f251cc8f90b9928de0da8294928316f41dd85cd12820f4a512ca250c661c542e685890b1628d6268896507a928ce0618298946316fc40b46bd8d7a0daa512c6c70dda289248bc9170d8d28be1a1870c945b10dc515c99307a528a605f83fe8927124c0674a2786862896268859507a9288e21b8a1c94430ebc2564a1f8686253a50ec34307ad286e05f829694330e1c2c24a17828a25a250ac7c703161f824b4c03501a922be2dd88a88c7f238c41746398bba1ff42f1882f0c72284445446398bba18e43fe863f112e25a44578a13858e2112457c5dd10ca177c44088af13421db450985cd0c3e13f4288889f0f8e15341d7857d0b0a159c12688b700c212042544a138bc61774503c82f132f257438a49698bba178c41785890b16265c27e851312d1265e2ee8865110226842f1882f0b4a1674503850b114a154c4cb4a078bba178c4178a07142625a6452834312d2238a509c5dd0bc620bc2d2859d132f136419e899711c5281e2f185dd105e095c4328881134214b42a988a50686256426646398bba1ff42f1882f04ae219444089a10b4a1674139868b0d22)) (q (ReplayFast.packedGroup 6 0x1c9c32e80ce91731a2c15c832b053e0b3c38c88b8918f14442e648b98bde0f3c234838906de1a942168aa709fa2aca38cc423083e183a167c615085a0b3a368c02100460a72346c5a905291a2e2f783cf0d4a119421682f105fa18543b6882f09420ed453b88e30d161a3439387190e2a1ca42e684fd14b1080e2f783cf154a0a8419583cf0bde2b5c352842d05fa0bc425082030c2a0b3e3e3882f0a22238c53b8906840717bc1e78aa50d4a231c232803705f20bf415083b5116a1cb42b782030b0108fe2f783cf02261a9423284cb00e21d341678ac1047e18544228949048e08d43d882a900c22a1424185a90c22262c36880c5107508fe5608113059e17bc1e786a508ca08fc3d88615108a24a43a68833046a2a1448980611172120c1c4861109561b445704929848e2b0211fcac10996044c167874d106617bc1e786a5047e0a8c4944aeb8ad21602560c113059e10b441985ef079e1a942328af10c2a206442285e90c1e26a420f849710762b04553492992522662167c1130bde2bac1674af18baa095c2168a770c2a09cc422868b0d1a1c9c38c87150e52282c2e685f1108213f4577c52d15b52bb61dd89ad935a0f4a575c4cb06062af2574c0bf080129c64108a7095c3102441d4add8ac21832506c38907221602265c071085a2b7457087cf0f960954265861504e61f6c3f0868b13e21c9c50687dc95cf093c1da858095cb142c2e64ae195ba0f3c2f7861515c20b0c3528ae5102e0ae43ff825715cd05fe0bf85ae95cf1d142168a7704e61a2c39387151416173440984fd15212b9612a842d15ca2b9c26582730ec61a2c4f88727141a1d92573c5ef079e1a942df89110b9a282c27e85110a162a443e1818b11412b9612a85bf099609cc452868b0e4e1c542e6851103161f1a571c2f70c212b8621688010b7e09542658273107e1a2c39387150b9a14440c587b095bf14b42c04add80e22b7430d87d895bb17bc1e7846505862afa56dc5650afd19be02786450e4219ba56cc56b0c191a4e358869311c52b5e001809a8d4b0db41ba846885d70bac352804e8c971c143254ad58aca274c52f4a318b7228c2569c25513f52b462de85bf10192b3e2a88580959b11ac3ba4acb8aca160a564c10108d12b1e2b085410b011b3656287bc899709542df82730d161a3434887270e321ba438a87290d9a17341e983d70b22132c2f84ac584aa16fc28688e8958709545154ac189fa250246dc2d511b52afe30d883c9573068433ec2750cfa071a230c67d04e901c6230807115722af630a88449577237c4004999852e0a5405d8998957307c4216861b0c2a227c3c68ab50f8e17bc440876d02c60a94125832b02260b4417983b5156f1cb41c9804c956b1444559ca7715631734557c715155b1c9c3634aab8776294e5298278955306c414a4aa78b0616141c8852506fd2a960aa816308c92a8e210841f07f522be2dc88ae951f0eec1e94a838226026a250c2fb05f20182235c6b10d26237a038c46b150601c42508a8e95430ea41d388090f7221e43088a9585aa27ea547ca8f085a2a544f88a9f102214d431a4a9f8b7e2a7612a88e89523159454889e893e3159428984bb09ea297c0118337074a27a41d789f0952b2a3c54a4a9b951a1c7a54cc497090627242c04a91876a125c5484a978b4e182a54ac2790d161c9c38a8a0b0b9a16fc4094a8f951e1594549c5110a0a1f0a547ca8f07460ed424b8a891523267c3084a8f951e14443dc4a8f89fa160c1278a891392279e4cf89e69513144439d4a8380e212843d88801137716fc12a89738a2223a2038c4a108d625cc03887b10e9a20dc2168a8306062a1c40c82570baa238c345868d0e4e1c6438a87290be214b429a883f076a2a2454789bb0af92a3e2b28841151716ec4744a8989fa141c2be856510812a0e23584a112e601c454187b1150b183c306847f10761b4621685650da22102541c837106610b42d2859d0b9e17a445c8819071a0e44471868b0d1a1c9c38c87150e5217c429a883f09b226ee2898a0b108101c61e7816305420bf419580710b520a5c05d89bb07520e9c30849bb83e217bc5418751139101c617e82a102c60cac307860d092e125410c89bb00e2039c0898083013525ce250846b08c207c42f7877b0ef21dbc3bf82fd150a1dfc3bd81f1085a17bc23f8783150618342b287890da3141c4a044a188d611840f885ef09421b443bd87790e6e1dfc17e829f150a1264241832b12ab09244aa46d185461b440b182fd14e51b4615186d10b7a16ec41d8841081211fc05f81b507fa16b414c46d18e9a20dc15181f10da212640b08a888da320cc41b874d12e60a8c21686d1093e1254544824d0e5a0e4c45c860b0ac20dfc222804c95132a1c308860f0ad216a403080bb052d25ce151803712522a1c14b8295016e25ca543c30906160182368c74d106e20cc073809f017e02ec41d83bb07a61b1439886d107da11b425583b5075e018445c83090c1d29d64fa8712937712ac1d3848300c2008400f80e6894311ac23081f10bde26ec12584a102c629d2396c03700f512860f884a1049610b43ba85bf04aa2a2454582f70eee175454385850a5a17c43968a8d8d621a4c13c4a8b8eea09542df877f0ef6092c5438585072222e43074a898efe1dec20f8a870b0a160c1c8856106fd) (ReplayFast.packedGroup 6 0x13c118c68704612cfe3b5886312652cf617e8296967712d4267466f95ee19bc4994b3985fa26a259bc3c70b5d2cd601980d4966706640e3485d850621741424b3188fe12a2597c47f11f62a1c3084b2d85be0a12595c87d00160024388462b90d218aa594c5b10a8e17e24f2c54713c92c9e11781cc964b15344af4b23875e12a2590c1c9013e1caa58fc031028203524f2c8750a9a002c4f24b1d8a8e1fda58dc5470fb52c662df87e285d3238c3f342e785d20b9c3234b1784f21f9220ec38308392c5638f892111c61dca589c0350391200e585825d1005005e00c801701a52c4619c833b0b5d2c3e01581cc87070f4c1c183d4883b18b436e843e882f0ef40778431082e1072586c41708e919be198832f07a9105e1de841707a514861dd83bf0a4202d20a4c66f02912c2e198833308d11b5e3dc800b00121b5a535c34314d52c2616187a4960f13f42c24b058966133a581c09f019d10be1de842f07a51bd60ca84f483eb134437a86f3124223f44df408184f21a3c3428691147e07d40f9804300820202580c8bb04f12bfe0ca80a1813e0a72040c25703c607840f286bd0d82189c32783bf01da0284040495f906e257a57ec4fb10f12bee28781cc95f30ebc2c24af78032005c0684af58962140c2674af38dea1342578c26704ca1bea4bcc7ef12f12b8604f80d09583020c0644aa7828e050c3cf4aa59012002c004870a953327d432d4a9189e6088c542c175037529ae258896a94d30d0c2684a678b8e06842818a58892702ac1dd86890d2227d433088fd0925296625884e4944f06540e444938cf6124c1e944718a1e289a237c46f08e224ca324c1e3096e192251fc22f007e07d251ec7d30a9a24124f2c0090dc926ce1df83d292f3002c00486fa92bf002c0048704924f10041fe8025078e0f240058338920b002400586b4918b002c004893c8e73002c00486e68c57002c39c402f80820d14017862a90bb067442e48658de219ec16a846d0c1d21860f0864290bb066446e485991ba067411481ca90ab06640e445c38b860a0a428c8990a1a1efa426c92715a12126429886f0ebe190a419c3b5095920161da85848fd715ac260852a8fa30954482874e8f6b22ec34b47998bda10aa3bdc5b5097a16ba3acc263060625e23abc26b04d20de23a8c5b9115e06dc36d474f84aa0a1239ec255050503f607e83788e730024391473185fe2312393c51513c919ee2e4867a801b1d8400647118ed21c42387c7370e1d1c2e3a2870a8e0b1d3438246fb8e821bea391c75910991bae3ae86ea8dd31d9437446e78e721b9a372c7630dc91b6e3b686da8daf1cec36b46b58e7a1ad2390c5e112bd0dfe3ab837e8d671d543594337804a0cda196c74f06590d561d2835486af0e941ab437f8ea20dfa005c00b06fd0026004837e801b2154006471190c20032387c77b00191c2e402800c8e0b20cc00646fb8fd60032375c85100191ba642e800c8dcf1e6400646e590b2003236dc86500191b5e3da800c8d6b1f4400646b3909200321bcc37900190cde19b800c865b0cb40064339867200321b7c36f00190cd619a800c86770cec006404f8dce013a358c6e70dc90006382800089731c4425c46778e2219da32ac7110ca919fe39189b28c4b1c8c31246418e46190231dc7210c7505ce358817280271ac400946758d6219fa2cdc7270b3518ae393862a81031ba404046738dd21b5a338c6e90d69191638586448ca31c2c37d464d8e161aca20ec7310839192639886488b371c3c2cd44b98dd612e220ec6db083905ce33a81728c9319c40b946458ce605ca040c6510101013e326804e8c77191402746318c92013a009c63b002518ae3188012800318ac00049eb874e2a624ccc2a31331237600c88dc83f30e840fc49d1889a28fa4dbc44d1479235619d88d492170a94485495f87862742468c4ff11a1256e12e89b692570a7c4ad41a9803606a2058c019016106ae00d81aa89730ccc25c455d874215722adc3a10ab511d61cf847488ef0e7c23b43ad87360eb205ac019016902ce00c80b29253145c533490f875229aa309c3030c250d361d389ea80770cd41a6401f803e00ea01cc01f00710ede1d183b68193008406440cb8042032a063c021018d06f601181bc8377008c0dd41bf804606fa246c3a709190f3619c83cc869f0cd41a7448f874e123a245c3a709150d5619b83548adf0ea42b74357866e0d5a01ec01f0079087e10f8a689173008449547098962138a380c50510551b1e17e832a8d4f11fc253467b877602ac1f6464b8c96013a290c0010a42194a32cc6590d4e1c22309c5e90c25189631280008c5f0d0c1b0436b86d618bc33d469f8e621a7a35dc07512bd1a9621e8aae8d17169427a44cb81860a5a234c731121d1196123823500c108fe471881883f30dac2ad86bb0e461c02038c071099607e43e7823f022617bc1e784650fa61cf42168a770c2a2abc2e687e109fa252454887a90a0e1f7211fc1130fa61f4421683cf0bde1a2c53b8615155e17343f084fd0e3211a41c48aa683f3132c08981f9047d080e062829683f307e410142cf8b52183a101c5ef079e1a94232842d04061a2c30a82b91172126436382cf0c22183c2d486d11212088c19282948d8f0a7c363860f0b521b4414a81b112111b1e09d876d0f1a24244b186c7013e))) (q (q (ReplayFast.packedGroup 6 0x9b45884bed8bba2f961d483a70c152f7e1ea8595099922fe2c68597117d12d625a882b179316ec4c3c4ff17c112d64c3881917be209c30b882f17ca20b4319856512da142c5e444b3896612d25f5c2a5049208dc250806117d302ec14d4be7817e101c4984be597be186c4134bdf930e20640568bdf17c72a6c57240ad815a20b25f0ca9b0b992f7e2de85bf0b7220943ff882f0c662ce25edc1c712f725ec2e64a25868628925ebc56112d92f4e2b682ff0c192f4615180bb01cd2f2e15188b493230f9419e8990930f142c54d8986919b16cc4664bb18b761732105c20b0412138a5cfc61f104d261e2e6861d0b7616f4416882b130e20925ccc51314f312ec4f1c5b109b1261e30c861f105e18cc413881d8aca27ba3a4c1590e91206e2af84c109e91d260a58060859f144c53c41f58aca182c09b860c815b187430d88270c2a20bc05682cf103220843a4881b1392054c24181f490370b3c29688210e92206c236848308fe209440e8805130e15fa40ec52d09fa16f441085cd0e2627d437b881d0b020ebc5ef49d1968e0faa40ec5bd0ab2159441583531731206e40c874910421c040fac6110ac2206c0fa84a8903720841d78bd68e8f03d42154701921215a42c0849d0c21190e19589e31212127457542cf8a5a2064410874906020bfc4cf89c912120ed42c085610c1223ec0fac1f517a2208a0fac821089a110446240ad8c2a20bc30e88190c36209c410874903ea208c167882b0aca1c0416a82fd05fe267c3ff890900c60ed44f4864309fa145c41487af015a23ec5d8860a815b16fc3a3881b103e11b423f88250b9a1c4c38a88f513ea254c45684cf09a602b40578597068e067414147018aca20843a486110c1a11fc40e89d1104a0ebc3bb85bd13d213f428b83550f5e274c01a81950b9a25ec0e442cf8e92208430d88270c3a206430a882f03ea208c26d87010b7617341678be10b76173438a89530c86234441442cf83ea208c16787af0e3a19c438986f713ea1d24410861b104e187440c8615105e136c5e9882506a61c042dd85590ad213845ed8909095e1654258842d07d620a423685b50a3212a41d58573173e0d82167c7130dee27d43a4861b104e187440c8615105e136c5e9882506a61c042dd8bcb0ab213842738595032a06841f583ef0ffe11b404f82fd059e0a725e5c7491042186c413861d103218544178bcb1052190c5f0c3b5075e267c5efc81d0c19190e41087490c862d2c2be89e70b012d2e4108b4a8c8711ec22086110c8612a25e9c47f080a0d5c48f41f58c36209c30e88190c2a20bc0fa88210e9227240a98483049e267c308857917a52f6e38987150dee1c942708bd58b1e17c20fac1f50c2a20bc30e88190c36209c5ea847f104a0eec2de848308da20843a48bdb13d220ac5eec35307d627d43898a0a97b720843a483b5075e267c030881d17b315a43064bd583ea1854417861d1032186c41388210e922f541da83af133e2f5e40e860e97ab1854417861d1032186c41388210e92160c2b4890917a72f44254492d925a139a5e8c0710fc92f3e4a988c8979b17345e5c71512a623424f3c24f139215dc4f34bc9953e1ffa0fac4fd0fca2f240fa882897931f94289882b178f2a6c50549e38656278c3084bc5848215fa5e1c13b06552f0605587d097071b7c23b464385fe24220cec19d0332190a36ac0ab17051a661db85848ca3171c05583530ca20fbc2cc8595050e1a6427246518b8e1b6436a869d0ca20a1c2cb84e4977f11fc1fd84010b4e0f2406381330c1d2ef632e88d7151d2eee2cc83ee9773171c0558bb786a6197a5dac25513252ece32886ca96b311b45ac4ba982862ea25d8c44d10392e9e093812b174d2ebe1a1896e975b0d0c1ea4bab806a2ea606a8b010cb92e9e1678296974b09940db829c93a715944e984fa926b24d43a74ba387fe0fec09a8083018d295e20083ff14ae16b409b8202974300ec26c4b9f867a1362395c2530e552e761dd83ea97370f041f2492392461ada5ccc3eb172f16542704b95898216ba5c9c2991723099c1328336971f1a4433080ce971b1bdc27042198b0a15f410c856e971716642c5885c95232a4427b4b8987d616641394a5194a2033a5c3c35309c12e16236860a942f09e448c8a1697070344472865c97030eec1e983eb16ff235c3694b7d8a1e07d61a181f496f713344b283d096f304ac24744d18b2a134255cc25515712dde4c4803a96eb099414a4b738e3e18f450b4b71828a033a5accb590c152dbe0c4837a96db12ec27b4b6b8c662ca25b4c14704dd2d9e11082230c1907be10d81ee8e1b09bc008870c8ce71bc4339867a83df05f40f749d9849a27624cdc263133507d60fa85970b2a1c3234cc6510d312d961a783e4944311345104b63888211ec253402b805603524eec2a109420a5414b81b913b92c162988b0496c30994133833496bf02a4052864296bb02ac51c8288959f091c1d98ace96b711fc48f4add8bd60c0c56e4b598ab213825a9ca790aca2d4a5abc03513ed2d5629a84ce96a70fd43084b51899a16541e8469b828625a2339c6730d352d3e161879e969b03ac09e81029697152429e88c4969312cc2664a0584ba2812596c25d014e2cb25a3c59509c92d162b085e50c1512d635e84b50c4d2d0e26181b709e92d0612e89fa8d0f) (ReplayFast.packedGroup 6 0x1c4c3f74879906e21d430b888090eb0e8c02b83a90b020e9c18e86108b8709742e14821880e247a02fc05f106d1fbe41085cc88df0e8c1d3846e8fa71854440446f864e12a202fc4fd1042017c2e688810e3e2484237861510f911be1ba837706da1fbc069c8e3057a231202bc05709aa015c46580d3106e21d423787d290eb034c41b83750a9e187461c4821874a0e9c1d485b90b7616fc2de888110f22024436861117ca2a5c2d2829109f511be43a837706da07c42ab846f0c3e21c2237c821045a13f429683a3074e11bc3bf86ed10d2113c20584a488df208427e846f0dda21a2410c5b918f111be1d183a7089e1294202886d006a16f44bd8afa81a721d402b84fd119614b4423839906ea0ddc1d183a706da208451e8a8100be22042dc8aa110f21bb4434846f16ca113c43684a50952102c09d85cd0efe1c7c38a80350c7a19d44a98afb01a600ac59d8229045e2d7a237c5b90dda21a44238753074a0ea443885cd0e261c7c38a89f50cea254c58284cf09a612bc2ca834109f606540e381c9045208bc01a835b08de1dfc1f58be710d92a8602f88810b722f32540c4fd10122fb44408aa10b7e21d4376886915022b8e330871d0b991bb61a186ed0b992a8630b88709503113c550482180ae13f443e8c85101216fc2e6852d10fa321440485bf074a0e9c1d4871311ea2a0430a888115c6184441082d517ca097414185a5032a13ea550c3a3074e12942548405081604ec4368c4d0efd2a0643a871512a6234443c405f874e0ea4641405791962a0402b88750a1a14b41d183a90b06089c02f887904a316ec5e6405f90ea14340e083a50752312c6168881032a16e45ed40579196070402f805707460ea441b861d0b0621f42a782509503232c2a3887d18fa31d40e083a5074e0ea430a8881059e2b8c43c86111042141c17e880904ba28e455048cb9502152c43a83750a9e30e43dc852d190231dc43c84ff0b760e8c1d383a90c3a185430d8837110221c415c861110420c7c2ea84a9085a232a640ca810f7209041d183a9190132161d383a90c3a185441b888119070bf43084a8195021ee263ac3a50b7216ec44082cf10f12a0663a83a307522a0441b824b1903074c2c14a8198ea320443a8519150132061bb836d098e155c63fc61918f32fb44404a81839e2a0263ac37706da31e443e855718ea31f630e883698f331dc43c837506ee279463c882118ee21e429687ef0962140412b8a4898f314b415e88370fde31e44048c7b91be317662e868e98f30e9c1d486130c32220263bc517185907ce11681f298eb14641258a8095c70e9c1d48ae295eb2bd4476c8ed11c531ce0ae8457095131c63fb850d0f550a2609080ce85030a242c6828098df1eec286888698db11fc1aa45c18b821fca635c8bd12dd31360558c4c8b870b842e14c69888e11645524c678b522f62632c5e917b1318e2c1838b0afd31861ab840298bf1c5c2e64c5d91d62342565c5131595316e2858bdf86862f7a62cc5610c211c1e027870698af169430746c98a6a0d0c3644c558a6a23fe2ea88fe98a714fc5524c518c3a2dac40a4c4f8c96195c05a4c4d806a034a625c4f909e61694261896d17a606ea624c5490a7a2caa623c2a1052d311623f8409094d1a5634a828498871f144458c4196fa228a61fc0350cea27da61ec9211877237c40a4c398aa2150459541eb83d615042af852a986f10dc1dd8a2a986b18cc2d98c33888e17e23a4c29f0e9114861988520986317a42f285e7118930be011802509f130b61d283a909f122b62e488ac833b006c0ce4b8b86622e2a458c5c711612d762e48b5c96bf00645af44178bb6105a237c39f08dd2e5e2e28b9696a7144c5a945218032148259fc87f167d2e9e1858ba68c93097c3244a3d8a9e28f23a8c75114612e662a38b989637153c58d47eb8bca1faa482c7d31209231641088c489df008c2774bf38bd62fca1abc02506ad30ae04180e6976712c41dd8353068613945d983d4946b0eec2588501068628d2472c8e50d2d30a604981870db5309e1158932984b02ac5b8465183421942065c053006e032c0734c238882113400546518a121942610c8810016002436d4b9793ea1bdc5cb83ee983f06d45b64c1d85e2098c14a4b6d8a2a2db23cdc5150f35306e45382c70f450d5601283549833015401c892a840712841018060982f0b1c3ca4c15898606bc27a4a598a022962609c3c90186100a121c5010962090a608c57f0b060e2c03b83b6981f17a4181860c879b0f342d746ef84ce0322364c5f10e521b243778b50981b183430581370915302e0108023053130260d8830905291afe13286be968f2d1c1f7412d85821e4a044c0890259301e2648468980b099413387049807099413387108e930bf414a832b03621d225ecc2ff17b104b609680c88c6300b406a41e78d7a079c3184c0188f6179c3074bff8982157c27d4bfd84ca06dc14c4bfb803e039a277c4ef06ad2fe621e8a8e9467099c519479b8976061c19b84f68b2722ec39282710b2617c239cc79b0e712fde5948bf5885a28aa5b2c3c1080a16cc2278b6497e7178c2f68b2a966f179c59b4a97874a0e9c1d48a97080523861bc86eb066e00844704bf186fe00240058339066e1bac23f840307f610240634bef80162fba042c3cb010a10aa5f7c00906fe)) (q (ReplayFast.packedGroup 6 0xe943e9861b101e209c17e88e30d221a3c3308a3b0a2200d4068809f144e0a723e9c89d150e1e921bac7ef05ce17742dd8c9312360e942c4858d06ea186c44c885104e21a3c4758b5505861f62050c1b901410dd648d81010fde0b9c2f285e90bba169c2ce85a50b7e16f41d28815112a20b41ba88a305fa14344238565006a18441fa87d309f5246e3f782e70bba16ec48d8c939926229a5a9c00b0319246e3f782e70bca179c64785e90bba16742d285bf0b7a0e9448d861b111e203c41382fd0a262d4c26c8b9b0a5a10b447f4c959686063248dc815105a0bf404980350e222e9404f891b11c5324e30d889a85cf1fbc2df85bb074a0b9c44d89cf101d32464e78ad0991f0d2c1bf800900160cd2173c61b0fde16fc2dd83a505ce20544e788a685cf16fc2dd83a505ce226c4e6880e85cf0e9416385bf0b76163464787a3006a0b9a647c3a5150e32364e68794965f002400586e894fb16d422c8a478aa6260a4cfc56b12d91fbe2dc889f074a1fbc404c61b11551fbe2dc889f006a1dfe3f78a4688df16bc133845b84ca1b6a224cba503190e9622487b10c3a11241d2846f0b7a1ef423f85bb0f861dfc3e244498b7e16f42dd83a508de163422488411076200422d883914fa210c038803516fa20fc1678565004a20244cf49a384c6268a53ec5bd107611fc2dd88410eff177453e445b8b7a20ec23f85bf100216ec42083c1080a30c42b289ef0c2217942f3899912be0ec422684a4889318741d28b2f079e16f42dd846f08b611fc3bf8c430bba182c2b284488eff16ec2de83cf08b616e45fb88a70aca144401a89ef0bce1d4e3bf8c490ea5116e602845a965f18742df85bd0b760e9423780cd191e2cbc44588a7112a228c1e084050aca144401a89ef175216742f28375108d2cbe2dd80cd0bba32342de845b0a2200d4466854f165e1f5a646c47f1919323e602847f191e222c40a88a70782101425d85130aca0ff4308829109e9323e23f85dd191b182c1d38c878aca22221d3c47f0782101422783fd094e020c1d34c0586aa0b3c4494bef8106025a3a9c5650a260b3c2be835107560d921d2cc050ea620f464388850f7e2fbc2dd83a511351d4e602861f10721ec432a87530b7621041d2c58b0b1a0e92645c61d0f89322630f8c878c3a2272602cc0518fe321644e8c818c3a20f263fc61f18fb186c4214c798bd2098c2d74c05980a31de63c87b0980b30142dd8c76980b11bc6028c7d107a214401a8ba90f3e0b2459787d898fb11bc2de85b30bba187c41d80350aca182c2428b25130611743f78796964b14fc5924c058b7e16f42d985dd09763014407888f078216bc13282670019301625d85bf0b7a16cc2ee861f107620041e08c050b5d31e630f87be98ef210463ac61f113531ce41d8c4d8c3e223a237c0cd055216e442287c708de22345c58c4b0b722fde2c5858d0c722fda237c5b9148600d42888845189616e42de8897080a28c43b685b3089e2e6c5b0846e989718744554a438b72290a618c021004a0ffa616c9990c1e18342448c238ad201825f8c35707f52fb65f6889e97df22645be88848cab210c32a883897db16e4455865511192fae0108bea94df2ccc5374beb80460a6a5c5c7c7171622924c9c58b0b1a264c4428bad11312f9644f84570f4d2e2e5be888c9677226c2e3880e96671a4447e8bac965f08b41d14b218aca13d257ec56509f12a1e0a28a8695430d541674a978bca2caa543c58d10e9255628785010f850a2e56a8565051613e202bc05712a92a0602b8c2294af015c5f549e980ae2fc24f3c05717dd080e02b82028e93015c3a4464380ae190a380c0570e01277602b8a5693b3015c4f349c980ae27724d7c05713b1267e02b8b2e8013015c004423380ae08ca493c057124d002e02b800a8943015c25046bb80ae1aea4ccc057150d248e02b89ae9227015c4cf490980ae2662232c05708c9235602b89c89197015c46a48b780ae244a440c057121121f602b89e885e7015c179473180ae1cc2030c05700c121e602b88b690eb00d413748719002171c420486d858e025a434c3e513120d3a343c07300f2076a036c0d101aa04640368686884f109c2d741eb898217ac0f548478b1216341f2833d12d520de0688363013e0d444984809827609ba3f7c58d05cd1f4e47181950d1e28ec0e447b9858e229a3bfc58d12451d4e5be883e8e73027c4cd4655886a29da237c58d04ea1a44347866114762c84068445b91062df4448444996fa22821d4c13b019d0716289853d0abe206c2bf8195044e07121d3c10f012d0e96139869111fa0f5419e8b988747163423081cc8733065433e43778caa02d21bac88b0f4a116c2248b2a86db0d4c1f5417d82fa06ea173c14504dd017e05b829880af0ea41d180570afa017c1738c7f10f90c9e216894085cf187402fc05707460ea441b805f0f72092c2c0405f906e13f402b837506ee0e8c1d3836d0752017c404887910e2160411383a510fa31cc43a846f0e722204216844f10d21fbc389871f0e2a23d431e867511ae0c9c173877f0812250443642e79666211c3a98399161e26cc58f83d30c4a0b9c5c54327874e0e8c19384aa874b20242df84fd074e0db41d487d3074a1854440861118620b5412e828311ea232a1d2c5a5074a0ea40ca81a115f91f4e5f287d29197) (ReplayFast.packedGroup 6 0xe2c03686551136203c0da85170aca13d425d89928cab16ec32a8a6f8c3e210232ac08d14de187c32a4a6f8b1a29bc139861f0d2223f42c583d5067a2eb45cc883e94df023430f8838945b162c537408d811a16ec44d8a2d0b7e204c1c58c9300da0a7c17e86bf0b1a0b1c3d1814504e61a4433080cf013e0a5c13386e8950316ec2de8892811b28b41c5806d0b7e023455f880e811b186c2df8a81145a0e2c036808d102a17742d9824b0a2e15944c08adb18c614fc30582f7090a279a046c06d071628b454085bf011a06d417e829f0d7e28cc388829f05fa1afc162819090fb16ac0da8b9109ed02361e084bb0b6a21f440a87450bba0b1c3938a7d0b5e2a9424287210eae023243ec1b505fa0a7c43e8294957f06d417e829f052a16a44e7408d8c1e04bc0464a81945a0e2c03680cd15a206d417e829f052a0a6c2d48267019204d43074a2d945a2a0455f4adf8bca1dea540c61d145b16fc2de85bb071601b454088411076200442183c10bba16cc54385170aca30bc5a18a2c950f12ec43e85ae950316ec63a85bf12ce01b41c583b10a2e159461781b5168613d42d284bb145a187c44e4a2d985a09342bf854f03210ec628b856507622b42512cb910b5d276622c8a26933f0c0c131829c90fb06d45c88b6c8eff06c403043b1836a0d5427c43a58a1628921c5c5b9113e20242dc88af146201b4521829f036a227c28b824b03b6009c3bf42e78c3e211208cc459088e3082045c3c90b5d01b62dc83a500da1f1c2dd85bd0b7e1f0c3de87ad05fa112403687bf0c3601b42dc87c7074a16fc3d682fd0b761f0c4c087c480db0e9418982e70716022c03683b10b7616fc038811905fa2b44409880b08fe1104423c8370bca15ac3054119862601c42dd8c01023211fc4d486110bca321c41bc44d080a2a040048337123d0ec61d282e700da0ec417e82ff0b7e2b443a2847f11021f4e47d891287630e94173808b00da16ec08c89a90bd2169c3e982e7074a01b40458449023316f444885bd180216ec4498ad10232246c28685890b1a09d4648868f0b5215941d788eb0da221f426789d915bd04662f2899e80db022c1c583a50b72229418985b90a1a21fc3b585890b1a09d4348868f0cc228ec4758b55006a01b40e6408b87160b9c1d28313023216fc04585e50bce20dc30382fd06020bfc5688745154a01844408b310762202c03884a8906f0b9c08c883708fe184404585e90b4e16ec2b287d388fe20ac471869106ae19843e948378b7a04642dd8c04811716fc1d282e702320e2c18980cd106e01c442389a905fa022a423c5bd150e113444148378b7e0e941738119106e0bf418082ff15a21d1423f888111f6018241bc3a505ce20dc08c408b90160f0404548378b7a16ec4d488468fa700d4237cae10805112623f85650c210e8e1e3842a838b11541d8840f0959022e202847f07fa30c42da89a905fa0c0417b82ff018e220404586a716c61dec22689e682330e2c1738491074a0c4c2dc858d0ed621fc22481c5111a1f4c3d38511006a0b0c3f0827304de1a441d18661045208bc0688119029107162ce85b9115e16f444b80350a2210142c682730d221a3c3308671147620dc137833d027628845cd81c508823082224c5b90b7a225c4578a3107160b9c1d283130b1a11bc44680710fa61e9c0ae8a2d04e61a44330803501a2027c1618448945b1db42508513049e0ed447d85830b0a11e42af854918411f4e2c5858d0fdd11be2dc85bd112e22bc25d8a310b6a0f04237438b85ce0e941c587d30b7616f42df8a2d102a229c44a876905fa11fc4d48c010c2217942b68b2b1102310c598c405136d28b62df80cd0bba28b41d389a905fa20445be880a945b17742de85bb108f324444947d3874a0b9c1c585b9115622942de850d112e2e2c2a1c44f0b660f042028846871703342c5858d0b7616f42df87d30a8628b42d4859d0bba17942f38815114e22543b48b2b05fa11fc308856d11020e2c5fa8b3087170ec41c5838700c2263c06284ed053928b62df85bd145a2cde2df85bb0b620b1c5238a8708fe26a430582fd06020bdc40984bb0ad62a9422183c7166e10ac046c08d01fd2a1e2de85bb15a2224c17e896d180215ac48d4a478b62114c52345438b7a150c2ce85a70bba17942f3888b112a2cac6478405089a0f922a1c5bf0b7a150c516c815167222522a1c5bf0a860e9c4d482fd1015150e2de888315a229f446682fd0a86300448dc00900161baa3e9c5bd0b721db451888af112e22ac25d86330b620dd45fb888c86eb113c1e084050b5e2d845cd42e78b16163417383750fa6186c3cf87ef887a28aa3e9c5bf0b760e943f787d31136203c4e6889c8fa71fbc1ba82e70b16163448d85bb05ce0dd43e9858b0b1a28b43d147d38fde16fc1d287d30fde0dd417385bf074a162c2c68a2d1919289e004800b0019246e2ee8a2d0f491d4e51687a686eb0b9c1ba875316fa186c44c4753874a0b9c1ba87530b7e16ec30d889b101e159428982c319291d4e2f783cf0b722fb21bac2e706ea1d4c48d85dd18811d4e1ba85bb123617742f388a70a2200d43a9491b874a246c2dd87b892370dd42df83a5058e1f4e4e7881486eb0e942dc82c711550b9e3f782e70bba0dd4442861b111501b60e4820900d90dd63f782e706ea17a42ee85a90b7e)))) (q (q (q (ReplayFast.packedGroup 6 0x177440e43f387e620f463e83f306ea023401c8779080e20e400f85dd0aca182c1fa82cf0a1e20fa1f9cc8906ea023422d861f00721e1444c84070a1e22121bac08d003e16f42dd80390f060fcc20588830a1e3014448408d803e16fc2de808d06ea100441d856d100119561d784a4880316fc046840106ea1954379c61d10291bbe2f285e70015195600f86550adb11fc05f854387fa169c40e440186ea023400f85bf0bba150c23f860b0ad615b42008021017e22dc622844308a62a92200c47f0802009445b8c4508a6249a2a1c5bd0dde220c2a1850f11211bbe1ba801f0bba16f42c4858d119a14b42a188910a1a29222a1caa1003d0dd61ba883d18fa150c1ba883f0a1a16fc40085bd1076023400f86ef0de60d0c41c46f38bba0f045f385b301220cdc5c88a5c86eb0dd42a181c10c3e2144385889886eb32241ba8543011a16fc4b3801f0bba07042c480bf0c3e214444c888507822f9c2d983fd1322121422c8a27098228922a1c543107a31f42a1801f098e17742d889ab0aca2fb22a1cc8908b7007c2ee85b10aca0e9a1f9c5bd18e50e9e2a38bec86eb16f4626408d803e16f401c87790f0602341ba83a70f010dd601c83750a1e1e1a046c039011a1de21bac0390b7e1dd42de878303820aa43bc801f09760dd423f85650a2627bc27a8611052229da1d3c3a7071718743c543758072023630f8784803f16f42dc803914621e3444b80bf18a216e451880390f1a1db42de8897017e007c04583f31089022e150814f0372258200fc5b900721e342de8897146202fc2a182a1003e116c3e3401f8b7200e43c685bd112e007c203888d011622941a1808d12ee1bca045c5b900721e342de88971462007c203888d0812227c30d88ab0c72022a00fca310b7200e43c68543054216f444b80bf0eda039c00f87c7188200dc250401f8b7200e43c68a310a860a843a8888d0b1a007c1c588a4803f28c42dc80390f1a16f444b8543017e0a843a981c10ea222340738313003e01cc1ba893b00e222aa3a8c5b90b7a225c51880bf17ce02445c8875105311d4e2dc80390f1a16f444b8a31017e0a842c5858d113e27745c882990ea2024404787531119150e2dc85bd112e00e43c68a31108a290c3e383f38a861024520408b8976144c2d8808b04ca06dc2d783f309ed290e05f8c428a8716e44228c4b0b722fdc452850d148616f444b85430e1622325fbc5b9108a16f444b8a3118ea227c1ba8c4a96ef2fdc5f3437589761db41ba8b990b6218cc5bb4c758b720b9a045c4bb0eda2e642d886330db62d840454c518f8e310e151845b836a28cc22d829897270a8c0da8b9316d9310615181b50535306e4e788d50b5202ec4c54a57836a295a56cc5e515b1305e0da8a5703b52fde048833692ef162c4bb414f82be053c030436787560d9a5e2c51717892fd62f384850c152fb62898b990afa15fc4c4807980f20eda5d6c1b300c12e2e004870e966f060c295450f8686143c3774aef8012002c3724a778b52169c14b860707f928be23f8357080128b62be89f180f215fa4c9c1b709ed2426605899912111dee3bd8c8e92d70b542ac895988da1842385c3430ddf16242c6896a87172564046c58901190dd62d8844f06ea2e6c2ef85e1191d02362878a6880db0d0c4b5403980da02341c585bb0b7e00e43778a81102611fc17e829f0c1e1afc2d4899317151bbe1c5808d007216fc03680cd0b161634377847f0e1628b440582730d2223f45d689f1102128b62df806d071600e404680cd0dde11fc3858a2d102a16341398a770496145c5774a2d819a01b4046838b0b7e00e4377847f0e16162c2c685dd074e2cdc4058a2f10211bbe3778ad0807316f41c5808d00da16e4066876d146222bc44b81b5145a223420283c10a2e206c60c88810072288423c8c208073145c60c8881053e0ff40628057116a00e403984aa945b16e4036838b146222bc2de889717da28b44524bed853e06d4519879a97173024101888104921b1a377c1b505fa0a7c385829b052a120c3774b3992261842598c40502ba11443534a7788fe10141e083fd0b0e230c39485f1085a1a9c0418153018d1c2e0da82fd053e1a34307438b8b1616341c585bb0e16228453b8a2f111129de1c5808d115e2a0423f840506ae247a385c38b0b762104385884d8c3a229a385c38b0b7602342dc88af150203341d38bf711110e2e2c5858d07161c2c2df880b04e61a4447e884d175a2042426c38b0e1616fc4058a77085a20042dc8c508e170e2c518808d00da2b44385868b8aca1a2a385c5bf15a211fc202884d035e020c385468b8a2e1a2a55fc35509f520de22088368cab16f430e889487170e2c32a808d00da294628b81b50aca1a2e34589ee8cab01b40da83550763145c57e438b871616e46258844871702341c585dd103a0ec403644358ad6130427d438b8b7218cc2dc858b0b1a0e2c446827314ee1a4421688fd175a2dac452438b8b7216f444b808d00da113c2d9840507822a1c434408d811a16ec32a838b1112226c53b8435086e306a4c9c0030dd10e2e32a85bf0b7a0234036838b111e203c0da829f14661e6c4c9438b8caa16fc046838b101629dc21a8437182e20521c5c06d036a0e2c32a82fd053e0a542d4829b0042027c2c6860f026a015c195813b14a119562df85bb011a) (ReplayFast.packedGroup 6 0x15840e28b2a8303060400383cc95ef2bdc3f94b7f9802246c588c54d08a6260a57bc68305aa186431c89a912e92a660048b109093066c32446838c3a1fea177c5dd0bd220b2123c11b05dd00761d98247003907ce0f9868304f11d6e1cf8ca085130f9c3ad8a9915ed04960928cb28237046c144470d943e2dfc20d44b791be1a4433086890dee095400f826f019e09fc05184e90b2a12dc386884889d313a41ae84e29967046c090873299631a244fa841a995f237c0558b8e995b0eec655c0ab0e6532a630685691352308c43c840f1065329e23f8611194e15940108ca2994f0ebc22a8611095215a443c4ca590f2115447d4ca388fe169c6304ca1873a2e744354c238c1e18342418c228a53087c30641ef8a5207ba64fc46d0cf532762f489a88f3b1e9c3cf87a3103a1e7264dc25f03c626f264cc2790f912be657c8ba0807700ec52c4c978bc2110c5944b8d80061c3a46ecb8d0e25069e1418285034e069446e4c958d822ca2599c3bb1666238a63ecbc1101d24d60a189348d87257437846c18b4e177c2f08c7c84d709ac19b463b880622e421540a5814a034229cc5390a661b021d6c63b0d860eb2649c54909b132462f685ae991b17b46474bbb815623d44fa8bba803b15442c24017802e2a6400e4bbb97761bc2058c101012d022e25d851309b2022c19a4001800202c2643c5a70bd617b463ecc8f07c9314e2a68c5298ef061437d4c75836a0a72635c11d00fe22ba634c10101391a5634a8554870b0f5c1c281089623002c5884c49803e1dca60bc5b10fed0d261a483d68ddb142c37644b38b7612ca543c5b5150d2db62e38b6c80270d1c00949d18b8a2742434c29f182d140e2d988688967140c5e64333866612ca49ac01f126923a600f88e896db140c5b64909854624225e0c5c917810efe2e283be8fa3007c3e8441b8b8a106a121c5c504851d3e00f874e8e7b007c39e4c3983822a4a4ecc44f13b129862a78c388437151c624417d843605f2062c021018a01822aac143019d10762c8841c8a8b15542a28978922b237c48a8a1e8e570eec50f86c506a627d4530872a937f0d0c4df4af382e206aa0e5c035039501062c185850a7e15ba009c041005a004c5794c5188a617e252cc5b10a32151c46584d88e571bdc2588a590e5611a2627ca3511292ece29688d097171024574441b87760db21dfc501176503ce20d83bf01e525161898990915f006462740c38792030c1fe484b806a14440e6441d883a1ae2332c6650c8d10fe59488af173110661168945063103c61de83bf01e10e0e1c18419087d0cc60da892e84b7096c5c5432f86620cbc1ea884a988713f44ce4c41869e2e6a52ac4ff14a9306e04786fa980b141454f49d18a120d4c4e8407980f215fa5fbc447191d2fb648889ca972b1b141e848f784d623da5c8c53f0c5525764ae869697170efc5154b6d83421c22584c1a10b8529de46f87f093b3111c4ec4a6f8032006c1404a518c361f12524c3430fb5290e5058a41868631aa517c08f0db51c6e326871a944b06d43cd49ed835a1bea4eec3b907d5273630a8842936b09e43fc423f924208fa4d5c2bf0f91264e2d68b911451264630b8619107925de53a83f08eff061c37d465797d61dfc14d40b18cae02c24b3c4371281007600c801d07e125862a6897892770d542858b6d107d249e25a88288eb7006400e865f0eb522be1c6856c908f08b45ed475384220bba1f9c09507e51d46471882c8e171234201467d866e100a2e5c195044e2f6a2e0c19517b515b601d8b988a8707c40c6450f811e1c421f9c08f0e4502362ef8b948117130c4c94039803e17043fe401f803e16ec045889b115e00e43c48a81081216fc40980bf145d022e00f8a810b7616fc40980390f1202fc457808b05fa311c13382650dd1022e2dd8a6f003f16fc01c801f011602341f98ad10eea1eb43a28449881211fc2b28517103a1a2c46086110b4e08844f6806087e7007c04683f314a20fcc046801f0b7a00e43c182a3036a159428b8abf118216ac48443f3811a022c00f85bd00721dbc3de80bf08fe10242a1408d8b7e0fcc04685ca87e70234045801f0072112428783f3017e0bf462089b50f8911262de856d011b022c00f85bf011a2b443d687450bba159428b81f5135e318c5fa8c530afd023600f85dd0b7e00e404689cf07e7022c2de8c73017e31dc15181b5053228cc132800d0733187c382408d8f0a0fcc30f87788117007c2de8039011a022c1cc82fd08920a840b18beb18360caa224c4490f050e661cc808d003e022c18985bf00722b443ba881508fe10240b186a700e2202c5b188468733023400f808b0b7e00e41cc8ad10eea11fc2048163126e12ac253856b0712110c5524399811a273400f408b8b7e0e6404585cb901e161e30d8814811716f41cc856d0072143c2e5808d003e163417e82a117d602fc14d808b032a0cac113867c8adb223c30d88948a1f1e1430d878a88b72c243ef440197222f9a1ccc08d003e16fc01c85890b0e16342ee85cb07e632441cc856513020b5417b87ff074e2044287827110161a2420383c10b66264434f8c69055a14fc0ee87ea874f16c41d34399803e02342ee8bd30b1a0bf41508beb029e0cac11380bf07320a6a1f9c9cf0ee90dd60058b8a811b007c01c808d06ea0fcc20487790716)) (q (ReplayFast.packedGroup 6 0x15cc43c84a8946314fc513498d8a7e27924c4c5c917751e96094830c8663142c1a18bdf131a0f5a0e2c61d0f4a32243fd8989003e03340e2827303e722ec38a85cd14621734505850b114e228c2b28330838b095c177882d060607140f9889493131fec00f8043102a237c5e086891176225447a87150e7a06542e68989146314443e249898d1622f650588a68c6317944bc43cd88da106a18bc63101aa00cc0d3431586060a52123c3b508da11ec30483ed13ea1c4c2e684fd11820f342be420f881e129a0f9c9a91802329c54b4125872212a208dc4551645020643c88fb088a32942b089e88087186430e8125115602042d185b1114a010c40b861f041e186430e8125115617d40404043824a18643fe8043015632a2040c0430c32187409288ab05aa0c4c3fe811b0202050c6578315102e091c296854f0a8e14fc2a687e1059622946108263082a09e404086910d1e1f1c33088eb0aaa23440f94247824a186402187fd0776187445586390bf210b4529411b824a186402183bb0b7a1ff430e88ab0f4e0b0441788e30d2222ec33088fd0e2a0c5c06a8cbf07a9010e021811b024a186430e88ab0b6222942d1861f0bea083e0928619113e049430c87fd0626187445582d5079e083c3d3814304f21ff400f80cd0d2222ec3308715019e173404f8989075e32ea107c6190c3a049445582d5058220bc47182570d2223a433083170a1a13fc06787c703e722a404f8c7481031864092886310fe1dac04081f304f22ea4107869100621984123411b8c3e049430c87fd003e22f430c8125113e1ff400f8313008609ec30e88ab0c72218c43f82d5079e03342fc842d08a62f942218aaf04b62ab40a18c210b9a197428e811b0aaa027c05a86531312094c1398a2b0d220ef433588fd070a19fa4c4c2970552142c01d88a480cb18f403280d4917b186430e81251156199629685470dda229216dc50b0b9a22f45ef4065828618f43368555020604240328c6a8087049430c861d1156205c02185b114621ff445282d991be051e45d80f38e2a2b92021c619024a205c30e88ab05ae010c3fe8255113e051c16d82d911be2da4348868f0cd623f447580f30a5a151c62d88a481e720bc31c887f0ed617e4160842d0f4e28ac081810901e601943324043824a186440b82d7105e187445582c10f4e1ff412a827311761c54348866b02860b6c16c8a3104de173402185470a162292021c2c10f4e18e42fc82bf085a114c22187e11456042461083bd0086019428e8b3e917f158465c8a268cf7115c16544b79312154c53c4125862e12dc588867b05aa32bc30f812503ab0eec00f86190c72183c2368733013e0f9c18980cd130204c40ea847b083e209c44d8b6b11c6226445d84ff1191075606683130c3218e41f383bb003e183c2368733013e04c44c0860d0ac222fc0ea88271136280e65888e2917f007c1298b7f04e507564c086d1052e0a745018c23055206b40ea88050a9a279400488c50dd210a612b81ef89fe23a2098c60d0c1e098c4cf86d1026210a40f7413193460aa44cf81d504c6280c306860f117e3284245813103df1d6415f81ee9943201461148bf84c615842a685f515310496092880e8ea722fc474412596220b544c088130e8a201c33d801f0776049414486190c7218346008c230ab2328403185b1102213fc25885cd0e261c7c37b892109c6238c3a94b7f8d121a4413789f511fa2e741ad894e94070a5c14e81d7055112de18b84b70c322c4431c867b003e0b5418980cd19862034639860d180215842b2891b16fe224c523854d075e168c4488cbb09fe027c50185cc9987237c45d87151302282c44944b78c3e12dc16a8619162218e44d487610cf60c4c066860f0c1a260461684850912158444d8a270a9a0ecc66180d5019e009c04f8cbb0b46098c65c85f9059605ac1c9846500f5330e00f865d0cc22ab438e842d0b9a2dac27f889899770a5c14e82a903ae07542c244b785aa186458886391352203c33d82db05b20b5430c8b110c7226a43b0860f0c1a260424485590ad2226c0308063096d2c4633d801f0c3a0b5418980cd162216a42f385e505de2cac16b88e3102a1a4445d83171912198438a83af019e173404f84fd052e0a7415481b503aa229c2c284ff0a92228a588c67b003e32ec1298b1104e60c5c34888bb04de23f438a8cc1929e32fe1af85cc997718743b4867b003e0b5418980cd197632fc3d28b110286187c1dd889d0c1e18346008c2308da15843998b2b003b027c14b829d0552075c00e82d2997f187416a80cd162207146444cbd85520a5a65dc61d102a19ec65480ab16232c446444ca991be0c5c5c74b118c3a0b544d4889495ef209c16b880e874712141d1467b92ea2bdc34185bd0cf61f8c3a086190c720eec16a8313019a3004307860d08da32a43c981430e66027c6118561162225e42d1854d052e0a7415481d703aa2012588c561162225e2654c639079e115c3a08ca89973153422f8982996f186431c82c10f26155432e866111ae1c7454785cd085a13fc58e85f88cf72bdc34182d505ae1f94096c0ab0c3218e4307846d0cf61b6431e8555025932d66508611154a14fc4c1842d092e32ce4a084fd13c132862b08b1115492a661bf8a98879b086c3e2850d114507163b483e7079e308c0ad860d1802) (ReplayFast.packedGroup 6 0x229c2b280a1159e1f7c0628607024a01943e240c58aca16f41dd861d0286010c308846d0e66027c14b8c750f8a08b418c86a90d5a27d438b8b9d0b9a0d4427e828a81432664308846d09061ccc050806080df187444a83af079e03342078a0b0a0a1c4c4a0842d13ea0f34252401d8c3a179c2f28b2b0ed2050c021847f003a159409286110f8a266456787df00cb08b418b401d8c3a179c2f28b2b05de1da413d88a70b760074032852d04360822032c61d114e0f9c42f887b0ece0194216806e803b11fc4cc8ca30c2215a4062400f81d218743b481c50286010c00788950b7a03fc02983b50416007456588a303cf142c054c94b143d00760748143038a187400788950b7a1da407f83bb02020c4c453801d105a079c53f861d112a0ed402181430b7a014c10582db06ee0eec21684310876091c30480a90b060c6427e8c5f0d59091e1da83cf019a2c42054c0630b7a217c43d876708f6091c5958a610152147461387de86ef14b42a488a3096213fc4ab42db876a187444a83cf019a20142c084fd0c1225042168b1084171da411389af06321f14356851118bd079e30e800f112a183c3fd846d140503fe4cc8c22803b22543b480cd15ba0c0c1318c010c1e308c595846d003a1cca007c0e90c3a21ec3b4827b0286040402183e708fe26a44f7881d185a2d1418583030ab220b40078b2b01fe10b445e871f0e2a1abc46b831902130f4c2cc86b90286010c08440658b76050c021820b03ce163c03286b8841716ec0a180430b2e16641e980658d8a1b3c37b86af00ca0c64105822709fa20120f3c1430086079c1bb83190d5619a446b8384801f187445385bb001e14b42a48209914612c427f8343099a259416d400f8702187445385bb00c60f9c42f887b0ece050c021806f085a003c0f3858f0d721b1436786f70d5e18f4032831901aa0824274400f8c3a217c43d87670286010c00741e780c6050c021837703ce0c621bbc1430086089c40284fd0b9a042638981090e3d01be1da88a708fe23ec1ab806f14160e5c38f8715067a18f446b855507aa0cbe04f83b9080508ae2218c011306153c46c4207888603fa084c69f00ca081c15640ff878e207423f842b06ae304c07f400f8b32097c1e986cf0d5e18f4336806506320354084822b001e18a20f3c6a90d561ab434f86690c6e0ab45a6855511ae0f4c4d983bd06ee079a0e2c32f0c3203a4568841d0c720c4c1d18695038a203432d8813130215940fa860b061a11ec10e84df1549196e30c86390746196c5528c971022199e27f8a410b99196e29f85f9085a29fa0e2c0e902862b4420e86190c720e8c18981c5130215940fa8937061a11ec10e866709bf14fc3f541c581d2010c0e2825d1056209405585550cb6198447a89890e3a0a0426f85cc8d37158429f89e10b0213f411385cd11e60c6234ac61901d22b4420e86390d2a203434d8443192e260c408852d0dd91a6e3a283a3154a32d429f89230bf20ed42168cb28d2b186431c83a301d2050c34a8565126e11ec34d86678cce0eec48d469b930214fc15987ea8d2b071412a87f30ff202ac65b466788da11ec655891a838b03a40a180430d2a02ac435884f038a224a20ec61d15a2010c44a88150156155432d866111ea262438e828106a217340ca84fd09be2bf4453432f8c320c4c1978639135211fc49b8225168a20741d18307061a04cc1ab84030b5a0f1c54c4307874611fc5a289a907ce0c1c4f48443078e0ad421543a38a9a3142197c0e9065e1bcc23f8b450286010c2df861d0ed220b412e8695013e0e8c2d385e708062cac1ab81250f8a1a6c2888ae2874720b412e885f10f620740e288a6865f1bcc074861d0bd2207445389ef0ab20cbc2cb85bf14161414389871f0dee18f4271827d0aa90cbe42f887b0286010c0e2c5bf14161c4c0e2871e862f0c64478869a824b0ebc2b2851718c618442be86bb0249071647a863d062d03a633380e90c3e1e7a074c66711a629e400f8619038a18e4074842d08be112c557832f0c3e289c45f8b450c1a0c2c245432f8896117c30f85cd0ec2289c51884fd185a22fc4f889e081d3199c53c801f0c3207142f783cf05822e7c47182570d121a4445d89f511fa1c5419780e90eb6187c2e6841d111e2dac1dd894f180e2262074c3cf0cce29e40e282c1173e238c34888fd065e1a2434f82571306186431c85ef0086187c437841d197214fc1578a2701d20e8a333c8e114f20e0e54d89ca81e3095c20e82ad055e078432586670dba03c41c18a2a91c3071453c82790d2223f400f88e114a510762ec85db0839294e22b8983079e0334529847b126e15cc588c40f0949294e29682db131923861f3847f126e115c4c185251972294c001800511c20dfa54bcbc1111d234e53c8619038a18e41898795152e32e4588842d08960b042fb87ff1456234c1dd8c4c91a70c4c4f38561168a183424488d29623186431c804306262c4430f8c7d18e52c461608983197214fc4f38bf5078e121421585690c1e03d4186479597da1e5254bc63908ae260c1608cb90a7e2a5c4f3814d08f6300449b822506191ffe12a82570ffd2a5e22b8983058232e429f89e708f6247449b4a7994f225d2469c8d3061a085c1db85808c770f1c242863a94f307143c9845713061d0465c853f12f211ec49b8a538ad2))) (q (q (ReplayFast.packedGroup 6 0x70e13386b482d71afc35a413f991e1362098c60911f504b616b8bc0824b10145ad4109890e1d1a079c5cd11f21bc2062c53f1479010e1e3848507f9003e30c800f008603143fe85b101e32294040c01f0a160202062c00f0c32312a021c00f0086186430e88ab0c721ff400f80f10f4e050c06287c708321f8415f854f105e17e44718257085a230c1378aaf0d5a17340e18318818b003c30c87fd003e187c44f861d115618e407980c5114903ce1d183cf007503c600786190ffa007c30f889f0c3a22ac22b86390cca17e2062c50b0b9a1c5446b8953066101be13c87fc803b104c5f8400f81e6031430f801d001e0f3c08484c70b6e01bc092889b13020c0c5998b9e80df042407980c516660074062810900de0c0c25a406f824a003c06283cf0212131c2db861d003e03cc144861f003a01bc2ce85a300860c4c06686d10c1e308c4c081d508da018c42d8877028604fc3d182c90fba09e434486910d3e27d447e80f1138220ac04f8130824b003c062810901e60eec00f801d09fe12c42e687130e3e0494490830311c62c5a084c61d0c3e003c08488990b622272084c61d018a007c00e800f0b3a0f3c096816b0b6204243b188a1060626642b28829076a182c471847b1176263438a81810af905ae2ce87690b6e229c07f85130aca0ed4305857d08f6086a096c0c5003a003c09685b102120c0c50888288213003c2ce801d0b621d8c07f83b500a601bc2d18313019a30044c68108825b1874062801f003a04b4181882d03e6238a096c00f0b3a007430e876901fe0ed402983cf0b6e01bc2d18313019a300410d8109958232ea079c0c5003e01bc007861d112a16c44488ae51536031630f87f501e6031400e800f02121fe42ce8565098e16f43a080ff041202a2084c0c50b7a03cc27f80a881e7003c30e81c4818b01bc3f9401d80de2b44007801d0c3a010c09680c517820424572806f003a2a6c09640c5801e01bc00e812d0c3a2b44021880d112a237c2d888bb01e6031200ec61f00860072096c06f001e18740e284c70fe60eec568859d008605ac3a087e3015604b410387f90aca24dc23683ed0ce627d412e87130fca1734491820989fa2304638420789fe173438989f5177104b6021860f025a11b43f2825d0ce505ae568881501560f3c066816b08da182c2b288a709fe25042e6842d0e3e083c31e83a8838b305c3fd416b81560eec1f686d90da627d431e88d70e26330406841258b3a183c306846d0ab2168c4fa86f707da2bfc27140e988da1c32062c89117822042040c5cd0e3e1c5449088d7137d01be30e800f008601bc040801f0c3e22742d88899018a15944c080e9101e0c0c5cf811b828e238a074c59f11be2b1434487bf11ea145c37a873c818b020400f861f00de003c30e889d0b6222644c3889a810325d4037c61d07ce003c2ce80430c320f3c248847f103a27bc30780a10ad204cc04f802100c203a43e8806f098e16dc0408303179220ac47186910cc21554067879d02760312040c0430fa2007c2b480611026020427f87950b9a28042aa406f88fe167440e80a1013e183c5a281090606046c2d8806f1052155448c88e28237229c508882c821320542d8881081d31fec3fc85b10b761fdc27f85cd0e3e18f42aa879310f2031622b88fa81431684630406f93de15a423f87a10ec621e4616811b11f61114577401d803a203a032cbbd1849007654b87f4801f003c644801d0d56187c45d806f00ca2604181882711c61fd2037c00f01d2007435686370aaa187c3b087170c32322431c806f101e15940fa85bf0156173444784fd074e2fd442889af0afe318c518401d801e18646448639079e187c00e8065087e0e9444c401d808603a40a1861f0632089c0078619191218e408083cf003a203c4c085650b7e182c2368125130615345188bf5195a223a032cc890c32019435586ad0c3e1c5c44d85bb0b9a13fc44c8b6b085a2ab43fa406581d232240a180430632187c44d85bb00ca14b42a3889909fe2f32032c5bb10de089c13d861901d2322431c8313020203340b581430bf210b40328303104e282c38a88d7151e0422032c42d0ec20f3c0328719111e118c4a08389160d01be007801d0d5622ec30f880f11be1fd200ec61901d2003c64486390286010c18c82270c3e2cec44d880f018a17e4050842d00de0f3c0808125101e2cec02180cd038a007404f89350fe9071621683cf07720f1c1e9846311ae0e2438a8585030313f42e641258c12107c5068462818b151c333889881431d8430c863906260404066816b02860f3c2fc842d00ca01be44780ab151e245c2aa40658c1a183c38c85690912118c03083890726161403d84fd004e198c2e6401d88260ff2007c619001e18e40e280e902020f3c18983a3003a01944c0856506120c0c305847b00de14fc26084df0bf2125c1aa858109f607dc146818103d901960748101038a003c30c8639003a0e8c0a18043079e0c4c0668a8100ca0ed434d822b00df246c54c83bb04a6098c4bc8a2b059610b44c24065803a0e8c18980ff00b2059c0328b45041e110c1bf4065874611ec1bf853f0d36125c2fc401d874611fc4d48b45003a2a64004800b0b5a0a3c33e401d93520c0c1858206801f03a430e81c50286010c3b4800f0b52179c2f28b2b003a22541dd85bd00de) (ReplayFast.packedGroup 6 0x20ac3ff8813054e049436188928643007444d82370ff21e2400f87650c860c8409d888102ca0ca42b4861108fe1274449858309fa173438f89210c7a238c067882b015617a407f88128c87007444d820f111208dc3fc8765089a11044308b2f0ac231644b68497090627ac15380570a5a14f42c188a109fa1d4a190c01d11361fe4190852d0c8611ec3808b2f0a7a1ba2380c52d0ff21524374c9351141190e48e8610864308dc191820f111217ec4da88bb0e2a255c453820f11121fe400e889b003e1d942e68ae509fa2284402885b1845083e11b8789001e210410783230dd1083e32188a70f121fe430a88a911e6003c0388841079e08dc00e889b0eca152429e8861165e11ec10783210fa5083e4d4861110b2083a374c643114e1e243fc801f0dd2185445485cd09fa003c0388841079e007444d87650b0a20142bf83af12261584430870113522cbc23d820e8dd3190c4538789001e21043d087f88c871ba43c4800f0c862102374c7f90f12007c45d87150b9a13f40078841079e08dc374801d11360c8c47c47a18e3e1c5449088ff0f421e8a47fc43d155908de11b88d28f431fe415d87a091a726d445d87150ff2007c54985cc8c87243c3fc4237846e21044268643046e210416dc7f9153618644ab42378c86007444d87651232220411b82db114e113c46985470a3223fa469c8d310561fe44b2c257079a22824abc01d1136113c3fc801f12ab2dac374cae511410b6e3fc8789003a226c48c813b0c861d9430a88a905b6049437449198ff2234c41582570c861e2400e889b0eca246445386151152092c16d81250656204c44982d50d852466469882b0c861fe400e889b003e113c47188bb0e2a092c57285cd114213f42a388ff94b22ca42c283871179234e46988f191e2185453d88a891a71fe43c48765003a226c09d82bd114e185445482db11a61ba64098caf1125190e44488f3030e1ba43c4800f10821fe400e889b0eca092c28c88f9114e01c430a88a90c8614b429e8549165e11ec1e5830901fa03dc41587a3087a23fa321c8051226190a47cc5b10a8e232c57c48f38ff202044504439803a226c4db886081bf053c06f896282d30b14453401d8ff200740b487c3087220ac398c2570d33143447444398c3e210415d861f10821e8c15e82b9114e1f7400e853508721fe40b489550c6905a63fc8169102609541e6801c82d3187c00e8841053e092c0b4832b0ff2210417888f282d31cc430f8841053e092c00e84910eca23e40b489191822255c0308ba70ade0dcc292869892af210412587f900ee16144a5c52d126b142c3a949198c3e21043fc801f09fa186c2e688a70e3e245e490890f91c60af441548f98ff20aec479c43110551cc630f884111e60bf439848f38c3e21043b287310f730a7c12586c713e6053c63389088e63185c45444218496151c28c857f0b6202dc4b1814f0d8e15bc487837301222e8200ec61f1082007421087a28563095c15844218c361ee200ec8a10c2e1fe447987c30a32186c45385470c3e21042d882bd1056095c125857f0b0a12443b288a916d615841c48b2f186a107c2108889174230dc62b88930e620072479c7f9187223a43fc861f1082095c30d882b11e30af445348b3877622ca0b4c05500ba05a2358c6b116192386053813d019d234e17b8c9c917f10145df48bd8bc2177c5974879889e1854453485b90b61f0c2ce85a510f20dc41b98519040d21e643088778c2a22a2430c5e70bca2cba42dc1c10c2a22a42f4882b04ae2a4c47448598ad2220242ac85510b1213e23f86dd106d1e86471882a81c7092c398890b13e60cac030816301c626e460846bf8b7614141a986be8f3b254c39289fe8f2b007c12b85d708d10ffe28b887d146d02e61e480b907fd1d662eb82af137a03ac07688608e8f0a1c1418121016504c6489813115cd1cce00f85bd0fe51c361bf800b00120cd419c83e48e0f183410e852a8deb175423446f38aca303a1fac3f506a91b7623f8b44839714240e546c98baa1b2236cc06702911afe05589f513122e5c4b583f08d5f17ac64646ad800e025a355c97d012d1aa62418c588d371dcc34ac25711d11a2e2f389da8cfb11ec49b4673932218ca334c2b3043a07b2332c01f09110e163f383850cc71ec432dc27911761c5431bc01f118d18a62278c948c0f1f9c2aac01f17c10e161c281870a531f9c41f8487803e2f8a1c2c7e704f222ec38a87050126007c1c2848703220b2c2f185cd0a0a210459483e31731121e1c287e703160afc243883e870b1f9c13c88bb0e2a007c421861b107a0e1455e44e980d20722265c01f04f222ec38a84898a1a1732243c8190863095c1e64385824a0e142e6441d8a2e2c8220cc4051735104e23d844311f50f3628588e8876318342d4829d013e0ea61f88a750b990e8628b89d4870b0d54282850b10820b3c41f437794be0c2a198c51714bd0c662b284fa862f0b5c5a0430b8dd213fc37243098bce10aa16dc24b0d8e059444080ff0b523022147c17516e90a362de83530a0a1392104c3a10e0e1572093c25d14890496202847f07820ff46188125168a20dc10484a5024e0d5c1da8bad0d150a2e30e888a84a717a42948758848f15242c2422b84ce132a105cb8f11bd082620286a6840f323c64941f3836a0ec20eac09f0fa1)) (q (ReplayFast.packedGroup 6 0x1d5400a80cf0db20342010c02500420ee41dd84030eb903962748bda81c70124488874080a311641bf4049800a000c028800d0732038c002800300921d143a0801f02621b6c17e8beb053e1cec4e780ff0039038e002800300a2003407186170c650146071804905561d1402d80590046008402885a90bba0a74605831b061d0146002800301ca1c8c3a280e3026205a4382800f0e6e1b6c02480510e82095c0ab85a30b6224243b186990e75055e3a0800500060394391874501c604c40b48705001e1cdc36d80490556014401280230746055c484873b02da0dfc21a853f0dba00742fc875d0a0e0c9a0b6c4430cfa325c2fc85650ec614b457a801c82af0e8c0ea80030b5616b40fb837f088611ec33e83090bf205b42b98157095107de2b0853f168a14ac2fc82db03ee125c56341d5980218342b0837e82d3001400186db12da0bf42b086d11802168c1d1837e8263039407186190e9a0b1c56b40e581c601243a2800500060394006861f0c2e1d3436d863305fa273c3a08beb003a007c14f873b01ff141c52640e581c616cc02482ab000a000c22780e50e0a186436d863313060e8c29f837f08f630041e18309021a05b2072c0e3089e01243a2802300421d0412b80e5053216a459483cd0ec5039607187450542000c43640e380921d140128023000a000c3b480a10e9a1d0412b86150db60bf45f589d3053e007439d850711d1028630e876880931d1402d805900a229c40108023133e1db4002800304c60a7417886190e09010616086e6807723d4378875d166218543b6401d8142210401d87dd02d200ec3ee80a11082007444d87f90eca1854454804100e22224220844d165e15842a089eb15ce2ce2020c0a11082185445487650092244c020404981c60284420803b0fba091430a88a9003a226c10781630eca0ed447d8ac708f62cbc2a88049026201ec072832a80830104444801d11361854454820f014221040b18c45112600ec3ee824505860cac3d182a5087a2a4c4a040e38c2a22a400e889b041e028442081630eca12b411b8833075e01844308bd880831854454801d1136083c050884102c61d942058439046e20cc5ec806080771fe401d88a10082229c059c5351269010601d8041112602cc44487f9114202844208a1f122e1b3a059c8a10166007444d844f041e102c050884102c6288445e88cd0a0614fc07f40b3841e007444d840b0ff202844208163114e185445484390a160d62020c03b003a226c10780a11082058c204804111120c84107801d11361024050884102c616cc22784ad08320e1c5b24041841e007444d87f90076228402080b306ae2e2c26a40b3803a226c10780a11082058c3fc87650902235419582a1054a204c56287c2808311ac453803b1142038c2fd820f003a226c20483e703e2028442081630eca0754236848111aa02cc02a83b5095a010422b8ab70a3502ce16a87f90142210410780cd003e1d9425082f300c2204c3ff882b040a237c2eb86890fa21a7c39782af055a180403f811d03ca156c32c80b283ab1fe400e889b041e0284420876503aa128426ac8130827142c54f40e3841e007444d8409014221043b288a90c7211fc4d481d5122500ee07188930826222400e889b041e0284420846b114e10243fc801f0eca0af4415825704e622ec38a803b090223540c088f880770284420801d1136083c0b187f9003e129c229803b118e1f0a235c01d1136083c050884102c61fe430a8071188a22a2209c20f003a226c20480a11082058c2358321914e1854454884f0d4d038e071888908d6229c190841288d716d4107801d1136102c3144413841e007444d840b014221040b187650c2a22a45b18a21165e14f42b08ae70afe244c35488d48643083c00e889b0816028442081630ff213f419088a70c2a22a421c835996c62884597856112da2a7c40943218b6a083c00e889b0816113c36084d51199038e19088d30ff2083c00e889b01422104209882b04ae0a941dd8163003e1d944d68273085a1a2434888bb13ea23f438a894f0b9a0cf41ac8b9d08da296425388a701c621da209c20f01422104152801d1136058c47843218ff2007c28c87c3060f2a6c46342378906129a050c0a1109907560b089c48143028423540ff87862cba050c0a1003a226c11b85e3119a16cc107801d11361d941d1853f06422cba050c01d11361fe44448619115208dc2f180ff1026190c4d4830708fe028416a81d481ff007444d85e3041e1d9407f8add02c2104c5978a4711e5190e3fc825511260eec00f88df117628ac38a842d12a908de32187f9105625942d882368cf718643194237905608dc0f88313003a226c16d846a8c87083c00e889b0eca14fc2a68b2f064211ae30c88a88643110c23d867d0ad215cc45b84a885b719ec4c142378c3222a43ee87f911c622ec38a801d1136153c3fc801f0b9a13f416d8561046e16141d78b2f192e142c45042db89fa15fc11bc2411525083e1078889046e210419082db114d0c8611b861d108108de11b83211152083c444801d10f2226a11bc3211152007444d820f111208dc3fc801f11a60a7c409846b0e3e173457284fd0c2a228445385b51652325c2a388cb117a177c103446b88d61fe2194c2250add0c8600e889b041e222411b87f90f120c8416a82f705fa) (ReplayFast.packedGroup 6 0x1b865578a0a8dbf016c0fb830c8d3313f418646578146227454d8673003e20f44a2889f0c4e1732186c60d0c1615fc51681370e02085c385830c8c4f07042838851074f016c1d340a38146007c2adca9b01bb231c3df40a381ba221400f889d0496028c407829f057a209c47186911176198438a84f38b9a13f42828349836a156c00a8299004e2b82051c01f1222028c2a38ae51131028e00f89110b9a13f4279889f04aa092c3af885310de15fc2ac82bd058a0b1c41388df0fb21e7c2eb82e10d121a445e087d10d3e1cbc47e80a70146326c1568601082e079458686e10dbe189c33f843b069113ce12a801f11be177412588bb09e61c5444785cd09fa141402d83f318c62fd451844f38d1223d44fa886481bb22743c287a10f7e0a94442824b0f46203c279869913e6242c19583ff0cae018405f80dd111e24ac28c8a3511311a6612582c5057a209c12b84a1006e1a643e9851914d622623e9c24b094200dc34c82a5133a2544210800c89e70a9427e850509e61f0e1ff803709411ee6250832a8f47092c00f88df11761c542e684fd0a0a142c44c85470ada286421c474985fa1d223d0c79b11391b1e15086c68f37007c15e88270f13095c4b9476d9416001205cc0b901351da638f89210ec3238c3b047658b2e239a3b1c5c30ec30af4413475d901e2bdc56947578156256a3aac9f50dee2d1a3a6c2490e59037e1e085ae8007000c06f474980061ee2210c0030841022e001808a8acf000c2b3414f8006053a224c003089113ce00184f280af000c02b42038006080a3a2c0030e911d060018b608e77000c5b74435800610d239bc003135d03f600180fc8e4f000c3ab4233800608ca19ac00306690cee001833a86f3000c1bc437b80060dea19cc00306710dbe001836e8943000c25046bb80061aea385c00313311c0600189228de7000c489446580061192374c00311a90d36001834c85e7000c17940618006018220cc5b3089e1062373c6750c7a2c7c01a885501a11b6612b86d18a2223a21bbc01f0df5010630e87110626000c37d801f06760dec19b8705001e1c8c020893d11c622ec38a86190c3e173436d89d909fa25fc1bb4041819a02c402046cf945202fc204870a8d8707dc0da80a0876325641d846b988da180226dc56905fe18420abc6b90be100760ab801c8653136c194442189b61082354c6f300390cc6198801c86330c6400e43ff87fe00721d0c3a10039107620e801c8d4f2c8400e44df89be00720f9c1f3003912de25b801c8d332f2c00e468b93be0072045c08b003919f660a801c8cb3307c00e443f887e0072321c93b003918a6512801c8adf2a4400e456d8ada00722b5cbfd00390236046801c8acf295c00e456589b62a022afc92f00390e9e1d3801c8ab721f400e451b978a007228bcad9003914564c7801c8a272a1c00e44fb95420072224c449003913e640e801c89ef273c00e44f589b621c2279c869003913c65c9801c89db2afc00e41eb83d60072275cacb003913a65ff801c89ab1e6c00e44c397a6007210cc4db0431130656a801c89772e9400e446b90360072234c981003910e65cc801c83eb07d400e42cf859e007221ac9c900390fce56d801c87472d0c00e43998fd600721bfc92900390d6626d8a9286af297400e432794be0072190c727003906e60dc801c836706cc00e430b89e200720d7c1af003906de0db801c8613159c00e42db89da007213ac56b003908de2af801c841f130c00e41b5836a0072102c4eb003907de28b801c83ab145400e41bf89b6146a0dec4db037905b626d81be82d313ec00e413f89f20072071c4f50039028627b801c813313cc00e405b8aca0072028c4c10039012625d801c804b136c2b7402389b60d5a00ac8b500390016289801c80071d0402480150ed2000c00288df11761c5430a86db0b7e00942e68051059e141400e402198ba09d200ac0150042177c29f80230bf101662348712802b000c02c8761089e005202cc0210bbe012402d80050006187c30b874d0db614fc2b082c5057a07b43a0852b097a014454f4021800a000c04c8059001a187c010874c80b3110c229837e80430284010837e80a3001400184fd00b10086002800301320144391841f004210b40248ac30e81028604c83890722028402485bf01c61732050c4fd0b0a092c5444051888e014204cc0490b7e02643b686190c2e1d343b082c500461d040b488df11761c542e684fd01421d8c2a38c97119604fa0b4c003002b005404d40a1800a131c0c840238006001402480250046167c2d88741153e13f427b830a81331d044bf87630826012200ac00500060054006861b0c3e1da4163874c80b30c2c2b28c2e807714f42be4015802a115c3b4861d000a000c228872300e21d0200ac0050006005415d82c101421c1200ac491020201242df827b004a0014001893d04ba01643b4861d0c2a1d3436d874111be1a2434888bb11ea198438a8169171a026459688bf00761d7416e80ab002905a60248169004a00141f98c450eba24545058763059e1d9202cc049000a000c49e85bf04f6016c02c802500460b1c382830d0e82186447186db11762dac4e98715061617320b4c049000a000c0ae87050c3218743b482c116d624f43b1874104ba0f320abc5650d1504c612585190b0903fe2838a9e802b))))) (q (q (q (q (ReplayFast.packedGroup 6 0x142c41a887b10e6092c52c8c970852323c47c40298c2e21fc2488bc70052142c43980dd07c500a643f801d0f6e00a4389871f13ea24841398bc700b60e7c1ce801f0b32095c12a83eb103e201c43581b503e6184c1fc899e803b2f1c1ce839b003e1444230877d09e617341b087130e3e0cf44fa8921003a219c1a1875b10e602f4006843907c502f65e38439178e085443f88e3103e17a427c401d803e173438989f5067a0e7c1ce80bd001a102c00e83eb0333166447440bd803e173438989f50e3e248405e8bc7073e0e7420e83e30782101c43f85b30c662e6c22c844701221acc1ab800b0306137a05ec01f042a06642d9839f073a102c20c844f10d627741f2401d978e21ac1e080bd10fe11fc00e80bf07f902f630c8615106a21ec0b185b3089e288464a8b64803b21ac1e0847f07fa02f400e86dd13d220dc32a44f3951a1ada230c511006a0d9438d85cc883b2e2443543e38c3621ea1d3c00f10cd0afe4cb8a08842b185443d41998c2e003600683a7104d00363fa88e311761c5415f800d10a200a600f85cc801b107401482bf0f7e00342a580050b6a1fd428a821507c20f8c0cc8c870db2209a10ac00d005216d420e854b0312001428a8335057e099c2308215113d0666014800d0b6a10742a58189000a145419a83c5033110763fa85bb057e1efc2838be0845f27dc1ad8a66805308bc01485ef083a3212117c7f50052221421e822f0f0a0034007883d048a007c01482bf0f7e185455785cd113e13f442885070a960fca117c02909e6203c46f8615113e22ec38a82bf0f7e08bc00680290c3a20f4122854b0eda282c1f944f3805210f427986210ab62abc3b64621990200a22adc00d09e6152c12284610afe227c2b4814f0d8d13ce00f87a0883b2d3c00640158f86005215fc3a7104e1fd415f843111310e9e00683a7057220f21d3c0290bde3222164c0b71345017e133805e857f062c006c00d0fe9055e39288d7087a055a129c25d0de9085615f83f3042a2a12006c029001a10720eec35503e5003601485ef190a0774407800d05420bf43a4828f031902262d48c46801b007c2ad80290fb200340598898801b077440780290bde187430a883d113e0a7c12582fd030e0034133822b052e1d14044825305a1077660282c905aa26ec3df83a703b9118630a8028874f00a420e851900b600a430e82870a2e20f42f3824b09e507764dd87bf0fb20b2416a80290bde226423081f70c3a185441e889f0496016c28b81dc85931f6400f88e50e7a0b241d388df0a7722ec38a8a0889e7318c51344c397b20182230c53518f50e9e0ca8029074e107630a889e874f095401482bf083a2264257853504e21a3c475850b099d0b26472873d032a095401487bf13f6185444f822f057f001402486a6850f016c30641dd87e6318c2ab4199809216ba090c0bb17f500a601487f481bb17741d340a39286173203fc05b0c1501e60fb813e805322740518029088e17842d985f9165214b432b4029913a028c03c807f01ba203c0cc87bf024207741b98255146200a413841dd83321efc4078a2703ba08be562889883bb0d2c21c4199907a203c12a801f153a16cc27e81990b4a177c5138207079a22620ccc24b0b66066444c84ff0852276452d8a26833313f42a38b290afe2764282823681bb20f406e87bf0ed20a7c3c2801f04960af441388e30d22198427940dd8f3620f203fc079107a2274051801f057e1d8445d871501b900a600f868911ea22740518079107a048415e8827140a0b243ec868f0d0a28ec34f82550ebe214c43782870b86256c17085d7033226f415781dd03ca01fc08e8399144e0e04163879f01de233c31189330dfe28fc014822f15f614ea1ccc5df00a208dc29542878b66227c31989830986016c4ec8c0d00a20e6406f818303d9048612a82c90fb201e441e889d003e1d7c4378507034211840e3822f045209c434488f513f60a1c090864f0e6a1d8c31042bf907a0afc19e8627144e323c1c783871132092c2c282bd03ee209c476896e8a2706d428983c509a9189e15f83e30bbe0dcc2d9875c857f20f415f8626885307dc3ee42bf88520afc3e9880e8fbb092c29f82370afd1f4e54f850b0a0a10e444c475999361d6215fc3db13b216cc048800d098a0afa313c83d085216cc313875d946217e2313c83d085216cc52d445d829e039a214c2a50b66007c2d385df13b2289c1f280db012203841b78971101e237c45d87150496310c2e642c980f220f4162889c857f09942d740798146227403c82bf0a5a151c44c88510ea50afe3df83130b660b2415f8619113e11a44c189d908ba0b2c15984de857f1efc15f882704ae186444f85dd0c4e23a2164c619085216cc44f85dd13060b2415f8c3513b2209c2b082570eba30340118be70f0a2a9c43a475d88520afc413895d0eb910a628383130b661f641168619113e260c21489d9059615846078ab9101d01e60518079113910a622e897f0582226421488268f4714b43a94079803e186403c87a197c6226203cc89f0a8e14644bf8a7d13b227842b080788ddb177436f46738b6617846194657926a2262051c89d0146195c3df86730a5a221400f85470dda2262339c01f107a251444f86730dbe1e842d8898711311e863398885107a251444f8983085a20f44a2889f0dbe) (ReplayFast.packedGroup 6 0x22ac363808111191b5647184b48d8f18cc2d980bd129617e2145c61f0c3a22ac580828b003e2322145c5070a1a0a2c45245638b6602f42fc428b8c6616c45b58005096e02f42b641ef904607bc14544f189e202dc314428b8c3e0a2c3f882570ac6186444645638fe2016c2ee85630c160e7427d8c6f11d107be3f8882304ae187c30e86191116223436385610d5a2dac0f788868d8f1b1c30c888d0c3a222c2ee861f0daa182c1cf83af0cde1cdc2c046d58c321874445861f0a0a0ed444685dd0fe218343858a9f10151b3e282847d06a62372363c8230f76141c34a87f08d8307c416546bd82b601821c3c4d9070e15f235bc39f00fd1ace1f9805b18c6160c2ab83b50de6145a2b1c1f70bba11a403f81f5073e191c39b85628d5b110c10a862a8d4f03b407786128d0b0d5404c430f8612016c187446588ca160233fc15302ca018233dc08b165119be2a68b908ac70e6c1da80610c56158c29f857e8caf0ed4006465594ee202a327c3b508321ee2325c39d0c1d191e1d786090c871cdc2c1463f88860854260443f811610fa31cc619107117ae54d862283d7012411b89d70a7a17ac29581eb0ab605dc19a412180a60482316c61d1089189e002844f007617ca311c6150c43231c00f87fc890705940a984828be70d842208c20820703b408145398cb61ff2256c7fd0aaa18e427e85070a1a22942a38b29009210b41c64493857a18fa01dc2370075052600f825704e61a2447a8b2d09261bc465786d505ba019c0a4438d93c60cf44ca83d685d312f45d0408b8cf6022c3198539071a1ec428885b90bc620642e6871f12420ba21c6c08b0be6177c2f086330982178c40c85a5031607543f389e304ae0e341c388e90b0a185c39b81cf0596190c0a684ac8a73022c33d85e3103228443f3401d803a14e2309c01d119d0eb600e83ac834f00740d3456f803a22ba199c01d0665067600e819c85d700741754149803a052227cc01d10b913be00e8932895300743374261803a18b212fc01d0cfd08a600e864e83570074325418d803a191a027c01d009d045e00e86bc81cb007447740b587361152045c1ab003a070416284f90a2212a43f882c70f261f2439f87e90bc61f9431985b90ab6169446387130e2a1c7434f802f0ce202d404587e309560b8400284390ade1d6419e835100d5022e0e082c509f216a431985e30fca12a43f887c9058e1e4c28885b9118e1c7c389869f0e2a00bc2ad80b501ca1dcc4fa85f30b620a8404581750319039600e86750c7a1cfc3f48035163e03440e486e70eb2027c0ca89a10fc502d600e86330bc61f9425487f10b72231c38a802f0e3e19d431e873f0fd2165c12e825f04c21f8c312865301ca1dcc01a8b1f109603540688229027a2d7c05a40e5803a12a43f886330b72231c38f86750e261bdc4fa85110e7e17cc2ee85e10b4e16a42d285b10542022c0ca817501ca071c19a822909b210e432384ef051a045c36787f281170a644fe809f06aa022c3f944f984f222ec38a86330b72231a256c3e308a90dae1cd844e835712b427c801d058a1eac2f187af04ae12a43dd82c70f1e09dc34888fd0d121a7c47a87a90f660e0431985cf082e06340b7861311d21eb428282e10b860ab410681ab03ca0daa309c5f30b4a184c27e89e3070e1614191831d051d184e2f185c78d2a1eba045cbb70115156e003818c89f312b42f985a50a32092c50c89e289e719640da8a3306a913960da855e895b17cc2f085df0b4a16c4004800b0dae0cd428c84d8895716e451c8b08895318cc25584ad0c660b1c30b84a8898318644af44ad8bbe178464785a50a3217cc4f144ab8c320e121b7c09306dd12a62d880bd0952037436044a9858a1ab40c644a796e61732252c59704fa1392213c425084d128e3b8800f0f9d127e1ce840907f512760a9806089371ba418083af0c2112661cd836108a1125e1da86f280ef114c03b8450892b0e745a244918ae6182a00ec01d0fd912361ce860a89171144227812b02ca120e03086e90612160a1a4c1f70691069e2e381a6890317143954421854a108223fc5c517b9081e1b88206802b0a9400a436d8b8a0db223ec5c5141111ee0af874c881b124420644678922119a231c49108c510462488410876f12441db44798922123222bc49109150036255800c88ab12a40064453894e0032228c4a50019113e256800c82c30584006416582ca00320a6c14d001905460a8800c82a7054c006444d88f20032222c4450019110e221800c88831104006416382c60032202c40500191026204800c8893126c006441d893e003220cc4a300190ed61da800c8817127400643f9893200321f5c49700190f8e240800c875f120c00643a788fa00321cfc47b00190e7623f800c87370ebc0064361889a00321abc45500190856229800c83e71144006415b82b600320aec4570019049624a800c81bb102c00640bd889e0032014c15d00190076014800d003a1edc5e381f7017a21fc02d88c101ba1bcc41a812506aa0c9c09f85a5036607d40304125889204941d3877c81bb016c2608c6d0c2102f605e8619106902f600f8bc7003a1edc014800d017a1c4c10a871d0ce21c7c49089f503ee0e7c1ce839b08520374439850b06c20cf41a188670832107206ec24b11f2296464b8c8e817b07dc2e686190c2a)) (q (ReplayFast.packedGroup 6 0x1864145801f1486173435482938e3e1a4c3e64291832a1c240da416b880a2e6a051c16b09461f5405187c90f9e07743ef82138bc6186430f828b0ac60c0c109425f8c3a1f7a126c7e10a8e29f461a890482d71f3c0b582498c321f820b5c7a90546028c164830302d5028e3d487c9003e09243ea84a301b20eec12684c71492142c051424d8fb609243ea87a9094603641f387c90f9a095c1aa8a0f0cb109263e487cf059a186430f828b0c66158c05e82cb018a0e7c30587210ae6042c22a42138c1e0e7c06241dd8c3a1f3a0ecc7cf0bbe0df4216801f0c320a2c0628561155e06060c0830c83a722ec64c411f823e106a0e8c4470bc20f0c281406d84ae01b20e7c185093a0caa036c4b10a0201b20d6c29f052906160b2832a82f714641da85830b0a14941944179865600a4168411f88da0032073c39f0886115206dc05b09d9017e151861f030a036c02f817b01cd017e08f81790c321ff406c87f10fee0f9c02f81dc81b7187c0c28053023e05e430c87fd01b21fc43fb83e703ba1cdc1da81a900bf036415180db077e25c437d819500bd06a60b08248830b18643fe8af1121105e630f8091012a1bec0bc80d7030a06a41da80dd049a1e820d4c0910df6099448481748323097c5c1411f8c32187c15187fd032206b437d8267016e262c484803702c2047c08083b50e6e062c4e384c70ace1cdc12341918546017c3bf417b816e31da0bcc09113da0a8c0bc805f0df505e6151897082eb18643fe40d982ea05e406c80bf054610244c989fd036206d40738061026e008c57440e7806e0584073417981b20a8c50d81750812264a0bac61f01b20a8c05f897100061c1400180d9012220e40478797054628cc0da822b0792008c514840902de000c41f861703162364422416f8686288c36588eb12dd047e60d8792822307c40c840d981b207dc27e81110546047c13281ad062a20943f982571515036608885fb000620ec0ba817902de061406c416f8222242401b805302de0a8c39b895082f30774088417584ce0994375416f830e0d5432c811f822217ec001883b01b31bac06c87f28223000c41d8619112d036613380d912120a2a06cc0b704ce0a8c14582c9052e024430f81ef02c2282c1da8aaf0e3e10b44908455002a1464323401591c6249a001c00301b20742001c0150546047c1218003017e27f4519802303520a6c4b885ad0806102417e837908f1000e00181a9016e05bc1098015022205bc00181a9016e061c1e7809b0c360b1c62788a282df000c08f82a30486015c0b18749022b1ecc175848f083e12841da844e8007047c151800300be05ba001c003023e0a8c121805702220f3c0bc8185030e05ec3a4840d05d6193c250872d0726013416381150b6e1154213848e82df047c151824300ae076c0b78711058a14640c8416f8c2a05ba08fc1cf054606c40a7879f023e0bc417e84a1054606c40a780e7039e074c0d68111079e05d44a881d9145e185428741d9802a026c21082d082eb06c40a781cf05460b140fe872d02ea186c32741759156185c327411f8362053c14841118546047c495814f02ea07643918267016e039c59e811105220a6a088c88d0c2e10240884291839e0a8c19541d983b205d61518175133a015c121c2fb17d107660ec80dd0122084e30b816e83b324ac0a782a303522f4402b806103b60a444f941a98546117208fc1d3023e06a40e981d905461c8c0bc818513fa1d2444686170c2a058c175888b09420b1c1da879b08f506a61518267016e28cc4b1829b167a053c44680e70c2e044208fc0910f4a047c0b7c7490db5047e00a802317ce1edc27e816f030a061c3a487e1114a1ff40d4811f105d06a60ec82a305e21e3c149411f802a16ec189827b0382095c480825709620d4c34f86f70486138410981a90cee1a8c381855d0bb2079415682b1023e0bb23dbc749112d1e962fd8091002a008c5f381d90546185c0b180dd17a202543d28379091e1ece0b182eb0cae12823d2c16303b20a8c0c282eb09420ed43d0cab7089d11764b1845c8f3f0a441954249889e044c55b4111894209244b1814f0546193c39681fd02221e6a0e8c2a303a200dc250829a8f3701341c9c3930eb9159e28c87f68a1f0b1c28740158ace00523c7c0d7065505460b0815100c10f161e2833885a707c4169476d8812192c30580770eda114a3c2c10f02cd1df6305860f0edb1c2c38082250f491da647a8ad28e370e7c22944dd832a13f42ac84dd0e351d8e11b8b2a8ec3103c229475f891e11523aec3710736115409b848e8eb71f9415e87e68eb30af43f243958fca0af43fd42eb82c60caa13fc57b0bf1084614f81b51839019e13f821111be1a4433088e101a2082c03382ea83ab185430e88450c361d3412581d50bde0a94195875903160b4417983b5006e01ec2c2839500991d660c38a2e8e9b05940a9874580c21cd618481b30abd1cae2268c208a37152c28d471b8092038a37fc01f14951bd6509828b0ff91bc614588448dcf007c21e8ab08a3f2a6c23e420389422aa4101420983e61e9a035c35309620d0c38987150e3a27d437b89530ce2106c32f824309c201ac09182130a3e0822363c8d712a62d42145c61f0c3a22ac14587c70d8e22945b585470a3210b410a80bd0886223461086dd897a0e32363c61f0c3a) (ReplayFast.packedGroup 6 0x210a130c67b08722fdc21f41f98906161422a83a70dd1045e397811703f2098425c86010dc61e541f4847483130624021449d8016002419b449b801e1e1a23cc783001e220a065cc2b01950ace15980428317062c021445d8b06318c217c3b70d0e0154039816d933a05b2210c61d0fcd10362ca847e87ff097417089bc87e718543fd43e789e618a21dfc5c506a627d437b8b5908350c865a087e4848b0914021430d8e16183a16cc53f12c10b3622c8a5a85730ae402142cb888625e210bc2170c190b0e161804285930b1402142b385720b1441642b18eb61fea143c5bb010909a62b185df0bc21304319425f880a247a126c1f500b615fc374830c849307d402d81f70dbe015c2bf422b8a0e12aa109c5d7055e326c353420b86860f5c36588eb175d06060a686bc82bb27c41db412d841e06dc27640c589661eaa051c0a3058e20e2051c2c70709011e21786128087010c15887c9008e1f2c20980470f961f2448887db0086011c3e587c9018a1f542df85cd09fa19ec30b842d042a110c58d86dd1209010e3f080a30fbe04b402187a8825b011c3e589bb0f91010e02180470f961f244a4891113f2282c27e850b16360fca051c0c501461f52062c7c9018a1f840ae805b00861f3c09687df008e1f2c30d821306021bcc37483b509d6160c3ed81f7158a1ea20aec047180a1f2a096c0c5008e1f2c12a88e90fc2010c3e7850b0a2214143ed87a906420932062c0430f9e18543ef812d0a16144428287db0f52022c33d8429088e0312096c047153e1f2a021c12d0f9a187c30e86190fbe26940ae87d5017a158c29f804282bb18743ef861f025a1f3430c87e1008e1f2c4d588df0d221a3c47e88eb02ba2dac3ed81810a5a316a0c0c61d0fbe186430f87e1025a1f344d580470f96237c34888fd02ba2dac3ed88bb0e2a16fc0c0805b09fe17320c0c61d0fbe18643f0812d0f9a269418989ab008e1f2c46f88bb0e2a16fc0c041d98ac214ac159860c82bb10b42218215151e241424a87d6825b097c30f812d049225fc3ed80470f9609741e687c8825b0aac189815d0595021627f8bcf12dd010e1438085008616d402387cb03b21dc42df897f0fbe186c0b587d706aa0b3c50486bf0e25042625f82690b5d021e1e18405089a0ff445c87988087323c02180858fc2185433d87de80870f0c2da80470f9607643b885e707c202142d780870e4e1f343e480970212031c02187d7015604b43e782c70fbe082c09d861b0e3502161e180470f9607643b885bf009212fc01186b5174602143eb846d01560d4c4bb8a0883b31f240ec80470f9616fc33d82d90fb5076602387cb0b7e07643ed850b045507660ec87c8852711b423f41d98fbe07643eb8355008e1f2c46f88bb0c2a1c543f0847d059d076620382870b6a2e6c048834b0d6a19ec3ef861503b21bbc3f0428f82be093c03d41d98c3a186c30a81d90f9e1f841da86f30c950a1e3ed850b050d076630d861503b21142143c0470f9616fc115ca9d0f91084e30e87cf0c360a1c28b85e7077e24120ecc39d0fc1028e30d80a303b1077664f87608147084c0ee824b045617bc02387cb0b7e0d5405185cd141613f416786b28457077424a82130496011c3e585bf0146173450584fd00b62fd463189048427011c3e585bf0f52084c3c885110b9a1c5447f87c884271f2430e87cf05761f3402387cb0f5216fc3c440a381461c7a0e1c5bf0a0e2492051c9211931011e0e1804701461f2438f8aaf1242238c3e682bd05761f7c21e87908387028c0e187c9003e0a7c46387a883a7144458941c38592070c147822b0d69070e02387d70b7a0eec0e9871505921f2413c85cd04260a4c34486910f9a0b4447e89ad07aa10b40e18795099219ec3ed41c383a60b24109829305a21f5c2de804701461b4c1dd87e113860a3c23683ed013e070c59e42c981460b5417e82f109420c7418f87e10f9a1f242eb85b904ae0ac430b83b504e61a2445d872f0e2a173427e85850b0617dc15fc5590d721152158c6150fbd0a4e10987c9008e028c18982c70fbe01c430a861b0fc200a40bc849b0dd215e41d784548427028c13182bd0fbe185430d87e1167a31942f4860f039e04d437440478f921f5402387e104260a4c30b86150fbe02f400f867b15ca1f6a149c0a305e20a4a109c2130fbe0ac43d4851101460af434a87cc8563028c00f829f057a0ffc15f87cc8427011c0ecc6150fc1011e05182fd0faa07643ef8213059a0bb4482861b06c20e6c1df82b10fb6323c2a482c9008e0e5a1dfc36107360e4c2f483150f9a152421887da8727136c33f8454862b180c1d786e90b010ac605182fd003e0a1c4b684b10ab20ac2023c60f17b20ebc030804705a10b2605182fd0c1e11b414382c918f20ee41e0847f0fad0b26051896d0ab20bf40ec87df003e12bc16442ed8bca2f5a166c1d90fbe028c17e801f0b3a16d4143896d0fb6156425882c98c360ac6143864b0d9e1f5a109c7d503b21f7c05182fd0bce183c30d839e83b3028c17e85fb0bba11a44b68561049a1f6c27f80c50f4630d2062c5b3018a241422c85f881471f3c3e480a30c3a186430f828b0fbe17740ec87d50426158c3e6852d1636031457a86b683b31f3c3e4861d0fbe187c1588443042a076448242b18f9e18743ef867b01461f6c28687c90f9e))) (q (q (ReplayFast.packedGroup 6 0x3d409c40f7809214642af846b0ae613546108ba101ee16742154087803e121c452828b108a021c41786d904ae1f1c125851901fa09cc34888bb0cc21c540678a09013e1d3410f84050782189c1fe83b507c611340308c21036611aa10fc89706aa32bc32c881681fb0e6c1234087810e0a2c4228499090e22942da801f17561f1c1258519127209e42c288bb076a1c541798a09030e145411b821f0d5e323c07e8727056d021e1458845090e229406685490a7a17cc610808705e2156c5d587c68ab7092c28c829f1832073a043c0cd102e021c65788968933121c45282790d2219844b48a1487cb10c4059882f057a22aa1a7c2bb0f4d08a621e8bb507ad048609083e4803b08a400e4121869e0dc41cd849916f2113a08ac16302421ba408a44598bf630d422c80408aaf1e2c007888a8aa7177419085628a1314245c341db858a1e2a0b6c16d03b5010600580408aa316c42a98215130503ce2df80f28a9f110c4af4545803e2b9224dc8011016003c3ba438f871e221a020c00900821c3a1dfc3bb09620d0c1df8b94871f126c41f41f1871e0e441f240438a8a010a0bcc1f102f106a60f881a88a37146c021446588ca010a2a0c1f116a5148e0f8855a899307c433444ab94c2010a24ac73b008508ce1198042843f07c410f448383e225420fdc1fb008508d611a8042809b07c402642018402010a23ac1f10aad08f611e8042831f07c40c7404b83e2012a0f6c1f103d9064e0f8819285a307c416843d18a82010a1cac55100850c862a7804283ff07fc02141fd83fa010a120c241008500c60188b26862f16fc28385670b990b5e25886ce822f0d741f840af8d3e23d42eb82e10b86256c1ff8795041a05c405784c90a46045a13bc2770b2e29a2140c6ff05021fec16a861b0c2a192c3fe42cb90861774592856283870b5c4d340ff81fe0b2c5b686fd0d3a070c3fe86190c2a2c2415841c385962db437e869d01fe12ac0e183d106421f9c30e83170ff60bbc23a80bd09050c86204816306410b2e28385bf147203fc3fb82cb0fce12ac0e1816307a2102419087fd0c2a2c241ca4321873a114c0068389092a0b5417b8320892b192c38c8630859703fc0e183d10c3218743fe87fb092a19ec10a82ca89f719ec05e842d156a20e21e8c0ff07a112fe0a8836a87a3068428385bf07a21fca248c5470ac50f461a9892d08f9070e30f84910e3e248446f861b09221c4c37b8b6d038a1fec2b884910e261bdc0e1859511ea141c45881a10b7e139c5b6871511ae13ec3f382bd0fca2c7404585f9085a08ac3fe82d50342141c0e4808b06b60f4430687f10ac212fa2b8c4910e261bdc5b687f70eca070a2b3cc3f0e3d08c602782308a970a9c19544ab89f62d5c25544fb8a0e16fc4bd44f7857a20a2255c0ff0ee5124628389f8881b0f1413385ae87631be414841d7858a185c0eb878c874318643bc4315889a114a162c06d0f1a18643bc8315058a19ec16386aa862b01b43c686190ef20af43bb831500da1e3430c8779057a1ddc05e843f0f0e142c34d43158a0a1a6a143c519174101b60368315050e27841f58b44862b0e842a6853f06ea0e7c1d883930ef2039c2ee854f062a1dd4305860f0ad2060446c43b18a9a14fc1ba839f0bba12421d0c5dd00da09342dd87730bf60e82036c5fb00da14fc24a87830b7a1032036c5dd07622ca427b807f0c16183c2b8856313061e042558a0b00da2b3438f44f78bf60e741cf878306ea16f42a6840d8ee60e8654d83a087630ec40eb8774876310b405e8781050e12543c183bb15861dca1d0c78d0bba282c12488c70edd0c5630c878d0c3e14fc2a683750a8e1e1c29685dd073e01fc63d8772850f110c2a5406d86061ddc3c3806d0ee5075e3b981d70f160e843bc861f062a0a1c3c3897f085a02f43708780850f075c3c583a10ef2187c2ee83150a0a0a1c1a187810f46158a143c28706290e8618a8505057a0bb634d877683af187430d877905fa0bb40eb860f0bce0dd41cd839306c21e04038877283af0bb418a8c4908da0e741cf83af0f060dd4374839b03ae1e1c2a48581081a0e820ebc35305fa141426384b10742318c1d881bf03ae06c40e743a18ab21b3a18ac05b09f61e2c27b85a50b3a17942f383a106ea1dbc288855d0f0e159c18a852d0ea61dca18ac5e50bce0dd430e87790c360e6c18a45679906145a2aec005070f15241c344f789f61e2c27b85178c3a1de227dc6a90eee016c62485dd12da1de428b84fb0f0e142c58a85cc8a9708541ba45178bba187c280450f959e010a280c39d00fd13ce29f854d098113b62a5804289d722443f986cd101912fe2fd84be89b7186c3fd44bf94fa30d44bc44b9888225e2255c59d00fe17bc0e285b314861fc2251c5bb14a9120e3f8861f0bba128c38989f50906110c10a8979092a15843f98b850835128e25181750a0a18743fd861f03e9128e30c861d0c3e1ff43fd8bb103e9120e0fa867b0fee177438a895309061fc45d98562890707d433d87f709fe16ec2ee85fb06261cfc007877300d61fcc23ac39d0ed907d62ee831300fe07d402d839d073e1fcc39984fb05b21fdc2b182490d321fc43d583bb0b9a0d0c38f87150cea235c1e8842d0bf2167c06d819516ce01841da890d0b01017e02f87e288b316cc22c89828873185445143e98c32) (ReplayFast.packedGroup 6 0x11fa074c06d073a17740928b290ac603a4067c8911486220a036c1770bba01fc036839b076a1074594830d019e10242b289b10c1615642b98569130601842d0812f0856246c16b8aee81ab28d457740cf8bba033c2ac860a819f1774036841d165201fc011839b02ee033c41f895f09ea12c4367863b1075033e2ee807f00da008c20e839b02ee010431d806d073605dc02085dd083a0ed420c87610ac6154c39085730c221c0408686c080db177430781770bde042c02a80f5043a115409d8161030201b441c855305960a04360406d80da177403f81ef107e13fc25885bb1062018c16a83cf05160c0c24d85cd0e261c7c47a86f70c7a033c06a80ab025a1564271827d005a069a145c5dd00fe07bc41f84ff10321a543f340f58216177403f817701ea003c162840902c20aac22a40f5821605dc07a80dd02c21ab422a40f5821605dc2ee828b08b207643f886ad06062ca422a880b071e1aec07a8a9e8517042c02a85dd00fe05dc29685470a9a0c8402080e703021b0418182810fe2202c63d838e85030ad4390410b82ee1774380828103b202f42b180dd08aa153409481670216028c39080408503177403f81770516003c162840905020aae2168a7f04dd0a062ee8280851717740bb821d05031df422a421d888608544af41ef82ee177459485510a9d05de2ee856102ee182a0ecc1ef107105de2ee853f0ac20ebc0ec89e10b021cdc0bb84df0a5612f40df4177875e158429f81d90bba11943068177099107661d7853f0bba0fac1da898300c2167c383412d926e0e7c1d785dd091a0d54096826f12362ca42a6839b1122260c2be85810a16167c11387370e661ef40df85c1063104b62ee848d075e14fc1408b291306167c295860d03b2087403083b5145a1604232873703da06fc09684ea850314fc2ee848d075e10b41f585810e6e1ef455a87f284df110c10a891a84b7153410a858106d6085c1a6425988421fea123c01f163108a63d687c108261eaa0f0c3530ea903ae37482ea803b17543508729055a0abc2f881e101de03ac00e41d588821b5a0d1c6b7007504461e78101098e026c0038110819700dc065406f8586020a01dc06f007505ee221831480df01bc29c87c680df1ff403788ab0346095420988a5141e0752037c1a30ffa01bc20988a480df022c2d8806f165212442a38519088608541748c2080df068c3fe861b115605ec452867b00de22ec34b82e70a32151c152824b026215fc1c48229054a240c1db4229832a088c39e814f149d05ee285817a843f0aec0414209812a020a0efc29f07cd023e047808283bb0b0404141b583e6020a0d1c7fd0de214e43e38817000600ee01d878c83230b1c041417b8aaa1ff208cc71508f900a6014808281f312d43f240f7854a1eaa07ac4fd09fe0ed402d858281e30d8422a4087810e0fba059c25911d1021e091819081070e0c3c9403b807603c440440678a6a1e7201dc0f1115618b407888ab0ffa00ec452801f01662b9415c8a068077033401d881700ce211429c87c704960a7c2ad84a102f60f9a033c0f1189500ee07888ab0c5a00ec44685b5023203c445580870276019c3e38623006a144438f871d0c7a19c407a840502d6113c19e836680cf00ec446806718521e9a033c0f10ffa0c4c2df803b111a16d408c876b0202237c34488bb11ea1c54504818b0106135c0b5889701562f0437f806705560b4207aca63112d020e28c818b049603f40c389390b0a1b6c1e2823706120ed4004806101f20e9c3cc82d0807703c4455808710c61dac0078845007604f40a0843d0ffa23fc373825b0cba144428287c70286205c12a88df04521fbc348868f11860d1419f85910b2a0ef447e8729031617c429986130952077c0d1864480771e9c0078845079e04640788087027603343fe801f04f21a2434888bb11ea27d433087150c4228243e380050106092c2ce85a106fe03f40a1881700760ed407a81dd112d00ee01d8139184103d607e806107c611543fe80f501ee027c0ca82808287092c14f83488107003c42283cf0232021c09d80cd000a01240418ba1073603f422784550dd20f8c2074083801e21141e787a70ffa0464043813b0ed603342a4853d184209e434488bb11ea1c5431087c70496061c36d83cb02720ed42b984e5102e0aec041882f0292225c07a87448273113c22a844d081d04660438139108a04643fe4139801e050c104888c8233007c07888ab062601c444685f30a7a09e445d87150c42173450487c709fa08dc49c40f18c6603c444687fd02322294594843f085a1b8208cc0f1111a02043fe40f1810e1bd43d38145028618cc42282c9092222941f287fc810f1ff40438809010e0b9c37a87a70a721f1c043801f09261a4445d80f10cc223f438a888d01aa32fc4a640f18c66007c45d87150a8a22945948119141210a2043c087111a03c43e384ad0bd622aa078c087111a03c413c8139105e021c446800f108a007c34888bb0cc223f438a80d50b9a282c1af843f07ae22ac21e834e8273021c44688e30d221984067809f003e22ec38a85cd11fa1a2447a825704de003c422824b0a3203f4505835f087e1d3410f83d507ae22ac1dc842d087a1e9c39a80f500c20ed401d872b08a903d628c80fd07c6115420180f7032a0c2c0da857f102e14f439e8c2105aa)) (q (ReplayFast.packedGroup 6 0x142c3e0405989fe141c3e04031804e14140188313079e028c125802709fa10a406785850736002403680968063009c0188429019e00c4214824b004e13f42c2843f0736142c57740318a0a009e035803b006214fc2ef8563058e020c2dc82bd0592009c162805901aa01fc0868563049601ac01d85b90fe21f943fb85d70962082c009842d0876039c074829f09021fcc10183b502ca06142c08455089e0b542ac846d07ee18041d8829881ab01ac01d82c500b20b2415e82c70a7e177c2b185b90b9a1c7c38a892104f2235c31e80830bde1eac3f887e5045600bc01a8969163e034409e8a43038a17e421683d3151e26cc2cc85950a4215bc0f1819702e5016615e806b007616e429f85df0ac60dcc214856d0b9a1c7c38a892111ae254c00a87ab0fe211c43fb40278062009c02c40b98fc61eb43ff86d080b310a4164853f0bbe0dcc2b1856d0325009e01882c70a7e177c2b180270812008c05c402780620b2415e853f0bbe158c02c800301aa009c3f886d91045009e018853f0bbe158c16382c900b20af400182a101aa03dc3f9873f00d604540b183730076044437480eb091e193c25084550b0210b42ac8063009a01ec01383530b722a3c5c086c50d9611cc37b864d09ce0d8c1b2819f067e0eb2088c2a10006017412189470379035616380830a7e177c2b187ab0f761ebc3de81110f822ca42168aec80b30b2415e82c7010614fc2ef856300d600ec06a80590f5a202c03f811110210166035803b0a7e177c2b182bd01aa16e418985ef024a04b43d582b10fe6175c12e83bb00fe1fdc25880590b9904b63ff8a0e824b14fc2ef85630fe21eec03f8413110d035606980ff01aa08ac3f240d584f21a242fe876881a703d43f140a98a7e0e640be84e880ff14fc1b984bd0b620a1a018c06b007616e403f80d30382035407b82c9024a19ec07382bd058e0c6c191832512f21fdc3c987e90e7e1f941c0839b06d602a42eb84550b0a160416282a708da15642e687130e3e1c54397867511ae254c3008031160a0b8c17284ef082e1fc420281bf091e0b6c09a829c824b08544bc40f780d600ec2dc8be081ab034c03f806b007616e406a8381042a0e6c163867b01ce0af404180a901ee0436483801481ef01ac01d82c5057a039c16485b90fca175c2e687130e5e03dc16a831d063e0afc2c040f780d600ec2dc85cd0e3e19d431e80f701d20a540ca81c7044e160411181ce81ef2c3c0158227178502a610a867b07360704035803b0b72058c1b5845508120374247875d026a311c27580f50fee02a43f840f58ffe23a206ac2bd118a1a544bc40d380fe01ac01d80d3070208541cd82c70cf60b2415e808301aa1fdc3f287ab049616142c081f70652009411184b101b60b1400980e7035a03a639f87e90b721f8c2e682e104ba1c4c34f83ff03ca084a073c5a30b5217e206dc0f705d50356069821500fe0af41cd80d50f5e085433d84310f81035633d806b0076092c2c281f70b7214ec00a40d38dae25e4035803b0b720354504871f1242034a06ac00b00120cdc19d86c3153e2a9203fc54d00fe03546298a9f12f103562a6800b00120cdc19d83210a8e1b0c0c7407f93ca14b4128406d817a03742d9870c80d705dc036852d00d60e7c4f282d9019e1d4a035c07f00d60e4c24b89b0819f142c4f2407f8bee01b606a806b00fe058c2ee856302ee039c036842d042a1ab4005800912f20ce419b849f155609ba036c06b00da01fc2ee8b2907260ebc37480610b02161402d860913e606fa03fc06b0bba158c06a806d0cfe01fc06a806b00da19fc07380cf0bba158c0bb82150d5a1b5c098824914862bba06ac06b076a1bcc2ee80d4819f01ac2ee80cf076a1bcc06ac9b1075e130a067c06b0bba158c0bb806d0cfe039c03f82150cb625e203fc393089e0e74207406d84762baa035c5dd00da033c2b1807f042a15441cd836b01aa096c07a834d073a156402d81510b0a13f41c784b10aca17ec06d874b10721f9c41d806b0a89036e367847880ff03a42ee817700fe2ca4577850b02ee1774067856301d218ac005800900fe0ddc2e6871512a61c7c4908979165209dc577407f82ee177406780e900fe0e74005800906760ddc1f5810d0dda093402d80db0dae13f42e58580821b05dc074807f0bba033c2b1862b073a246c1dd829281eb15a410b858080ff035421685dd00fe05dc07480cf0ac618ac0058009066e0cec19a833912be0104036860b07f615a41378151001a14141df857513c62bba06ac06d0bba0352074c06d0bba03a2067c0cf0a5a03d4085c4ff04a103d62a6854700da05dc2ee8aef01d30e7c22180d588a601dc3be40cf864215340bb85dd00fe14041cf8b250016002448d85bd06760cdc19380db066213f4074406d82ee1774036839d073e049459480cf0a9a0c8459289e50016002448d80410b7a0cec19b80dd0cde142c06a833101b603a636b8195108d033e03681251306167c2ee8449073a033c376824d01b6016c27e81950b02089c07a80e90f6103d6036839d0bba04945948983019e1bb412684fd0b3e036c0ca844900b61604113846903ea007c4748bdb04ae08a418187ae81d31ccc5ed40cf80da04942ee856316520e7423680cf01d2221c1dd847e81d301b41ce85dd024a2ca42b180cf08da03a43f885050332) (ReplayFast.packedGroup 6 0x1cc0fb84fd042a18cc02d81e1063e064416481ad0dd2069c030808b0076065c0138371083e10940cf8355027e001c02681bb02d2167c2fc857b00f600f404884eb0e66173438f892112ce195209fc3710c66009c04d8503186a10442bd80e1009a0a3a039c2150c66016c0f0831b059206b437481a700c2022c0cb8199007615fc63185830a7e17d403989e7084a067c1aa813f025a120c0dd40818fc6202c040881082ff231436b8aef0e6225e2096c20f02fd022e013808b04c2151c002812d046e03520c1c18303d9085630b802684270f0420280e907f9083621e894083d705ec0f0409783d6025a105c4e7040f11b42ac81d880a301440e1803b02d203a41aa4097812e257a041c46d01d2106c41d407788a601dc041806082b7056c0f78454840b0f442324203831e07820aec55900b612c40ae41fb831e0182080c10105a507e608086c083eb0404231414d8202119a04dc10101350136080804c81070534041415b82b6020a0f9c357010507be22280828297052c04141138226020a0acc159010505560aa80828127024c04141eb88be020a0f3c5fb062100962fd802483cb17ec247403b8c1600ea0f1c60f00750786306803a83b3184401d41c5875e00ea0e1c275007506ce182803a835b0c0401d41a785fe00ea0cfc4850075066617b803a832f0bf401d418f8ad200ea0c2c5610075016e02d803a8303182401d417d8c0a00ea0bdc303007505de2f3803a82eb179401d41498bd200ea057c267015d003e007814882e717140f0416b8006156a0b3c5c50ea905762e286ce82a300140f541438a22129a09ec5c50a1104d6024855c825f1634252412d8b6212da095c5ed11ed04a62d982cc824f000c60c41218542090a08ac53f0731043e1068af2821b0b2422d406d821a20e2025c01f0242187c02586190076049c087404b801e0434090861f022a07cc2da806d02d60d5430e804b05de2844167406d822a003c086861d02420334189834b025216a42d38bf30c3200ec56f85e70dde01b2094c1210c3e2f1c087804a824f2a6c50441158c3a039c090801f022a2a6c2e68511024d04560738114824f062c3e24125873e00ea090c48701ad045618982d282230404168401b8b6a0dcc10340198032006c37f8742821f0b3c2808354821b187c30e8027111503de00f85d504ae2c2a074c39d0075035e06b80e78c3e009a06bc61d1145027630b809c81ab05742be40cf8612088409f40c589420c741da85848187111c33d40bd91be1ed42e140af884e0f8406140a58b6a145418482370cfe323c22081f9076a01841d383e108a5028e30b80271399028601383f2813b009c21c40978896020a04ac263192101fe15080bf0ad62dda03cc3e300c101b6007804106de0762035c557108500c600380c90975009e018806d004e027201cc03918e214443ff83cd0f8100e62e6871f0e3a248433880150caa18bc3fb4031858e00c2013c031058e020c013844300d601e4204803900da19ec03f8031012a0af421884b4812b009c221803100d601e4204803900da19ec20a803b110e224427b83bb10ae095c4d682730da210ec344869111761f0447e87150006253c50585cd015e204203cc027088619ec018806d02c605ec22983a7089e0ed4030846d06aa01ac01c82bd00fe2f8c44388291122095c1dd86d108fe1f0418481b300f101fe3fb87f103ce1fca036c027088619ec03680dd03a101b603685b3004e110c33d8371080a3102036c027088619ec2f0803100d600ec2dc82c5057a158c296841500da1cfc3fb87e50fe62b9428587130e3e1c5447a863d12a61d5c3f184d306820d1c03f87ab11a2050a03fc4cf006a0294199406d804e110c33d803100d600ec2dc82bd002a1a2434888bb11ea198438a85cd0a0a01b40a1850b105222443ab881080eb03143fb403180d600ec01384430cf600c42d980ce8063009c22185e100d619ec2fc852d007600c449a81750fcd012e30c803a804f01ac01d802709e603541e780bd04d20e6c06b807f00ea025404b80a300ea0f841cb804b03f5025e228812b0f09025603f80d700d600ec01384f301aa158c2f1809502a21b0411a407f81ae01ac01d802709e603542b185e30b4a02f4134839b01ce025c03f844f08aa037420283f5091e0b143ae813501421b0c65e40a1807602840748168814300ec2bb80a101d3065430c883f103220ec400850b03862d7206bc06b0076009c27980d5017a158c2f182690736039c04b807f0b7216142c084fd03ee0b6c102830901d20b1415480d70b9a1c4c38f88f5124203dc3ae82950c322aec3f340f781ee0a5400a87e309d61f9c09387e481ef04a418740e981ba12fa06ac06b0076009c067809780fe19ec2d885470092001410a80bd174101fe035803b004e025c30c806b007619ec31f80bd0fce01fc27d87b0819f033c31c409780d600ec06a80970147186405140978046009c035803b012e130431f854d01aa18e42b185a701ae178c1cd8219037e1b041208581004a015402e80e881af1014498836b021e035c5f740e98b66009c035812101ba059c3af40d5804e01ac067c03b074a00c204bc06b00760dcc29f82690c7201ac01d80310b72199a018c619107d009e013803106b2009c018806d087e00c401380970a221f0204bc50b004d01b605e867b0a22)))) (q (q (q (ReplayFast.packedGroup 6 0x240c0d142698486186c451426181ae01bc41f42438486097e06b883e849b0af43ff824c834b0694324425b83320782128c19f007509365078038849308543194243807214142aa87f68483049403d40b18162113a11ac18108a9019e22a80670b0108ae2ac80ff00b508a602d858318c60ed4107415982b201820f8c17b052d024e30c80a28063076409281c50dd200c4631897902ea0782018c1d9038a1ba407487330fe60494236802703c216742d3814902ea25e41cd858103e215241ca80dd02f2044404986fb045200c40fb82a684530d4c0df829f04471f8c3b980ab0751053630b837d06e6053411180390bbe061411287e303420af43f2825d0b76078416a828311ea1c4c4634225832e0782111c61f0fcd08761ec87410ef5084625e8189081a1252107c05b03460806039811483cb03a411081d906a21564251805a8353184c35385db055d039616e80e48307071402b415781d2078a09fc1850a55039e073804b0d0504ce04c821906a90466127832a822b016c0f0410d980610d207ac1970655031e001829f0f16238c5b88739105902b6421804b0ff502a612b8255105a084440a409b82c60104013824b054a0cac04d8131076a0bcc08981110315026e05488bb013502a601388a30e2a142c00189f91029026e01388a3085a235c04d80dd0812222c45988948137009c001881502c60a94125832b013602b417a882d04ba09cc3fd409b804e228c0b182a504960cac0638137026602a41fe810d07820f2404d40c7804e228c00188150b7e058c152824b0656010406383eb076a01840d182f3044a20b42bf825d0bae07dc25880230b360ee41fd40c781d61ba40b18027008200342c2858101d21564112806103ce0ae40d48201010e001445140ad82c61ba4195802701620e6c0568115102902c6020800d0b02107c0f28180815b1ba4020816306560ed403082250afe13f40138a9f0ff502a60b1808704960a94195802705ea02a2043c4c7032501c62bf8041804e0104033821b114614b428587530ff5019e30a80088083002430a8441004e222c0048615008207bc22080090a5a10b401380670c32210c2768027001216e41c8842d0ff62abc46387c504960a94028c2eb0222013417983b508f501060f7844118d1002e30e87b080130e44028853d00e2021c005800906760ce4020891b015a02c2020c009093a03a41fd8403081207640998041032e031a056c0510a7a0e440438027015a2caa058c005007902b603880510a7a0e44296842d08fa1c5430e872512be17c405885d503322d2a043c071083e108c01d407180a214f41c8802700b6008c0438071015a12e43f840ad8a0a14f41c8852d085a02b431582211236164c08c40ad8b76107c211844100da01ec54e880a810f086c10787fa80e3016c028853d072214b4043807112f1021e505871502ae07ba028c3910a5a10b4013805100ce021c44380ad0a4a016c57787f714161a940f740ad8722021c09f8051110e02b4216821912822242056c087072213f4282851100e6060c3e040878a16021a038c61d00e1021e013842d0a5a0144033852d085a021c2e6871512a61c94267852d085a2f52043c5890b16007c3f8834316f5019e451888b0a160d0c36387150b9a16242c58b7a80a3009c1c8852d0882021c28880671656228c2938525043222542de84b30b9a0144389871f0e2a00ec0ca89f50cea254c23681c9099e134c1ad8a6480cf021c28880ad00ce009c1c884750a4a149c296842d007603a4115889080cf02b40438511085a16f407a8067119103d60138391015a11d42928527010e0784288861d107e065c0cc80f50fed02b6043851108820e441e88aef07221104005849d0442002437585bd0b9a1c54296842d0f39021e22083910a5a10b405683d109562bbc24e800b00121b5c110832d0dd6142c2de85cd0e261c544fa89530e4a17c42e7858f0b2217442e984cd010e016c0c140ad804e0e44296842d08ea149c292821d11461f040c180230442224423e87150c3a1c9441f85f10b22175423f80ad08da06640ec421d804e0e4423a85250a4e14b42168223045208740118505044208ae31a87f28453009c1c884750a4e149411182290456060c3d881e1032e1eac20987ac845710b4282847d0a5a1e7438a40878b7a0d4c1a0808708fd088e2968027044508a6013839108ea1494293852d0c3a088e3e2810b03050886074825e843b060c3de821981d200ea10bc19903c5083e21684410dc2222a058c0270a7a0c4c1c8897900122cac038862b0c2a06d40ec846d07f203a40e2891b0dd202c423f832b054a166436886d681e7097407942018f8a03fc40a4025844a00940b68037034506ee0138199034604441da820108f5068e0d681a700c1060e0fb803b03c20fac09b8642807b01cc0d1803c82ff009c3fd40418082257a09fc17702ea2bba08ac163004e12841da800d083e044c56483db01ba058c0cb84a105f60ed400681e5080228a44fe8091004606dc19b40a98222044a046c4a105f20c741da80250b0501ee0cb81e280e716940bb8175007b127404c4039842a016c31981e1035a1ba40d3806100f6065c0cc803b004e0b2403981f7007a115c01c85b30782279c08a8183011900e603d808b02fe14fc054858106a20eac123803880f715341d98580807b) (ReplayFast.packedGroup 6 0x4400680450016092c037809d006609cc2dd80630b9a1c4c38f87150dee248446b805703ca00543f8843d1439015e00582730b76027412580630b9a1c7c490805f00ae076202fc00b04e616ec04e824b00c6173438f8921054a11b400a87f306a6088a02bc09d002a05743f94033808a0ae2006c05f001a002c0cc8110801b022400581a302ca00440d68057032e066416a809d04e6018c1da80670b7612c4006845502fa061401180cb006602042e6871311ea03e412e8253065e0a12019c057017e00ca065c44107ba0d844f340bf82ca07f4396405f8112002c0d18165002206b402b8199013a017c03183b500ce11540ad8185085a07cc0da862b0d92231203bc409022601da044c00b033202fc08880bf0016068c0088181024a03a40d6819705aa032c1da80890a1e081448d8bc112f1032e00581ad00ae068c1da85810a1e08140dd8374817f002c008809d00de011629a810b04e500ce0b28057076a103c058402d85ba237c34488f5003e2cb434788eb0d2219ac33089f514c602fc019802d031a06ac32086e308ee0da421980ef18aa011408340bf8b9202ac53183ed07e20d741ad84d0810f0a940654011813a021c008404f8d2a20b2008c01100161fec00f87c5013a14342e6871f1242238c1594011813a013c29a8011126a1eaa031c4fd09fe08a2008c09d009e14d4008800b017e034c008804f00c6027400580bf0a1a14d406681c501d21ba4259806900b604542d2835502d206e433f8061076a16043a9804108ea00c4207836a80c7027400580bf0a6a018c069c1d90966016a031c09d001602fc286853501d22b4425985cd00b61c7c0f083550cea169403140bf8a6a06b40d18165017e12cc1da805b0dd2019a05fc19701d22b440c0850d0a6a12cc2e6871f0e2a19d44a98b55095e0d54031c16900b306540e9404f8016013c1228063017e076402d82b900b2171c3d540bf8016068c0b283b501a5018e005809d01d21ef42de82b901f2046c3d5404f8022002c03182450016013c03d817502ee065c0ec809d01ee25e402d8395073602fa07bc14901db14341404063813a002c008804f00de03a4399850d0572173438f87151242235c36a87f317f205743f881970061013e04e80cd0016018c02781d9031e19fc122854a809f03340e281250466152c33f840b009e063c2328205072a2a92027c50d158a01bc07487f3009e08343f84063813a002c0d681a30466059403183b50112034e033845500b6010405fc1bf0b0902261da81250302143c1028aa480c7068c0b28063035a08cc0cc8313011208ac1da8066811316fc16a850d0b9a1c4c38f88f513ea19d4537808904ba17545968a0504622c3c40184f8811311b40748825015622b2008c09d010e004400580bf011102ee05d8121037a099462340898f5a1dbc0cb82a102c6022205fc011017e0274005850d05720bb205fc00b013a02fc26587e3048a097a05fc50d0332065c06940118326004200cc1ad0dd20062008c09d002209dc3e2406982ea070c0f04011801602fc008876f02c60374122801900d203b40ec8453030a0752076c069024a1b5c0ba818503c101a61b0836a8033058c0d681610345004604e805f001602fc28680110032013e115803080330ae428685bf0626095436a84b50d121a3c47a86f7147628141158203003206540d081e106aa16940b4401984f6006439e81c703920b7c03440118a1a16fc18982d5033206b40d1823300c6059410982550daa12d4344868f0baa03dc47a869f147623ac15782ad14de1cf43a78a0501da04740b8804f033a08c434081cd03d200440a940bf80be02740a387bb017e1eaa0a3c05f013a085c2df826f028e29da137c50d087a2df411581d901d225043f94217813a143400581ad034608cc0b28a9f042505861da816101d202c2109c22b076a143c1028067024a25e205fc43d017d06ce0cb8274811303d411981c50176022403d406980d208c20d8c149042d017e037800a801f007c144800e8017009c294800b009606c43fd400b8a520e2c294800b0366017c04e81b1102a03640ae850b050d06ce294827b013a18740d942038b7e084c46d81e483672054209825883631874294416182c2195a0a9c52f169102fe00f850b1561002e05f81b3001602fe0a980bf040506be2ac81ae817f027428681b104de009c3fd827d102a02fc44a815d050f06bc140c695096909f604e802704ef2b143fd426f813a054c30e817f16fa01b2134c0271129090e0ba8185043108f62d38218840718740f5c1db009605fa0d9c0270f8906c630e8152835f05240f541538cc61f9a06bc1490366080a04ec269013a06bc121826f04ee035c41f829f019203d411e8057022207140a4807a8193065c14f800302a619fc0d88963052a1a34133807b01d2032213bc81101ae20fc1378273180a1fda13ac2a101d6044405d899a84bf0a8417540bf817e084a0d7c09d035d05ce131817b03e20a5404f819502e506be13481af04de097c0148197053e29ca137c7f70cb61f02130c0e915d106be04e8811035e09a43fb8787009620fc137824b04c22a7a139c24b03ee08a2130c4fd04c109be3fb82550da21f02130c505045106be12188a30c3a204413487f70486098446f88bb0e2a023c372883f13761f04152824b1416087c0bc81f7035e)) (q (ReplayFast.packedGroup 6 0x1c402b404b8092026404a867d00960d52027c03b00f2013c01e805500ba019a038c095078604ac0848378809709ac06f403d80e200f4027804b00d318643314057812a0124002801b01dd012e083803a807b00ec038807f05421854086805302be185c06e80910e2209940db8295076a093c058403b807a00ec0eb8057009601a4124814b0cc501a601d803d059209240a5852310d9015e01e803b03ae00e406a403b810e00f404a803b0f16145c0cb805b000a045409a80728077013c043803d009600ec331805b023900ee02b803b007a02140438089032e01a42a080cb007a02140524057809e012c07b80570077021c04a861b0075021e01e80870492052c0eb80c7009600e433140c7810e185c01980c681ab039c3f340c78492158a052c0950149021e06a804f007a042c30a80950096210c04287c50092021a057c0950092031c0578354814b012400280a5018e0e8c29183348217013c02586170c2a015c42140f780ba198a043c6d9105a001400d808701df042c2a040af815e03da06ac6150f1500f604580ef007a1e2c027804b1086056401e80ef012a00ee024805b000a04d403980d50076026407a819f06a9015602d812100a903be10a80ee807b17bc02780710c36056401e80678c3a198a01ec1f70092006c02d8067007a090c1aa415984e60152038c07102a718541f4415181a61c12077c04f00e20e84025838480e3013c0388615102a0954048871101a61b443e24079812203bc3884071809e185440a82550f160124002801b0c2e09c4344869111d21b444fa86610f8a045c125811b112a10140a3807908821d8c0384079800a122c22983b500f1045e00f80ab1782298c2ff8116821317b4084400b843a002a045c08b00150536108800a8037006c00540c38186002a052c0a5001504c6098800a8297144c00541478e6a002a07ec0fd001505160b5800a826b04d400540438086002a084c109001504ee26e800a824b0e1c00541218a36002a08ec4e50015046e3a6800a82270e34005410b82a2002a083c4f1001504162af800a809301240054005800a002a081c9e3001503e65d0800a81ef323c00540f58436002a077c189001503b626a800a81cb19ec005403380662c7206bc53d0015034e0c3800a8197152400540c789b2002a05fc4bd001502ee28c800a8153151c005409d8b62002a04ac5b5001502260bb8240810f002c2da83c3012902160ef800a80eb05dc0ba8978809f1fec027842080cf002c02480050036016c345803c80bf18643f3405d8316002a02bc00b000a13b412280a50afd01560058049000a006c02d820f01c60154542404f80160124002801b0c2a083c127861b045100ce263800a805730f438f4017953e2052005c00b002e028404e800b0b722f8a00bc6170015004e0bb819f03c50046022805f00ba089401581d8801700cc0088017013a015c00587fb0a1a0ae4027400b80ae1f1400987fb002e002c03a80670e3d01d604e80570a8a1fea033c92111be2054031c9210c7a031a02bc0110592005a009c01100de005a008c0110016004c26d404782960562008c09d0022005c02b805b008e03b202bc0130022005c005809d0c361f1405483cc808f052412d403f8b5210d2015c5a902ee286c22b4013802200e400b4011801602740088bc909b500462dd809d09fe00442588017001618cc00981c100ae1cfc3f48773091201d404287130e3e1c5429685370a621bdc31e867511ae06440a2802b045e1f8c1128559030a138c0cd803f0fe204a43398978807f10dc4d980468027005c04e800b002206445e487ab0ee6051431985bb09fe1734389871f0dee18f40098197053e08942ac829116060a6a009c00b0022027400b819117921dcc3f180630eb214dc29685bb09fe173438a88d70e26051431984b114461fc40948013034a00fa031c10b013900fe2d9825d0e3e19b4389869f0fd21cfc33985f912f210b428e81030d4e06a4082803f01c900de2bf8673030a25e2008c0170016027400884db006e07042dd861b0cca0214389871f0dee248433a822f11c620544168063043d00de528803709b5013610f87e4806f000c2098586802318cc00b800b013a00440e081bf00ae00843f18a43096608ac3f8852d02520352010c63300cd004600b809d0626002c0c880110f5624fc0b787f10042005c3198129009a02242d9824b000618cc0d181a7063e00dc043828f02da0f7c13f4021802e18cc09485b30046101c4108c41011207440c085f7017625e2008c09d002e13fc3198a9f0022019c3d64011813a002c00b84ff0322004454f86330006202c2d98129004214b433985f9154a061405dc09107b60dec2628b370b5d008600b8003057a1ffc010809c811318cc48589f303f60782040c23b0655019e02f822480c7011406b811080bf063c022405797920272022c2a1032e053c08c80bb00c1005e00b85288067186c005401189fe0042016c14d12f1005e30f800a802310dc559400b804e002a006c07b030603d2005c00b002200540068815013a104c3fd400d8022002c0068015853e032412580f4801b0034008800b013a092c0198015039e0bac195805d031e04ec01481d9081605e4125858103b203a4092846d006609cc2dd8063040a0e5407c891b12f20dd45528017005a03ca00ac09d0016) (ReplayFast.packedGroup 6 0x2e0018384801302b4001c003001600340b1801f0011003e00281a101fe1564008826901d2102411e83fa8013000c006800b001e002400a8019002e203200cc0e9036202e200bc51f000900560078009000a0d6454f400982c602ec152800914e5003e00287e3001e1eac0d0822b00221fcc074840900320762008c0050a0a16ec23e83530e26059c47a86f7025e0a0c14682d50b2a0a4c0ec400f82c6070405d824b0012036a006c00f001a002c0018011004e00543e2400f800a000c00685bb02fe14142e6802700550036006865b000a002c001800f0112065c2dd800d0a0e173438a88d70e3e18f438985ef00461dcc01a8021002e00743f98bf90fe2065c012846d003600b2012c1b10221005e00287730006002c2dd85070b9a1c4c4fa8029002e1fcc1a98461075600943f8840f023d009600b87f3005206d401884550ab211b40164017805203a41218017009e02d2010c005006a16ec28385cd0e2a235c38f863d0e26008c021824500de00743f98bf906a61fc423083ab0b0215640c2818f005a25e433f846d01e1007607481570b4e11ba007c0050006002c2dd800d0a0e173438f8675124209e400287730fc60684328822b03961fcc10c822700ea0e6c0658580801b00345e380048013092c0d183b50262160c0048234801b0014001800b0b761eac3b985050176092c07e8075001a1f8c50587130e3e1c5c31e805d0042003c3f98353015626241118b9705aa081a007c0050e7e1fa4011822101d2055c3f881b105aa10f400787e504ba0072010c00513ea1eac03a800d0fc6141402680170fe62ee41a980ab01e61fc45cb82d500371564018401780ea03a40ab8243034625e41da815a8017002c30a8011800a000c283855502fd003e0a08b348017000c013800b001e001400180270176004430a8013980a2052008c145000a023406b80c4801f18543e2400b8142000e00280110c2e002c00780030041003e008800b0066003c00282bd0ffe006a007c005002203942168617057a002c0198359019a16ec0c882c90fd21cfc3f187e50f56097400787f10b9a1c4c38a884911ae00bc4d98016801700142dd80110c2e064412480e50026075c112807b030a107c012800b06b22f82005c0e5015206440058131071207d2012c00501ca02a42dd8979071204c40a187aa80270044126801280370d6447440138ee6006c00880e5085a185c05481910176092c01f81310afe0c6c1c48185006e25e401c80130fe5005e3128653000a23d454a8005034223d44fa86f70e8e27441a9820a8023185c0208017000a065c15080030021005e00286170082136c01283590c36005a012c005054a02ec125802508ba063c0a74025800a0a9405d824b065611740c2802480830014020804509b6186c3c58a1714162944031871e808b185c020819709b6186c10f8045105a1b643e24045853e02ec125832b024e011a020c0050b76136c28285cd0e3e248430d8c3a80670a9401f402d800a27d437b836d0b2a04f2007c2490066064407281290ce600b2005c24901760394061800b001d00fe00280bb015203941258585071210ba01ecab9000900e63f880650fc5003e124809d015204a40818673001d0036064829f0019007e00281970542000c0408044803700143f18773062e1eaa007c5a50b5602fc54c40058116003c00d801f020e00e412c86630c3e001201cc00f0036041c02a801f8036003c1508039003e065c01e810d02be046201ec03d0c3606ca01dc65b0f8900e6007801b02aa007c0cb82a1022a046401f401f8036003c00183f30c2e185408687c500a618dc38f8921054203ac1788750803700e4002801f0036186c035401f801e00ec3fd801f010a0c1c3e2403b8072186c00240398c32273430b85b9001e021430a87fb03b61f1428888c7006a1a5438f882d0c7a19d413182f101a2027c02c829c801f00e40138039000a00ec025801b007618640078247007207dc30a88151086017446f86890d2222ec4fa86610e2a173408d805103b6045c44a81470092010407a8139089a0f1c1da857300c2041402d81950bda02f44164049828e07dc12580fd003601242c2893901f20ed411b859d0b42018459583e300b6107455183fd06160304076405b885603ec0884051854a092c07e8050807700e41f98004801f003c01c8005800a00ea007c00f07e6012e30a804b1029015e1a2894e80ab01a402f404f83de07cc4bc400f807207dc007803b80761674024805b024a01ca01dc04900b604ca007c1530072087c0078615054a00a40fb824b01360cac01d8355019e079c09b8453011e03844ce87108077051c0f3813700ed003e10f81c10036091c01c83f30ffe185444581db102a20b417085d711be003c3e886890d2222ec05388f50d3e1cbc47e87150b860ab42e6810f027619e435886008073022c63f80390b0e00ec26d861b009726ec3e2403d80b600140ff82450afd00ee30b803b03ee012402d8684807707dc30d805b0496318c2bf807304a203d200dc08b009e006c01d81010411006e025803d012a012402d8005003607fc1d1809900e605340578336809f00f402581970092016c002801b0401012e01e8055009e00f4025405580760254024805b000a006c04c80e300e60d541e080df025a0244136404b8292012402d80050096))) (q (q (ReplayFast.packedGroup 4 0x2cc389871513ea235c000865e8027000c0078259000a1874009400f800a000c2dd87e7001e00643d8850700560094011801b0c6e1b4441d87130b2e095c1a986f709c206bc40c400f800a000c00487e7001600ac05b82670546141400280030b761734012871f03e208fa005c00b001e2a0c072400f805a003c00a8619004200be00480050b76036415185050b9a1c4c38f8173124218743a840218c3a00ea007c003000a00b400782590042187440a87c50a0e08b401e400f800a0024016861f00ba1864011861d102a003c3e2402d80061f9c331800302a100ae001800500531f9c6028800804b000c051402181a61874388400180ae048c000401f82f60a7200dc0090812098200cc00318fd005e005800300d9002e00480050016005c0138023003e006430e8279102a22ec5f3801a80330014004801700460064005861d0c32003a00fc00b002e007630e817e8033005c013800b19160024048801901a61c4200dc71508fa225200cc61d0015005e30f800a802b000c12c4011819a0026004861d002207ac00440118c3e0026004800b000a000c006806d0fce282c389871f13ea248404188df11c629b2004c003001601b43bc8c69000a000c00487b10a0e181a004c0bb00061f9c30d800901ca02a42168097017e044a006c0030125) (ReplayFast.packedGroup 2 0x7b2007c0050006005c00080270c3e1f9c072842d00ba1ec42838ab280030014004800b0b76003c00980b704ce000400a8619005e18743e28507045a1b445ed8257032a007c4164001800a005c008801304f6003c30f800b00fa16ec30c805d0046141400e801b0c3a1d9c42f87c5112a18dc1dd835308fe)) (q (ReplayFast.packedGroup 1 0x9c30f80e50016001c05d8005016e099c151800d002207c40fc4005800a000c00080270c3e00a2008c003049202a40ee8097017e061409f857f0472) (ReplayFast.packedGroup 0 0x2c003800f0a860024001800f0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2475751 : (runProg 6 (evenMask 217) (s2475751,get4 s2475751 0) p2475751).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1.H1 := by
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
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
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h36 h44 h58 h60 h64 h74 h82 h94 h100 h120 h123
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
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
  have u124 := (R u60 Z3052 60)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2475751 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4035,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u82 Z1121 82),(R Z2221 u123 123),Z3237⟩,⟨⟨(R Z410 u10 10),Z4131,(R Z410 u10 10),(R Z410 u10 10)⟩,(R Z1362 u28 28),Z2415,Z3524⟩,⟨Z652,Z1589,(R u36 Z2650 36),Z3820⟩,⟨(R u65 Z853 65),Z1905,(R (R u120 Z2909 120) u128 128),Z3951⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4055,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1172 71),(R u101 Z2307 101),(R u64 (R Z3288 u56 56) 64)⟩,⟨⟨Z494,Z4153,Z494,Z494⟩,Z1426,Z2476,Z3593⟩,⟨(R u7 Z722 7),Z1638,(R u37 Z2712 37),Z3866⟩,⟨Z926,(R u37 (R u7 Z1974 7) 37),(R u121 Z2933 121),Z3974⟩⟩,⟨⟨⟨Z264,Z4074,Z264,Z264⟩,(R u120 Z1221 120),Z2356,Z3373⟩,⟨Z532,(R u94 Z1536 94),(R u121 Z2525 121),Z3670⟩,⟨Z769,(R u36 Z1724 36),(R u120 Z2783 120),(R Z3904 u90 90)⟩,⟨Z970,(R u121 Z2093 121),(R u57 Z3011 57),Z3993⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4100,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u57 Z1254 57),Z2376,Z3437⟩,⟨(R u74 Z587 74),Z1566,Z2615,Z3753⟩,⟨Z802,(R (R u36 Z1839 36) u44 44),(R u120 Z2834 120),Z3926⟩,⟨Z1025,(R u74 Z2158 74),(R u121 Z3137 121),Z4016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4040,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u7 Z1135 7),Z2256,Z3257⟩,⟨⟨(R u65 Z424 65),Z4135,(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1366 u28 28),Z2427,Z3563⟩,⟨(R (R Z678 u10 10) u30 30),Z1597,(R u36 Z2657 36),Z3825⟩,⟨(R u82 Z897 82),(R u101 Z1933 101),(R u57 Z2920 57),Z3955⟩⟩,⟨⟨⟨(R u36 Z154 36),Z4059,(R u36 Z154 36),(R u36 Z154 36)⟩,Z1183,(R u101 Z2317 101),Z3322⟩,⟨⟨Z500,Z4161,Z500,Z500⟩,(R (R Z1446 u90 90) u124 124),(R Z2485 u128 128),Z3614⟩,⟨(R u71 Z739 71),Z1649,(R u101 Z2742 101),Z3876⟩,⟨Z938,(R u101 (R u71 Z2000 71) 101),(R u121 Z2941 121),Z3980⟩⟩,⟨⟨⟨Z289,Z4083,Z289,Z289⟩,Z1225,Z2362,Z3385⟩,⟨Z541,(R u94 Z1546 94),Z2544,Z3710⟩,⟨Z782,Z1730,(R u120 Z2791 120),Z3908⟩,⟨(R (R Z994 u18 18) u28 28),(R u121 Z2106 121),(R u57 Z3015 57),(R Z3999 u90 90)⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4115,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u121 Z1279 121),Z2380,Z3452⟩,⟨Z599,Z1572,Z2620,Z3763⟩,⟨Z806,(R u37 Z1875 37),(R u120 Z2841 120),Z3936⟩,⟨(R Z1046 u5 5),Z2183,(R u121 Z3144 121),(R Z4020 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4044,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u7 Z1146 7),(R (R Z2274 u100 100) u124 124),(R (R Z3262 u123 123) u128 128)⟩,⟨⟨(R u74 Z470 74),Z4141,(R u74 Z470 74),(R u74 Z470 74)⟩,Z1384,Z2435,Z3569⟩,⟨(R u94 (R u74 Z695 74) 94),Z1605,(R u60 (R u36 Z2667 36) 60),Z3854⟩,⟨(R (R u82 (R Z915 u66 66) 82) u90 90),(R u101 Z1939 101),(R u57 Z2924 57),Z3961⟩⟩,⟨⟨⟨Z158,Z4065,Z158,Z158⟩,(R Z1206 u56 56),Z2336,Z3330⟩,⟨Z514,(R Z1472 u30 30),(R u57 Z2490 57),Z3620⟩,⟨(R u71 Z746 71),(R u37 (R u1 Z1677 1) 37),Z2760,Z3881⟩,⟨Z948,Z2052,(R u121 Z2977 121),Z3984⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4088,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1229,Z2368,Z3408⟩,⟨(R (R (R Z570 u10 10) u28 28) u44 44),(R u94 (R Z1551 u90 90) 94),(R (R Z2565 u18 18) u58 58),Z3716⟩,⟨Z791,Z1765,(R u120 Z2795 120),Z3914⟩,⟨(R u82 Z999 82),(R (R Z2138 u44 44) u58 58),(R u57 Z3110 57),Z4004⟩⟩,⟨⟨⟨(R u71 Z366 71),Z4119,(R u71 Z366 71),(R u71 Z366 71)⟩,(R (R (R (R Z1310 u18 18) u28 28) u30 30) u58 58),Z2392,Z3477⟩,⟨(R Z621 u5 5),Z1580,Z2639,Z3780⟩,⟨(R u1 Z823 1),(R u101 Z1891 101),(R u120 Z2886 120),Z3941⟩,⟨Z1076,(R Z2195 u44 44),(R (R Z3183 u30 30) u58 58),(R Z4025 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4050,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1165 71),(R u37 Z2285 37),(R u64 (R u60 Z3271 60) 64)⟩,⟨⟨(R (R u74 (R Z490 u66 66) 74) u90 90),Z4147,(R (R u74 (R Z490 u66 66) 74) u90 90),(R (R u74 (R Z490 u66 66) 74) u90 90)⟩,(R Z1391 u123 123),Z2465,Z3577⟩,⟨(R u7 Z710 7),(R (R Z1627 u28 28) u30 30),(R u120 Z2686 120),Z3861⟩,⟨Z919,Z1958,(R u57 Z2928 57),Z3967⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u100 100),Z4070,(R (R Z189 u66 66) u100 100),(R (R Z189 u66 66) u100 100)⟩,(R u120 Z1215 120),Z2345,Z3337⟩,⟨Z523,(R u94 Z1528 94),Z2511,Z3661⟩,⟨Z754,(R u101 (R u65 Z1703 65) 101),Z2773,Z3898⟩,⟨Z961,Z2064,(R u60 (R u57 Z3000 57) 60),Z3989⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4092,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u57 Z1244 57),Z2372,Z3430⟩,⟨(R u74 Z574 74),Z1558,Z2588,Z3724⟩,⟨Z798,(R u36 Z1821 36),Z2806,Z3922⟩,⟨(R u82 Z1009 82),Z2148,(R u57 Z3123 57),Z4010⟩⟩,⟨⟨⟨(R u71 Z370 71),Z4123,(R u71 Z370 71),(R u71 Z370 71)⟩,(R (R (R (R (R Z1314 u10 10) u18 18) u28 28) u30 30) u58 58),Z2409,Z3505⟩,⟨Z638,Z1584,(R Z2645 u123 123),Z3787⟩,⟨(R u82 (R u65 Z845 65) 82),(R u101 Z1898 101),(R u120 Z2895 120),Z3945⟩,⟨(R u94 (R u82 Z1113 82) 94),Z2214,(R Z3205 u128 128),(R Z4029 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4036,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u94 Z1122 94),(R Z2222 u123 123),Z3251⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z4132,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,(R Z1363 u28 28),Z2418,Z3530⟩,⟨(R (R Z675 u10 10) u30 30),Z1592,Z2651,Z3821⟩,⟨(R u65 Z854 65),(R u37 Z1910 37),(R (R u120 Z2910 120) u128 128),Z3952⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4056,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1174 71),(R u101 Z2310 101),Z3318⟩,⟨⟨Z496,Z4156,Z496,Z496⟩,Z1428,Z2479,Z3609⟩,⟨(R u7 Z723 7),(R u94 Z1643 94),(R u37 Z2719 37),Z3868⟩,⟨Z928,(R u101 (R u71 Z1988 71) 101),(R u121 Z2934 121),Z3975⟩⟩,⟨⟨⟨Z267,Z4077,Z267,Z267⟩,Z1222,Z2358,Z3375⟩,⟨Z535,(R u94 Z1540 94),(R u121 Z2529 121),Z3689⟩,⟨Z770,(R u36 Z1726 36),Z2784,Z3905⟩,⟨Z989,(R u121 Z2096 121),(R u57 Z3012 57),Z3994⟩⟩,⟨⟨⟨Z334,Z4101,Z334,Z334⟩,(R u121 Z1274 121),Z2377,Z3439⟩,⟨Z590,Z1568,Z2616,Z3754⟩,⟨Z803,(R (R u36 Z1842 36) u44 44),(R u120 Z2836 120),Z3928⟩,⟨Z1028,(R u74 Z2161 74),(R u121 Z3138 121),(R Z4017 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4041,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u7 Z1139 7),Z2262,(R (R Z3258 u123 123) u128 128)⟩,⟨⟨(R u65 Z427 65),Z4138,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1372,Z2430,Z3564⟩,⟨(R u94 Z681 94),Z1598,(R u60 (R u36 Z2661 36) 60),Z3830⟩,⟨(R u82 Z903 82),(R u101 Z1934 101),(R u57 Z2921 57),Z3958⟩⟩,⟨⟨⟨Z155,Z4060,Z155,Z155⟩,Z1184,Z2325,Z3323⟩,⟨⟨Z503,Z4167,Z503,Z503⟩,Z1447,(R Z2486 u128 128),Z3615⟩,⟨(R u71 Z740 71),(R Z1657 u128 128),Z2748,Z3877⟩,⟨Z940,Z2011,(R u121 Z2943 121),(R Z3981 u90 90)⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4085,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,(R u120 Z1226 120),Z2365,Z3386⟩,⟨Z545,(R u94 (R Z1547 u90 90) 94),Z2553,Z3712⟩,⟨Z787,Z1755,(R u120 Z2792 120),Z3909⟩,⟨(R Z995 u28 28),(R u121 Z2109 121),(R u64 (R u60 Z3057 60) 64),Z4000⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4116,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u121 Z1280 121),Z2381,Z3456⟩,⟨Z602,Z1577,Z2626,Z3769⟩,⟨Z807,(R u37 (R Z1888 u5 5) 37),Z2843,Z3937⟩,⟨Z1058,(R Z2191 u44 44),(R u121 Z3149 121),(R Z4021 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R (R Z61 u10 10) u18 18),Z4045,(R (R Z61 u10 10) u18 18),(R (R Z61 u10 10) u18 18)⟩,(R u7 Z1148 7),(R (R Z2275 u100 100) u124 124),(R Z3263 u123 123)⟩,⟨⟨(R u74 Z473 74),Z4142,(R u74 Z473 74),(R u74 Z473 74)⟩,Z1388,Z2439,Z3570⟩,⟨(R u94 (R u74 Z697 74) 94),Z1606,(R u120 Z2674 120),Z3858⟩,⟨(R (R u82 (R Z916 u66 66) 82) u90 90),(R u101 Z1940 101),(R u57 Z2925 57),(R Z3962 u90 90)⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4066,(R u36 Z159 36),(R u36 Z159 36)⟩,Z1210,Z2339,Z3331⟩,⟨Z515,(R u94 Z1475 94),(R u57 Z2493 57),Z3656⟩,⟨(R u71 Z748 71),(R u37 (R u1 Z1678 1) 37),Z2762,Z3883⟩,⟨Z950,(R u120 Z2053 120),(R u121 Z2978 121),Z3985⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4089,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1235,Z2369,Z3424⟩,⟨(R (R Z571 u28 28) u44 44),(R u94 (R Z1552 u90 90) 94),(R (R Z2567 u18 18) u58 58),Z3718⟩,⟨Z794,(R u36 Z1773 36),Z2796,Z3918⟩,⟨(R u82 Z1000 82),(R (R (R Z2140 u10 10) u44 44) u58 58),(R u57 Z3111 57),Z4007⟩⟩,⟨⟨⟨(R u71 Z367 71),Z4120,(R u71 Z367 71),(R u71 Z367 71)⟩,(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58),Z2401,Z3483⟩,⟨(R Z625 u5 5),Z1581,(R Z2641 u123 123),Z3782⟩,⟨(R Z833 u18 18),(R u101 Z1892 101),(R u120 Z2888 120),(R Z3942 u90 90)⟩,⟨(R (R Z1098 u18 18) u30 30),Z2198,(R u94 Z3193 94),(R Z4026 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4051,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1167 71),(R u37 Z2294 37),(R u64 (R u60 Z3276 60) 64)⟩,⟨⟨(R (R u74 (R Z491 u66 66) 74) u90 90),Z4148,(R (R u74 (R Z491 u66 66) 74) u90 90),(R (R u74 (R Z491 u66 66) 74) u90 90)⟩,(R Z1392 u123 123),Z2466,Z3578⟩,⟨(R u7 Z713 7),(R u94 Z1633 94),(R (R Z2697 u100 100) u124 124),Z3862⟩,⟨Z921,(R u37 (R u7 Z1962 7) 37),(R (R u57 Z2929 57) u58 58),Z3970⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u100 100),Z4071,(R (R Z190 u66 66) u100 100),(R (R Z190 u66 66) u100 100)⟩,(R u120 Z1217 120),Z2347,Z3338⟩,⟨Z525,(R u94 Z1529 94),(R u121 Z2516 121),Z3663⟩,⟨Z758,(R u101 (R u65 Z1704 65) 101),(R Z2774 u56 56),Z3900⟩,⟨Z964,(R u57 Z2067 57),(R u60 (R u57 Z3001 57) 60),Z3990⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4093,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u57 Z1245 57),Z2373,Z3432⟩,⟨(R u74 Z576 74),Z1559,Z2594,Z3733⟩,⟨Z799,(R u36 Z1822 36),(R Z2829 u56 56),Z3923⟩,⟨Z1021,(R u74 Z2150 74),(R u57 Z3124 57),Z4011⟩⟩,⟨⟨⟨Z386,Z4128,Z386,Z386⟩,Z1341,Z2411,Z3506⟩,⟨Z641,Z1585,(R Z2646 u123 123),Z3789⟩,⟨(R u82 (R u65 Z847 65) 82),(R u101 Z1899 101),(R u120 Z2897 120),Z3947⟩,⟨(R u94 Z1116 94),(R Z2217 u123 123),Z3211,(R Z4032 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4037,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1129,Z2250,Z3252⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z4133,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,(R Z1364 u28 28),Z2420,Z3531⟩,⟨(R Z676 u30 30),Z1594,(R u60 (R u36 Z2655 36) 60),Z3823⟩,⟨(R u82 Z891 82),(R u37 Z1912 37),(R (R u120 Z2911 120) u128 128),Z3953⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4057,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1175 71),(R u101 Z2313 101),Z3319⟩,⟨⟨Z497,Z4157,Z497,Z497⟩,Z1437,(R Z2482 u128 128),Z3610⟩,⟨(R u7 Z725 7),(R u94 Z1644 94),(R u101 Z2729 101),Z3874⟩,⟨Z932,(R u101 (R u71 Z1997 71) 101),(R u121 Z2939 121),Z3978⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4078,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u120 Z1223 120),Z2359,Z3382⟩,⟨Z538,(R u94 Z1541 94),(R u121 Z2532 121),Z3707⟩,⟨Z771,(R u36 Z1727 36),Z2786,Z3906⟩,⟨(R (R Z991 u18 18) u28 28),(R u121 Z2100 121),(R u57 Z3013 57),Z3997⟩⟩,⟨⟨⟨(R u7 Z335 7),Z4102,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u121 Z1276 121),Z2378,Z3443⟩,⟨Z592,Z1569,Z2618,Z3755⟩,⟨Z804,(R (R u36 Z1843 36) u44 44),(R u120 Z2837 120),Z3930⟩,⟨Z1032,Z2164,(R u121 Z3142 121),(R Z4018 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z4042,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,(R u7 Z1141 7),(R (R Z2270 u100 100) u124 124),(R (R Z3259 u123 123) u128 128)⟩,⟨⟨(R u65 Z430 65),Z4139,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1378,Z2432,Z3566⟩,⟨(R u94 (R u74 Z684 74) 94),Z1600,(R u60 Z2662 60),Z3833⟩,⟨(R (R u82 (R Z911 u66 66) 82) u90 90),(R u101 Z1936 101),(R u57 Z2922 57),Z3959⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4063,(R u36 Z156 36),(R u36 Z156 36)⟩,Z1193,Z2329,Z3324⟩,⟨Z509,(R Z1469 u30 30),(R Z2487 u128 128),Z3616⟩,⟨(R u71 Z742 71),Z1659,Z2753,Z3879⟩,⟨Z945,(R Z2035 u56 56),(R u121 Z2944 121),Z3982⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4086,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R u120 Z1227 120),Z2366,Z3388⟩,⟨Z546,(R u94 (R Z1548 u90 90) 94),(R Z2562 u58 58),Z3713⟩,⟨Z788,(R (R Z1760 u66 66) u100 100),(R u120 Z2793 120),Z3910⟩,⟨(R (R Z996 u18 18) u28 28),Z2112,(R u60 (R (R (R Z3076 u28 28) u44 44) u58 58) 60),Z4001⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4117,(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z1282 u90 90),Z2382,Z3458⟩,⟨Z605,Z1578,Z2627,Z3776⟩,⟨Z810,(R u101 Z1889 101),Z2850,Z3938⟩,⟨(R Z1070 u69 69),(R Z2193 u44 44),(R u121 Z3150 121),(R Z4023 u90 90)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4048,Z88,Z88⟩,(R u71 Z1161 71),Z2276,(R u64 (R u60 Z3265 60) 64)⟩,⟨⟨(R u74 Z479 74),Z4145,(R u74 Z479 74),(R u74 Z479 74)⟩,(R Z1389 u123 123),Z2462,Z3572⟩,⟨(R u94 Z698 94),(R u64 Z1615 64),Z2677,Z3859⟩,⟨Z917,(R u101 Z1941 101),(R u57 Z2926 57),Z3963⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4068,(R u36 Z161 36),(R u36 Z161 36)⟩,(R u120 Z1212 120),Z2341,Z3333⟩,⟨Z519,(R u94 Z1476 94),(R u57 Z2497 57),Z3658⟩,⟨(R u71 Z749 71),(R u101 (R u65 Z1692 65) 101),Z2771,Z3892⟩,⟨Z952,(R u120 Z2057 120),(R u121 Z2980 121),Z3986⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4090,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u57 Z1239 57),Z2370,Z3425⟩,⟨(R (R (R Z572 u10 10) u28 28) u44 44),Z1553,(R u82 Z2580 82),Z3721⟩,⟨Z796,(R Z1813 u100 100),Z2798,Z3919⟩,⟨Z1001,(R (R (R Z2141 u10 10) u44 44) u58 58),(R u57 Z3112 57),Z4008⟩⟩,⟨⟨⟨(R u71 Z368 71),Z4121,(R u71 Z368 71),(R u71 Z368 71)⟩,(R (R (R (R Z1312 u10 10) u18 18) u28 28) u58 58),Z2404,Z3486⟩,⟨Z629,Z1582,(R Z2642 u123 123),Z3783⟩,⟨(R u82 (R u65 Z840 65) 82),(R u101 Z1895 101),(R u120 Z2891 120),Z3943⟩,⟨(R (R Z1102 u18 18) u30 30),Z2201,(R u94 Z3202 94),(R Z4027 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4052,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1169 71),Z2299,(R u64 (R u60 Z3277 60) 64)⟩,⟨⟨(R (R u74 (R Z492 u66 66) 74) u90 90),Z4151,(R (R u74 (R Z492 u66 66) 74) u90 90),(R (R u74 (R Z492 u66 66) 74) u90 90)⟩,(R Z1393 u123 123),Z2470,Z3579⟩,⟨(R u7 Z716 7),(R u94 Z1634 94),Z2700,Z3863⟩,⟨Z922,(R u37 (R u7 Z1971 7) 37),(R u121 Z2931 121),Z3972⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u100 100),Z4072,(R (R Z191 u66 66) u100 100),(R (R Z191 u66 66) u100 100)⟩,Z1219,Z2348,Z3339⟩,⟨Z526,(R u94 Z1530 94),(R u121 Z2519 121),Z3665⟩,⟨Z759,Z1712,(R u120 Z2780 120),Z3902⟩,⟨Z966,(R u57 Z2070 57),(R u60 (R u57 Z3002 57) 60),Z3991⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4094,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u57 Z1248 57),Z2374,Z3433⟩,⟨Z577,Z1564,Z2601,Z3746⟩,⟨Z800,(R u36 Z1828 36),(R Z2830 u56 56),Z3924⟩,⟨Z1023,Z2155,(R u121 Z3132 121),Z4012⟩⟩,⟨⟨⟨Z387,Z4129,Z387,Z387⟩,Z1355,Z2412,Z3512⟩,⟨Z644,Z1586,Z2647,Z3792⟩,⟨(R u65 Z849 65),(R u101 Z1901 101),(R (R u120 Z2906 120) u128 128),Z3949⟩,⟨(R u94 (R u82 Z1119 82) 94),(R Z2219 u123 123),(R u64 Z3220 64),(R Z4033 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4039,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u7 Z1132 7),Z2253,Z3253⟩,⟨⟨(R u74 (R u65 Z421 65) 74),Z4134,(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,(R Z1365 u28 28),Z2424,Z3550⟩,⟨(R (R Z677 u10 10) u30 30),Z1595,(R u60 Z2656 60),Z3824⟩,⟨(R u82 Z894 82),(R u101 Z1932 101),(R u57 Z2919 57),Z3954⟩⟩,⟨⟨⟨Z141,Z4058,Z141,Z141⟩,Z1182,(R u101 Z2316 101),Z3321⟩,⟨⟨Z499,Z4160,Z499,Z499⟩,(R (R Z1444 u90 90) u124 124),(R Z2484 u128 128),Z3613⟩,⟨(R u71 Z736 71),(R u94 Z1646 94),(R u101 Z2734 101),Z3875⟩,⟨Z935,(R u101 (R u71 Z1999 71) 101),(R u121 Z2940 121),Z3979⟩⟩,⟨⟨⟨Z288,Z4082,Z288,Z288⟩,(R u120 Z1224 120),Z2361,Z3384⟩,⟨Z540,(R u94 Z1542 94),Z2541,Z3708⟩,⟨Z777,(R u36 Z1728 36),(R u120 Z2790 120),Z3907⟩,⟨(R (R Z992 u18 18) u28 28),(R u121 Z2102 121),(R u57 Z3014 57),Z3998⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4114,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u121 Z1277 121),Z2379,Z3446⟩,⟨Z597,Z1571,Z2619,Z3756⟩,⟨Z805,(R (R u36 Z1844 36) u44 44),(R u120 Z2839 120),Z3935⟩,⟨Z1038,Z2170,(R u121 Z3143 121),(R Z4019 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4043,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u7 Z1143 7),(R (R Z2273 u100 100) u124 124),(R (R Z3260 u123 123) u128 128)⟩,⟨⟨(R u74 Z467 74),Z4140,(R u74 Z467 74),(R u74 Z467 74)⟩,Z1379,Z2434,Z3568⟩,⟨(R u94 (R u74 Z690 74) 94),Z1603,(R u36 Z2663 36),Z3835⟩,⟨(R u82 (R Z913 u66 66) 82),(R u101 Z1937 101),(R u57 Z2923 57),Z3960⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4064,(R u36 Z157 36),(R u36 Z157 36)⟩,Z1194,Z2330,Z3328⟩,⟨Z512,(R Z1470 u30 30),Z2488,Z3619⟩,⟨(R u71 Z745 71),(R u37 (R u1 Z1666 1) 37),Z2758,Z3880⟩,⟨Z947,(R u120 Z2051 120),(R (R u121 Z2945 121) u123 123),Z3983⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4087,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u120 Z1228 120),Z2367,Z3390⟩,⟨(R (R (R Z569 u10 10) u28 28) u44 44),(R u94 (R Z1549 u90 90) 94),(R (R Z2563 u18 18) u58 58),Z3715⟩,⟨Z790,(R (R Z1761 u66 66) u100 100),(R u120 Z2794 120),Z3913⟩,⟨(R u82 Z997 82),Z2117,Z3105,Z4002⟩⟩,⟨⟨⟨(R u71 Z362 71),Z4118,(R u71 Z362 71),(R u71 Z362 71)⟩,(R (R (R (R Z1309 u10 10) u18 18) u28 28) u30 30),Z2385,Z3469⟩,⟨Z609,Z1579,Z2630,Z3778⟩,⟨Z811,(R u101 Z1890 101),Z2858,Z3940⟩,⟨(R Z1072 u69 69),(R Z2194 u44 44),Z3158,(R Z4024 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4049,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1163 71),(R u37 Z2278 37),(R u64 (R u60 Z3270 60) 64)⟩,⟨⟨(R (R u74 (R Z487 u66 66) 74) u90 90),Z4146,(R (R u74 (R Z487 u66 66) 74) u90 90),(R (R u74 (R Z487 u66 66) 74) u90 90)⟩,(R Z1390 u123 123),Z2463,Z3574⟩,⟨Z705,(R u64 Z1616 64),(R u120 Z2680 120),Z3860⟩,⟨Z918,Z1957,(R u57 Z2927 57),Z3965⟩⟩,⟨⟨⟨Z184,Z4069,Z184,Z184⟩,Z1213,Z2342,Z3335⟩,⟨Z522,Z1499,(R u57 Z2503 57),Z3660⟩,⟨(R u71 Z751 71),(R u101 (R u65 Z1698 65) 101),Z2772,Z3896⟩,⟨Z958,(R Z2059 u100 100),(R (R Z2998 u90 90) u124 124),Z3988⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4091,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u57 Z1242 57),Z2371,Z3427⟩,⟨(R u74 Z573 74),Z1554,(R u82 Z2586 82),Z3722⟩,⟨Z797,(R Z1814 u100 100),Z2804,Z3920⟩,⟨Z1005,(R (R (R Z2143 u10 10) u44 44) u58 58),(R u57 Z3118 57),Z4009⟩⟩,⟨⟨⟨(R u71 Z369 71),Z4122,(R u71 Z369 71),(R u71 Z369 71)⟩,(R (R (R (R Z1313 u10 10) u18 18) u30 30) u58 58),Z2406,Z3501⟩,⟨Z632,Z1583,(R Z2644 u123 123),Z3784⟩,⟨(R u82 (R u65 Z843 65) 82),(R u101 Z1896 101),(R u120 Z2892 120),Z3944⟩,⟨(R u94 Z1104 94),Z2203,(R u94 Z3204 94),(R Z4028 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4054,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1171 71),(R u101 Z2304 101),(R u64 (R u60 Z3283 60) 64)⟩,⟨⟨Z493,Z4152,Z493,Z493⟩,Z1425,Z2472,Z3589⟩,⟨(R u7 Z719 7),(R u94 Z1635 94),(R u37 Z2703 37),Z3864⟩,⟨Z924,(R u37 (R u7 Z1973 7) 37),(R u121 Z2932 121),Z3973⟩⟩,⟨⟨⟨Z261,Z4073,Z261,Z261⟩,Z1220,Z2353,Z3341⟩,⟨Z529,(R u94 Z1535 94),(R u121 Z2523 121),Z3666⟩,⟨Z764,(R u36 Z1723 36),(R u120 Z2781 120),(R Z3903 u90 90)⟩,⟨Z969,(R u57 Z2074 57),(R u60 (R u57 Z3003 57) 60),Z3992⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4099,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u57 Z1253 57),Z2375,Z3434⟩,⟨Z579,Z1565,Z2604,Z3752⟩,⟨Z801,(R u36 Z1834 36),(R u120 Z2833 120),Z3925⟩,⟨Z1024,(R u74 Z2156 74),(R u121 Z3136 121),Z4015⟩⟩,⟨⟨⟨(R u1 Z398 1),Z4130,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1358,Z2414,Z3515⟩,⟨(R Z646 u69 69),Z1588,(R u60 Z2649 60),Z3810⟩,⟨(R u65 Z851 65),(R u101 (R Z1904 u69 69) 101),(R (R u120 Z2907 120) u128 128),Z3950⟩,⟨(R u94 (R u82 Z1120 82) 94),(R Z2220 u123 123),(R u64 Z3221 64),Z4034⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2475751 ok2475751)
