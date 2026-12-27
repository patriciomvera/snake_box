import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s2267088 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3227975) (lf 286725) (lf 286725)) (lf 87045020344130017658339344) (lf 175926222913568) (lf 7584161895)) (node (node (lf 42334217805837) (lf 3482023) (lf 42334217805837) (lf 42334217805837)) (lf 10920940892388331929608) (lf 100344827939109294114897932) (lf 1080995317913796814)) (node (node (lf 1946329093) (lf 16644243480) (lf 1946329093) (lf 1946329093)) (lf 16040452263) (lf 999917878962077846) (lf 208915598884956)) (node (node (lf 120409073885339) (lf 117660629778496) (lf 120409073885339) (lf 120409073885339)) (lf 12752183446) (lf 105784551419033653416149022) (lf 3227927))) (node (node (node (lf 1409392645) (lf 3391829) (lf 1409392645) (lf 1409392645)) (lf 123705863905425) (lf 811075) (lf 7449976939)) (node (node (lf 1302673) (lf 3506557) (lf 1302673) (lf 1302673)) (lf 58827831877675) (lf 1712335) (lf 13577312604388730732592)) (node (node (lf 30238650327059) (lf 102265856147496) (lf 30238650327059) (lf 30238650327059)) (lf 62126769446953) (lf 16711950553) (lf 14093861976347205419070)) (node (node (lf 88521223397517) (lf 2031811) (lf 88521223397517) (lf 88521223397517)) (lf 106115557187757) (lf 53332287299617) (lf 3522845))) (node (node (node (lf 73735) (lf 3342687) (lf 73735) (lf 73735)) (lf 92370051022980) (lf 14564335815) (lf 7584194637)) (node (node (lf 5436088337) (lf 12482723847) (lf 5436088337) (lf 5436088337)) (lf 1351139264859291660) (lf 16174948497) (lf 974899)) (node (node (lf 7896026205551422750854) (lf 117659287601196) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 132503030833297) (lf 53332555816989) (lf 3195139)) (node (node (lf 6375596059) (lf 126458199326806) (lf 6375596059) (lf 6375596059)) (lf 35738356244511) (lf 876643) (lf 3244331))) (node (node (node (lf 9731907717) (lf 3424615) (lf 9731907717) (lf 9731907717)) (lf 100617059377319) (lf 1695949) (lf 1135039063399416012)) (node (node (lf 10134659219) (lf 2031751) (lf 10134659219) (lf 10134659219)) (lf 3288719399) (lf 6241689621) (lf 17249018089)) (node (node (lf 119307817394313) (lf 16644489270) (lf 119307817394313) (lf 119307817394313)) (lf 2523186) (lf 123709890977949) (lf 3227913)) (node (lf 18144022470681) (lf 106115691405487) (lf 61029808136231) (lf 3473719)))) (node (node (node (node (lf 1204357) (lf 3195211) (lf 1204357) (lf 1204357)) (lf 106113677910173) (lf 106115557105825) (lf 136905372803303)) (node (node (lf 86321394720901) (lf 3391859) (lf 86321394720901) (lf 86321394720901)) (lf 92919941079177) (lf 14832738501) (lf 1974385)) (node (node (lf 86321931657349) (lf 102265050841116) (lf 86321931657349) (lf 86321931657349)) (lf 35737416622125) (lf 122060220711062) (lf 16980484285)) (node (node (lf 120409073868947) (lf 16644571200) (lf 120409073868947) (lf 120409073868947)) (lf 1531963) (lf 122610245099679) (lf 3408153))) (node (node (node (lf 9463472261) (lf 3539285) (lf 9463472261) (lf 9463472261)) (lf 8264866511433774596240) (lf 630853) (lf 109412288176133265261609002)) (node (node (lf 1433735) (lf 3408255) (lf 1433735) (lf 1433735)) (lf 102816082665643) (lf 1712209) (lf 141303419363537)) (node (node (lf 84023517438318590189256710) (lf 11274936360) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 91882494649641645491191824) (lf 1117015867454570648) (lf 141304224686305)) (node (node (lf 121506572230797) (lf 14362992726) (lf 121506572230797) (lf 121506572230797)) (lf 139100906021037) (lf 12986944728738332016672) (lf 3457315))) (node (node (node (lf 1122439) (lf 3473761) (lf 1122439) (lf 1122439)) (lf 30239321546787) (lf 15637995657) (lf 62129722466349)) (node (node (lf 10805715081) (lf 1105987) (lf 10805715081) (lf 10805715081)) (lf 130304007577771) (lf 745555) (lf 811091)) (node (node (lf 18143619768329) (lf 16644407340) (lf 18143619768329) (lf 18143619768329)) (lf 132504104607889) (lf 6510321741) (lf 3285391)) (node (node (lf 86441664369572614550798358) (lf 126458870415456) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 4362592311) (lf 7047241797) (lf 3522861))) (node (node (node (lf 92919001391241) (lf 3359083) (lf 92919001391241) (lf 92919001391241)) (lf 127005338427555) (lf 1925327) (lf 62129856929895)) (node (node (lf 1220629) (lf 94568200896536) (lf 1220629) (lf 1220629)) (lf 7449468971) (lf 1531274456344330260) (lf 1024123)) (node (node (lf 972861642219094152) (lf 12482895930) (lf 972861642219094152) (lf 972861642219094152)) (lf 2523156) (lf 139103322218653) (lf 3326221)) (node (lf 53328528793625) (lf 105015911309487) (lf 108203214782563847118569510) (lf 3391803)))) (node (node (node (node (lf 1335431) (lf 3342667) (lf 1335431) (lf 1335431)) (lf 123708011454623) (lf 1153027620231151792) (lf 136904835915945)) (node (node (lf 112710479093893) (lf 3449251) (lf 112710479093893) (lf 112710479093893)) (lf 8560081976655523119240) (lf 14832738445) (lf 62129856716849)) (node (node (lf 85772108734596) (lf 117658213859356) (lf 85772108734596) (lf 85772108734596)) (lf 62126769446959) (lf 53332287348761) (lf 8255299647)) (node (node (lf 18143888236557) (lf 14362894422) (lf 18143888236557) (lf 18143888236557)) (lf 94905178124557991190806554) (lf 1843297) (lf 3522841))) (node (node (node (lf 10000375941) (lf 3473751) (lf 10000375941) (lf 10000375941)) (lf 6644097059) (lf 13758931077) (lf 130857723322538)) (node (node (lf 927837191354318982) (lf 3539327) (lf 927837191354318982) (lf 927837191354318982)) (lf 129205167055019) (lf 12396716465226540220432) (lf 9445818464107210014896)) (node (node (lf 118207768879251) (lf 126455112319016) (lf 118207768879251) (lf 118207768879251)) (lf 106114751783081) (lf 104576584825608357357961242) (lf 141303956250817)) (node (node (lf 8117414155484147122316) (lf 15436734566) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 139101174472861) (lf 141302345474257) (lf 3326247))) (node (node (node (lf 1122313) (lf 3375461) (lf 1122313) (lf 1122313)) (lf 56628540153895) (lf 15638077577) (lf 110016824881924623630434348)) (node (node (lf 14027071633) (lf 14362402902) (lf 14027071633) (lf 14027071633)) (lf 130304007577765) (lf 5973368901) (lf 2072825)) (node (node (lf 10330320810210796666888) (lf 12214362166) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 483379) (lf 53332555702301) (lf 3424517)) (node (node (lf 14966595743) (lf 131956831289446) (lf 14966595743) (lf 14966595743)) (lf 34638576148511) (lf 195720318353506) (lf 3391797))) (node (node (node (lf 6198790635083801870468) (lf 3211631) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 8486285992611741450374) (lf 1679437) (lf 7584210991)) (node (node (lf 1946329107) (lf 10201096216) (lf 1946329107) (lf 1946329107)) (lf 11879702699) (lf 52232641372183) (lf 1007723)) (node (node (lf 32437673631771) (lf 126456320278586) (lf 32437673631771) (lf 32437673631771)) (lf 11437512784544503578662) (lf 1826911) (lf 3260687)) (node (lf 53328528777241) (lf 860289795624386718) (lf 131407143297191) (lf 3350935)))) (node (node (node (node (lf 873787397950718084) (lf 3244369) (lf 873787397950718084) (lf 873787397950718084)) (lf 106113677893777) (lf 1153027620096835744) (lf 16175145129)) (node (node (lf 253969) (lf 3391869) (lf 253969) (lf 253969)) (lf 1400875) (lf 663631) (lf 13577312605488510992432)) (node (node (lf 47830433718291) (lf 16644276252) (lf 47830433718291) (lf 47830433718291)) (lf 35737416605713) (lf 123709622509721) (lf 1720442135784570942)) (node (node (lf 10477894764999764770828) (lf 15436636262) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 104466222637210) (lf 53332690018337) (lf 3326235))) (node (node (node (lf 13221666949) (lf 3277149) (lf 13221666949) (lf 13221666949)) (lf 93469629776035) (lf 12027736546106338197510) (lf 62129722712109)) (node (node (lf 2214731785) (lf 11274616839) (lf 2214731785) (lf 2214731785)) (lf 59926403964941) (lf 132506252353741) (lf 9445818463007429755056)) (node (node (lf 118209782145171) (lf 100067101294636) (lf 118209782145171) (lf 118209782145171)) (lf 97318390276241) (lf 122060556427418) (lf 1157563658807279808)) (node (node (lf 2214846487) (lf 2031823) (lf 2214846487) (lf 2214846487)) (lf 1135012671898615964) (lf 9445746397716005126304) (lf 3457321))) (node (node (node (lf 9739988966106397196292) (lf 3506533) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 88859811084653856798556166) (lf 1044953874094915720) (lf 139104396091597)) (node (node (lf 3422724115) (lf 15436144742) (lf 3422724115) (lf 3422724115)) (lf 8707709976289488486540) (lf 5570600981) (lf 974903)) (node (node (lf 10330573015638421438472) (lf 117659958689846) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 3691405347) (lf 8389369885) (lf 3514795)) (node (node (lf 12819095703) (lf 138554572243056) (lf 12819095703) (lf 12819095703)) (lf 4228309039) (lf 1892455) (lf 3522869))) (node (node (node (lf 42334217707533) (lf 3375473) (lf 42334217707533) (lf 42334217707533)) (lf 57727649128487) (lf 6241755205) (lf 132507192090855)) (node (node (lf 1677893637) (lf 117657945423896) (lf 1677893637) (lf 1677893637)) (lf 11745452199) (lf 103367511432038939215052822) (lf 8255135803)) (node (node (lf 10404368998033204142098) (lf 12885450816) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 93696104730988573316399126) (lf 53332690001951) (lf 3457297)) (node (lf 35736342700049) (lf 175926223028272) (lf 127558852591782) (lf 3473729))))) (node (node (node (node (node (lf 286739) (lf 3260743) (lf 286739) (lf 286739)) (lf 87046200935750735069642768) (lf 106115691421873) (lf 7047274537)) (node (node (lf 9887797112474236461060) (lf 3506545) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 1333122667058085896) (lf 14027432133) (lf 1080995317913600174)) (node (node (lf 237589) (lf 138548666662936) (lf 237589) (lf 237589)) (lf 16040583343) (lf 122060287959190) (lf 1711436586065690716)) (node (node (lf 102815008776339) (lf 123158187999296) (lf 102815008776339) (lf 102815008776339)) (lf 12282282134) (lf 123710025195735) (lf 3277079))) (node (node (node (lf 4630618117) (lf 3424597) (lf 4630618117) (lf 4630618117)) (lf 123708011454617) (lf 1614019) (lf 7315742763)) (node (node (lf 1433745) (lf 3539325) (lf 1433745) (lf 1433745)) (lf 58827831861283) (lf 1695943) (lf 141303419363565)) (node (node (lf 47832446984211) (lf 105564391079976) (lf 47832446984211) (lf 47832446984211)) (lf 62125695639569) (lf 15101272217) (lf 141304224751857)) (node (node (lf 103914654638235) (lf 16912449603) (lf 103914654638235) (lf 103914654638235)) (lf 106115557187741) (lf 12986944728738600517712) (lf 3440927))) (node (node (node (lf 188423) (lf 3375457) (lf 188423) (lf 188423)) (lf 94569074278532) (lf 15638077639) (lf 7584194605)) (node (node (lf 5436219409) (lf 12483354682) (lf 5436219409) (lf 5436219409)) (lf 1351139265060642828) (lf 132506252353681) (lf 1007715)) (node (node (lf 1253401) (lf 123156845821996) (lf 1253401) (lf 1253401)) (lf 106114751733905) (lf 8389369947) (lf 3227907)) (node (node (lf 4228112407) (lf 131955757547606) (lf 4228112407) (lf 4228112407)) (lf 4362592315) (lf 811043) (lf 3309867))) (node (node (node (lf 92919001325701) (lf 3457383) (lf 92919001325701) (lf 92919001325701)) (lf 127005338443943) (lf 1794253) (lf 1080994218401956012)) (node (node (lf 10403094675) (lf 16912449543) (lf 10403094675) (lf 10403094675)) (lf 4228259887) (lf 1531274456747098180) (lf 17249018073)) (node (node (lf 720660063086346376) (lf 138550679928886) (lf 720660063086346376) (lf 720660063086346376)) (lf 20669939732) (lf 139103053766813) (lf 3178765)) (node (lf 35736342749213) (lf 106115691405471) (lf 108203214782563847118798918) (lf 3506487)))) (node (node (node (node (lf 1335429) (lf 3244363) (lf 1335429) (lf 1335429)) (lf 123705863954589) (lf 141300197728433) (lf 16175145191)) (node (node (lf 95117487743109) (lf 3424627) (lf 95117487743109) (lf 95117487743109)) (lf 97318121824393) (lf 15906480325) (lf 62129856946225)) (node (node (lf 85772108734610) (lf 105563585773596) (lf 85772108734610) (lf 85772108734610)) (lf 62125695688749) (lf 1777753) (lf 16980353213)) (node (node (lf 981871590655615122) (lf 138551351017536) (lf 981871590655615122) (lf 981871590655615122)) (lf 11585104751532957909034) (lf 1008928926708908190) (lf 3424537))) (node (node (node (lf 10000343173) (lf 3359063) (lf 10000343173) (lf 10000343173)) (lf 8265006124671624773776) (lf 5167947781) (lf 16040960235)) (node (node (lf 1433759) (lf 3441023) (lf 1433759) (lf 1433759)) (lf 102815948431523) (lf 62128917192781) (lf 132507191877809)) (node (node (lf 84023517546408279781031942) (lf 13892911144) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 97318524526761) (lf 1794139) (lf 141304224686273)) (node (node (lf 6936696433977169445004) (lf 15033172047) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 139100906021021) (lf 12986944727638820388896) (lf 3211559))) (node (node (node (lf 1237127) (lf 3490145) (lf 1237127) (lf 1237127)) (lf 56627600613411) (lf 14564237449) (lf 8389501005)) (node (node (lf 11879456905) (lf 1695751) (lf 11879456905) (lf 11879456905)) (lf 103915460059301) (lf 679955) (lf 811059)) (node (node (lf 18143619751945) (lf 138550008840236) (lf 18143619751945) (lf 18143619751945)) (lf 8855234388183685070992) (lf 8389402717) (lf 3293443)) (node (node (lf 10805829787) (lf 131956428636256) (lf 10805829787) (lf 10805829787)) (lf 4362592303) (lf 7315677253) (lf 3178801))) (node (node (node (lf 10268844169) (lf 3441003) (lf 10268844169) (lf 10268844169)) (lf 127005875298467) (lf 1794243) (lf 7584211051)) (node (node (lf 1677893651) (lf 100065759117336) (lf 1677893651) (lf 1677893651)) (lf 4228243495) (lf 1531274456746983444) (lf 8389615723)) (node (node (lf 972865490711134344) (lf 13893058618) (lf 972865490711134344) (lf 972865490711134344)) (lf 1499191) (lf 139103053652125) (lf 3162383)) (node (lf 53330676293663) (lf 105015911309471) (lf 108203214782563297027211302) (lf 3440955)))) (node (node (node (node (lf 1335443) (lf 3440973) (lf 1335443) (lf 1335443)) (lf 88521223381137) (lf 1153027620231151776) (lf 15638257833)) (node (node (lf 112711552966797) (lf 3187075) (lf 112711552966797) (lf 112711552966797)) (lf 1044928033423917192) (lf 15906480269) (lf 62129722499121)) (node (node (lf 1237015) (lf 123155772080156) (lf 1237015) (lf 1237015)) (lf 35737416605737) (lf 6510288921) (lf 7986733119)) (node (node (lf 51129505521691) (lf 15033172035) (lf 51129505521691) (lf 51129505521691)) (lf 105015911211163) (lf 53332690051153) (lf 3195163))) (node (node (node (lf 11074117765) (lf 3490135) (lf 11074117765) (lf 11074117765)) (lf 10699552943005631823907) (lf 112163408068740) (lf 1941613)) (node (node (lf 1187857) (lf 10200743943) (lf 1187857) (lf 1187857)) (lf 837765199746654370) (lf 15101206733) (lf 8892402629997261095088)) (node (node (lf 100615985504407) (lf 131952670539816) (lf 100615985504407) (lf 100615985504407)) (lf 132503030849705) (lf 14967087323) (lf 141303956119745)) (node (node (lf 8117414157133615890572) (lf 16107044943) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 139100905906333) (lf 9445746397716005191888) (lf 3375401))) (node (node (node (lf 22541129293829) (lf 3391845) (lf 22541129293829) (lf 22541129293829)) (lf 56628540137507) (lf 1044953874766020804) (lf 139104396091627)) (node (node (lf 14027202705) (lf 15033171975) (lf 14027202705) (lf 14027202705)) (lf 130303739076749) (lf 5973368853) (lf 2064632)) (node (node (lf 10330573015638421454868) (lf 13087719478) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 417827) (lf 68725987057693) (lf 3449251)) (node (node (lf 10671579287) (lf 16644882534) (lf 10671579287) (lf 10671579287)) (lf 4228341815) (lf 195720049868868) (lf 3424565))) (node (node (node (lf 1155085) (lf 3260783) (lf 1155085) (lf 1155085)) (lf 8486322024707295297670) (lf 5436448837) (lf 7449960551)) (node (node (lf 172051) (lf 13087473688) (lf 172051) (lf 172051)) (lf 11879702695) (lf 103367511432038939215151174) (lf 1007707)) (node (node (lf 32437539397651) (lf 131953878499386) (lf 32437539397651) (lf 32437539397651)) (lf 11437512784544503578646) (lf 53332690034775) (lf 3293455)) (node (lf 35736342732817) (lf 1581121) (lf 130857454854342) (lf 3375425)))) (node (node (node (node (lf 1089541) (lf 3293521) (lf 1089541) (lf 1089541)) (lf 123705863938193) (lf 565315) (lf 16712016041)) (node (node (lf 385055) (lf 3416479) (lf 385055) (lf 385055)) (lf 32438747504683) (lf 647239) (lf 111225344864161882050265136)) (node (node (lf 30238650343447) (lf 138548935098396) (lf 30238650343447) (lf 30238650343447)) (lf 62126769446957) (lf 16711885015) (lf 1720442135784439870)) (node (node (lf 85837127537679366701088780) (lf 16107044931) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 855787295844155546) (lf 53332689952801) (lf 3391773))) (node (node (node (lf 13221798021) (lf 3211615) (lf 13221798021) (lf 13221798021)) (lf 95119098552483) (lf 15503909063) (lf 8389501035)) (node (node (lf 3288473609) (lf 11275395112) (lf 3288473609) (lf 3288473609)) (lf 1351106279510458380) (lf 132505178579089) (lf 1007735)) (node (node (lf 118209782210711) (lf 102266124582956) (lf 118209782210711) (lf 118209782210711)) (lf 132503030833321) (lf 1810525) (lf 1157561459784024256)) (node (node (lf 4228128799) (lf 16912449615) (lf 4228128799) (lf 4228128799)) (lf 1564735) (lf 9445746397715736690848) (lf 3506473))) (node (node (node (lf 9740061023700435124228) (lf 3539301) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 88859811120685952352403462) (lf 1044953874766020744) (lf 139104396091565)) (node (node (lf 1812127763) (lf 16107044871) (lf 1812127763) (lf 1812127763)) (lf 8707709974640019669132) (lf 6241853509) (lf 7986798679)) (node (node (lf 119307280507029) (lf 123157516910646) (lf 119307280507029) (lf 119307280507029)) (lf 3691405331) (lf 68725718491165) (lf 3547567)) (node (node (lf 14966579351) (lf 16913465468) (lf 14966579351) (lf 14966579351)) (lf 4228309023) (lf 61029942616103) (lf 3359031))) (node (node (node (lf 24740957888517) (lf 3408241) (lf 24740957888517) (lf 24740957888517)) (lf 57727112241161) (lf 7315497029) (lf 132507192090799)) (node (node (lf 1677893637) (lf 123155503644696) (lf 1677893637) (lf 1677893637)) (lf 12819226795) (lf 119311441649815) (lf 2072701)) (node (node (lf 102815008792731) (lf 13087801408) (lf 102815008792731) (lf 102815008792731)) (lf 105015642742935) (lf 6510338079) (lf 3358995)) (node (lf 53328528744465) (lf 175926223028256) (lf 1071984270166769830) (lf 3522881))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3342663) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 87046201075363972919820304) (lf 141300197744817) (lf 62129454243881)) (node (node (lf 9887797121270329483268) (lf 3539313) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 10920940892388331929608) (lf 14832771277) (lf 1080995317645164718)) (node (node (lf 172037) (lf 92369446043676) (lf 172037) (lf 172037)) (lf 8781505959783715651750) (lf 118761685827734) (lf 208915598770268)) (node (node (lf 120407194820755) (lf 126456722931776) (lf 120407194820755) (lf 120407194820755)) (lf 104465886920854) (lf 123710025195679) (lf 3326231))) (node (node (node (lf 4630683653) (lf 3473749) (lf 4630683653) (lf 4630683653)) (lf 123708011454609) (lf 1630403) (lf 7449960547)) (node (node (lf 1695889) (lf 3359103) (lf 1695889) (lf 1695889)) (lf 10994736874783114616866) (lf 1827023) (lf 132507192107217)) (node (node (lf 47832447049751) (lf 11274838056) (lf 47832447049751) (lf 47832447049751)) (lf 62126769446929) (lf 136904298930329) (lf 141304224751841)) (node (node (lf 121506840682651) (lf 16913031292) (lf 121506840682651) (lf 121506840682651)) (lf 139101174472891) (lf 12986944728738600517664) (lf 3178785))) (node (node (node (lf 319495) (lf 3408225) (lf 319495) (lf 319495)) (lf 94569275629700) (lf 15638143175) (lf 68727060930637)) (node (node (lf 82209907429036952849055752) (lf 12885426183) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 97318390292645) (lf 8855446076609906966672) (lf 1007699)) (node (node (lf 18143619768341) (lf 126455380754476) (lf 18143619768341) (lf 18143619768341)) (lf 132504104607913) (lf 6241869853) (lf 3252619)) (node (node (lf 6375596055) (lf 16644751446) (lf 6375596055) (lf 6375596055)) (lf 35738356211759) (lf 7181492323) (lf 3440941))) (node (node (node (lf 10268778629) (lf 3506535) (lf 10268778629) (lf 10268778629)) (lf 127005875314855) (lf 1925325) (lf 1135037413930401964)) (node (node (lf 10403111059) (lf 16912539772) (lf 10403111059) (lf 10403111059)) (lf 7449485359) (lf 1531274456747098132) (lf 16712016089)) (node (node (lf 7969714099905612644488) (lf 105565599039546) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 20669939732) (lf 139103322218701) (lf 3195149)) (node (lf 53328528793629) (lf 106115691372719) (lf 108203214782563847118798886) (lf 3522871)))) (node (node (node (node (lf 1597573) (lf 3260747) (lf 1597573) (lf 1597573)) (lf 106113677910169) (lf 141300197630113) (lf 132506789404841)) (node (node (lf 95118293082253) (lf 3539315) (lf 95118293082253) (lf 95118293082253)) (lf 792726454291169416) (lf 13758931085) (lf 62129856913489)) (node (node (lf 83572884127876) (lf 13087506460) (lf 83572884127876) (lf 83572884127876)) (lf 35737416622121) (lf 6510288983) (lf 1153060608667254972)) (node (node (lf 981886983952621714) (lf 1695811) (lf 981886983952621714) (lf 981886983952621714)) (lf 11585104751532957909018) (lf 1008928926440472734) (lf 3473689))) (node (node (node (lf 11074084997) (lf 3408215) (lf 11074084997) (lf 11074084997)) (lf 1335331) (lf 5167947781) (lf 15906726059)) (node (node (lf 1695903) (lf 3473791) (lf 1695903) (lf 1695903)) (lf 129205167038635) (lf 62128917192721) (lf 141303419117745)) (node (node (lf 87421443301523) (lf 117659019165736) (lf 87421443301523) (lf 87421443301523)) (lf 106114751783085) (lf 6376104027) (lf 141304224555201)) (node (node (lf 8117414157133615939732) (lf 15034081376) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115557073053) (lf 123710025212065) (lf 3227943))) (node (node (node (lf 1368199) (lf 3514795) (lf 1368199) (lf 1368199)) (lf 30239724216359) (lf 15638143185) (lf 8389500973)) (node (node (lf 14026940553) (lf 1105999) (lf 14026940553) (lf 14026940553)) (lf 130303739125925) (lf 6107619411) (lf 679987)) (node (node (lf 48930482233365) (lf 102266795671606) (lf 48930482233365) (lf 48930482233365)) (lf 8855301943827497287824) (lf 6510321693) (lf 3326211)) (node (node (lf 10805829783) (lf 16644833376) (lf 10805829783) (lf 10805829783)) (lf 4362592287) (lf 7315726405) (lf 3211569))) (node (node (node (lf 11342585993) (lf 3195245) (lf 11342585993) (lf 11342585993)) (lf 127005875364007) (lf 1925339) (lf 7584211047)) (node (node (lf 1677893651) (lf 102264782405656) (lf 1677893651) (lf 1677893651)) (lf 7449468967) (lf 1761367) (lf 8389615707)) (node (node (lf 972865490711117960) (lf 117660227125306) (lf 972865490711117960) (lf 972865490711117960)) (lf 34638307581975) (lf 1135030266232520908) (lf 3211535)) (node (lf 18143888220177) (lf 864796144299262110) (lf 131407277777095) (lf 3522875)))) (node (node (node (node (lf 1597587) (lf 3490125) (lf 1597587) (lf 1597587)) (lf 106113677893785) (lf 9445602264933595480224) (lf 16712081641)) (node (node (lf 774704907479523460) (lf 3219847) (lf 774704907479523460) (lf 774704907479523460)) (lf 1044931881915957384) (lf 8707854109071898083468) (lf 62129454063665)) (node (node (lf 17044108140563) (lf 126454307012636) (lf 17044108140563) (lf 17044108140563)) (lf 26941055115281) (lf 15101272279) (lf 7449862207)) (node (node (lf 15944730714125) (lf 15033983072) (lf 15944730714125) (lf 15944730714125)) (lf 855787295844155546) (lf 53332690051105) (lf 3244315))) (node (node (node (lf 13221601413) (lf 3539287) (lf 13221601413) (lf 13221601413)) (lf 11208532131) (lf 1630279) (lf 7584194667)) (node (node (lf 2214731789) (lf 10201653272) (lf 2214731789) (lf 2214731789)) (lf 1053937981860438178) (lf 16174948557) (lf 9445818464107209818288)) (node (node (lf 118208171548823) (lf 16644374568) (lf 118208171548823) (lf 118208171548823)) (lf 132504104607919) (lf 14832853147) (lf 141303419248833)) (node (node (lf 1302559) (lf 16107823216) (lf 1302559) (lf 1302559)) (lf 1135012671898730668) (lf 8302034753247350751392) (lf 3408169))) (node (node (node (lf 22541666164741) (lf 3424613) (lf 22541666164741) (lf 22541666164741)) (lf 56628540203047) (lf 972891882010476680) (lf 132507057873069)) (node (node (lf 7674638256168252833928) (lf 15033491552) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 6936768500368374268044) (lf 6241804357) (lf 974951)) (node (node (lf 10330573011789929414664) (lf 12214460470) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 417811) (lf 8389369933) (lf 3457285)) (node (node (lf 12819095707) (lf 138553901154406) (lf 12819095707) (lf 12819095707)) (lf 4228341807) (lf 195720318304324) (lf 3473717))) (node (node (node (lf 24740152582149) (lf 3285391) (lf 24740152582149) (lf 24740152582149)) (lf 1384489) (lf 6241787981) (lf 7449927727)) (node (node (lf 1946361877) (lf 10201194520) (lf 1946361877) (lf 1946361877)) (lf 12819243183) (lf 103367511432038939215151126) (lf 1007675)) (node (node (lf 50031738724379) (lf 16644522042) (lf 50031738724379) (lf 50031738724379)) (lf 11437512780695877238806) (lf 6510338139) (lf 3326223)) (node (lf 53328528777233) (lf 35738356162593) (lf 130857454854310) (lf 3408193)))) (node (node (node (node (lf 1409359877) (lf 3342673) (lf 1409359877) (lf 1409359877)) (lf 123708011454621) (lf 581699) (lf 1117024664621465768)) (node (node (lf 9961593105864873607174) (lf 3441021) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 32438613270563) (lf 778319) (lf 13577312605488510795824)) (node (node (lf 47830836387863) (lf 94569274638376) (lf 47830836387863) (lf 47830836387863)) (lf 62125695672337) (lf 14564384921) (lf 1720442135247568958)) (node (node (lf 10478164982626875818004) (lf 16107724912) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 103366643761306) (lf 53332555800609) (lf 3440925))) (node (node (node (lf 7231862348606289805445) (lf 3277151) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 95119098552453) (lf 8486466157489704943750) (lf 7315742765)) (node (node (lf 5435957257) (lf 12214255623) (lf 5435957257) (lf 5435957257)) (lf 1351139265060642858) (lf 16175079633) (lf 974947)) (node (node (lf 6715326495144419672198) (lf 105564659515436) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 106114751766673) (lf 6510321755) (lf 3162371)) (node (node (lf 6375612447) (lf 16913129596) (lf 6375612447) (lf 6375612447)) (lf 35738356244535) (lf 9445746396616225063072) (lf 3522857))) (node (node (node (lf 84122371432581) (lf 3359079) (lf 84122371432581) (lf 84122371432581)) (lf 100616656707747) (lf 1044953874766004360) (lf 132507057627309)) (node (node (lf 3422740499) (lf 16107233392) (lf 3422740499) (lf 3422740499)) (lf 8707709976289488437388) (lf 6241853461) (lf 7986798647)) (node (node (lf 88520954929289) (lf 126456051843126) (lf 88520954929289) (lf 88520954929289)) (lf 3959840803) (lf 105181121531399715726917660) (lf 3178761)) (node (lf 14966841503) (lf 96111964126363120197550110) (lf 61029808365639) (lf 3408183))) (node (node (node (lf 42333143932933) (lf 3441009) (lf 42333143932933) (lf 42333143932933)) (lf 57727649128457) (lf 5167947789) (lf 132507192058031)) (node (node (lf 204821) (lf 126454038577176) (lf 204821) (lf 204821)) (lf 16040452267) (lf 122609976533143) (lf 1711436586065690716)) (node (node (lf 120407194837147) (lf 12885549120) (lf 120407194837147) (lf 120407194837147)) (lf 104465886920854) (lf 6376087639) (lf 3490067)) (node (lf 53330676293657) (lf 1441187619047604256) (lf 130857387475110) (lf 3547567))))) (node (node (node (node (node (lf 1106053) (lf 3162443) (lf 1106053) (lf 1106053)) (lf 88521357631641) (lf 141300197744801) (lf 7584161833)) (node (node (lf 9887797121271134814221) (lf 3359091) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 1333122667527872520) (lf 15906513101) (lf 1076488969238724782)) (node (node (lf 86321931657363) (lf 100066027552796) (lf 86321931657363) (lf 86321931657363)) (lf 1450033) (lf 999917878962077846) (lf 16980484317)) (node (node (lf 120409073901723) (lf 131954281152576) (lf 120409073901723) (lf 120409073901723)) (lf 104465886920854) (lf 123710025162911) (lf 3375385))) (node (node (node (lf 9592613174099549683717) (lf 3490133) (lf 9592613174099549683717) (lf 9592613174099549683717)) (lf 7084274890716363292816) (lf 1613893) (lf 7449960491)) (node (node (lf 1302663) (lf 3383707) (lf 1302663) (lf 1302663)) (lf 10994736881380318601250) (lf 1958095) (lf 132507192107185)) (node (node (lf 84022336846697872777953286) (lf 13087604776) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 91880723694654925561987088) (lf 16711884953) (lf 141304224751809)) (node (node (lf 121506572230805) (lf 14362001487) (lf 121506572230805) (lf 121506572230805)) (lf 103916399599773) (lf 12986944728738600452128) (lf 3359011))) (node (node (node (lf 581639) (lf 3440993) (lf 581639) (lf 581639)) (lf 1368103) (lf 14564253833) (lf 68727060930605)) (node (node (lf 9731940489) (lf 12886007872) (lf 9731940489) (lf 9731940489)) (lf 97318390292621) (lf 712787) (lf 1007667)) (node (node (lf 13745439023113) (lf 131952938975276) (lf 13745439023113) (lf 13745439023113)) (lf 132503030800529) (lf 68725718605853) (lf 3260675)) (node (node (lf 6375858207) (lf 138552827412566) (lf 6375858207) (lf 6375858207)) (lf 35738356211743) (lf 6913024035) (lf 3457325))) (node (node (node (lf 11342520453) (lf 3539303) (lf 11342520453) (lf 11342520453)) (lf 100617059360931) (lf 1794255) (lf 1957999)) (node (node (lf 84672462880915) (lf 92369177608216) (lf 84672462880915) (lf 84672462880915)) (lf 3154468903) (lf 1531272257321074708) (lf 140754200363224)) (node (node (lf 972865490711134356) (lf 12482797626) (lf 972865490711134356) (lf 972865490711134356)) (lf 20669939732) (lf 123709890863261) (lf 3293453)) (node (lf 35736342749209) (lf 106115691372703) (lf 108203214755541699262988326) (lf 3359035)))) (node (node (node (node (lf 1204359) (lf 3293515) (lf 1204359) (lf 1204359)) (lf 123705863954585) (lf 869299194305052832) (lf 16712016103)) (node (node (lf 95118293049477) (lf 3252619) (lf 95118293049477) (lf 95118293049477)) (lf 1044931881915957412) (lf 15906611405) (lf 62129856913457)) (node (node (lf 85771907383428) (lf 13892812828) (lf 85771907383428) (lf 85771907383428)) (lf 62125695688745) (lf 5973401625) (lf 8255299679)) (node (node (lf 1286173) (lf 14362001475) (lf 1286173) (lf 1286173)) (lf 11585104749883086422042) (lf 1004422578034032798) (lf 3490073))) (node (node (node (lf 13221568645) (lf 3424599) (lf 13221568645) (lf 13221568645)) (lf 2886000675) (lf 565253) (lf 16040943787)) (node (node (lf 1695919) (lf 3506559) (lf 1695919) (lf 1695919)) (lf 102816082649251) (lf 12396644407632502292496) (lf 9445818464107210014928)) (node (node (lf 100615582834835) (lf 123156577386536) (lf 100615582834835) (lf 100615582834835)) (lf 132503030849709) (lf 6376087579) (lf 141303956250849)) (node (node (lf 8117414157133615939724) (lf 15435874383) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 139101174472877) (lf 141302345490641) (lf 3309863))) (node (node (node (lf 1630343) (lf 3539297) (lf 1630343) (lf 1630343)) (lf 56628003282983) (lf 14564335753) (lf 7315497005)) (node (node (lf 11879587985) (lf 14362001415) (lf 11879587985) (lf 11879587985)) (lf 130303739125901) (lf 5839151123) (lf 13651140118577370775602)) (node (node (lf 48930482233353) (lf 105565330604086) (lf 48930482233353) (lf 48930482233353)) (lf 450611) (lf 68725987057741) (lf 3350935)) (node (node (lf 12819112095) (lf 138553498501216) (lf 12819112095) (lf 12819112095)) (lf 34638576148527) (lf 1603340847951921220) (lf 3375413))) (node (node (node (lf 11342651529) (lf 3309933) (lf 11342651529) (lf 11342651529)) (lf 6715398561535624495238) (lf 1053962173398220994) (lf 62129856897071)) (node (node (lf 1946329107) (lf 105563317338136) (lf 1946329107) (lf 1946329107)) (lf 7449600047) (lf 52232775720983) (lf 8389615675)) (node (node (lf 1269787) (lf 123157785346106) (lf 1269787) (lf 1269787)) (lf 11437260579116744491030) (lf 1008927827197264028) (lf 3244303)) (node (lf 35736342732825) (lf 864796144030826654) (lf 128108608413863) (lf 3277119)))) (node (node (node (node (lf 1597603) (lf 3178833) (lf 1597603) (lf 1597603)) (lf 123705863938201) (lf 1153027620231053472) (lf 136905372803241)) (node (node (lf 918820095555379332) (lf 3375485) (lf 918820095555379332) (lf 918820095555379332)) (lf 1044931881915941000) (lf 1695823) (lf 13577312605488510992464)) (node (node (lf 30238247673875) (lf 131951865233436) (lf 30238247673875) (lf 30238247673875)) (lf 62125695672361) (lf 136904298930391) (lf 1720442135784570974)) (node (node (lf 51129237069837) (lf 15435874371) (lf 51129237069837) (lf 51129237069837)) (lf 104466222637226) (lf 53332690018385) (lf 3277083))) (node (node (node (lf 11074183301) (lf 3359067) (lf 11074183301) (lf 11074183301)) (lf 11476983971) (lf 12027664488512300269574) (lf 68727060930667)) (node (node (lf 5435957261) (lf 10470088732) (lf 5435957261) (lf 5435957261)) (lf 1417261) (lf 14027432081) (lf 9445818464106941382832)) (node (node (lf 118209782161559) (lf 138549740404776) (lf 118209782161559) (lf 118209782161559)) (lf 106114751766697) (lf 14967070875) (lf 1157563659344281824)) (node (node (lf 2214846491) (lf 2031695) (lf 2214846491) (lf 2214846491)) (lf 1135011022429847708) (lf 9445746397716005191840) (lf 3424553))) (node (node (node (lf 22541666230281) (lf 3457381) (lf 22541666230281) (lf 22541666230281)) (lf 88858040197222780681601030) (lf 1044949476048404616) (lf 139104127639725)) (node (node (lf 1543675923) (lf 15435874311) (lf 1543675923) (lf 1543675923)) (lf 8707709976289488486564) (lf 6241804309) (lf 974935)) (node (node (lf 10330573015638421454856) (lf 13893025846) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 3959873587) (lf 6241755165) (lf 3482023)) (node (node (lf 14966579355) (lf 16644964464) (lf 14966579355) (lf 14966579355)) (lf 4228341791) (lf 195720318353476) (lf 3506485))) (node (node (node (lf 24740957921293) (lf 3309935) (lf 24740957921293) (lf 24740957921293)) (lf 26940786663433) (lf 7315529805) (lf 110620845065368920025317422)) (node (node (lf 1946361877) (lf 13892780056) (lf 1946361877) (lf 1946361877)) (lf 16040468655) (lf 103367511405016791359471638) (lf 8255266875)) (node (node (lf 50029859659795) (lf 138550948364346) (lf 50029859659795) (lf 50029859659795)) (lf 11437512784544503480342) (lf 6510338135) (lf 3375377)) (node (lf 53330676293661) (lf 1441187619047604256) (lf 1071984270166769830) (lf 3440961)))) (node (node (node (node (lf 4630585349) (lf 3375445) (lf 4630585349) (lf 4630585349)) (lf 106113677861009) (lf 680003) (lf 1925227)) (node (node (lf 1187975) (lf 3473789) (lf 1187975) (lf 1187975)) (lf 58826892337187) (lf 909391) (lf 13577312605488242360368)) (node (node (lf 47832447000599) (lf 100066832859176) (lf 47832447000599) (lf 47832447000599)) (lf 35737416572945) (lf 136903762043033) (lf 1720439936224313406)) (node (node (lf 10478164982626875768844) (lf 2031683) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 104466155389082) (lf 53332555735073) (lf 3490077))) (node (node (node (lf 1105927) (lf 3318163) (lf 1105927) (lf 1105927)) (lf 94569275629730) (lf 15637995717) (lf 8389533805)) (node (node (lf 3288604689) (lf 12214919222) (lf 3288604689) (lf 3288604689)) (lf 11068532859376786292748) (lf 15101206673) (lf 974931)) (node (node (lf 7895918115861830975622) (lf 13892943916) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 132504104607917) (lf 68725987057755) (lf 3187075)) (node (node (lf 2080595991) (lf 123159664394326) (lf 2080595991) (lf 2080595991)) (lf 35738356244527) (lf 843875) (lf 3195179))) (node (node (node (lf 92918464454789) (lf 3408231) (lf 92918464454789) (lf 92918464454789)) (lf 127004935774371) (lf 12175328519692063703106) (lf 139104127393965)) (node (node (lf 82814444134824463330082835) (lf 2031623) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1433647) (lf 5973254165) (lf 7986667575)) (node (node (lf 119307817394327) (lf 131953610063926) (lf 119307817394327) (lf 119307817394327)) (lf 20669939732) (lf 139103322218715) (lf 3211529)) (node (lf 1318945) (lf 106115691405495) (lf 61029808365607) (lf 3424567))) (node (node (node (lf 42334217674757) (lf 3457393) (lf 42334217674757) (lf 42334217674757)) (lf 1333122667527872550) (lf 7315628109) (lf 131407411994799)) (node (node (lf 1946329093) (lf 131951596797976) (lf 1946329093) (lf 1946329093)) (lf 12819226791) (lf 122060287959238) (lf 208915598884972)) (node (node (lf 102814874558611) (lf 13893107776) (lf 102814874558611) (lf 102814874558611)) (lf 12752183462) (lf 6376054815) (lf 3211543)) (node (lf 53330676293649) (lf 1441187619047604256) (lf 1908841) (lf 3211591))))))
set_option maxRecDepth 524288 in
private def p2267088 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x144c07e854b02b228c43e84b97856a0e7a5adc5bf0c062ccc5ad85d0972b28cc1b14b93869e0dd254cc38307020bfc54c4b9197122bdc3804b8f8d8e1b2c38188570ba12e36293861b171701bc22c46698cd227ba5c4c54b09c92e1e30a8b858a421b9a5c1c6c509c92e061a783609043046c08b89fc8fa31f444108a9586ca1b3427247b9952a1ee25bfc70316fb2bdc2724b7b848e0a125bcc6ff14b21a825bbc25d14bd2dd608f86df06e52dce1f1839582f60e523e5c33d065a02c2193c3270f9602725b8c1f10b552ab637e8857955a215a3c8c63f0dfd1e2e448878a8eb71d6c3c8476d8eda02725b7ca3302b12db62df85e296d727e41b347578eae1ee25b4c09d102e224c3b54b6784ca0dfa3dbc8910f6d2d961dd838096c7091c21a85f896c304e41c1480b9016117a5afc1ef07f52d76518882096b7214c3da4b59826e14125abc59502a52d5628981fd02a52d0e0728b4296a7174c36484e696a30eec1bf4b4f826e0e025a6c0fd09cd124e1d882150e1a124c0d94b4b868a1ae20aec15d05192d2630c86b8901b09741bf474988be1d244064b4781260b725a2c24d079e0dc25a1c1d303190afe32182be8f1f21343c747538fa61f543a98757113a215c5a0c7030d86174259fc667086a17f259ec3a9055a0b6a515c20f14552cee09b838296731b741288370966f010c022837495a71b5c37485770a961c6c5698700966b174436186fe9667180c128827e94db1b1c3608a6c966303f41b4482b914e20aa122c3df073108fe11f800b04892cbe29a818a965b087c1a184168fdf1dc443a87ee9657033c0584b298ca61aba593c6790be52c962c184fe964704cc0584b2187920fe2452c8a5114e1f3a199c3330161176e2ed871889fb13f422a4b1f86920cd40584807819e0bdc058473f8e7e201c22f4b1d826e2ada58dc66d0aee1c7258cc35106c12c5e2df85d0962b12b43504b138c2610f2588c6e90dfd2c3e1a88367142a1bfa586c89111392c2e315868306060bf41cb4b098db20f24336860513c12c1e05d80b907fd075e0eb85370b152c1626384f48e3f1b542f2471d8e3e1aec38e4b038dea0e2a580c6c10d8e1c6a57fc08d15dd2bf636186c70ba62bee4fc836095f30c0417b829495ef2274411c89110452bd636c83d306e52bce363870095e3161c0584aef8f3e02c4576c17b07d60e623cfc2a90f3d2bae17f829495d319b434b4ae788761422572c17f01cd2b8e404845e8f3f0fa41cb47598eb21e7a3cec2ab07391d3e3c2845f0e9e20420ccc79d03312a761f08a9c95c315dc38d4adf83962b161cc839d039e2b1256ec32b01612b6e1f4837c95b3186c564479d93da1e7256bc4b30b792b5625e85230b792b4e528889695a30a5411a829694cb152c2d5485d94ca2172567c3df07012b3613080b0959728bc2734ac98a4e1b9a563ca2f06cd2b1617d80b0958729ec2004ac18cda17923cdc89b0f352afe2008abd94f60da2113c5b30b7a07441134abb86760a5a55cc2650525200e43a8802956f10ec2824ab58dd2193437f4ab38dde1c02558c6e70da21ce2557c64715230b0c54886fe955b220444f4aab8832073c2084aa984ba0e0a553c6d113152a96111852502d52a8e00c8aa18846109422c4a9f93f2174a54ec3e301612a5e1308a9695370bd454cc1cf01612a5e1f2837c952b1d5c3ea4a938a9a067c3ce87530fa6208c1b386cd09d11e863ad87a09523227c3e3c8810f8d2a3e19880b0951b21ec429c89b10a52a2e14b8295046a090a241c45b08b2120c2194a898ea6211a543c4c709cd2a162ac8702950710ec2fc4a818efe22543c94a7f8fa622443e24a5b94b6208253eca7d066e0cec4c34a7d927a0d144a3435f87ee0d7c53dc9e90fe929e644a87be94ef12f422d4a758a4e148c4e64a73897a16f242ac89110a929c6293851d138929be1a286b694db294c1fc4a6b8e2e29a6528884294cf28043d94a65914e21e2531c3d30e351f6e3ed88a70f0d298604e845f0eda22544044a5f86fe0e0c0ec813e94bb2824200484b909a212a44cc89914b7226c4224a59940e21ea52bc6990e2e2956528887894a71c6451cca391149218644888608fcb1d6c3f24a51914e2292527c861112222aa526c1d301ca04f2525c66d0d3129262bb85a4948f15c438b4a4591561f7e44887de948709942fc4a4189ea28fe4558a3d912220ba51dc1d50a7128e645387f2946f0d8c3ecc75b0fb128d60aa8a338fa228c644d8788910f1b3c3808887114e225a517ca130fad28b62ac8700945708840584a29910e1b3a513c09d00b61dac449875c944b05ec1cc4a23811a0b72510c8050eeb02743a78774943f023406a4a1d846e09ca50dc211044a02c250cc3510e06285e1b18a1593da2272509c759104d28461a88362941f014406a4a0d94120fea505c70114131fd4503c89b113128164288a03914e2172500c8a70fb527fe0cf819d00f605cc0b889fd800a02743a088950ed91d1600287438e8a1d0a4fdc5d113f31f544fbc88110ad27d61a783628ff71d6c3fd49f387f2138c3fa89f1913620824f7c00508be1d0c447880a93db1d4c3e949eb8dde1bfa4f4c89b0fa11f2e3b588930f95279e1d3839305b1279610d820b0161278e30682650529278612885e50d960dc24efc2550cde17922a8c4ab0aa216aa4eec31b07f1) (ReplayFast.packedGroup 6 0x269625f80d49343038c1cc499d869e22544ccc363132b27a43ee44fd89fa16d24c8c06b098203524bdc18117a5254e1a983550e89249e0c38244912322441cc490d82f60fac1cd48f387420cb419e8394916f170451448a78b8628a244dc63f12650e5654e8395016122561a7837291270d3c1b84891831211aa447c2d905aa195400b800d048122364bf82ad001a25fc15582ad002a20fa445c3a715dd22263778b0e9103029c550487f8dbe277a00cc8dd003121b646a886c90d723944354869916a21a2431c8e110c5213645f884c907f231c41f483791a220da419c8d91065206e45b881a8fe322ec3f8487589462c4a212c04f084921ce1818be688df013450e443d894610f221cc49b087110de24d84368873107421c4437883a10da00bc01708dd0036006846e802b00542374019933a0062436c995003121ae4d2801890d323cc00c486393420062426c953003120fe4bd8018906f264400c48339332006240dc90d00311fc6493801888d711ac00c4425884a0062211c42300311d363f8874c8f631fc43d847998fe21e623c2c7f10f091da63f8876888bf20fc22f409d907e0272002c83f0009205641f881a8ecf20fc3b3474790ea1d1a409c87510e51eb644787ac8f03223c3c04801911e2002407c89515c51d0644a87408ffb22544364765912a1d923aac8930ea91ef63fe87bc8f931ff43e4477d91221df2013c891004d1dee44d877a8fd3226c3f44777909a1dda3b7c84d0edd1ea642688328ee722043b940c5910203123a5c8810e951e9e440887e8f4722044314779914e1de2298c8a70a6108ce453823281bf229c06f46cf911a1b3a3bec88b0d9d1dee44486ce8c5321ac314477990d218a2298c8370a61120640984808eef2054240445f901e117a119c7a704651dce3d4823283931e8c0e440df8ef6037a3b7c77d01bd03163bc80c48ed71ddc062409d8ee602723aac76b01391d463b7809c804f1d44013474b8eaa009a002c74b00091d1e3a380048e9b1d340024be78c561a8c3414aff874e2bfa5f0c04b17cd2c2e5eb8be09043010c4104a9382062a4a3dfc49f0f7d2b7e2538b0a954302b456f44839542120a513c041144d277e2878c34892715ac24942078dba277a096c20702592f4e1ef8bd2976b18645da4c3f8a362ada59ec65716792c4e2128b1295eb0d5c57a425b808a096a12bc04504ad049e021812684b3011412c44b1893212c233bc49f0ced160624e858080b7010402d40598082016221cc047087110de0238436895f1264257412b808604aa094c04302512ede3068bb6970f1cbc5c34807894e201a038c04900e1131625084c4827f012c09f41418096050209ec04b0279287617c8a1c84e30134138426f809a09ba139c04d04e5162e252858a8d03129c3404683894e1a0a342c4a70d09163e252858e8b1b12942c6443d884a10f2343c4a70d0d2efe17e8bbe83af12940eb4a4d8096293261ec66d187716fc2f24c3997061c0261bc43b0be530d6263811f09e92e2e21d8b8a98671e0c3b8c77101392c362ac8b0c8fdf1c6434c830f0e2e1a640e3832307bb1fbc1ee47418e820012618c05f051930be3f4889b115130b628585b498571a5c350866b064629823f6c7fd0fd91f9e45387e69537033c54d4c298d961742613c5d10d960d92514c8a714510cbe1a0832f016130961558396943f01ac50f4795820a1d0e0bc80050e861e52404c4bf0b691efe22f86771012225443847938ae213fa001c8950f261efc0bc80030549308e09d83809843123c24882d8983f28541b44c1d96fa1c0260dc04b009a0df260cc06f02d9305e1d38c15855a0e5a2bec57f0afa29823d2c7a50139304e33385fc8403027410087a58ed6224c3d24c11814602841f84b0d82062c32607c4a5094216ea606c6e90e01141e21d85069817044c02881648fdf1fbc04e477190ea1dc2604c48f0ad9301e1a78b38980b14d41cc4bf392de15dc4b64a1f8982287a5f0cbe117e510ce2118432980710ec27f412d820e04b40b347b986ca1ee413f4c018d9213642e94bff8262140a5fec4c709c92fee25384a30bf52b361c0837f02662b325fcc13702cd2fde5f1837e97eb09841bf47d38dd21f4a5f9c6b70d72123c315846e97e300dc0874b7387462dca5f7c3bb0cce1c625f6c53309fd2fae037816a97d312242428452948f199c5234be7882610640ec8a8e97cb04240b64be387ce0f940584753971e1d4c1b04be1884610942294bdf9436104a5eec343151d2f6e09b816a97b301a406a4bc5978a17525ebc4a709421ada5eac6bd0ba12f4e1d1839897a31afc2724bcf898e13da5e6c46d0ad92f2e35d87009793137c1b34bc78d821afc5d14b0d86c61f4e3e98b0d0e012f16213845c9787044c5e0c5710a052efe31782b4977b08ec15582d4977708ec12f82ab04712ee60bf81ac976f098c33e85f4976b0d1c2b9c06d05291336266857309e52ece374871a976302345d84aff95de2bfc5d8c21303651cf6449873d00092ebe1708698975b01bc14a4761911e1d825d5c5270c3601bc22e4827904e21344508ba98dd21bf2544c5a5105f2a244174ba7866e10425d2ca030f652e8e1b18ba1945e13925cfc491012d2e7630b87230dcd2e6e37785530e0105860e681d102c2140a408c81108bd2e661b18a3302a128c630382868fa3)) (q (ReplayFast.packedGroup 6 0x26dc46f899f0c0e0d943e787d70faa29443c78a13109627dc03c8b530852330465f830f198a204403f877503d20f5c2d486910e39331631a8cc38b82174265fc3650fae1e3c03c87d50f4e1f3c52886070f7232ec1238811070632fc08981529983132429e84e4997f07a43ba82eb0ce232f634f859b0e3932ee33586350d3132e61eb871a996f0d943ea87a70d321ee4176825a95270c845498a1094af18143368a568f0b0204258812b0f0a207265ac27f048e17d2659c0ab01420d32658ca550d3132be0288158995b0f0c6284cab8ba6216c42c87d914260d943668b4c822b2cc43ea87c70fae31bc16182bd010201ec08a4ca983d2054a150c2c3057a020c150873f0ec5329e20c841307ce1f2a652c3bb18c9328e1238113070d045607e8351053a0a6c150880b10221d143ba84cb02e604543b74ca18c2a25ca64fca1113d21fd464ec3c307f5206e006881a9937010c020815499332d34011847d01052b0e5618a10992f0f0c50881fd192b29ec1fd4c7798ee1412649c5bf0cda322e36a8c8a992310d4647c6670be532363f98a510e39322e4008953086e0d942f18c898f461f52643c3cb079a1d42642c5bf0c061742641c4b10e7e205a640c6f50786204a63fc37f07060764070813e98fb153442585a498f7131c2898b5509ea31e64158786951b2a3434c4c778276162c27f4c758a2603dc2a684e498e70bfc1384c6d8dea204a632c6f50901312e2f985f917a30c043414b9581e604144f74b578e2e28fc2794ae18a7a15244084a9393d21fd451cc3c307f127fe37a83c307f228e4240484990a621ec52548138dae2b82240c6d50cda1c62013c027120612044bb47e98ea2200421c476b823e131c28987cf0fae20ac3c78a130ed51e6e28d860f0876116402885f9048e0a0a3c6c60f0876146c2fc8505048e044c1b7476b90fe2d5c2724593946e22c2240c9db09020f4c1ab8b7516722bd44e38c4313a9120607e835713310ef601981b2804f009c368897480eb183c2fa4027877a1b441e98989004e240436c86f500ea275c1c8894916321f3c3eb8a010fce29443c78a1310961c6c4098718885707540ee853887230ebc0a3c65b0e1901d637a86d9120226dc4cf835700ea252418b80fd163226743e787d5023e28045288c4b0eae271459c8719050e274c3338c7280fb00344ff407586ae0ebc38680fd13321202013c901136e237c4cf898906ae1cb439589cd13ae1b6437a851318ca03f403e8075163224643e787d70762009c528878f0c72192438d807900fd01f607e83570dea319428986d9136e237c4cf814714021f9c528871b0e3219ac2c985750db2224c1248af50236045c37a8357189201fc1c8807d085607c45494593972a01e21c8c09d0ee21f0c3cb82a502f20e42240c0fd136e0d5c31983650faa1d5c4fb8c6c828f03f41ab80c58f9e0d9203fc5750af6298203cc05703f6056203ac5130dea1b641ab80f703e215345e8879b02a6312c0ac4027862e0d5c37a8c650a261b644db88df133e164c5008a5115ea0dc438d8719022e09242ba866b004e03a407d8145028e06cc624874d00e612b440880c50a9221242d5402795ea045c2898027062e015c0fd84ad02b21e34062807900ea27ba013caf5023631243ba8055102212ac2a4807f0856009c2404593862e0d5c37a8c650db226dc46f899f0b2603a407680fb036606b4039816f0ed61f743f48391053a0a843a6874518e91dae57a8c49028a051c256876a98eb1f843ef88ab0e3615d42bd88110ea212ac02b81fb0189164e4db88df133e164a639c5ff186d2f462a681f118ca144c36c8787103e210c5e885510b4a16ac3ef857511561c64335857b095a2982615c15902a6015c410459390f2214440f87b30c0e0d5c37a8c650a261b6463685d70ba21f7c21486c91156139438d853d0af6164c6154c71853a171c11940df8996045c06f4c6f862a01dc16148138db2224c1268af50236045c1ab8b3916ea1bd4581838d054219dc409852f107a1e5c2c0817917a3144c2c881f117a131b630385d7083610bc624805706460a1a635c4cb09c931a621d860f0be5319e297817898cb1b64126867106e231865228718877b31844ed890112ea0ef407e8a1113d21fd45af8c5107f20fec48c8949064207f41d989d7139a196c394870c98c700cc4314c61869e1b44481897701fa0ef450887cf13d228043fa8b7516720fe41fd89c713aa0c840fe89d9139e182439785170dcd317e4f487f5164131763fa8c5b93d20d8262cc0fd06c5315e37a871907220ba443bc627013a21dc33b4c5589562982002c0050f860a92629c0db150305e4540812898a30c4c1fc4c4987a61b641ab8af517ce0dc240dc017002a206a5e8c0f702b2054c02a8057189215342d584eb0932106c5f38bd106e131264c989ab186a2f9e1268c4893ff005c00a88628f370d5c3c3878914021f9c3cd837117ce067c124807713fd313e14d89fc989b13ac2d5842709521172625c05700aa0d5c50087e706e22f9c624c2491041311e18b86a0988b0a745814c43822630fa620c11315e930d636c837097cf0d5c126829b06e21aec1c54bd38aa607dc0ce4b1383a603940a04b0f874e023416a4aef862218dc5304ae3855608ec12e823895430f7c1d0840f0f9604cc1c04a1d866e103a4efcc150029) (ReplayFast.packedGroup 6 0x1c5a6a5ca391a9328545594d478c9a17420a2c513028935162fc85f3060209ba5aecb5d02a9350e2e786c909c51e6639784bd0a4216f20bcc38d01b60e2c1c6862302f21e644084d2d8e6a34b26a0c647062e2de269fc7a90fc529ae53585a29a7b250c1d68912827304e455b4a878a1e2a1a697c5130a9634bc37e4d3b8a1e2ff2532c513095a07ec5324d39887617cc2fc8c77060211b434141458a96131c36b8577171213d40a285a49a6f2f8c2094d358a262e22699c35707a62ce45228c649a6305d465c4d2f913a208c2754d139356344a696c4bd0a2a16f2695c43b137d288e19e8a229a370c8468d86989a43132c27348719a2234821e0c1b9038a16920dbc3c1036e0fea33bca7910e219da694c2ed05ca09fa693c6ef14593496257869e836f06dc1c647bf85ca1efa5a2c35716890f461ab811b07a1348e40585c30e892b0e4078ce315862982690cd1f14c2079c1e683fa9a3f0c341e583f89a3b09ac2fa4d1b9a221bfc382840107f21bac376855503ce0bbc5304d198c42298268bc3d30e31345646d899b14c1344e469899314c1344618f81f90801055e0f4811b02ad343e2078c230f9534360df838c9a17155432286fc9a13126424e85a29a0f126424f86969a0b170c2e84d039936332c5304d01849209fa67fc37117ce0dca67ec1f90ea133ee21b85e680ab01541434ca399460a121e8c3d106e52a4e6628a930c82203a5b4cb69095d33e64de8017001a00544354cf783fa0fea67ac3c319e70c841fc4cf1895216d2677c7d9166133b618a828699d7015c0f6815899d3196c32f89b5002e003400a801899cf12f42dc4ce582260e02671c3db07b21db2670c9531015337e3a28c8699bb015c0fc815899b732fc272855d88f2157266cc53d0b49335e021804102ad335624c849f0d3d334e23a847309d53346187869f05da09fa667c8110e9a0d744534839893212742d44749895615242d1447989ca11e4273455d8e9220e42ae4ccd899205d42a28cbf0a61332e20f841b09cd0efe18683bf07f132de37a8c97196e054a65fc4c90a5a139265cc4c90a7a15d42984cb78dea071465c4c97837606f438d42058f4a0812649c49f093a1c5a63ec41f084228a25fbc6f50af632e25afc6f507aa2b0e3388718952733142eb8429101d29ce01387af926e1e6e36889348efb1df4455474f81fa327a31cc3c318c90a8e37a8a2882fb0ebc6534027804e05f4481897713b61d3c4ec86391316276407e879b05461ebc53989ce8f5f03f464b42a381fa28443eb8a130f1e1f541a889bb1346238c285851b0a42271c4e784c703fa33045aa807909ca2b0c0ac811d02321524186805504ee1db43a0880f0b860a8c3b9479b8e5e325c4e7463986a203f44dd89a311c61cc451c87cf0fae1f64528878f142618545c386e7139e142c28d80790c72271a3c2c271002604fa3a7c96312ee240c07e874f0f5e240c51c87cf14a21e6c183830f0646105c1dd8c6513aa1e14290860f0dcd1e6e51c835101fa1e6c4e788e5137a181c3dc82470a4216f425f8bf694730d4462c479b8a2616441a880fd1376268c47187cf0fae1f543ec8a510f1e284c3ab89f700f2181c3c2863916a61ee44e38427049e1e6c4ea474f920603f44bb874f0f5f2a4c4c5474f92ee240c399874f061e0c8c3c2c9cf0a260d4407e89bb1346238c30383650f9e1f5c3ea87d914a21e3c50989f70c7233045a98cc5138e10a4217880b1022146c649877513aa07a421d8153022614123a7c97712061ccc4e7851312c60d4407e89bb1346238c3a783650c821f5c5098cc1197d18e666086f5098e1b5c636857709ca1b3c38b83d707aa15243128a608aa31eb412d417d804e1b444ba855113ae18e41a8890101fa05f43d7836313d21fd43c2898907860c4c5af8949076624623d8c6d513a51ebe183870d0cb625241898419131105f62a889d70c720d4448080fd02fa0d8c4f487f50f5e28e44c447af92021e1607e835106c6275c1c883b1129224643c289cd0fae284c3e78a510fb21bd44eb835101fa267c25e85b90b7a15c42858515138a131c36b8b4d09ca1b3c38d871708f215142df85c107aa1efa3c2c3b1123203f41b187d71096284c3ac878f0a261ebc03c8c7503e215342bb857b0996054c0cf87850b5505f637a835101fa23844dc89b711be267c38686330cb6194c32c894900fa0d9429587cf0faa04543f387c712320b0c03981af02de05f41c683bb0786262458f84148aa3240407e8551152626223d7c51301fa0ec41b189190fae07c463e45518c7224042a887b106a203f465b83af076225243d78918998f19b436a87168f5f0d8c3ea87a713ee1f1c30386430bae17443508c6f0f5d32de1a880fd0e1a18cc30383650faa1d5c4fb87a71462175c2e886a100ae1ebe21485bf0b8632dc25788150f5d154631c85510f630c1c18b8949075e10622a8c9010a260d4407e89b711be267c3d883af07620d8c4a489190aa21f5a3d8c9010a2618e41a880fd136e267c38686330e9f181c1b287d70faa284c4fb8b53198233142e88429102216fc2e187b1196d18e648080fd198e275c39587291312325c4e6455183e215343c787591426212c2a88153033a1394660817102e6131c08a812b0c721d3a663c901198e2582664c0e30219331e07e8a9313121cb44e6851306a2))) (q (q (ReplayFast.packedGroup 6 0x49c37381618bfe1b444bb86150c1e25cc4b8863f0b7e174442a889d0da22c444bb41278da225dc6bd86e30dc2049c4b287310e6625cc4b7863f0a962ea444b889d113e280c41187a702c21334263896c899b25cc26684eb084e34e44b88b6d0c022ba421a84a908a51336074810301fa2424476821517f105863688977024e2594399896f0a961cc44b9863f1752227442a88230dc635ec2718b89084e13346938920824f1b8c6bd836b0da225dc460896707e6323c4b9872f12de152c3748701112e228c41587d916620da41b088ed01d203cc08286c10d9a0d4c3a0877f024e04dc1c0838302d2059c17f816107d9049e4b7896d17e62b4c27a83cd024d378644e8b1095fb175c57e8d549a4f227441186d112ee152c27280fd11da01bc5d584a91a4d323e36889770dc21b8c31f8b1111461ef444b8a0307e6377464788ec9bbf181c13f4ddd8c7e372a6edc3cb079a29825d4c6d1175225da31bc6371bb52bbe1888aef14c2376e37586fe9bb319c43358a609baf131c5c8c54b1721375626380fd1711374e3ec83609ba300ac01b82929b9f18442fd4dcd86060fb26e3c63b162136666cc88449b8b035c09348998dfa22642d14d7b9b8a25cc397896f1af60fcc6e688ed0a1614344b68137169e140c1c182ff03ba0fb26e2c6d112ee35ec1f98dcd11da142c370863f1622225c4518a030f7a323e647843516da25c46e2824704ca2484303832104fd37162fa838306fe0c0c09983ec96db180436a866d16d9323e31f8b11112e294450186e916b225b436b8c8f07760dfc1238dc512e230f63008c3c9b8b18fc52185f31242199c30383211ab9323e2408719191e25c26d8c5910e7135ee368897712ca1cc44b9863f0da225dc4b286e90e6625bc39889731b9a23b42858db10a96143437e896d112e2d3c69c8a51077635ea6d8c9650c1e25c46e28dc71b6137366e789730da225dc31f8dcc9b9f1cbc289896e9b9b1b444bb8dcb9622053667788a281f3228c3fd87d91a220da41b080f9029a254c64383fa899b18fc3038d050a9623044b3896901fa041407988ed0ba2175c66287410e8a1af436185bf08521ffc40586fd12e2149c21c88971056133458e896c9b93154c6064a0d96220f245064dc786d61b444bb86db0c7e16fc30d89210bfe23044b485d110a22154528887d0cda1ba43f74dc592d6230c372838117c6087c6e1c06b02d51126224821f02d5370629d8521097a1e642d981d10ae237042ac89089b8325ac46189e51b821adc199832f05e6248449d85f512e2180c37485bf1aad3706333867d12e21ba436a87171152281c588420b918618cc31f8973097a18543cc86af0d72082c4034dbf946e1b3a6dec7cb082136ee24086c30bc536763f187df0f5222ac6ce4a5b94b61692520c37f07060eec0898a410e3936e63aa8763010536ae3788daa9b6f19c438e4db5898e13ca6d9c3cb06220ffa6d8c13712d936be089816a81bb03740934dad8cda120438e86f100fd36ae3798a609b53044c2804da78de61c5a6d2c9710bfe10d45b64c55895a31526d1c11f0a222dd436684f49b431b242ea4d9f8d721abc17b86869b3b13d436288129b37190c34c4d9993e213926cbc1fd07fd2176574885d0bc534de3628d528223215443e8ae88217042c0048110951f365469b8be304122a3c2084d958432364e1a184189b2315346c7c4c709ca13cc6c6c9f11059362e07e876b13e936263d487d69b0f284c3f14d8581fa26725a8c0fd16a1360e51487ce9b0313d463c81529acf1814128866d06ea359c2f24d7f83e2054a6beca45090135ee2408970878f0f1c6bcc1eb07f535de0b581690426043a693c54b113a2284411884b171216ac07481df02d92df607b855916fa349a6bac4b50929209617c88248e3f007c38f4d7382fe0e6269fcb751a7e21fa655c6d9020632aa412c23705690cce1a383328cd319a44124cab879226725efc34f07920dca334c6e10cd2183c4ea4b5199561b2c364871f95960d92334c61513b219a407b85ff0b7e1c7c4b186dd04a22b0443387d913e91c7e07b871f131607bc1908b310faa27b43ab87f704fe0fdc50dc24716a11c7e29085bf137a23941b487cf0faa280c52889f70ba2190c4a58bdf12ee0d4438f83bb07ca2f8c50d84bf0cda1b5437a87210ae216ea38fc37f048e1ee4345871e97bf0f7c1d0879f17bd35c63ec83689adf27e45984d6d886e20044054a218bca178c1278a208cd319a4412c61b126d19a62ff89cf0dca18544ec860f13aa07c4289854d01ee19a463a8823108e16942b888290eb6054c08985ab02b220944fb88e5095201446b6842708aa140c21e4d6d8b7e174a334c5bf0a2626ec4d188e30d7e132426584c7138e35ac43288590ba616fc21784290cd210dc54987fe8cd3179c2f1824b0cd135ae3c7884b02a62f0c2d24a21944210da6b4c4bd08b9359e3d187e09acb1b1c38c4b2397c60dfc1c0826d1645330e31e8cc29ac7047408c89fc9ac30c5c3218b5a86b30d641ad87409513144c544887e94bb29743824d5f8e2e295434b4d5d9622296652c86989a3718fc59887d513d227b43d387f5113a346a6adc57114a21ba41e486d90e35356619f83ad0829355e6a3864d1aab27dc44f86fe9aa71b5c2bb87169aa318fc6a7c6ff1a9b28541b04c918dae20ac52884f31922) (ReplayFast.packedGroup 6 0x29be3958a6e8397072c5954d2f93721964329807c8bf7184c21d85fa9a470bec17f82389a33038c29c4c5f97061bf2075c35501d60d925fcc4e7170b1b242e745418a8215d42d24b218b82348a579c34306622f8c058838582660e122adc36906c203bc07f86c706a62bcc3a286ff0a8e156c5fc4b07826605aa577c16d039a05a24bac2e30b56169406181c70ea125ce3d6875085c30b9417085e49187086446149698cf230da4b3c6790be924ee0b089749187082405848c1817602f435043f5842a1062105c0bd017216a20b0c1610dc2058436889771276082c6f88964841724ec0b086d112ee1ba41fa820b024e2534460896712d20f2446187f3112e2c8467b8b0707f61c044b781e708fe150c3978aef12e5230e093894d079228044618307141b379c59049218db2224a461c127129a1b641fa80511186248414a8247112524ee36889770dd21bfc6e088a282c3049c4a686d90da225dc37483f500a2230c490820b02c225941e48b851402294438c8ded1276283437f814911460ddc3fd824716420c1c14a493b9186248436889770dd2049c4a6816112ca0f2436c8b8514a21c646f686670c66193431f893b12e60cec3584b85824e25340b089650792082c3f9889719ee317c5c2896e98bf1b444bb86e91186248468c86fe82c3049c4a688c312421b444bb834f02c20d1419b8973127625b6323877f9a9a2c420b0c3f500a2230c4908161052a091c093894d069e1b6410586e717021f3c5008375023e25b428b8d5a87eb082c093894d07ea1dfc4b2834f18be31623bfc8c312421dfc68c8d2f1ab738344b74d2f8416049c4a68d2f13f11dfe36889770dd2230c49086ff112e38344b78d5b12e6383c4b6851713f218443bf4e0f9c1a25bc39986d112ee1ba437f88a30eb6082c093894d023e0584373850b01fa05526adc733118624841058127129a185c3738d2f8a2e28d44b64bcb885234ba5ccc54b174114b6300852c96c71ccc10e841887eb2e644b68e0d12de145c1058127129a0d3c62c89ed113a1f3c50086d112ee05844fc89651c1e356c281811316c6077c1fa85b706e614ec5e54e0f8da225dc3978de912e5383610586d112ee382e2a58e098a262e825ccc20b024e253451ac50f023e0d3c07e8a3518b12d8e1058127129a0d3c07e8b9893f31ccc37348c393f2230c307897093fb093412489fc93f3049c4a6820b1c12047c36f89f9118625c428780fd13ea1f3c500882b06ea2d8c5e74e09918625c4105812704ea050c4b6860f0a3610ec55b8d4509fe004c6c3c1db027927e6093834f1299230e1058127129a1b444bb86dd04a2230c28585210a3625bc4b6811f069e37546c383749187180c4618973024e253410586d112ee03f44fa89f9104d381e213805108b1230e093894d069e094436e85d9041609d40a186d112ee230c30a8e0712da10f408f879906ea25bc3ee851113e23752703c127129a0d3c12886dd041616fc07e89f50f9e280450183750bce38160898e03886a14126b3c6dd1acd38063fd88348f33148439784bd08a6116c01780710192032c3cc85bb1bfb14cc5854a698e3629a42d24cb199621c626f9c1551bcb03b407d874091db150c530452d890219b4658420b824e253436889770a5a248447689650dd20f2410585ff0c2a183c4b9897106421204336863f1961082e093894d0da225dc3748dfd12e237946f98973041637fe6de88a30e0137f64768965024e253429689211bf309441e486d9112637d63ee89e9170137ce093894d0db223b44b283c90da225dc374852d124236f445887190cce318421d896d102625bc2fa872f048e25cc449832114021fcc5904c618db217e42f982470cce318444948ed8a5a2484093894d0da225dc36c88ed0bfe1854307897312e218fc128866d0b7e179442f88530ba123b6093894d0da225dc37488ed15921cc46f189728a5b37cc6fa86d112ee1ba437e88a30ff61f642968127129a0d3c476806f0a4e37e46fdc16d01d20d9a6fcc8ed024e25341a78215121237de08183669be737d436889770dd21c04476852711461fec6f9852d8a5a25926facdf512de1b442a589769beb23b456c8127129a1ccc4b28de70a5934663688d1912ed37ce36889771be61b9c68cc6171a3137ce36889771be31cc468cc63f12e514b6093894d0da225dc460896712d20f241fc83fb017e0d3c3748def0e022c4429687cf06c114b623f86d90dd22804528889317661c6464b82ed0a5a34626f7c34f1a9937b6308861712e219b44b94deb940e37a631f8b109bcf0d3c62e4de5824e253436889771bc70d3c6a84dc1824e25346dec7d91701369618f8d7b83fe1002693c0f503de2dbe5b783689a3718fc51887b513d2214c614cc2906c1209e31f8b16899b08641048be31b79049e0938973099a142c36889770c7e146c293852112da23b44b78dd50a96209a650c61114852ea636186fc824f1334093852711d9049e266850b024e1b444bb8ba9174303f45d08c8f914622743ec882315292e8607e8af30e0231643628ba097532ea41054bf98c76202a5d4c6091751082e36889770a76152c2ac896f1212082c6e04bf38c0e346a5d4c9710bfe1b444bb85bf16621f544fb85d10c7e32825c4c8551bc12b4e30a86e68eff294450189710daa1b444bb86e90cda1c5c6d28792899b)) (q (ReplayFast.packedGroup 6 0x195c00b488f85b219744474ed1926e3b3e4998e4912613b2617a8ec89d973b2c766c6030c0e2742765c9330c0224c2745c34f1d162ce2764c8f307dd0e5631f85d684d308d411b8269161e0e52763c0f503de2afa762cde707f13b0e1e98c349d8310041fd836906c20c7c6438ebf81fe254a3cec3a703021e7275ec0fd09c93aee191830f00fd1eae3d5825a9d730f841cd4eb78fb228e275ac54b0e053ace30485f49d6327b444e8ab49d37152c74d4eaf830206ba756c54b09d53aae3268a909d53194c3864ea78e360bbc38b4ea587c20ac41cb4ea39bb22562750c5250dcd2f362328bcc9d3f27c454a4e9d868a1062749ce9312c53a6e3268a198dde286274cc2a905a93a5e0c083989d2b18b41cb4e938da22582748c7710f0604aa25dcb470976022a3d2c08d05b1080e3d282028fb71f6c1b94e8f96022ce2746c43b1a8932263018c889d171f9442d4bdf8db22f7a644c5bf0dba09444fa8c890bcd3a2630486e699f3197432a8cf89ba7374c4584e87855a195433c86309c87153408184c70a1a2e8a6b6c5251cf52b0e36c8ac299b714347214ccb9996336a68dc6071a3503b620e8d6c81bf03b406f4189801e06226ecc54b0dd21c0444b8a511aa6143441584c70dae15dc279889d1046138c450884b10260bbc58281c3093e010c2d285a301821d44400843908e61d5440b866d0961333e20d8cce8fdf324c3f74ac399262b0a180c5150601290636b8a4099b7127466d4d378db634da4bac83912e933463038cd0899b0eb42664da3893e376262ac49918a927f602289fc9ac71b7c6d149e18dba2782666c0431ac51c7e082871e94af1b5452b457d893a15f237cc6f919992d5e36b8b5680ff127403f44fd8a2a13f26b6c49d1ad9375e2868dd6904f18144134d15936634521cac3a307292a6672d8a989d0b147458e4b7780222dda3ccc6150f3134c637c8d3098e30d7463840df86b6037a618c3391861384636c8e1099731bcc65c4a23875a288a440c0a1110138667208e1892d3182c4b44ce98cae33a21c8c72b072101f64dc807c90eb013c43a443d809e10f24d2c08d13493a0e11b827093330d3c07e899906e93a0615483969cff14cc2c74aef945221420a0caef028139f6156839c9cf7185c39786e69123285438242cd8fee0ffa15ac63f15f9022e0458009007600b416582c5059a0e6406a8495034a062a0c4c189002600242368891056a0e7273cc3431bd939de1ef837e986308f46184a8384ca184c5414d6d8aee15d46b64e758c7e1bf2739c86111563192738c6d113a9044632181111cc903961ef80e49c53214c7144a5f9cb6297a737cbe3184602c2736c26107d20dfa072c3a501c939ae1d8856b0e1934e628d8d389cd31b4449b4e6791362c42732c6431c452e9e1d78ba69cc71044209833111852dde0098b769cc30e0c0ec837e9cbf1ba438b4e5d940a178a5b5c64316d6388a72dc04b009a0e0a6aac63f1aaa38a202fc33900be396611e82969caf1b444e74e558da2258a71ece3d183938c62898e309b83109c254805108ad03961c0824501ca37026e6c2650bea0dfc1c181d91b99394e1ef83a307020dfc1308e45068602c40e98244948f1b54336863f0c0214b434c83bb10f21de61bf8a03048e383a2f5c43b186e291c27f42578b7e1b5450186e914c21d4431d86730ef21eb42f5822f04ad394636a83cb0cea1c626ccc1f70a9a3662296c6e90c7e14b24fcc61b0a4227e2727c3d318d9393624584329c97199c2fb4e43898e1b6c2bb8e430cda091c5204c5f9426227462f4e498c7e2e2471448898c7e2222723c5591c2d39161d188c3081d390e33686d71c1e34dc430811311560e041dd8b1a8e471c8c398872713b11c8e4c38723131539063978733130d38fe4e88731130938f63668e3b98720d9a6eac5130aee37546c68b049c73260439889c29c6f280c5b64e35881e0c144614e33907e1cc400c42b585f60ad2718c54b01fa30e45084e2f90562c12716c7d9142138ae1ef84109c5318fc7114e278db2338c3b68e258af61c6a26cc6fd113a21542ea84d9110d388e2df86010ba136666cc85a49c432b441394e1f8da2240a70ec6e90aee38746a986910d16226270ec8a9115e281c42586fd0d26168a70bc63f0dd2385a70dc6d5187938664c187311395385e37e8e138daa384a70ac62b0d0d384e33688971406383a69bc5770cda383c43288610f5222ac69b84f49c230d5c1e983789c1f16fc30085e49c1b186c6f8c06f052d37b603682969b83074c09f44458bea11142fe4d5b88762adc62584ff026a11b42c54c9584d60e0a2d7c167005605aa2c3c855184d00be0178432860310ec55b8c3709fe17e4625804b094e0c042c385af08ca02c422d845300c210ca61cc7d713da284c44e8c38965732541b4490f82062af467944fb8ab234ea223c58f0b69090600480130481049e308826517f6290c2fa838306fe013c18181d901620a3c093812f00d20a542938a9b17e205b2147c28f01960a4a093c61104ca290c1bf85f506062fec027838303b202c422386e70da2243c09383df09f60ce42b944fb877213ec5da868289f711b4317839d01ca062a223c04f070613ec2238a5f05260a5400480130672090a487c38904ca0dfc30885f506062fec521804f070607640588dcd080a15ca40dc90f1035) (ReplayFast.packedGroup 6 0x3b2c4e8895f0b7e3a2c2e843778f3a005c32a8377074e3b64155839d02f62b7449984470c660bdc221c9d1072b2e2464243778f3a005c32a83a71db20aac1ce817b15ba111c1bb82f71d9d0dde2238633074e32c21b7c607085e0e521a6c3770d820dba17bc22d074e0aac223826905a20d3476b84430afa18cc408860705ee257a447c9ed1bc120463a98afd0eff1bac27083688dd71f544f689f7113a2cd22beced905560e9c2be82da8887275c4b08607056a0d3c21486eb1aa110fe290860f08b90d365dd82d1088e247c76b8bbb11360bde1a7877e85a309a45dd83a700220aac486826b10220cbc168893500ea183c17b85f9069a10ec5e142d1874e0aac486801110220cbc135823905a215f44eb8447074e00443ce82ab1db209ac11c881105a215f4486832f060e2f5400b873d1a3a17f421f843b088612542b389c51bb22732439c6e914a633ca41dc6fb0da520461d3879d055609ac5dd8ed9111e0b6422386fb1e0e1b4a3b7c06b13490db6135837e84d30e9c13483df184909a615583a700222eec47982691966341c43982ab1db20e9c008844711e609a43748591191e0b643198b63045a25844fa834f133e237c4db87cf0fae1f544f686070db229443ab89f7113a342c66283950dfa1354217853b0a8606bc549881102de20ec3a6876f02460484561858106462ecc1b68dde96c70aac1d3801111e62d8c1344d0784d20e9c008879d055623cc5dd8ed9111e341a439c2ab1db20e9c008879d088e2eec479888f04d21ba46478c25153a02cc65988731a0f2d8c4eb4cb396c624d2439c3bb074e035c5b1896081af0d3c30380e9036614ec16c86330dfa3bd444e87dd10f622a442a8d07072a3bbc20d80250d7a3bdc1b980d70e3607144fe4269991e004415583a71db223cc3ce84470df62eec44782d904d2106439b840f10e61b842fa4c8f874e004446183e118492e5607e854b0a26323c37e46ed9466054a2bec3a700220aac76c844705b223cc76b857d05560b645ca830717aa1cf43764cb19e063bca61fc89d0d9621542e84bd58c0e18fc60a86310776199c34c86e910f632c44298bd4972b0c1c4c386ed0cce1cf460a83bb16e70fe45368c5c8ddb183c68e44f785563b641d382d9002213da375c6070c7e1b0c37686eb072e17441dd885b1de61f64462897d12f2253c5ca89f48afb0aac0088ed9074e0b64479823b1dae32cc27bcec91849111e76b83a70f3a0aac76c8013088e3b4c4ed857d177a0b5449b82351e122dcc73b89630db2258c31984f7042a103c20c83bb10e601d44ea8e8b190913de4b18903027a03f44fa87cf0faa20ac4fb8c8513aa183c61f85f9138e10d428784f69e131e742238ed3074e3b642be8bbd126e2764319898b06423c2478289d49e130e9c155879d088e3b4c76c857d05aa08d44ed8f0795be01d2782c607109232122dac5250b6915f61d3879d05563b642238ed30c660b442be893715ba05ec1ce4eff891e06ba2bec30713b20e9c2be4efb819601c227bc4c7023e13da77bc6cb0d7a0dc22bec60705563c0c77b87b30f6a28044298c850ba2275435e8239048e09ac4498962888f0e9c1558ed905b2111c4ec8efb13aa3bfc2be8f0387763092780ca0314a22db466384350f2515f600882ab074e3b6416c830711e6262c2be87f307f115f61d38ed905560b6c16c830700221e7411d893711e6262c78089630daa19b44ed89a311c6280c5288e0f09021c7412786f10ae20e5c4458631153602cc069801708e215f403f89c7139e145c2b385b49e030f2477c4eff85ee1a1277dc3a71db20aac16d823b088e276c00882d911e608d430785f50bf20bdc21d834d01422f0e06580d3178538de2738cbd945e27d25e1c2ab074e0e5c008800b00263b2439e8465086611742938a5e952b28045288bdf0ebb2f0c38d473d85ee1a0a223c2ab00223b641d382d911e61684223861d8da226222d0c6d113ad111e1d382ab00223b6416c88f305b608ec1cb82f5069a034c065839d03aa2a6c005879d002616840d9870d0da2043449a860707de1cec223861d0d0a274c31885bf002e125421385d30a46116c42884351c6d111e2918e85088d16861d382ab00223b6416c88f305b608ec1cb82f5069a02cc1ce81d5060e1e74116853b0ad215ac00b86310cce0eec368899f11be24d44e6860707de1a1465e87b30f9e1fcc40f8879050e0ffc6cb869f0b422a5408280f300b21cf43ae4cbd8c0e294438e8577138a32f44f688231df61fe43d3869f0b2e3a1454a8efd81fa240277dcd971d0a240265ec7f710fa32f41ff4ef99666299c6034ef784fe091c11c4a0f85b218cc35082870952283a2a8c551190d3bd64f48a0713ea1bf4074853b03653bce3038cf30fea214c5038b3494171ba450583f89de30d3c4b04ed9874e3b646124add80222ef419c8adc9ddf0b6431985d09ddb275c31f89da9c531ba42408e2911513bae4fa895c9dd327446fc895e9dcf24cc29689309dcb110c2fa843c9dc7117422a860f08793b8652886e909013b5e15583a7072e0e740ea8ed900221e741978ed7111d3b7e37488129dbb256c76289829db70d3c5ba4ed9855600443ce83a70126023400b8a9d073a075444583ef1a460c0c16986309daf0aac00883a704762c3c1ce8d2303aa02c276ac9c7138639244e04ed38cbe)))) (q (q (q (ReplayFast.packedGroup 6 0x1ba407c895704a21b7424b89ad069e128c2528a0114a20dd46a981131352140428f80af11ed156e07c8df912ad125e07c8957069e02941ca8725137a11a63748d5081f325ac07c89a8887f1b1466340f988d215dc36b843f11ee144407c80a5072a263446580fd0a9614f42a489bd0e4e25fc1908c7b022604741c083bb1b2e1fcc3fb8a510f161c7466e8da288d310fc47b80a5072a26344658497135a1c9439989bd17e625fa233cdeb0fe903e621f88f7014a2634465849708ce11a44d687250e6626f44bf86e90dfa03e45d04469887e23dc2bb851108ce0e5425386070da226f43748e1d0dfa295c45189b10f7a183c65a4467872a18fc5dd443f97761bec07280a5072a1a2425084a5087e25fc39c8321042e16d429d8c0d11461fec3de846199e60eec1bf82471bbd10fe05287331bb226b2072c46108ce11a440d86d1137a0e544c688cb092e181c31f86eb0ab630fc1b040ad95ee1bf2052c65512fe02b447b89b501ca26b44d48a450caa25fc05688f701ca26a436b8395014a0eec4ab83d312762b242ff860f136235842df866d04a224fc2f283a110ce10443de83071bbd02b621f80ad015e14844d640af92ae146c6c589a8815b02b44b589a8815b10fc0a180a5077609d427684a3015e02b425386e507020dfc2f98784887f02941dd84a3094a294c27f86d113520e044de86d70226375421f89ac94a7255c1a784a3094a13fc4d48a53149726c43078a4a9467055451989f494cf0dd4533828294a7047c1ca85bf1acd0296052896b8946129428d84fe81cb128c252851f09fd02964d480a5135a039447b896b12ae29161ca8ac90c1e336c4d8496b872a2b2430789b1180e291458d40e5935202944d68511028615dc36b865512fe294c4ab80e5116222bc3ec87a914da2c644b54a6d93522b3c0898b0481cb26a476f8c6d137a039449d4a538aee0d3c69f40a5935219544bf846708d212842528461136a23dc052843f12ae2dd43ee89e90a4216ec10e881b01ea27d221fc65512fe26d405288f71352143c263843f12d62eec2338469094212942308b7d14a6352a21fc46708d211841ef80e5137a1ba4586881b0746087420940a584ea02bc05680a5094211841a8834f1276255c73b83df070204fc004801300e209c4219843e8cab19545dd4a0d8c922a3232ac395064219541ca8a0d0642263446584970c0e2eec37482b50c7e346c6a88b7914da007c4a980bd190d29b61ca8321131a232c1fc87f50fee27a43db836106d228c46ef835306aa29b400e8c8f8e8219c43d54a0d872a282e1908a0c936b149450546e38dd2355a1cac9b9177626e41ca89b50942129c37186150d5d1b8e4dc86e3136930d62b483ab0e19303e2bb881316021b0c1b284e10ba52f5e02c87610ea12f562c0871697870eec1fc4031847a00c416e4bbd86ae3b0a57ec3df08250e561ca89b89417088c60746659c0213ca1cac46908c20e543688664872b2bf44da84a308ce129c6748cf9072a282c4d843958c660e5257ec9b508ce24ac57e8ce919f20cec4dc861717ae1b8e39789ad094612946ec89a90dc613fa5ddc6d113792d8e1a783c918692bf657e846908c2199259ac50113512bf636889b895bb29fc15e4a8d86260af2529c53b103608742dc4a4b8946129c2f94a0b8c1217ca504cafb190926963218e650c022a32486c3a31b2a2a7473148499cca215443e86010c860c6c52544f79cc239b4058444387f2282455a42db85ee035e1d3801105563b6406b82db121a13dc78184428f3b070c0a946818d3219b44e9452d9092388a27bc32f0cba0b62221c3a71db20aac16d890d15ba035c2388465088e1a0427b83a7088618cc16c83070f3a261429689868f3b18fc4d988db1336282c31d854310160fe43fa89e906c20da4082895288871bec768879d1de6110a27bc3df09ed1e764c28e29130d0b6e06b8465074e004400582ab1db2004c16d88f305b2308432e84870d0213dc54e821901aa06cc035810c89ef0aac1d38ed9002223cc16a82351c690b6e06b8447074e00441558ed909ee1e744d28a9b14a608ec56e82db02f63bfa529c0110f3a0e9c76c844701ae13dc4d28a9b060e0eec491891f15fa0cbc0bd81ab01d2294a57ec3a7134a0c1c1dd8ee694a70fe4507ca7b13e926961558bbd05b21974767479d89ee035c22386fb074e00441558ed9073605ec56e8923123e0f243ce82d90cba3b423cec307065e3b9a27bc3a70f3a13dc612479d84ea035c22383a705563b6416c86330cba15f6765881089ef0c1c1dd857d1dae13da3b7c2510f71195631f8f048afb111c13a868904d33b2c31f881081af0e9c008879d05563b6400b8c25073a05ec06b82d90c620cbc17a82690d0913de4e88ef912bd0dde5338b3284d3035c15583a7073a05ec16884f681af0e9c76c82ab073a05ec56e8c250776111c1bb857d01ae248c1348e291261035e2be86070afa0ddc1d38c250776111c06b82f71c52261206bc57d00221e7400b8633074e3b641558c250776187c22388f304d20f7c54e82190166035c7118eef0bae26bc4ae899711ae1b2c35e86c3085e10a477a87dd0f6a21ec4548cff141e1c6c47e8ebb0ede272206bc85b0fb22144770895d1dd61ba406b457d86ee1e7400b86550c660e9c76c82ab073a05ec56e8c250776261c499826907be) (ReplayFast.packedGroup 6 0x24bc49b80fd0a262e42147c0cd01a60a52121c0a5125a3284308826516ee013c52f807506fe3984004830301620a3c036824306720a522dac6c108c31f4c1b042bf880e0e02150c6d505420afc23080fd0f3239c2230c0fd057e0a8413a86d70286118436885b50f331af436086070c7e27ec1b245b5939e232c4e3446181fa1b0423083648b5b183c69c44618a26164407e846105421b5c36c86bf0fae1e3c5098d3518ea3af429d86d1138e1b4428d89630b5a246a230c2a108c209d436b86d502861afc3608985130203f41b287d71196284c4c18d35154d0afe15084610dae1b5415f89851302261c368898b01fa09d40a186bf0d820d943eb8799142634d44c142bf8542118436b86d5057e38fc4e089d10a362b4a15fc6d705421b4413a81430d7e1b0415f89d9138603f41b287d71196284c69a89ca8b3f044c56742bf85421b5c39886090dce1afc360851b170e271c4df80fd158e34d2150c4610dae1b5435f86c11312274c4e280fd0b6a276c15082bf139a167c4a483650fae1f5450989f718ea24641d8869313ae1cac052860b087630dc2fc867d009a230c20c46938d7a23da2cfc461131216d44ed82bf139a144c07e86bf0d820d943eb8a131d7a14ec1c889d7057e273428986bf0d8203f41b287d714263af423c87d50f4e27dc3ab884b0f1e1b644b086d7138a1b544e989b70d7a181c2e88cc50b3e054c0898ae7070615c412385a90d26377a2cfc513198201e40f4859f19a2340a2d6c43b028631dc55b897b0226009c0ef8152857f02942da89db01fa1b644b086d7138a1b544e98461131209d40a186bd0d821cb415f8949075e0d943ea89f70876145441c8ab709fe275c02586070ba218cc38685ad02f90afe07e86c112550a8607e86d912c21b5c4e286d513a611844c486c10542273415f894912570d942da89db08c2262439686d7138a1b544e987d513ee09d40a186bd1072275c47bc6430ed3181c2e842bf814a145455b804b02761f2a150c5b501fa1b644b08461131209d40a186bf0d82144c15f893b054225243b48ac71d791da6052832d0a76153453989191cb6230a150c513060e16d44ed80fd08c2262435f8b19178e1f5c3ea853b0a92153429e878f14261f1c03c8b4d12320ec44cf89b7085e0a8431986430e1a1cac4eb42bf8a260c1c2da89db01fa1b644b084611312267c4db86bf0d820e941ef8397053223dc30f8c151d2a25241b287d70faa1e3c50987c700f23af463a853b15c21c343b4872b19320afc4eb48f78db2258423089890b6a276c07e86bf0d8223dc48c8ac718e923de1ef83a5072e09146b9817b11ee209473b48f7814a0b6c43180070f9520e621d85150c1625a425e8b25107201f422d843109122b5c438c0c900e116d635f80fd0d8231643eb8a131a6a27344f6889d0df61b5c4e2846113121aec5868b11181a246429d821d1a5a3bb2230c6c108c216d44db899f11be21c22dac4610daa1b042da89af132e235c438cc5913da1fdc44e8c0d0aaa150c6e3887091971e6439dc60f0a2e1b9c30783008b6b11842da86d70db21b04372836113da1fdc44e8b111b8e192c39d89bf11a6264c4d5895b1a5621c428d852b18ed1cee60686d71196263c46789a70e75232e13a814311961e6621d8798919730344d9899b11b61cee2a1887088c316d436b86d50d7a1b0423089db139e271c4ea87790e76276419080fd06ca1f543ab89f70876183c3038a311c0e174a230c6d108c11e1661a893a88c31e1436b89c50daa274c2da89cd04ea050c35f86c118b21f5c3ea89ed14261d5c3fb8461084e2d3421d8b251196275c39489691a5e182c25e807d08b61ae42188efa91970c84200814f146111863608c5913da1fdc3ea87570db2258436b89c50daa274c2da89cd087620e423089d69073182c25e845288c30c84230481b943633ca3c2c6d7138a16d428a89cc8ef3276c4e78517138d1cee3978ad28e4b395c4e645b58a2616d2389c70d0da21cea2dac1fd0b6a1b0462e84008dcb1aec3608d508cab0e044b045b58b6a07f436083610fae27b442587f719ee1c4c23ac5a508ea16a22dac31f06420c340fe86c106c21f5c4f6878f10961fdc66b883919ee0f3438987550b52205c25840a5814a26e2251c5771b3902960528bba8943214c7324395820628420a2c74d100902964dc80a5094625fc0a289f9135905163748395149619b44b589a91aa622bc42587a9115227c405284a1098e14342a5814509c623dc2138baa894f047c6c240a5814a24aa251c4a307760f244ab84a713621b541ca866d0c7e2c443bc8896894f26e4052892b04ca18445fd44a38b6a255c1ca863f0dd20e54052892b0946129c588889714a212044d882651b9e26e22dac6e91bc60e52052c0a51371156e04781b08a031fec5e144a584a230f224bc215081d03e675f8368815f25cc12d40a5872a029407c8957015e26f43938a0b12fd02be0578a4a81cb05b407489f4815f03e44ab83950dd202bc6be8c06815f140443c87b30ab625fc072839501f2255c699893b074619b437482510dba181424b89ad069e263446583d907b602bc1ba8d670fbe17144558cc70aea3154574869f0c8a3aea057c3bb12fe125c4d680f912ae128c25281130b6a23dc057811f166916d60728215081e0c1c14280510a4e05aa280c3950cda)) (q (ReplayFast.packedGroup 6 0x10a44f9450198f614044a44c7b91c20b6c4458863042602340bf81aa8a03142c1898c7b022604bc58285170a0220d263dc8e115e62c7c035816281b30c4c3e787f306c20da41fc80d906a6041466f4c779bb22712636c93b187f0d446e98c80951f355c32686cb151d30c60838109192a218a610c94917f70c4c55f4beb82061ba458686cd18392f8e4ed83b3075625245ee893a97c31ba42a5870111461f6444b8a5106c20da406c8353020a1d043a2876d190e15ec5d94bdd963229ec6564b1f95b62bb40584adb84da2b6a579c21312fd05e66868178805b00b401d845695e3040c6cc4ad792960eb448d40af808a02ba525c10900ba20e610981648f630d0444546c184ca0df2324c3a312750206324808105850a3e1a486b8815b0a3c05687b08bdf099452582948a2f0db443140ad851e02b448086d7138a147428b45ad969e271228bc28f015a240436c89610dae2c744e24449843e0834058428f851e02b428b85ad15ae2bc4579851f026e1b9c72d838116b211244d845ad8b5a146c2d686e70da217fc30486c10bde20e436c895e90731b4458f86e70bfe20e258fc6d912c51b0605688ff1072240a2d6c0ad163e149c36886e70bfe18242d686d7138516b641c8bdc8a2f0a3c056851715ae2bc4579851f026e141402782bf87020afc6e189b08a2f02b414787310e6616b4360851f0a2d1b062938b1e8b5b0a3c36080ad0e621ccc3708d5b0a2f16b428b4ab9826e2b3a360c73317c21c9c0568b1f1572396c36089de97c31b5c4df46c18d822f725c4c06b02d91b060568b1f043e1b042a58c0d114601ac3ec8dfa907320e431f8b8897bb1b5c4e34bc7953a24625e1c43100f92eee0988168976f059c0b6813500d202c21e2c3c506220fe25cec1631723042450fc10710c5278e19989e286830d041098a1e959b09ac2fc46bb80ba1aea52cc10900ba05b2397c06b0d751b9603580b08d77084c0b645b594b21bfa147c28f0b6a1b644b046a98c22147c373843b00de31a4354845a8b6b2b3405685170d761b0436c86d112c61b9458685b512be241c29d872f042e2b52579c6d50db22572566c6d912b61b44566896295731b6436b89588a2f1b64475428f815a145c14789010daa1b5c4e98ab913891ace03185af02d226b401b828c851f1acc5798525051e04dc72d8b7d967609844ab8bea9573099459d428f8a4a35b4578861104ca049c6508217009e21d41bf8e6100de0c0c0588ab902da1a0c147803716ef11942198baa95e702b456b8a83163d1ace0568b7715e6147c09b8505009e186c5588b3b0702140c130826503ba162c058833308da13047068687175600ec72686b295e702b447d86d115e52dde5788b1f0a4e2cd6132861119422ac45db804f1cc22ed40584b23878624ea28bc5170dae02b44808a71015a240436b89c5026e1b5457bcab713a51cee12384351c95145e57b86d10a2e149439d86e70a4a1b5436b8b2313aa1b94592cb8713a12c8e3048b230bdf2cec2f78b588e772bdc368872f0daa1cec4ea86e513a11cee57b86d10e5e1b5c39d8b2393861b944e34517815a2b5c48186d711f2145c37288ff0e5e3a2258fc6d711f12bde0568af715ae2bc428f8aff826e14140278b3b0702140c17f81dd04e202c4009800b00d635da57bc6d115ee2bfc28f8b1c95ff1b5c4e38acd137d2bde05688fb15e72b344814af18daa1b5c4e04ad78daa23f2566c54b0b6921d62fe88750be92b1632b807c95430ec44fd4a9d8ac615ac03e4a9b8cbe01f2515ca2b009a39da36dc9c50db6274a54cc3ab073112c625885a290731af441c4a8f8dd60d82546c5650abe01f2539c659096a1aba536c04b009e1412180c3010e71133626689e48ee7092c3b94a5f9b0e13fa486cdc714c10296052890c89ef029427b42db814a0b6a06bc0a501ad0bde05282f685a302941684a57814a2f72223c0a5088d294e0528e44839702940e54a4b814a2bca522c0a51cc528ae0528e52942b029473749fb814a2a3a266c0a50999230e05288c293cb029465349df814a2c8a199c0a5066526f60528d0e82fb02940be400d814a003200ac0a5002926e605289de8f9702943e548f3814a23ca00bc0a5002d26d60528aa0936302945f149ad814a2a6a4d4c0a517c126360528acc865f0294197497f814a2a624b9c0a515fd25ae0528b1e92af0294515493f814a2b12445c0a5111524ae0528a9c8163029405848f7814a2792465c9fb06c120e631f85d08fa7075c28146bf81260b54610803703650a866188862848703f45aa40ad815a0a8449a86d912c21b544e986d715062712056c6d90486395436c8243015a1b5c4ac80fd0a2e256c28586be848702b428586d70daa090c4e08517139203f473886bf8d7e1aec5c840ad814a0a8436b86d90daa1aec36080ad117e25744ac891f0fa61b444b18b0d18b2241c4f6889d181a2c4429d863f12be1cbc5db89e50b7a16dc2618af08fa71b6405680fd0d7e1aec4ad85130da22e444b140ad85421b541218931015a39ec4e886d113aa18fc3608b11142a3162056c6d50542090c49889c9015a27445ce87999c162752056c6d50486272407e86bf0d761b444ea854b0c7e02b469a424385421b5c0a182430fa61e640a186d70542232c121479982861b5c15082430f321f4e21d8ca08f330a8436886bf0d76) (ReplayFast.packedGroup 6 0x27044d388cf131e1ba441c854b0b7e180c6ab8911181a25044518d1b1962058243bc089018e0b4457f861510ed291e1908a4690ef3b546368dd919b62762168c6d1018f2734063898881bb070c27a40d98ff61f644c840c781b2274c06389db1bb23a144e240c7926a03644e988df136e037448c80c701d20424083886306da0eec4b9894905a224ec37a8351193e284465881eb03fe1f3c4f688b10fce1fdc38c838b1a3e33d443b4973957a314206ece851b09031e04480c712761bd41e18c3f19622714458813718c5031e49a80d913a6022406383ab138a15dc06e8c7b1292365c1dd8d730a2d03764e2850d0aee0eac470801b01ba1fcc4158b050226292c58f40dd938a143446f899f136e0dac0a18adb077625cc4a48d7901ba07fc4f48c8712a60d824b9c3ab11c2305454e897295b723846288cf31292275c4b98e87153909c668d8940818f0eac576813704e2141456d804f0162084c0b280c70fa606aa06cc0d91399264607c83159a3e34e41fd8d4b0801036606c898884170c5410546bb8b7e180c6a3450191c2222a1f5ca5117822eca06cc0d90d7603a449d83eb138a320471688b087d7036435d893b026e0f0c37a893511be26dc07485d901122844658835117ba327c65689910f9e22c40f581ff0212041c3f387191ca202744318b030ce61f0c11682a481b31aec2ec808907d627142868577126a237c4cf89b70a02246408481071b22218c08980d7160a252441a882b0ff603621f5c1371cb631cc1c183810026002c13383eb01621b946bb46bb81121aec6be8c7798ee276a35dc0890d7624ec61f8d7d13891aee0448d7d0d7636164e285771b9d1aee0448d7d136e267c46f893511c224644e283ab15da15dc2868d8502262c1441a882b0ff603644a4888b0d7631ea06ccd7903fe03626c2c16902ce361406480b09afb04dc0b48167019225fa659ccb30e3520e60fb8dc911461fec6be42718a0a09c402788389b9f14342804d9191be267c4db80e90212041c43180d712920da44f687f718a2347c1dd8cd91b0e276a6bec7d91d8132b628689c5078632b266cc6e90a961c0445187fb1af207fc5f04271875609c2656ccb111621bd4631cbc10e352e762cc83fa90730fac1f480b10dca20e253dc57519b1264649a891903ee040c2a68beb193e2f8c4ed893b0fea35e41fd894907760ea46be479b94f63272016c13300de0ccc14a829706f600b4260898c8113149c044468582063642044c08913990ef6084810710d902264c480890f35056e1dd8b4e81131a14044850b00de2e74089804b025e04cc0ad815f13a629c42bb8501160a24644158a3d108622ac640893b07562644058826107d20e5c15782f10562218c1468a9d077926462bb88df133e26dc059899113ae2c6c6638749195926460378619066626445688c63052d32b637886f31bb52e76342806f0a1629c42bb850112320e0c656825d17392bc6361870f0bc929a62a681f714d21b1457846858d0a149c4c446858d0a149c4e64beb8ab22faa6e2cd8316311a163428dc498e70e0c63983809b8b149c3cd4dc3927637646684c6d9bb227523cdc9db1bb229c2342c79b0d0a149c285891903ee15340818be3108a16942bb8a7097c727a474f46858a4e29c45f18c6d14e215dc04485270d0a25246cb83bb1b6903762bb8d9707960f3418984c70fea20b42008b0503fe036464387750f02254c06e8dc515c22e8a6cbc31307f2370c3f9468593a62384445879f0682275c34283211e0a18cc6cb87129b871fd452889e916020d826dac39706fe367617c8e829b331b444e94d97953a0ab43184d9587f20fec18f82028417082c14343bf8dea0d4464e83bf036e080c1e180bf07f109c66c382709afb35f413844f98086011c27c4d87875635f26c2c3e906fa0be41cb447587fe11d42d4831f19051b9602486e49afb0e1c11b83969af7158c0d64271870e0e5c17c82709af30c4c2004d6799ba24da6adc577138d2ff62a6810317f9352e18f8c869a73078c0f9875081bb29443788d53102618941e680dd145134b61e68d789a5715dc6da47e989361fa268dc2db13860d04445800f000e20da687c043008e2f3c46740f981f20d82686c58b0a11024604881b29a0f07ac2d24b3b947e2c12520c8570bad022604482651676149c4e68527138a131c2bb82650a16290467cc66710e90226293808899d3271c48d85770a0133766ec892c96cb0eac1d389c716ca252a66bccf514f729ec58c4cd1987e271a659c8b119631f6458c4cad82be2bca653c107021221aa650c6d116cb15dc4d188e3137632843f987f5105629444f48b0506c2044c5b28b0099430c4c2bb83f908020eec0ff838101b232660898e2e991b1b444e34c31820e042441b40898a3a142c4e68989126a27142bb808913e627145f1cdd917c502264e6851d138a15dc4c4850b011227ce48c8501898e2bc2044c08902b630c2044c989139a14744e28c6d139a262449a89c50aee31dc4ed850111c202244a4888b06822ec44eb8a9d0642195c60a82ad077618c41fc8667191902264e2857711be267c4db850b062602240898b05106a20ac3fd8d7b01b102261898c7713b62714263857711c2237c4cf89b70bb2142c5798b1f0166022406c81b3035620ac29d8a9d02de13cc30f8cb908721ffc400880f190e))) (q (q (ReplayFast.packedGroup 6 0x7ae01681eb15be24dc2a586e91bfe247a409cda31b561c623cbcc4317bd1ace26384cb025119d60798c6a828f0ecc0a341eb83d61e5c46a4473940e37220eac1d503150a5e56d84730d8e2ce20f5c29711aa07ac52586658da2246a21fcdbd11610a5e56f88d5052e10fa239c66d0c0a120456d8a4f13c10a5e2bb8a4b138e292c2b8829708e6300c4ea447387922aea21fc8d515be2bc44d188e3137619d44e3850d098e10fc3328df5069e0f245ef88930246049412484728ccb04142178e3688e71acc3a0831f03fe1ffc1ff84390cc910fe28683c9180e10fc3ef87f3103e210c45584728ceb2bc41e4834f13e6252c0f589bb11c6268c409816105b6282c4ec802d0cea27543048e8c8ceb0f2433a8ab095e30f246de88b117652b965038e7488d311a44ea4adf8da207aa56dc7df11561f843d182510c0a2bc42404abb869e094460386030b7e1f743f089e910a61e8c4fa8af118021dea534c3c90cda1c7445888ad0fca1e8c584473b912634ac39d871c93c70eac083817f1ae60e7415682a913c606ac0d680930ac60052507c17f1cfa005246ac1eb005a1b444b1854b0dd225544a888bd0e02228c3fd8da50dd2152c38088a30ff6347c5f048af9b4a2f82430c4cb1745204e37a8cb283d707ac4c447e3886a36a23d4c25118751e6e6b2837083d707ac222879787921dc60fb810308eb283c1fd41eb83d624621a6c483007611620f5c93503d6111401683c9052e26dc4cf88df138a15dc286834d0bb21dc43d987cf0fe6210c42889f501d204143cb87e30fbe128c3d488ab02260494695881302ce22bc37886f303be181c23a4797869e0f245ef8113024a059c35981df063e0ffa3b8c50d0aee28044158a51112634ac46a871c869b271428683c910c107ae0f5830d94d211120f5c935088a0f2414b830d136e237c470834d076607ac33ac603180e16fc3ee89e910a627d426f85d2861b11141e4830d07660d364a4834f13e50c3622283c9052e26dc4cf88df11c20d3c4f98949156207ae4e9843b03d624ec33a82f710c6042403284ff0e5e05b40eb893e83d70d3c1e486f516321e6c66b8cb11d8a1f3c0f581ff11620c3450087e70ee2315c1a6871b0f2e036c6334ab1879209443018c070b7e1f743f087e314021f7c4f888530f46212c3f988ab190a174c2f385e508e6188421480ec869b0d341b982470d8e304c38c455b8212156a46ac247167d02f605e85aa8ceb041c46a44738e361c7436286f10de619d4336847503d611ca554c10313e911160168960852f149c4e68527126a26240168297088923560988ae4888b262446a85d90a1600b44cf88df14e225842bb84450fba1f843f187df094627a442987570f52212c45581251a561c7421a86670be617fc457c5770e3a303c69485a503fe1fa2222c5770bb2142c44a88930246091c12484450cce1c7445888af0fb21ea44fa8d2b020a05160a2843894d3276c525c6e90a9637fa4f9cc5d18a1278e0e783ee91ab142c0168a7110c315dc4b084c7136e267c46f89d3180e10fc3ef84a30fe6207c42188ab024a204c58d871d0de21bcc33a847508e707fc3ba8dab15c2168c23984e28d8306046bd46b386e20dcc09189fc8b2f10bc2e9443f9402294474743eb87920f0c4a6429787922582138c6ef1195031e2548ee28113336c4eb402d818e01bc04480c7005a2cd4138843d052d0b4630b8aba84e301bc138429795b2186c5c68ab10906116c01d86ad1c1909c609b816b0c3625fc28180a1019e03442c582971756118c01d8432834f185c430402d805a27320adc43f09e900b601680c70112276c63b813704e2056c48c8dc907d6225a016c989018e02240168e5b05a2069c2cb421396020d9a0d3c089018e00b472d82d104ca21d4730837f060602c41f6806904260eac4f1816d15be1a0c389862f034e0e72168c265026e2d645b086c115521acc212402d818e022401689190b2e040c2a681f713a616fc72d81371afa2d64281815b07020e0c21a857103ba162c534824704c201bc058846302d602cc06880cf05a20a5c22e8037086500b64e98e5b04e210f44e28cdb13ae01bc30c88d5005a120a46acaf302d509c66be810704e1218619982948f63186456d4597938a15dc28689f285a3237c4cf85ff0c32179c4eb886710be280c430866d0ff627c443c88ab0e321c741fe86c50de2165c18884e900fe11ec5744271826e35f45ac8aa902121092063c27113060b444e7892f11a6264c4d580c701122bfc3078ab11496235446989ab0286063c22189430f6225bc58ecb190f9e27b43f387f7077d110e3748313156a1934548844311460f341e587fb080202d41014aff84e20b444e78983125e1ba446a88d3132626ac04489c915fe180c54785bf1aaa26fc4a189cb098e232c4b787b11497244c4c7c55901b2228c60648cb86a2371243bc6c70d86232a138c27105a2262c43b8e85107121de13882d11316022457f88399bb22602138c2d11496359c5258089018e21dc168860f1562396c3448b1d1bb2152c4d388cf131e303441c88a312221fec6588d1f02c233641384b1d99a2271c0b0850d19d232843d8894a9497022458e887785a2022457f8d670112031c1688aff10ee2ac472d8689087a292c6ec850d1b8633a45b28aed1b6a0fa437280b115b7130422d4a4b938e) (ReplayFast.packedGroup 6 0x27a41fec853184d04ae095802d139a2404197ce0b13b504ae0168901139a04ac29d854d0a9214f44e681fd0e9e24ec48c83ab0a2603f446f899f136e0da455f87d70faa27b43c787c70fee2d540ac8d2d19ee044c05d83bb07920f2c6b9896114c20cbc6c383971292218c14c863d003636e4160432f91c2222c1d58aed0df6111c6b98c1715320e5c4318181001a197c389832f09750fae2178b4c825700b448089cd0a2603f40fe88df17c61fd43c488451a5a33dc2008b550b4a0f244ba85770f0204ac1e3c35510c10ee636286f119950ece37985750e350e7e20f841b169a23c21bbc0f3158e1d1a0ffca9f1701026e04d8bce83d70ddc59c409b8ffe10e2016c1eb013600b44ad898303fe27344e786e90a4e0e7c18689c9076629a41dac3c9140229445b18719048e33e21d9c6e911aa29a21cfc6e90792131c4df875d14d10c363748a69069e0f245008a5114522d8c2ef871885a30f245008a510bb62d8a165c1e302510a463368a0314a236ea115c23b04be0a420fbc6f50c7227fc458832506221fec3ec87ed07f60d8c0db81f683ff1b4404d89cc83ef040c10141d79d620d820d1c2ad05b104a607c87508137026c09481a3131637644c081eb0a96303445187d90dd200b44a7834f15b201bc39c86a9130a16fc44381d709a60d9a0ebc6890a3e262c2ad82d1047608f471d8e3301d22eea0d1c1290456026c01681a303ae376423a895883af026c094802d08ea258a0d1c52703d600b418686e90a96303444b88d5005a07ac293830d0a963034450884b113a208c45187fb112e294456c87390d5201bc4ae81f703460eec1f581ff12720b4452082cb17fe075c1cf41ff8b7e152c606889d10aa228c3ec864d0baa137c1b441a38a4e29b4354861b00de2ecc2b8859917fe140c1fe8135060e069c7068ad108de2904426827307720ed408482ff02da068c1cf41f783d6186c0378527005a07fc48381f702063132186c3b312c5095e0b481131c2108ae18688c7005a07ac094809b09ba095c286898115b201bc30d87390d520f1c168833b047a08ec14a8aa304e604c40b480a3015605ac083822a878f14344c086a9130a16fc4c5893d156a215c1e3425781360c344c5883901360c34016894f069e262c2a58257020638ea12bc30d03d6026c094802d129e13741a7898b0a961ba44858ad900de186c39c86a9130a16fc2ad833b05a22b4411e8257107d156e4c5893d0c9a136471d44dd9316147c41c430d8252026c293830d08eb0ecc0f54445912e228c52887fb173a2eca1d9c06f0c360f245348a0117022d8c4f682470fee0a5418383f8861b07ac01689630a963034451889d11421f643d0882310aa212c1868dd9120e25640fb810317a605bc56c806f0c361ce4354895d0b7e31341e3893906760a542378a11073a0582186c02d12c6152c0f58c0d113a215418681ff15b201bc39c86a912ba16fc1e383b312710f1e30d806f15b219342ea842709be2eac74d86ad02c22b4414a846f04e60bfc1cb41ff805a07ac18689630a96303444b889d1142212c0ff893915b201bc39c83b385a2290412bc107177507fe2a5884f14a21ba44aa8951117a09d432683b3084e10a430d8bab171a2e2c254843512ba22642d58e510aea07fc12b43b390aa208c6d084e2861b3a8c4b14129861a026e3688989013611140f5814302520f243b8891907560f1a04dc44503d6026c4e281298a1a15dc1e485e0813711141e4877109da026c1d98949025213742ce8474876724640f5802d02860ecc1e3c93b14d21bd41a783c914021f9c5288bdf071a2fdc38d80db0a5e2a02094ca6911be267c4db83c9028628045288bdf17021f5c4f68a130fee0fe41fd83c702520c64184859901e6132c38d84e9085236aa04dc44507921dc448c873b03d600b40a185951292026c29d8ab10df600b45008bdf0226235437a893b088e278c2ad47d3820a10bc565874c8ab7218c3e9855a813725241e487711232026c558c7cf15612aee58c893a909f15ec683409b92920f243b889190136213c3ec8ab196320ecc49d409b94022d8c5ef8a51069e28bc0a18ab1013528be082842f0e9a28bc2754ab1869e218204dc11309da237c4cf89b70136094c57b459589da237c4cf89b707922e043e787d713da28045288a130fee2f7c1fc83fb078e04a418c830901e6132c33a84790b2904a61fc83c706320c24619812890c303cc430478383fe0ffc06185aa8e9b04141b2474781e6348204dc74d0e8e1d043c18129013602641e08e270de22b821d9c3b300de1bec22389e310c608f40478b3d153a156c0c08109178600f254ac49f093a1c7239dc44503d6262428583c914e215dc2f0ca69140220ac528873b16c634ac38e86130bc129a63e78b808e7715dc1e48a011056294439d8b631a561c742f0c5e113a51b061d586c0888b1b442224a4f8cda2692520c23d047621323dfc32b1d3116562ca8dab0e3507ae0f5802d1482273c3748983125e256c1e489931b7a37e445188b11622303438c862108fe150c52787bf1d89293e4c1892f06423b7214bc3c9052d29063688a40852f0a5c5344a4183d627324f0c63f0c0e290437e475d940229443ae889483ab0e5c0ea839c91ab0f2454a41eb83d600b44a7834f15be262c374854b13163534380473b8a1a28044158a510e75)) (q (ReplayFast.packedGroup 6 0x1bc4379836313da1fdc1fc83fb064a0c440f18a610852155c27442cb8ff61f641fc83fb064a0c44165405d8da201721dfc5650cbe1c3202ec2cd00b90bde67788b0859b2e1c356414d8eba1f3a0a5c1bd040501760a5893713b201740a684d284e3181c07e83210f661ed43db8a5113d2214c07583650d8e1b2c1a987190b2e1d1433882cd03ce33f20fcc4bf1115053602e814b13b224dc13883c912c626ec4d188e30bb2181c1e683cb07920eec07e8321166233bc0fc87cf0faa216c643876d0eae1eb45498ddf00aa1bcc264825b12a6229a02ec14b13b224dc13889030d5a017467987f70f6e1fd44f48525064228c41b4805101d2040c0b6821712350176292832111ca26ec4d188e307760f244b1837f0702091c136826b026604bc6ef895710d602c43da87b700ba27a43fb816d1322042448d414b84e2052c49988db1366266c17b85e107960f340a685550a86266c4d988db12662cc44f687f7113a344448642f7933626cc46d89330dd21ab42c888ff0a4a263c48b8217087e11a4380853b122e26cc46d89330886251c1df8b1d02c20e9c17b81ad036605fc047801888d3225c4518a510ff611a45d9443f87760f244af8e5b06fe0e04136826b026604bc0588a590031052e3a9814b1136372a0a5c6e9064210fc0a544d389ba33ca142c41b0842173a0a5c4670ea609c435685910bb218fc19086e90dfe228c3fd84011a22227442a88230f7a0f341e583c90c0e34145bc814b050a01142a8414b8082053c0a58cd309a51d4e374875312520c8421fc607087d1d4e13886ad0b220ad445c88e70ea61dc4733877f8dd2225c4518a510ff61c645d983f907f619c40de832504051dc63748103183e28b23a9c525124a22e437483bb0792247c72d838106fe04cc097826d04d61fc40588957003602cc02e8c8702da0424482895316190a5e0bf82970359119e190846707f118de4f48a0706c218dc67042b58c7e0ad4303877f0ea50ad630382b483f307e468880570fee1e2c3db8ca302a10536374814d0e01176e19083cb079a176a269c05716d110fe6498a5519a90a5e2b08567141d09c6138843f126e27644ea829712c510fe13886e909a6247c4998931079210fc24044d384e23ba42698a0b12b9134e19082970cda22f44aa895110e60f2c1e685db052e255445e8951131e241c336860506421ba435688eb0a4a085c26987f30fea1fe45288a070f4e331c3b8870089a70c844c786ad0b22100447680c101721a7c44287bd050d11a668f83fb037a3652138ced104e211a446b89af132e27545f989d088d309c423489d901fa1ba44cd89b311b63b2c1b489ed0dd6134c3fb889d0c76192c1e583cd1a221c042a18d1488d309c407e846883ef0d441e181f691db0c8468f8cf308020f34101481b8ace06ca138ced11cb61ab4138890313b22754190866d19ae058440d878307d20dfc1238e0f174a377a40dc0e908d30da43e789ed14061fdc40d8c3c84e33b2c13889d1056a11a431f877f171d09c63748ecb0d5a164452388ff11b626cc4cd8525131e2a3c48b8947042e0efc0b3816d025e09c409b8ed484e316fc263827102c2019416d8018877f245c4d988db11fe03a4084810706d200643e789ed05b61f9c3fb83bf02c122be0328be48d0f1adc35c86530d0d226630c83331bda02c2443c43308a921865c284e8909f04d40b5484d80d205b241cce5b04ca14946b681270c22085c037807502da373414a873d1ba213dc0698b76903b21244a447ed91c20e0c0b5826112ad0a4e292861b00de2e341a684831c1a0a4c01c82f30f051f46292813716f91e9650f89188f4312a422a47838a46255c0b3816d02661b922f1c61914ed107620e84210bc51dc634f85710a7633c23a3c9030e771b4448047398c8614b2015c02b007235a2389c1f90ed91ab61f9812a8d53010c7484645947e2c0231cc7a51115188614c82bc8abb15745c1405b803e0c8402d419b810a066a30ec421083617520fec2fd0d0d0336241843300e20334229412b805a04ac47789830a2607f45cc898a817b03f4289854b17c621140fd80bd0fa112c653083dd197a330223fc77500fe207425844458c8a368a175c2eb0bc907f630e812b8b3a04ac22281fd139e18841e4895b077603f459887d70f1e11fc0fc8abf017633940a8447f93da22746068543162211fc1e583cd1b8e344a310cb310dd21f3c4f68a510fee227438c83fb07f22c4460682e503f2079c23f86210a86344a2f0cb3109a71ba43e789ed14a21fdc44e871907f6347c6888b11181a079c3b6847f0c42090e2a1880e83fb04ac2ce84451c1607f41dd83c912c60e04089824309a61e22109c7f30fea29444f482128bbf132c5144445805a23ec481844507760f241e588eb0bbe396c2f083c302c117866ec88f9116623c447a8e6d184602c40598be08bbf152c60688a30ff622cc47888f5115e239a222c54b181a228442588a30ff6225c52886e9116623c447a8719088a0fe43c182e517c1176e37480fd16622afc4f681f9113a3034685863711d91676368812a8b330c4c55e83f68b2b28e41e189ed0fee27722adc657055a0b5a26fc5631d5d07f60fe83fb09bb1fd4269c9e9166112ee21484ea88eb152425585aa85770c6c1e583cd190e254c1b087d50f8e0aec5068db8883f0c8430383ff0fea) (ReplayFast.packedGroup 6 0x2fc0a5408b88c6022a2adc3170ab5137e05684de894b1b7425245e18a1a2ff223bc50d08ed119e30984668bb71214243870c88ff342423f45cf952a204a045c0a10115035e37480d68abb02b46df40f9883603e2296c6010a59156e301873885a302b41684501815a232a27bcc1b137913c62108b2089bf143434244d79cb613da088c6010221129e056899c852f0e9c14b437786aa0dda252c6030f5111de36b8d2a88cf14745c544478dbe129a21fc6d509490fb6056899887730eac26f43b58752156a180c0470fd10bde03687b0859b1cc474e42cb815a225215dc7331d4104ee12d80b500020174356818b06d61bec4cf88df126a24642b483ab054204ec4a442a191c2111c4458b91176104ee19083f90fea27a409d87f70f6e25cc4f98b7304fe04141a9866d191d096e000818b04b6017415042b18d9213a2150c99f11be26dc08182af12920a8421f89d285432b8c4708265070613dc09782a0855f2af44ee425b80ba243c49a41f782060da20c5c05d120104ee079835506c50366025813b016100061e483c3077602d402e86ad120224ec4b08001126a2d9c4e980d912320eac40e81f715c62e4206cc05d126a02d40818abd00ba0f0c49d83c912c20eec5b389d3169e2714356818b01b20c940f984008317063c5b389d311c2142c40e806f07521e7c1cc89570f062c1c071818b01622cbc29b880881b3017446f89b7190e040c263899f079a0f2c06c86c71b56155c5d140d991be26dc263899f01b220a43ec812881b3040c4db88df133e11e427284e70a8a29842e280f90f9e28a4217895281231f6407c400180ba24041e1893b136e237c4cf88e107761ab42c88001123215a454c8217075605fc0bd8181072e0a6404880b1016623b43fa89e906d203a40828bb105762522048c2af05622e44431809100f900060818abd00ba237c4db8321080207cc4cf89910faa1d5c18a87ad0ec20364303805d136e237c1e683cb0eaa205c19083c905960a1c02c800104b609fa165c885064201742ec866d0d020b2c23b869e85271b1414942cb910a0c8435685910c0a349205ac05d016a276a149c4791b550a460f780f702a5053638e82910d8e1bcc1b984f10b0102d602e89d71bba017405a86ad0b220a4c4db88df133e0b2c45140b5829a02d2149ceed1621053602e83c912c20eec0a64285874e07de16d88e11d2e0e5c6b982a9055a218c47b81f700f9090e154830483ef023c40d414d96ce39244e940b580ba02d44ed40d78de21bcc362855c816b01744eb805d016a119c49a40b580ba24d402e80b5133e237c4db85da816b0c841e683cb07920f0c374805d0d5a16444cf88df136e24ec4b0898f1232035c10180b501661404557894881af0c8437484010fea281c6068d0b157e150c0828636818b06cc047886280bb1b44166805d0d5a03144ec86e903ee03f4290814d12be035c12189d0829b03f41e484a713ea05344e142438dd2266c4d988db050a2cc43e789ed14a21fdc44e8e5107f62c446068dc70aa2192c12142859cb61ba44cd89b311b60f0c0b08b3113da22745168ab5162230346e38917128e192c2a1888b0166376a0fbc6e900ba1ab41f988ff0a4a07dc4e8883912be0a1453441f780ba23fc35685d909ae257c72d829281af1844132837f0bea0eec33387191ae222c2062c05d0d5a16441f980d7018a07dc4ea80fd0c220bdc4b183c90bc214841da89c706021b9a1dac34f07920ee469f42f78c220fcc093826506fe39842fa83bb06061a0c1f6862b0c5e23941b489ed0fee27741fc894b060e0e9c31c41f79bba035a062c0d70d5a19b4724852103ee258c1e4834f0b9e031438e8d3f116222b44e387e50f4622547028b6c83ef035c35685211376268c47186010b2207dc21f82f701fa19b4240871d0d8e1b14378857118b21f3c3eb8291142610d466584ff0a1e271a0fbc3bb06fe091c61e8cef10cd035e02e86ad07e6035c0fb88e51206275441c896314d20f243088525140222545b18113048e17d4037816b15f2255a142c8d5076907de06b805d0d5a1644374863f1622225c5288c9303ee1d4c30887130a4a1d74374863f1622225c5288c93113a215445187fb14021c641fc86670d1e17d41428247112622f4165475d8c7e2c4445187d907920f2c1e688bd12a21d74483806f042e05b407483688ebb18fc2ac8129064a07cc52e47138dd218fc588889714a2324c45188b311e21c4c47547538dd218fc588889714a2324c45188d7132e2574389c3c905970b2c3bf41f78dd218fc588889714a2324c02e86ad0b220fcc72d81f71072049c13288b3031e0dfc1dd877e83ef0a4c47e40d780ba1ab42c885d91c92238c4d189bb11ca240c0fb8525109205844a580d7123610fc1e4896305271f4421e829289af1ab447f85250dd20c3426389c311aa1f3c44b89f509ae30322f0c34f00ba18442f088b10fca2dd43cb89c68bc30d3c07e86ad0b221c6438d86670cd630dc4e384c70a1e047c5ba8cab0fba27c466540c5869e180407e86ad0b2215c41dc8779138e031450082910fc60dca1dcc34f01fa143c08f8b7519561f744f883b88b9f0d3c24088b1115a1f943d1837316ea2db429081131c06271a2a8c1e70e25134e1a78c5881af035c6538217074e05b4031829710d510fe08182cb105222c424086c70d8a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x34ba0f3c7290cb60ea460a83bf0e1a301403e41e383de03f45fd8b311d8e349c3eb831914260fac5134139887604e43058acd08a6116c4318431005d066608f85110aee06620dfcdc901ea307a0d1c4bd05ee089a0ccc4a316ea19146b1416581ea2dba0a7c509149a14e2095c0ad0255053607a84a68253091c70d402b83de03d4595401b8076108a001c05d0002275c05683f3120200b4470801b13a6000c49a860d021a1ca429184bd00561abc35b8d2f0666157c1078ad4821b0174369400380ba006c4e9800113ae02b41f98901005a000c4ed8729025227b43fb8523097a182c01586af1a5e196c2af894915aa077c6bc402b8e52238433c867d12ae2a342de400380ba006c4e9800113ae02b41f98901005a16444db88df133e263c48c8b1d0886085c49d89491d0e0e9c16d8b910005006e02e800113ae02b41f98901005a23842ec85bf0036053c4ed8729029a2584086806f0c3212f46b4842717021f3c3ea8a0113ee2f7c2ea81130c661abc6cf84650cf610cc4ab802b02c906461d4870c829f017400d800113ae02b41f98901005a1ba40a68961061a131c4e2851900de18646b48427029e0b44534414f8b7e07fa0a6c05d0036176400089d7015a0fcc480802d029a01bc2f1843d026e1fb20a6c05d1202043605683f30a4600b200dc05d120202b41f9802d126a148c30185bf0bb200044eb810d13b604a43ea875713ee165c64285d30c66109c0a684ed00ba02b41f98901005a00044eb84bd025227b43fb87d50eae1ca42c889b711be267c00d8919163a1e1200dc103062a1d8464586670d6a0c1c00d8400829b017405683f3120200b400089d7097a1ca44e2843d098e1154028806500d60a1c18383131292052449d8c3507521c341df855f173e068c03e41498dea1402094c72916320da449d80e90206246410b8c350d8234ba086c05d015a0fcc480802d0b2226dc46f899f0dd2263c6ab8919163a252410b893b05b60e9c5c88297018a218c29d85610ace00346068c17077611a205acb81132a301a048c525010b02b4016405d815a017200fc047008a179a00dc28703e60162001c297018a159c2b0807c800302b402e801f0036000449d88df136e28e43a786f50b2a0d443e781ef03ce1f9c5288b03071a2d7c38c871b0a5e15443358002803f2c8c00dc0ad0036007c05a800102860fcc356805d123203f40488085055e2522042c5690756238416d80850252218c047810d06720cac05888f702f606ba094c8e102fe35cc1ce82fb055a23dc1f781af052e07740498d1900f904361d588e1047a023c1da82d505ba0aa432f88f7077201f2042c5690756238444580850436023419c81af036603e60bf8393021a00dc5874091816a1ab400f805d123215a400080fd11c2164400d86fb126a0c844b9894901220ffc20f87f5042618d44f489f10ae227d41b289610d9a222c0fc8ccb043630b2048c05d126a0c8400080fd0036237c4cf89b704e228c40a48091094e258206dc99513e9024602e80b50d5a007c48c85690756000407e801b126a25cc4a486070642237c4cf89b704e228c40a78b51084e077c6ef824700a2050c470888b03f202340d9838309fa31fa00dc0ad07920eec00f80b500021ab402e891912c203f41d58aed1ae60e5c14c801b012202144a4864315ba0da2042c3ab1d2e35cc470888b05b60a1460a8339010902461d58e971ae60c1c18d894905b60a1460a808590c62a6c018401b879225844db899f11c2237c1dd89350642181c1bf82471b3a0be43dc851701620d4c1aa801b0166337a02dc1bf01b61aa200fc00109ba00040f783fb015a0f341dd800103de36cc07b80b50d5a01742c888df133e26dc20083250636321c3ba894910820ea41cc816f012222c409487d70f1e1d6400f819d0a1e155c2a28dab1b462f5200fc325190e000407b81ef012220a41e6876d0eca1d8418d83c902b2054c00f86a900b60dda00fc0f7098e2a1c23c80f9003e02140cc414b984224d209dc7db052102d634480ad0169000605681e30322078c0a6813b0d5a1644344800100ba258449d8c9d07f20f1405f814a83c7053409d8689000202d402e86ad07e625844808919042e15a40f189491bce27720f1c3ab03c506e60dc8c970d8e0dca0f1c9e305b603165c880c4829b05343fa89e9027601745548960836f29445008671049a1e6a0c9ca51140207040df8b0106e50536344800107f20fec67981e306220c94081813b0d5a1644344800100ba258446f899f136e0d3c65589f51a721db43ba87cf0fae1f543ec87810f5a21045008a51142627dc3598b63029a1a3c38e87190de60a4c2778580829b29444db899f029a09641188a930de61b3a0c5c4290c8221820a6ca010cda0534240413b8276062c0c8c7f513d22aea0c5c689000204ec0c886ad0b2201741fc83250622052e1fd893b11be26dc0a5413b831604ec0c88689000202d402e86ad0df624642b483ab0542252415780e911c239b43c1414b8406052c37a83510e3630bc0db413b82760644356859100ba24ec49a88df136e2c7209dc68900ba04ec303893483231a2412d81910fea27a41ca893a83231a2412d800107f20fec0f180bf00ba24ec46f899f0dea0d4408183630f9e1f5c3f38a51071a1c640c9817503221a2c3488da308521dda0a5c3fb07f2) (ReplayFast.packedGroup 6 0x382c47e44238832104c19e892a863f0c7c07486d113aa37642a581bf13a218fc4e0851f0e0a228c3ec86e70bfe2e3c1b2431f81d21644056844f0846275418f854b037e27442c8863f0e0a228c3ec84e112e2021455c8eea89c306fc44489d0855f1ba415744dd8a9638f42a584db8d8e1b145d1444f91fa000c4c287270f31108e393802c88030f7c1cb41bf8006261420081be84ef0eb4495831b04ed06fe4e98e71037e25c41a8854b1a920d820dfc003130a23640df83e387460bfc10c88c31256108a17fc41305fe10621a0c92b016205ec54c42ff869224aa166c215068224ac6ac41bf8006261448a82cd074a0e844ea89450c9a20440df85ff11fa2b244e942cd922a0bfc0018985067e251446c896b07c60cd41838413039611240e6839b11fa0e0414c80f512ba27d43ea87c7057a193416642ff922a000c4c288d9079623f40df82cd9b3227520d3c3450c2e1b9c166841109b6073c05882ff0606069c22786b689b7028c05080c91c42069a25dc4c10146186435b8e1504a5129e1d28e2a891b0e8c1ef849688fb230c18982a903420b62239c647188d06de1ec81b688d31bd453140df82e6037a221c11b03c2054a211c3350821107e2a68b7088031cc44e943938832104c1f38a568057208c015431f9bb22702188c6770549020e1d38313035d00864c586e9066623144bc83170c8e1bfc54888a3113a1f2442a82bd0c0e0c4418f8cc51a0a0eac1c98d41004219c41c480b7054e1f043e187450ece03bc04143ff89ea13cc08c814482cb07c40b243fb8c1619e435843f98666262212dc5c10b7e096a04dc119013500d601a848d08650fde07e8cbc854702b41a882a287d70c5c1b38a7f05850f36098850487870f0c35d43cb8832104410f892a87931bd41c68b0302e205cc62743c58c2a2b221e1c64d15590efe76f84731151053608f814c8773091c49043ab8c9e0b0c23e85d682b71b5c4158a5102b50ea6337824f0bd10e5637a8d16872725941a886ef1aa20cca1bbc34f03ad0cce4c3861506650d7e25a8d9e86670d7c19986e686db02b42df86031cba3212015c84700550d7e290812a83332a7c1b341498a961b643748577098e066408f8a8910fe0f6c1ec81fb106a20b43b687e513e234d407d814886b3215c35d43339c8204aa192cdd91c310c86191830f14c10c7e30385b486370f8474043199d2e26e20e0c3d7071a070438d431585fe0a32189c3a711860aa475c43118dd218fc3c886eb0b0e2272174c3d507160ba438c430d911e0da2184c36710aa1b2c3b442f788c611b433142d589ea13cc092830085a3280c5288e1b14361202157c34f16190a8638b871d05c636aa14bc00312921c9c49e4141828205a2149c3df0006262a148c1c505950a1e110844900590a1632f8ac48347068c4fa41398a9214f4270813884ef289405842718dfa1b0c3b4425b89e2202c08c880108722f3a12cc4a90d2d095607b84fa84a713045a442318a9212ea113c34f06a22532109c5130b49083e036845684071754217874283ff144c4e641f9899213920f9c24b18e107be28784ed1a1e31e464d41e783761e720a4cde506b205243bd41e381fa134c28781a3823e1bb20c8c7cf105621fa0a5c0510f41052635e823106e9051e2b8887e8277324c37489ba827313c42e9411d86ba3112086c2ed0e31035e6c18a1080bb003c003886880b70dc41b9825504a62082015c5111491000e02e800113ae0434001802b12c20f2436c86ad0e5212f402d89190ad2051c4a48447170227144f685150fee16f42d981df0b060fdc697814a80b7017400089d712c21b6435684bd021a1ca41e48003031e07bc07b834f17020d7c02d87cf060e28045018371048e035c4a4865b0d721ad430c860b0cce24d425289d281af12f4394814307e616640a589351a5e2ed42af822680b7142c28a813b023e2712015c05d0002275c08689b7133e000c1f9802b029202b42ce80fd0b221ca425e8b310f9e1f5c4f68a5114261fdc02d89190ad2051c2de85b31292077c2b8859907ee24d4183814b0c3234bc35b85830cce2714390850f01ad016e001805d015a0fcc086859d0002275c39484bd166227b43fb87d513ee1f5c3ac878f0f9e280c07e814900560dac4db81ef07ee0c1c08e89c50272274c2df81911a4e054408981a31292196c35c85ff0c320b842e9893509b60c7c02d819c834712f4394814b1a5e160c28141918b7e0c1c05680510322252432d86b90d6a17fc30c86670bca09dc49a41918b32052c49a86330c322f1208ec0030a1e04720a5c30706261ae430c89348293000c02e810d0002275c01583bb078624ec05683f30b3a03f40a581491231052e39481f28293079c25e872902860fcc0c781ef1d8e052c18386190d7234bc329855f0b66068c11385830a6e10f41b680a3172d0476263800316621f5c5098b4d085e3af429d80fd08f227b43fb878f00ba00044eb810d136e237c0f78d27052215141fb8119023a13c40a4893b03c6252432d819083c702ec2cc8309144d00ae285805d0002275c08689b7133e000c1f980ad0b3a03f42c887290a2a271426381e300562cc448c87cf0fae27b42b48a5114261fdc06b83fb0e36077c2b88ce683c7043402e800113ae1ca44db800307760f0c1e683cb1276079c4a481e3123207ce1d58c351d2e)) (q (ReplayFast.packedGroup 6 0x72e1d284a707be0914209833103951e162f286308f0704741e4478180d205aa3bfc3d90ce22ebc490413d827a1de60ec81cd08291dde05883988ecf1d4c20883e508911d761d283ca8eab14bc20b4753882610641a4852e84ff0c5c13f474f880a0e1437644a1826602a2239c4a110bd0afe3c8889f0f4e228c3ec88971cca02b437387390e860afc2fc812f00d6087c436816d0bde00e44978ee30c0e12a42394743966223ea135c26b0bee2fbc1bf473994a2146c78085870bd5033e20982f3039a033c054466f80061c8c7058e1887db24cc4d988db0cde046c499866f0b7e26cc46d83ed13ea1f3c3ea8a010eae27dc2cb81c287db2e043e783ed0fa911ee3fe8650838709441a780ad06ea301c0e18b3305060b8c05d8bd687db24cc5008c07140612941778251069e02b41ba81c30cde16fc4d988db13361d5c4fb8b33050632142e98c01017611ec6d58a28823709442df834f015a03f41f689f519121ee408f811b0f9e1f5421b8a030eae2014170828300ae1dd21a1c423079608342f842ab86862f620eac01305560b6c0ea410d821a24821c9c0b1015222042074007800e0e4a38dc007154106fe00381be8a47001c291444f800e113a0afc00702bd108e0038422899b001c2664277800e09da1f1c00707c50bfe00382fe8683001c1a042cd800e0b320d3c007034d11f6003847c8107001c0414287800e0a1a189c0070625006e003801a8797001c1e54713800e226215fc007057d112600384488e0b001c5db45ef800e17ba052c00701491bb60038a568dd7001c52941cb800e072a36dc00714891b4e0038a148d7f001c4fd46b3800e230a356c00713c917e600385f882fb001c0be45f1800e1f2a235c00708d517660038aa28aa3001c4794543800e26d2297c0071361145e00389ac898b001c4c6420f800e201a0a4c00712d50336003893e8163001c49540a9800e02c204fc2f304dd022e12f8486809f001c1d38485091e023c0bd81a50f961afc16e89e70552022c058404d8af6325c2d2404b81ea35fa024c6190982083a01fc59d0be1004652f8504801f1564081800f06ce1f5c4f68c5e801f1b1c3668b7e800f02a40088007001e012c43688e10aa22324466803f000620fc393873110d6012428d8527106e05244344049809a012c04f84c5009e0124003888681530044003800f015221a4470804d000e149c21980cc8153004400780070a2e20dc04f804b11c2013402780490866146c05484828a2f0044003800f0aa2012c6c5886c819b012c470804d013e013c02486e70153115430a84c48097238429080a90022001c00788e100962e1c00c404b91c214bc0258049154a001c008800f0fe2013402785430b0e033225dc5d90a2d069e2ec81a687f7176425d41fd8bb207f2042c3fb01091a4659380848d0f1764343422b84560212345cc9501091a162ec86da8d032d9c042467f959a0212233c467010917be2f780848cfb21d4042467998d2021233bc5d91b39141e283808480eb01d4042466f8bb23b32322ca83010918e674380848c6f2b9c042462f9d6602122f5c5eb0109185e6e680848bf717ec0424127824e0212309cc610109184661b80848c1f312c042460d92d20212305c9670109182664880848bfb351404245f993be02122fbcd1d010917d665a80848be71e3404245f1948602122f6cab7010909b6136808484c7098c04245e98be2021212fc25f010909ae1358084887710ec04245e78cfa02122f2c6790109178e33f808484cb099404245b58bda02122cec60d0109166630880848b2b184c04245878c1e02122bec60b010911be2ec846e84e71764139448b8bfa0212243c5f7010911962fa8084887b17e4042435f8be60212053c5d9087901763048084809b017402684870916238402780490a42115202ec04d090e122c4708551009e01240088007001e21b402e845508ae142c28d861b0c2a183c46888bb11ba021408f82511a6d017645a804d090e122c470804f0092149c22a404d8022001c007835f10da013445d88e10aa2013c02488c9119a00fc05388d10c36120c293805d029215f2053c35f08c6029c027804b1a190d7e02688bb0153238400189f9118d01361af88dd08ca02a4027804d0d06150c2fe88d88afb1b4447245438aa2094470d885f10a62384368882711c90d7e470804f009a0d7c46c86090bf10d7e007868911c2004400380031c661764232861506bd07e62a181f88a5f004400780070a5d154672d88be8a5f000c41f40c7884e014406341bf874a0f2c2098343125502164e98085139206fc498800313f226120dfc08513922c9436889d504ea1a240df452380de04dc2708a97089114665c786eb06cd113e1d789b50f3e112218fcab304e332c4451426991422164138426794262e0a0dfc26913a102166cc89d5089e274c73889d3010a06fc18f8a4b12ba149c133891502061372133c8d9042a1cbc0b681671362019409781331066099c05845179cee0f7c1d08d9d072d02162c880848a0330e44fa44fd8a962aca0dfc513037e23f2133c26706fd06fe28589d3063e06fc4e885910da227542a5863f0a1a27040428d7d12ba13f448a8891155113f64e8863f0afa0854037851d02d913ee11e87be89df3314530415f8892057c54b431f863e274a270c51d17b50c7e738831f089f) (ReplayFast.packedGroup 6 0x1ef43ad805702aa056408980bf16f60e0a2c5c0031279161610880a88b0710ec25c84528adf0dc4386456d89361ae22b4c0a90292179c35b42e994ea088c27d411b8c06046a02dc6dd00b50b5636f82d484d318fc13441c18dea0ba20ddc6f5038106e60dd81b8836f1b640db41938db2064a251c6d709450ea630283a881f3186407c44a78a3a129a155c21f05550e5636c839488d31b64234428781460a1a095c72b0255159e2c887368a53164429442298b2208a22b2c5910add15862c8856c8abf16442c545518b221632000c5bb000114962dc80008a4316dc00045158b66000227dc5bd000108861108000844b0894000421184220002261c583000112fe2b08000897b157c00042238446000225cc515000112ce2d88000893f130c000449d897e000224dc4bd000112662c2800087eb12e400043738ace00021b8c56500010d0e2598000842f085c000421b8436000219cc56900010c6639a8000858f149400042c58e52000215dc7330001087610e800083af1cb4000413b8bca2ca2095c7290255017621d843c805b00b44db40118b0e146c008402d815a00b447a805d058a075c09d89ba80bb00b447a805d0dce1b4419c89ba80bb0b1c2c3402d86320b1c01689b300ba000c4be873105761b9c0008dd90a3e269a016c02d125202b431f8607093a127c24c86e91abd00b618c82c70b3202b401688f502761b9c19cc34306371484000413b858a000428982c500021bec2a58d091086294409d402d95b21bec05682c50002152c01686e902761cc44548ae513650b1e18d849f0936126405685bf058e26cc31f860110b90b1e4db8339058e24a46b6812b06db1cc41e242c786720c6c4db836d06e20b1c000437186360db419c89b7093a127c0568591005a397c4548ac910a61cc441389b286730c6c47a833906e10db64db849f093618544d9863f06d90dc60008343893a127c24c80ad0a26152c3748a6a86730c6c4db800312fa0ce44fc8928867326dc24f849b06da18fc5c389b2858b26dc39982c4863726dc18cc6d113750b1e15d82c5800625f20ebc727025503e61a28bac81b7079c712408387420d0a000c33912de036c4e581d70002260c1d0831b06e6244c1b8808301f20b1423e840e858b0b142a840f9867225bc06d89cb0002260c1b981d712260c6c4e687250dd203e449786fb06320c1c3cb853b179a1cf4163863f0c0e161c37e88a30f7a17d2163c3731226075c19c896f01b6272c000898306e210341d08551058e17c40bd81ab01d20c1c07c892f0c0a19dc73b895b069e1dba1b9c7710e490c6e39286e90c660c6c4898103183e2a1218dc33912de036c4e580011306063c0eb837101060e8439286fb1d2e30243cb831b0dd5020e0eb840501050c660eb83a105ba2d1c18c43718742108c10486b30be20f84208433981b6272c39281ff8dde0d446a840db939a036c0ff80ad005a1a243c6891303ae0adc19f8d3d07e9036e0ff89130d12075c15b88fb0006260c69e8339139a1e3402e80db099a077c359895b0bce078c30889be81b70ce40eb82b703fe23ec00189831a7a0cfc344878d0d5a10544ad80fd0776036c1b9433983ae0adc0ff88fb0006260c69e89130d1227343c684cd01fa256c19c83e312dd0ce607c892f04a22844195c7cf14022ef218cc1d705b6023c046886d01620c62135c24b0ffe33ea0ffc9cd0c2a07fa008c43b0bfa004c00841ff8e4a156413588fb139a1a240ff81030e4a0da437387d70a36284c12a89be83ff1c9433781ff174109ae4e6868904d50c4e2ac8103060718fc3038518834f0ce419580a882bb1124130815d152d03e607c89130e4a069c4b786ef06a22c320d3c1a7139a000c4c181d707420cdc1ef84110d0239dc3c682471c2637a439241a78e4a03e448982af12b506861d0831a81f3075c0018983066e063c1d680f912de068420c8083081d06860eb82db075a1acc189817f034213ec43640f983ae000c4c183ad01f21b6c001898303ae0eb407c86bf12b60d5c19b8725077602b458c87cf13da280444e8371048e273420c86b30606069c6f489ca834f069c31740f98e4a03e4138c27113d503e6392863f01f10ef630c8df0857f087c42641d783ae273212dc59500de17ba0ebc1d704b6272c135c78d0789096e4a183bd12b6075c056802d0a4e1c9432380ad0dd239245888587112e2274528885504d60afa0ebc3bd1286096c4e5895b0e4a191c40886070c0224bc1328003130639dc0eb835112dd096e47d89cd0be61984344878d0e4a02b44d5899311a6193428d89bf01fa000c0078743098e260c48987cf0fae0f8c4158a1312de07e45438479054610bc12d46618d121e3456945f38d121e342858ad2891f09945da852f0d011116244848508b90ef6392837712850dce1a788fb1db617cc4df40f98f1a2732041c725122602c410c83a30df6023404180f90356279c29a8c0881f3020c29d891305b61c9405880b307be256c1dd86fb077a23ec5e689cd0f1a1cc407c8a23091e198207cc34f01d21c9437486d91326234c01b836510da1f3c3eb89ed01c228045288a13113a0dcc5ba8bb30e321bf40e289bf0ae21114281850b197d020e48980b1011a0b6c10c83a30366020c1de80f88f2f15442f882c702f6020a3c6c0031c311d9e3b3878b841a0522253c43b0799))) (q (q (ReplayFast.packedGroup 6 0x24040e589db0882275c197878d09ba391c48c83ad1292192407e808889bb103c27a879a8883072c4ed84410632152c70489008883072c4ed890101fa0984220851309b911063c68685082d072e130858503961bac29141cb8256072c49d86190e36246413086eb0d0e105c06880a9039a07441a88e43138a142422085028dd704ac342c7290a5d161648080fd04c2091c4eb858512760f7c37585231232144c2a68be310be386a2c2c9d71202091c70d8eb710cd148e0eb85230b0a105a2c9c74309420e1449a8efd06fe0eec1ef893b0d0a275c1a8859318c91a165da852e8a4708940eb841689eb1ba41ef893b0df60c644eb8ca51152281c77686fe89b31d0c18384a1126a0d1419b89d7149e2522262c1d30a7112863a18935092f09942ca8681091f0f9c29786ed0ae512363eb87d5142627dc5fc4403926a275c001848f13110fee01c816c870b24d40038742851b199c3f8428b809200ec389425d82ea05c435f425b84b602b4037828684b7001c001898080c7018c72c415d9222376448d412f87ce0e12044c35116d5001e044800704b601bc291861b0a4e029c1a64089825e001c12d85bf0a4627142638089172208d411d80f91292275c732885102ba0f7c151893a82bb04bc044880d17210226097821504b616fc2918685138a01bc12e84cf02661bb4246893b06a2022424b815d07620eb44ed89490a961bbc32684d8811314bc1bd8bb501110576097806f04ba04cc376848d042a133c291849707621fca097c25b0b7e148c4e28919025e24ec263810314220a8c3e7412f800e04bc1ef891900de2fc40ae825d952e11240b1415d8a462714263825b0d0a044c0ae850d0aee17846c684f482bb01bc1118a7502b904be29189c500de04bc54b844902be058c07481071232178441487d914221fd20aec1330dda096c12e87b103ae0aec4eb8e4913b501a62bb8d8e800f0574146806902d6001c538415b86a20662003c15d051a001c0af4069894205740ad806905161d520afc06f14ea05aa003c25b02b60574003815f15b20fec20b834513ad0fee297840307f6275a146c4a104c2056c14644a182b6057400387ed0dda100c1c2428d82660dec59680a882bb0cc40ae425d8f02105a0afccdb04b5056e0af828d048e097413084a104b6056c18c82bb03ae2e444ed89d71c8e24620adc15f051a091c12e826109421124262874f04b615dc3fb872b0e4e2e444eb850d1232178440f806f1b5e056a3fbc15f051a091c12e826109421124262874f04b60fcc3fb89db19b61c8a3fbc15f051a091c12e8261094211242628dd90e9d1e0658386ec8e9f096c1f989c518621c9c71c82bb1222271c2a98e16898b04dc3c087a88943112415f84a102cd0a363a7828d00d214bc26245dd8632275a0afc06f02be1d3c146415f94e2096c29385230d0a29d4037815f0a16091c13085dd022604cc3898d3713ad177612e84c704b6058c5c889190bc2207c2ee82a30feb2b3c49d47f3927627144ed86ef1bad1fc6132867c8fdb0a340ae80690ea91fa6110849d00011f8e12f805c8fb7017428387d1848e044c3d647cb839e02a23dbc49b0a490fd623183f50a4a07742c740b9817216c2267ca751831048e267812309e91c4606082010b49189652886250872354c3ff86f10c5d18963888a290bba189421c88010b790cc61988448818303042d245dd94a220ac2bb86c909e61b0c2ee8d52818303042d147b18632088c20b420582a608140aa44db84ca39da158c2bb0ee1060e3bb818301510406080842f0562165a134c5130a9603f426d8b9484cf144c2a580fd0c7e09a41338b948f5b02b45c945b38b6637cc2f94375869e0a0c60583748f5314bc5fa86d2850f138409b828712fd1e864f888531a851e7608985ec872f02c41cb4729868e0fea2a3c619068a2c2a298c0b300b50f2630d80b786361b9a011ca510fce1ba432183170c0e35046ab8eab0d26330c68283ab0bae357436586c9016e2d7c01181bb1b461ca41e487990a8e1c54298479b8a5e0894003479982e605d439e433b86762d223cbc43b17d9145625c85148f1b084411280a886830e9475485651d4a0d023c1c34f015a299a3bac51b0dcd13361d684cc8adb18642b644618aa611823b8c3a10846104411280b08edb04dc111816b00d614bc5a74583893615f425c843b0ad2160c27d845b17d200ba2b4c319044a08442b4476783d219ba3a8c80310790d8e056835106c61f3c50083d10ed62dd40f18a35079e081605c82048e87000c4c4402d805a1e0a0e1c02d0385046e016811a89df00b427740af805a02ba190c02d06410a8601682a0879300b41e4473f805a320a09cc02d02711cf601689ee80b700b402d44b1805a12c2354c02d0d511cde0168daa89e300b427843dd805a0f72100c02d04010c9e01683268e6b00b47134733805a36b2396c02d13f91ca60168db882f300b40bc4725805a333236fc02d1441081601682048dbb00b467f46db805a338a08ac02d02291afe0168a608d6f00b46674677805a2a4a337c02d1a05117e016845e8cc300b439f462f805a203a2fac02d0ee917ce016876c813b00b404e45ef805a2f9a2dec02d101516ee01687508b7300b461545b7805a31222d9c02d104116c60168a268b230fd427d456f83ae15ba2c6c2250a5d0e0e3b38752817f) (ReplayFast.packedGroup 6 0x16fc26386e90786157414b83510a8624ea1d4c0ad0bc204dc4e143a187da257a19fc9d70c9a1a1218fc4731c350c467398e1a815702ac106870485530aa414b41bf837e1d72148c1c7052103860b580e102d9007612884a510ce1f643f287bd13ea00740e14201840211d2172c3171b350b363218c4684f714bc208424186ae28a2114c4c30a41066636484d10331055e24d857d0ad1055635082e50d2d03b6302866d095a12ac2bb857b0dbe171403f80ed0751045e09b89c481a318ac043c43b0915013e19f83a10829006e068801b022e0aec04380fd009d045e02780fd0452021e4fa87d513ee1f5c509878f009e050c13d824d008a144c660815902aa08c41cf815700f207c408b866f0be61cb42e08765085e17543a5863d010d08a600d831b003617fc37341cf8e46266c3e8831e81a3006c3038144809f013c00d85ff04a2091c001860711fe2b243918e19087a119402e84350cce03444e1404f80361a24027814580060cca027c5ff00361cc45648e1f003617fc398804f0dcd034626386e90aee14345ab404f848e094400d850b0dd217fc3988ac9087a119421a843b0636199c47c8577098e2d5a00dc27b0bfe094412380031312181c4eb8145052e0cfc00d834f009e240406889db039e126c1118a750fe637f400041cf869e0a5c0018989133e118448c831f059a24ea068c33f07220ebc32d87f7010a1ac435c8a9d0bce12d4260844900fa02a420a853303b218dc3cd404f8006262419f8143009e09044ed8391075e196c20880850d72073c54e849b01a208a2120c00313120cfc121805d04822712121c3bb07a610441d0893a84830d3c5ba87dd0fbe27a44558b191dbe1dc449d404f8006262419f8419075e0eb44ed89190fa2160c2ac80f70926271200dc60713ae000c4c48145052e1b642ff8251048e09d418c872b13b60c4400d87d11231006e0018989074218e419f82db048611f400d807d0302013c431808f05ba00dc0d5404f87421ddc1208a2280370e8419f8b4704820cfc1d08b4701260b6c431801b006e35d402781aa88fb000c4c4847d074218e439589db0c661974243807d07763a5a121c3a1067e090a23ec72b13b6152c18c424388fa1acc20386a304850c4600189890c0e275c39589db063205144cf825112760c4418fcb19063e14fc2a7431187a61b645cd88970fce294418847f389360ba2243c6e90006262418c86fd112e294476f8719138a199c21d84868d8328fc3904493823e143c5ae8d3a828b17fc1288247028a01744e241458006262430389d704a217fc1bb89db0e560d3c4cf827b0492091c02284c70fe61fe43e987f71c86246410a8577024620d43ec8b1913ea24ec07486c10926182c03e41238db211dc09181448fef1cac24d822314ea1fda3fcc72b0a16143424d82230fef04ec27d87f5897a0dc403e47f392023bf408f850f14651f461a784608a9f27b444e87cf0fce28041a786e907a62acc4f58af50a9e05e23bec6471a9d189600b800d002a10922dac51b0876161c2f687d1087915e62bb854d14b6178222ac5bf0efa331a228c3511c8509ce5688272888b02b42a586e91bb21c0447c88970a361f8c39c88fe87030b1c0b5800108a21b9a143c489088a16d422a40dd8af2037209bc13707020a1c035852e89e715dc528882b1aa61a1c38e86c70d8a189427947f186ae0f4c58145c79d4e03042f943c58b8e0f120bec17d052d1fb619f82968fd30e8414b43fb88b6120c22c80d107f5157e236855e8fc71cc4569479b92321e0672189c48eab104c20c8c1103b20bd405445938576164a3a7cbbf05660be423246ff8dfe246238dc3af052d1bfe0ff86648dd703d41b446e187420ebc4bb46878aea369a177c4cb09921cf2175c2ef05d51a1636889d88807100c4b046818dea0e3408e879887fb1f641fe4649863a2c52313c08912c10cc6660873c80b716c41ec805a837f0cc40df461584c62eb2304c68914fa1864358431186ae0e540e08b030c4e08bc18845df83ae1c3200ec01d0505030e34c80c30d2d0d6e1ad85de8b27087420c458b829210522c2c44909c31b9427045038632104c28184108a47088c53a876d082610641f3852f01a61fa473f84fa819f033c208450384220522247c2650b2a123a171c7ef0d321a5c17180c381860c9a094c68102520dfa27ac2471876099226cc5950fc512862ba86f314f63a9c060804d040111061288827140a386a1c2c1db0abd0a5e220894b070a382c14b43c584962b021c2c949070a1b444a543859292162c15d8297070a0f14373861b0b0e247431f8d6f19090f1618d8948870b251c4a486151292162c15d80b6852f25241e284a1078a0a5c2a589490dd20e144a3863f0dfa227442a88e909b2247437080ad190a13d21e2c9490da2252c1e288e909b20ad448e43c5928e25241e288e8852f0a5c4a54385870a252226cc9490c362524368894909b2140c4a58003127a148c1b689468a47152c374863f0dfa227442a8e228a0725242cc84d90882252c56c80ad09eb152c4a480030dd224f439889470c7e1bf444b873912821376263850d0aee182226cc949058e1b9c250c2bb0b1511063688948870b1cc42c540239bd2225c451889d0f922154011432f86ae00b2130c72b0d0d072e508893a811324d41c284a109b21d0c2c98261048e)) (q (ReplayFast.packedGroup 6 0x35c263857708a9035e09b89c68043000c1638021024e262c15d86e7010624ec12d8587126e0d4437a822311c602b40a185bf0cda00744b1853f0eda2b5c4e38103098e035a12dc003024e11cc4c540058c460012093c021024e0aec04182c70dce088c12d82ff099a0e9c2c982e388261d541c0425b8bfe18fc28141278042000c4628de9112e227c3d3865f129e1944528863f0dd202b4001812704b616fc300866d198e120426382a30afe0b8a32fcdef1bd1194615a8922804319446f488a30fb2392416380030cbe0084491812700de253c1a7836701d2040c0b6821705fd197e72482bb0cbb161c3734651858e000c4c582bb0dce161c163800313160aec32186e70bfe19b4732885510fa2144501831f048e088c30d8937062e10fc34d8e930952148c3b68e77025e000427d83ad097e163a30bc5770a1a19b42f0857903ea207c41181e514a2211c6a98b1b0e920f6439b45cb828a167e6ec89c2838f0cdc38d84188187071c061457389f639fc0004555874e0bfa26bc1fb11820562114c4bd0451134e16d82fe899f147426943e988920382093c25b09da001c0a28265024e16641bf867d042e185c1f484cf09ae1a0c084849d16ed14461a886ef0ef9140e2ac81030a31020618b8080843b087417fc2ff123113f618c878d009d057618c815d0a05138e19e840e89a7165403784d9094e1762210c223090d0f8e37b88b687bb0c643f943b38ca2117c43743938e3605f422483e5065a104217fc665028a245c17f82b512090bfe1d982ff08e50ac619b82b085ff186c33283930a96051448b863f015a1ba417f86fc87270514332861b122e1bfc484854b0c0216fc3718e17066e1fa40d082470ae60e4a1d9c00312150d8e15682d8818b0b6c5c88bb90189009636586fb028a36c41f984fd114622743ec8855004a143471c863f0c0e2f242eb402589fa2284425889d1046225c528882b0a96170c2e084210d921af437786fb028a36c41f98c1d1a1e138c2e58025085238c4007867509421cf210fc5270bf2087c5c4426d84da112217fc8970e7213744884297876615d475383dc83230644269428b87a602d20b0c0fd06c50576058822505fd0516288868900060ccc3f182970a160a2c37d8731028a38c40b08beb07c605720a2c68900060ccc14b828b0a2205146ec88f88a23144414bc68900060a5c1994511828a387c344800306660a2c3448003066602b436888e31346271c28885771b16131c07e8e930aaa246c0f884511b02167c0b04555898e1a2400183330e620f8c49d8b1906a21bd43e787d90fa61b3c41585bf0b860ffa1e5c64b085215545d485d486db0db41e5834901610db6209878b07950516344836d02890076301801c84e709cc14a411b81fa3224023811a8517146c3f140498142094c024828b1c99196e052893281e3132c07884e48caf354c1ca8958805700ac69d40fb885e03ec5a94381892607741c0429786361f8a027c04f052d090e121829680c7018c14b42b7856e1d3a17bc2b705ed18e6370829685630ac414b45f18ee20a5a19dc33b052d133626682968107020c14b41d583aa0a5a0d3c1a7052d08ae115829684ef09dc14b444f889e0a5a25dc4bb052d108e21182968343068414b45c58f7e0a5a142c285052d15a673e8296818b031414b43b5876a0a5a16dc2db052d00c601882968abb309414b4189856e062202fc05f052d153e5d382968a870adc412453f8d5a0a5a27bc4f7052d14c644682968a03287414b44938be20a5a1c8c391052d121e2a1829688fb305414b44758f3e0a5a232c2b7151502360468296859f0b3c14b42c985920a5a196c32d052d0ab6156829685a70b4c14b43cf8cae0a5a1e4c2b70cc5023e0478296866f0cdc14b4095856e02521a5c2b706950ace15b82b285b30b6414b409381260a5a1dbc65f052d08fe15b823e85af0b5c14b42dd85ba0a5a1d6c2b7076d0ea632d8296847b08f414b423b84760a5a19ec33d052d0e9e1d6829686b30e9c14b41ed8dd2152c05289330c9a1bf41ac858680af015c67641a3877614c4058414d898e03dc1ab81a3029a28d40f681e1079e1c7c2d840a593ae05141f980a511fe11940e58916814b1a140a180a507520f2412a89c30c361dd21e4c0a50792208c44e8dc88793050c05283a90791029648b80a508e70aec1e440a58d0a0294718893a814b144c07e83f3014a1c8c2a58a2b0a02257a232c473074624ec1d889d911fe001c4af818f08ea119415d447595b223fa239c8ff07e611d4239872315b111d615d8ad888e71ba447f800712be0d3c10a818f0a96119449d8dd90e02270c451851f0fb20d9c07480ab057e1bb4058840e88cb1ba41a780ad1336236c1e984fd1bb2225c4518a010fce29443ec838d0fe206ec1d98c531c2208bc1b380f30f290ebe10a81070a3e04c40b343a991fe275c00189870576144c5f587228397261c4eb81cb12be0ea4157872287530ebc4eb83a90bc2270c28f86e70c3611861f685868753208c44e8dc90d09072e4c383af0206275c1d487231b92376445189c30fb22ae40e543a9875e275c08183a910521f64508893b1572020c4e182970da214344ec864d001d0ebe4eb81030576118400386d1126627642ac83ae88c3275c4af82bb058e1b9c2c38ad907d90ebe4eb82c70dce088c3b685871386) (ReplayFast.packedGroup 6 0x180c24d815702ba160c35c807d138a05241b887f30a4a0fd439d857103b6064432a4053824e04b402982fe82bb0b140ae414184461062096c2c506720ec47544053858a049c3298145025a014c09b893480a7194c0a28103015a237c4cf861f028224ec37a835114221f3c3eb87d50fce284c4fb81bb0d9216fc2e1878505320e2c1c783d507ae05d40b981c109d2155c0cb87990d7e014c3a541c1885210bc35b41bb854613442e9412d825a050449d415d893615f409d4141874a0572096c1270ca6187c096814083331f3c3f387f082831cec1a88103015a051446f899f058a0d9c3e787d70faa1f9c528878f142627dc37c8b53085218bc0dd81c10be604dc6758934826f0d142b6412d824e088c30f82c5025a1c6c3f68418825b0d440a2810311be267c1b387cf0fae1f5450989f7093629d43f986f916a614ec2a38429085e03c427289350b7a1d1427884c7053a08cc4e2824b0b05049e16281451a5e01f41b887f3028a0b141b8856f074a24ec1a883911cd60bfc23888df133e1cec07a83670f9e1f5c3ea87e70f1e284c4fb8cc3024e03ec37c86810c5e0f4c1ea83d712c217cc6758088824f0dc4162835106ce1f3c28581990b220a8c2df815682470e2c1c6829b04b903963e48834818f031c4b140d3828a1d0a065c23d0b89031e5ad8936814724d4048c1450cb500ee00c88e6804b05243d8401d8d9217242734019828a000c00e865b015a1b444ec86e9003238642a5802500760cfc0f68eb5064a0f0c44b8e3914e229442f5403b800638640a2898703960bfc10a83a7007602a4249840f07c214bc49d81cf12bd00ee29381450006072c17f86d113b238642a5812d007604d42cf403b800605144c3821502ce16bc0748e33181a0b6c4518e2d1275009600c8003028a00744c381cb05fe085401283a709c6007400c80a10146000c0a2898703960bfc36889d9042a0294293803b064a38e42c384e1074100ee001801d0032051436889d9064a38e40018145003a261c0e582ff075e006401280a1014608540568137115e1b942ec82db1821009605080a3028a000c4c381cb05fe1b444ec8e190a961ba410a865b03da0c941e18e3914e210ec45786e5090500660a2801d0006261c0e582ff0da2276410a80250dce00ec00c80910832105c1d383a303da1db46084091800605144c381cb05fe1b444ec80250dce17fc10a833d0196034c19f81ed02da13ec074853b0a3100660018145003a261c01d81cb05fe0ebc36889d9004a1b9c10a80a50122031c11f834b05e60bc411c88af0031031e01d801d028a000c4c381cb05fe1b444ec8025042a029404183a7099a124c209895f0eaa07741f685068077000c0a2801d130e072c17f86d113b2009437382150b9600ec04880c701060e9c26682e2818f00740018145130e072c17f82150da2276401286e7007602444e184c70dd202b4052865b067e0d2c17a8413074624ec1a885870b7e2bbc6424091800605144c380a5082e14bc230895e807700740018145130e072c17f86d113b2172c0128215014212742b940258a3e172c163402188be1f0a00ec6d1000602b4010801d0dd218fc75a8897113a227c5018a5110aa1e9c01285bf0c0219b47328827003e331c2408ae90d3215ec17584ad064d0096010801d0c7e1ba475a88a110962274411889714a220ac2a580c70076161c012403b815a000c0a1850b14e2343c02685770bc23a9c388402580420074374863f1d6a225c06380e5113a00ec04888550dce137449686070ed20094281893b05fe0b6c13b8c310e5d039600189810b0e1372048c1450b3203940488db10dcd03962cc833700c6149c06bc06f175a08ac13183e90bb1031e010801d0c7e1ba475a889714a2161c28f80c68077008400e863f0dd23ad444b8a511bb229c401d8587018f1ba405685ea80773764538863f0dd23ad444e88550c3a228c3e487d9000626042c386e7018e3374003806f0076256420680e4818f233c00189810c7e0c5c303802317020af4281893b12b20a6417f83a30801007601080ad028a268c00e864301ae048c49b83170c0e149c2c38127138e0504333807506be091c21a8477106a20b441887bd10a61e9c14085d7018e0b320a0c50d0aee181c1728879110613cc4258748824f10ec2f6860f09fe04d42af412381ae000c4c5800712c602b42938ad900de00ec202840b081a1bb40b581d3022604d41cc89c7127615dc2868b3b1c9d00ee03785270b3211947068009006e00ec233814081af19b418f855b134a091c49b83070c362eb200ec01d01ae186c001898b066e001c4b1806f052a09cc12381a112760f4c18840d78006262c19b859900c6149c0378bad0456098c1f4886a803b000c4c58021015a049c293801d01ae131c2bb850d19b617e4136821f00d624ec1fd86f5086a137c5ab82ff0cce17dc653401d926e238c0a18963024619b400e4123926e258c001898b0a4e181c09189e913ea03a408182ff042a1cbc0b6816704ee0144089893b0f061bd457a82470fbe017403a88ab0cce195a091c963069e268c47187dd105a16d44e384c70aee143423b87d3086a048c11685fc824f049c49d825b0b0d09b6243826d1ced096e49b80031316238c0a1866d097600744b14127804224dc001898b11c602b40a186f506a2161c336801d12c6)))) (q (q (q (ReplayFast.packedGroup 6 0x1c4299845908ae14a4355813d0c6d021635386a5083221c422b403f8afa0d7c2f3843d002e14ac23684630e5605140298383007e1cec04283910e1a150c31986a5080200bc2858529013e1d4c28481df03a202a4064821908ae03d4213899f11be24d449d8b6f16a209f408a409f86f6033a017c453005e116a042c1450e5615f41af85e7002e014c09385350e0e14cc1228175007a019606c863680930d140248779015100f64e284511275005e2be872b002e00f400480650d22005425a865914e605d438681bd0bce122422b8071070609bc21e4065802e15f439580650bd229cc312865304c205d404282db056e1fb2032c017007a15f430580150e5612d42be86590d5e1ae419a870d091205d40d38053028a060c03286c702ad005e395857d00a6051404f843b02a2182c00b84b50cb2069c0ba870d091204ec110cef102af10ec3c041518afa08dc2f4826114e6005a04fc57d06be15f433f872b028a179400b865902ea10f41238237072e01a649d815712c101963338053028a10d421d85e900c900f62be8221051a027c305803d0019019609d89c51276258436b857708ee0f4c360403d896a15f439586590d721fb438684910a761abc0de81750862069c029823f087a10d409d80ad02a2019413c803d0a1603a40348a7082a305143448239138a362c4b0413b8e5605142be8053070614bc39d83870a5207c407a811308ba01440a8878913d21baa04fc57d0e56027c26084b5001a1794329826105b61ac417c82b30fd9027e2be80530e56051409d800d0cb210c40de86b90d5e027c2f483830a52114a146c72b0afa014c306843b001a12d432c81a70862115c229805100ca142c0b2873a84430514431415d8c6605744fa421b85e6049c3864207830209120fcc215083106f62ce8b4a834f0bcc175870c82ab0bcc3864153811a06ba096c571022618da094cafb0bad030e3368897113e280c52887a7040e331c0618480819b0e14282409b82fe15a2033c3150666019c31f8aa680cf2a9c033892301fa02b4199809b130203341b287cf0faa27dc3b486c30e7103360338923066602b436386cb0ed21ce4428409b80ce248c199826701fa181c0568979118a143c5a8842f0852026c4fa8365129e1b2c1a989530ed22064428885b10aa20ac3ad80bf10fa12bc0aa87250b76054c0de8b048137143c07e8607015a1f3c3eb87d51056284c4fb81f9190a1da433b809b09e1032e321848d13e9019e5538067028a1bec6d88ad91c1623ba033c0ad06661b444c5863f00ce253c37480cb112e2c42065ca0314a21ce409483bb0e321204146406786d61b444c583330196033403381ff12c9033619986d1131618fc081888f13e9032e1a783330da225b44c540678442019c1cc839d05f6032c2988093061a03340d740cb85fa04b41f74067844205ec0bf8181034e075441f8067011e032c054821b093a035216ec09305b90c5600c88ee840b0f6410240cd843603320c7c18f0ac90bfe0c783ac821f063c0874097831e025a04ac18f0129042e0c7810a835706ac17f41af835e0bfa0d8c1b105fd06b60d682fe8437086c17f431186720bfa186c37305fd0bf625f82fe8413082417f408d811a0bfa047c08f05fd042608482fe8433086417f4215842a0bfa17ac3a305fd0bce1d882fe820f041c17f409381260bfa175c56b05fd06060c082fe834b069417f41a983520bfa0bdc17b05fd05fe0bf82fe85cb01342e3414d8a1e0532171c4f907fd081664d820485b70d0402942cd803e1b7a024c347009103b636a80ec858f1b5422a416180060582162c50d0af106e636c81b8833f15340cf42a58c0e0b32147c60705c90a1e36a83c484f3121414340a5814a0fb213bc513083d09b6202831483270f6c0c942638fd2108a129c34704a50986329878484bb1c6c56b425b828a34ba106c60512c2040c106424b91be051446d42399202051447f4233933e05144cd422d865211ec3e6420d869e0c5c3b7419f81ee07c40cf404589da01bc5388df10dda08344274043808601143d688bc84430d6417f421f815a1bbc1a88c7c82830d1418c8140842f178453841ed8b860a741ae8d05046609e415e41dd9d2e0bfa062c54b0a76156406282fe83a729d40e941b383660bfa0e9c06b044205b20e7c01b02ad070618c85828377181c47f4199977a265455441978c8e0c320bac4c1051d05ce48085130095055e1958b80824f158c17f411999861cf2062c359042e0312010c38b071a0a940ba802081a7034c08c85e502ae02c449d8127026d055e24f83490d6904de0cc8b18824f0a643184119828a0c643a14053824e1cec0a28053058a12f40698173127628e43eb8a130f9e1bd477e852b093604640ab85bf0546131c09b89c4823320ac1a880ad11be13ec292850b097215c44e284c7150e2c1408c84790fa60f8c35b417380a6034c09381451dfa05cc0fb89f505fe25ec4b04173858a014c25e80d3074a1c34319849b0f9e1f5441589f702e62c5c1d281450bfe180c49a83450e5229bc13082fd072d05ce1628053097a034c1d2849b028a049c39d81570b0614944e285710a6e21fc122896082bb12343eb87d5142627dc00e85d4826f130c28a412d893228ea093c2c500a612f43f980d280a705143a182c5028a34bc09b81451a5e014c2ff82c5126a) (ReplayFast.packedGroup 6 0x242a685bf006e180c02d893b03ee1f5c3ea8759142627dc2f08c850202330c4e2864f008e08e4289819f18ea03c415c86cd0ee5011e0a18ab9008e061a02dc6030b7e040c508815b0f9e1f54214842f03e60a8c69889f70996046201bc9d700a6003400183f90012153408182330146189c1a789f51c861f3c3eb89c514021e3c3ac80370472144c221819f145e059403b805a806f18641a2872b037e29c403780f9008a24ec2328247006e095a035c06b0bf1003605a815d00060fe40068123057604fc04241239c16021600c8238801b02d40ae81a500060fe44eb8377030e052418c821d0dd2193409187cf0fae1f544f68a130f8e27dc44e87030a76003449d83df05ea05840428307039d0036415800307f2275c18c80ad046607b41ee81c104723bf44e2800d0f6e2a1c2638571085e0b8a0d2c00307f2275c0ae80b506ee061c0a48319043a1aec42d87d902472c64091893a829302b46ec8e0b022e240205ac1d10292275c05a805282931b440e840b5816a061c00183f903a20bcc0ae824b0466275c39580090706180c11c851316a210a421781f907be0e640a481a483f316fc49d8b1906a228243e7863d03e60bbc15140b583a21b440ae836b00060fe417989d70e56002410d8251042a01a40fc83bb016907e620a8399029305ec0a4415d82ba074404881a386ee189a0aec0910c4e0d3c00183f90cb6028c1a2824b0466014c39582f3001207e42df82391dfa06f428987cf0fae1f545008a1313ee08c4660811d034a02c40d18253085e05720d2c72b05e610541cc81a50302096c386411d8fce28041a780ad12761bd41e98af5071a05e41ad811d07a2080a0c4ca0710a62d020c1c555067a124c196817b030606240d54225811a0aaa110c079046207be6608cc50cdd028649b890312c6046c05081ee803702b44908b450036092409485d110ee10a42e080208437258408d890084231534023c1030c0627d464487cf0fae1f540238a0114261d5c4fb81010385083e2aa833703f1080627885d083df00444e340fb8a2618042df89f50fae1f543b58a1313ee08c46608cc501f6076e64585bc83a3276c0a289d8801f142c00780291c86146c4e341cf8c420e6a078c54d01ee03c419841bd8c4e3bf44fa4195858206541c741b195d609ca0d3c5b10b65042608487a4833b10a43d04189811e218a0c3c961028a257a06ac0a90dca03520a6c9c5029a25820c2c153199206ca09dc13b160905d60298311013e14942ed83c882df0cdc2f8416788261044108820e82c3087417a841482af126c2b94155893a0ba20a8c19d02de0e6a0a7c313039608e209fcb310faa27dc35d831b0cb904f605680fd03de058209dc83507fa20b209acd0505c504ce30385a113b1049e0338988804b0e0c01282ff02662b3a091c2f515f901962aa8064822b0684054410b88761e5c5f4856081eb0eec632848e81cf0fcc1dd852f016608042e740d98c561842067c3b705b903260c08153035e02c4167839a814303f41fb8d3a813f0c440aa40978a7e16340244095842a06cc0b181ab024e2d0a042c17b043a162a038c77702f602a2032c53f04120864249827a80c3086405440498822104c196878c807f08946c9403385b20b5c0198096807b018425b80d4806b1854224402f84ba023404780b10aba21ac0bf877680530d441a7897709b6258a00ac3d3065e10b4091401393da2154614400d828a1a244e2850f04710026006857d06be002421d82f3074a014c0a2803c801b002417983a500a6051401a80290bce130405484b50bca002417983a500a6051400a800d0026162401e4013802e179c01484c1015212d42f28015001a00bc00482f3074a014c0a28012805f076c2624015802e00a42f384c1015212d42f2800905e60e940298145009200bc00a81850a72076c073402f828a014c2be8009074a0bcc00b85e50052130425a85e7015200fc032846b005e10f4241825f00e101960a2807c807f01f401f803d026a162428340498216043c253803c805300243848028805f02a4294858900ca053a014c5e700120bcc1d2857d00a61cac0a28175005200d4017843d048e00fc29486d300d100fe28e803c80531cac2be80090e360bcc00b8175037a1ae420485e701520e9402981450d1200d401e86d3005202546ba8427007e116c285851d127624d44b08239039e2d4201fc44b00e20f3409a810f02cd00a621884950052115a01ac43b0079005e3858008801732bc22b40098016002421d843500a6051401a400b802e002c05081870eed002e02980090876154401c81450016005c38385390442060201cc00b0752002421d8435002e11b43958053028a0e0c01a8401124e06242a1813f07be0e1a01ac9c5127611dc6c48b188017002421d80170e5605142be805302ea086c38685350eee00f2004c57d001200fc21e82470e5605141b68068801300fc2be835f0bce10f400b872b00160d14004828915561c4a004c14500a615f4395801708c60d7c02486a5005e14a421e846d0752150c383803f00160d1413a82470d12115c72680350072002409e85090a6e0e740d88403033224ea024c57d087a005c1af803f0016179c395814500a605d410d870d0a6a14cc02487770027142401e400b8bce118c395857d00a605141378013001610cc04281750e1a)) (q (ReplayFast.packedGroup 6 0x1744808013138a12e402a893b074a00fc30880b102cd0176001812703ae088c0df815f188224ea005c935001a0004313834f02060d9c3ea89f71cca165472189c50016011202ac79d15e9004e1a784c70322111c51a81e30a1e1f4c2bf83d90171002e00580c08003000c093800d00021ba402a801308e60ad402bc791114633bc01d40558002015415a800c80ab004c000801d801a1ba43c88d5511461f6400e8e0b007500760018127003214445c081971276136c07e88ea8027003400082b5034600060018127003a087400986d10636000c093847305761974056800d126e181c18b8003024e0aec321866d190a031c42888551406294443e8e1b0d36091c2548e7706fe000449d83bb0ae21bd43904013803a276c02e800d0c0e0c5c3448003024e075c04f82f706220bcc4cf821d0c8601dc03489011dfa01544b0808712760d4458c801307d61ee43ea87c500e61d5c4fb82bd036606bc02b8d050536038c0c681b5015d021e179800d0d12075c04f82f7043a0f7c122840102c23a540bd82f102ea150c34180870b1d01561a789f50f721f3c3ea841314021d5c1dd82cb00ae01542f74069801a1a24001812703ae148c0aa82e906860f24316862b072e01a4123848b01a23b9203bc00d0c0e0c5c46f899f0006049c321866d190a3584428885b10aa258450187d90f7a21f429182871c361a6c480824f095203ac02b805509f614943a084b90b1e06d42f9405d8006049c4ed801d03ae027c18882f3043a003434489350c4e01dc4808efd037a1f3c3eb87d514021e3c4fb8e650b2a01744e2850f1db6047c0f3820480bb184406c8bd100b901de09381551352057a014c0990e69007600e800d00ee02b4321851301fa0304014855b16a2106c214810506ca1b1c365876910a2216c42c885514a21d6c509887d01b601e464d8cc11b460a3a014c077003a030407e85130116000c09380ff0051030607e8513001a190c1b589f501961f3c3eb87d508362804528878f142627dc3d380430181022e0068143133e3bf4289808b01ca0c5c0778b31020b190c3eb87d514261d5c4fb87a7198209fc682828f0cee0bb43d540ef8a262d44217834f13ea1ee43eb87d5049a09243c78a1313ee08840f485b881cb144c0a18efd11be267c00686430c4e06f43e787d70faa2804528878f142627dc3d380c19982174426b877f0cee1b0c39a408b91be267c006866d0ab603ec313401d800601dc00686010016144c303812701fa0074014c08b1cd21b446ad80ad0da200a44b189c706ca099424787cf19320df2045c6d112c6191449b401d80ee03f4001800d0c02002c28985ff0286190c1b589f50f9e1f5c3ea876b140229443c78a13109627dc3d3804304620074660839f023a0e240458571191a146c3ed400b801a180430385ff0286000c321899f11be3bf431381bd126a362c28987cf0fae1f544f689c5140229443c78a13109627dc3d3843b0462007404285d5084e10bc04580c101ca1a74254859b0015022e28980ad011603bc34684ad0e2e1c7437883d907b612c2077c51319821a742d486710cd607ec3b340e58cce1c541dc85fa818315ec289830b063a1a3c03f81a70e6e0a7c314408b863a1a5434785a903d20a8203bc747001a000c0938077011603fc01d8317015a190c00c899f11be276c07789c50aee14340608961020a01ac10a816302262c1441a87c905e60394310840081cb0bcc10a8163012a044c0398b0501ca0b0a082c0ad01d204243458113027503062638577001a0c5c1a787d3020a03cc0608a311a021d043ff875f0872016423b882f0415030626385770f661ed43dd882b036e214c42582d502720302082c34f13ea1ee43e787d70faa0934415884b0eae082c16a40ef8006049c00c800d015a13b421d851d022e25841a783170c862e0409480130faa109c43e8757054a052c518408b8c0e00ee01d893480ef1d1c13a8003024e03bc07f8595008a02b400680070032085403788df13b6189c4e2850d05e60d3c04583670aee02b4006864301d203cc082816302262c4c58281ad105a20ac51e853b10a601dc42188ab0942080207fc0ad001a037632181110cda16fc7118a4f095a12ac428830b1056280c5288b6d003e1074343873301e210dc2bb8d5305421b1428680dc81e31ffc402862f0bea1bc42bd8cc681df00342ff8601008a1d1c00686010bfe09d40568003024e190c0038019042a01bc4ed8627138a0bcc1a7857701161434056836701d2058c0898b13160a06b40d58835105614ec03987c91086168c34a82c2811714342bb899f0006049c10a87cf0fae20ac4258477160a1d2421a811309e6058c333808b0211011621d874709da000c0938a71008a01bc1a640b58dea0902042ca51140211a40968af480ef1524327819c806f091c097402585e61cac1c1400d801a00dc32686e9004a006403b4025806e1ba4326800d004a01de11c86eb13da2274542402580060fe44eb800d006e01dc37486fb004a061c02dc34f00b5009618c8383004a0f7c17f407780060fe46e488a30fb22e040c38dc911461f643758901015a376408b405b8c9a040c50b8a84808f32140238e2d10b5011e07780ff06a21bd4642885110b61f9c0f987c9032a1d14637829b005a0f5c2dd403783a21b44006824b0466000c1fc89d700a6) (ReplayFast.packedGroup 6 0x24431f82690889003e00686e9000e189c480854b0db2144c00a863f1d6a225c4508a5110960134480863f1d6a22844258a650a262274411889f0f4e215444b8a0111be267c77e834f04623304007877f09dd005600389010c4e237c4cf800d1dfa005400680071202144c77e8ead10521f640de40158a261b642a586e904d22f8c31d87dd115200541ec810c802b1b6421480138a26152c37480bd17c61e2442288a901b611fa007c513001e2b1c756400f8b9a09a2006c7af001a00040038003024e003c36889030b3200746c58015138e24ec21d851b021606842da8a0100261554038802f0432017c0c2401d8da2125c4b140158dea1b442cc8d8b07a6271c21d8612801f000400680ad0122000c0938337000e180433686d111c6268c481851301fa003c0f8854d058a19a44e380150a36258c6b587a910ca01b427a8294801f240c09380010aaa003c4b1801d12760a4c7368acf0a020734030401d8cda0d4400e86f5000215546a980f5138e140410c87a8801f03f44d188e30cda03ea006c9db001a003a00ec8b10fb23162007c0071202189c6c589c5001e15340f880fd0a262f8c3c48845009604b42d2400f8c4e001c4808003024e362c4e284d90b2a000438d800f1276007411e886302fe026c3bb8bc70432054a00ec71b066e033c73c83b500fa02c40ee400f8c4e001c4808d8b138a10ec37a83d30c2500364ed800d0cb6001c007401581ee03ea007c66d1202189c46f899f01fa03ea006c003024e1cac000839107521c6c19b860904a60cec25a800d178e19ec2a787cb038d0036000818f006611b40fe4007801a00640038003002a189c0938001066e1bec00785950d12018c2b384cf041e090c1df89c4802b189c46f800f0b7e1ba4000863f0c02030c75a400f80de0004313834f0a96049c19b865b01f218641de82351bb23034031886314e2228c07087d91bee0852003c007001b006449a40078002001c0018127066e003400e80ad028601bc2ca801900c62eb4022822b006a189c4ed8247138a218c1a7871b0aee103c1dd800f022604940b18107058a178426f81f5103e0c045288db6801f128c1bc40078006049c0038001066e0034037800f0a4e29c44cf88df0c4e276c26385770c2e0d3c38d82c7042a1bd4207893b036202c42268224801f01bc0018127000e000419b800d002a040c00f86d10c36238c4d1896300c6120c30b800f014d007e0018127002a0004081800d133e237c3138617001e271200ec1430a1a1ebc00e8595003201144e2401d8a1a000c28580150206142c0078c8d1389003e0378003024e0054000800d0cda003c056801d0c66007c30d862713b61c6c011893b005a02ac15f8114805b020c19b8031021e268420380e0804728444528394803f01bc0018127000e000419b806303622eb42418ad1048e11bc2128e1b0262219c0b487d901c6284449d8639073500762df866d1c4614b442888551406294443e8b6d083a007c170868715d210dc25584ad01e10056093800700020cdc2aa8215041e1404037816d02d606c40ec861b021208ec13684d307e1003e000800d028617fc300803b066e018c06b400d8122196c05181d101121fb430c871b0e56002403781b10821002e2f183048003002c000800d0c86003c3748791112e228c44e889f114229443e487bd10aa1e9c42580150b0e007418b86071a8231bc3498d0519860a3c15e861d0756175c25486670ce2109c03a824705020104028802308ba0a9c285831b14f2154c03f82e4803b003400786e90016000c093801d08e6015a00ec00b003a003a00ac6e9001a1e4444e88551cc9003e0058003024e005415d831b0cba0054006800f0c0e0c5c00086430cda16fc36a8c8510a2216c42a8a030fb21f2443e801f083a1a6c18b8103010231bc1618367095e01ec4a98818802b00042a6800b001a003c00c8607062e190c081805d108e21f43e286990c9232ec04086710da2238c4d1890300fe07c4109400f8016000c093800f08e639a2007c00b0002005400c800f0da224dc48189630a9a03dc0f886450056271a007c00b0006049c00a800d0002190c1a7810306ce1f5c0818e69142617842a680190da2003c48189c703e2144c6b540158daa003430080dc8017002c374800d00021e4444f87a7113a215445187c9112e237c4cf8643002a0c5c30380231a8231bc1b78d05051e0af41d58cc30ce20a9c3e087c30e8a205404e845f02ee32e425740158002002c374805b0c4d002e000800d00160c5c4ed88df133e000c0938643020601743e282bd0532011c00a896100d200044cf88df020600540068643062e01743e282c300f60af463787eb06a2284414d829d005a1f541eb8757015e377a00ac00d0c860c5c02e87c5058601ec15e8c6f01021fac3038b81069e1ee443b81290f9e1f54126824914021d5c4fb8a311986005415387c10f8629e43b08745013a117c36d8059024205dc0f082910391011e00683170c86040c02e87c5057a0a6446f899f0006049c106804700d324ec1d2840080bb27b4184403f8b7e19b41ab86f50db21f9c5018a51016a0e345b68721099205c421b87510b01004e28981f10a9a03dc3c3881f108605642758dc104ed002e31389db000200341a7810306ce1f3c3ea8a0113ee39940058003024e075c49a85950c4e))) (q (q (ReplayFast.packedGroup 6 0x944eb8b5f108a237c4cf84a10e22039c2bb85ac801724040018127042a00040568005000e00344ed871b069e002c4eb87ed0722005c3958bc70b7e180c12884150c3e0eec0f58c070fba1f8442987570f4632142e9828305c210a405d822c801700041a789010006049c10a8005000e00344ed871b11be181c008853b002624ec699800b13d2214c4fa80f30e9a04e2005c8a9001611a2009c4d3021200c2008c005000e00341a789db0006049c008850d138a316c480821500021c6c42f88a9087e129c00584691276134c08488630062060c0478bc7079e0d8a008c34f145e0014003800d0c0e237c00183610f9e1f5c3ea8a0114a206dc42587570386002c2d281b90e21002e48080050ae215dc4e28a71007d001e001800500021ba42a580071076051403380ad002238c4289826701fa02f4134893b17c608cc125800b0c761fa43ee88451152004c75385770aea270c317873f0b56077c00a818707be13da00ac6db049a2482008c00710760514002854b0dd2004411c81bb0c7e278475a8189084e225c44e887b10aa209c2c384dd11f2146c33c843b0cce09642294011803220ea005c0050dd2192c5e54007800e001600580190009002e0008005015a000c093822300221fa42108961002a006c00e89db018a008418c801f1dda181c2208303031203a43ee87b5006229d418682fd09660dd403e8247055a07540c18023073605ec0d4800b01a9008e0e980b0804300040018127000a020c008401d8fd2075c188809f01920a1200dc001000a00540018127002210844b08143020627d43e789ed1406227400d86e9029e2a143f683190c6600ba00dc001000a000c093801113b6075c0414015800200140018127002210844b0834f0fd2088c49a8263003a14044ed80b10dd22c3404684d3055604242598030802300040028003024e088c49d8011002a2584032802d003e07fc4ed40158002000c09380110aaa001449d802106a21bd44cf822307a6006c4ed8b19026e0a2c3e787d513da0a6450087e713ee227457a83cb1bd2007c4eb87ed082a008c381863302f2034c16c852b0029008e49d80050036276c58c89ed113a37a44eb8003024e14ec1ee401b8002000c09380110aaa001411181d70622027c1428a7502aa148429b8499035a06bc24980a902120b4c691841480230004002893b0042000c093822302862aec3e787d514021f9c4fb801112c200b44ed814f0fda0c643d883e507ce29d42c2815680230084000800506a2267c00183d30022006c4ed803300a6072a010c99f0002001400181270446189c49a801d13b600442aa81411dda09c2008c103155215643e78a190fce18ec3258020800b000c01a8127057600040028011043a098a008c0010006049c0028555043a00d415d803b00ca0514011893b044e0d844f6889d1bd208e40c380a5002204f44e140418c0e174442a887d10a202b45288a2906a60d5439e866b0fdd00fe21d84fe806b20ec0114031836606b4047817f0302075443140238002000c09380050e8e00d401182bb00ca3a4a011c0010006049c07e80ad043a267c31389db0062014c0eb809f127604cc319828506a2008c1b289c50f9e1f5c3ea84c70a1e20ac50989f70fa60f8c6658c85026900d63a380010006049c07e8005043a15541b58035057600ec73489f502361f3c41586d101420c6c008853b0a42051c4e3403b866e106201ac0010006049c002821d0aaa276c0eb8311013e104c142842b09261062011c4b9045100160018127000200143f48023007600fc0a282b1006a247c189895e807f00ec01185590006049c00080050fd22404313896101ee0f7c189801f13ae0da427e804f0fae0aa40ef875902a100ee15780238006049c00080050fd2008c0188e93006b0aec04b40318fd2276c4b081d708ea0f7c200878d082a11f416487f50bbd008e3a380010006049c00280230062051409986d106d603dc4fa87cf1402010c3ea89f70fae1e3c08d827503a2268c05080110a8a271c33b850f1db633ac36d40318fd2276c0eb85f10092145c13140238006049c0008023056239a2011c0010006049c49a89db03ae05ba002c003024e24ec01880050ab202b4081831315762864119824b0472007c3e787d70faa18cc31d864b1406284c4fb8255006a0c6c37385ff0b0e04042df82a30992132c01140358006049c00f824b046600044eb89c50fda070424d85bf0c061ad42cb82a30cce13240ed4005927600c437a8003024e00043a380ad15760d443e787d70faa1f9c63e8a1313ee001401a871b00a6075c09981290ba210a42e08021007500160008003024e18cc01a871b00a6075c2ef81330a760404002803b8da2000c0938001012e2582002c0ad06a21bd463e87e7140200040cc8b3701be2d143f88249000900d6001812713b60aec33480b6806300c42ac8103142228643e7863f0c76192c3f3821f01220084313403180621d1a019c6410c6a00861a886f500020f4c0cc87f105ce0082018c003024e00c4029865b14721f3c500803506d60f4c22380330da2053425c8054806b1b44313403387a600fa018c93708e6276a017c49b0d6a1ae433384a50af900b60eb817c80471cf4317826a804308bc010401f8576177200ec1d7038d0056049807c801f033427f4007801a001c0018127001e) (ReplayFast.packedGroup 5 0x3304277400b800a144c003800d0c0e2d442178429083603f4056800311c6258c6c5811b069e03bc4fa89c7061e0c8c005401180121b44007c009000e006448140098012003c07b800503e215342898143133e001c4ed800d0006049c000802b0022275c1c880170b7e1b543018b5117c610a442f8789108a05cc03c82770a8216940e2873f0ce60b32008c0050012003c003800d03e203dc2a6802b138a144c0a188df133e2f8c42f8789108a05cc13b85a5022615c40768636801f00140048513028600040018127000e276c38d899f001a003c77e801112760d441b287d70faa284c4fb8013046233044eb839100722f1c642861f0765004e0048005000e00340008003024e276c007851302863bf4008893b06a20d943eb878f00f202b43e78a51196e284c3038b51002610a426a853b0a7a009c104821901520b7c1f1866e80270014003800d0c0e003c00485130286276c0018127000202b477e8b5117c610a43c488a900f2004449d8351196e2d7c1b287d70faa284c4fb81ee80231c6c23a84d3048a0f7c103817f02f601c423e88630926023410c803d00f9003e00481430002000c093800713b60014006800f13ae0e4410d8016801f0014003800d0c0e00244b086d90a26050c46f899f00063bf410d8d8b069e03bc5a889f5138a0c3c1918429085e002e3e787d70faa28043c789f7010a1b7466281e709610026000800b02060014003800d1202267c4ed8003024e00242278393127604ac37a8a1113ae1f3c3ea8607105634c44fb86770ffe0b4400840098002002c08180050a9a001c00688df133e276c001812712c208444fa80090f9e1f5c3ea89d7036e1d64509884b13ee1e9c3038101198a062c00786f30cc21d8c009809903ca064c0cd40138de6181c0028737064231540fa869f0e1e169a007c00713b60014006800b133e040c4b089f50f9e1f5c5098003024e084400489d70c0e15343ea89f70316331446f85e1138a10ec4808217109606dc528800f0cee00a40028ac318aa07d43c985a6801f0014295800e802302b44808003024e001408b843908ed002e4808003024e08540028007001a00044ed871b11be267c0058961089e009449d89d706a2181c008853d0a92004c4f488530e9a0d940798138802702b400287b511522d7c5fb8013081e0eec29780b30b9d004e0008307092600dc6ef4011800a001c00689010006049c4ed800b12c200944eb86070002113c49d83510dea02b438d801113d2214c1b280e918021dec2df806b012a02342fc40119202000c09380ad000a004428681168023001c4ed89010002000c093844f127602b400288a917ee)) (q (ReplayFast.packedGroup 3 0x16dc1e386a8801f1b440044001800a001c0068607000200240568003024e0054032872711c6268c007851301fa2d44214801706a20d943e787d70faa29443c78a1313ee004a00bc005001e144c003800d0c0e00040048b51085e10a407e8003024e005403287271346238c1b5893b1cee2b3c1238113002e00642e086f10c6a3314020885b0d9a28da00cc5bd12a60d943dc87d706421e3c6544017802a0014003800d0002002400780fd0a26000c09380650e4e238c1b58607015a1bcc29e8cc117c620a43c488a9017e036c14b400f8002000c0938009002a0194393800e802b002400886d10015004e5af8bf700f2) (q (ReplayFast.packedGroup 1 0x1c0068003024e181c000854d020600442898b5103e22f8c20d842f00561f743c48845115201e402581130782004c49d800f159e002a009c0ad16be) (ReplayFast.packedGroup 0 0xe00240a28685000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2267088 : (runProg 6 (evenMask 217) (s2267088,get4 s2267088 0) p2267088).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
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
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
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
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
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
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h18 h26 h28 h30 h42 h50 h60 h63 h64 h92 h100 h122
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u90 := (R u26 Z1288 26)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2267088 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3645,(R u1 Z6 1),(R u1 Z6 1)⟩,Z779,(R (R (R Z1632 u28 28) u30 30) u64 64),(R u50 Z2648 50)⟩,⟨⟨Z267,Z3830,Z267,Z267⟩,(R Z993 u18 18),Z1931,(R Z2853 u127 127)⟩,⟨⟨(R u42 Z458 42),(R Z3957 u60 60),(R u42 Z458 42),(R u42 Z458 42)⟩,(R u71 Z1174 71),(R Z2218 u105 105),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨Z635,Z4071,Z635,Z635⟩,(R (R (R Z1390 u89 89) u92 92) u123 123),Z2404,Z3425⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3708,(R u1 Z40 1),(R u1 Z40 1)⟩,Z802,(R u37 (R u1 Z1678 1) 37),(R u37 Z2703 37)⟩,⟨⟨(R u71 Z320 71),Z3878,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1032,(R u101 (R u71 Z1988 71) 101),(R Z2885 u64 64)⟩,⟨⟨Z505,Z3983,Z505,Z505⟩,Z1200,(R u100 Z2266 100),(R u63 Z3237 63)⟩,⟨⟨Z680,(R Z4098 u60 60),Z680,Z680⟩,Z1528,Z2453,Z3458⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3757,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R Z914 u90 90) u114 114),(R u100 Z1849 100),(R u50 Z2765 50)⟩,⟨⟨(R u7 Z343 7),Z3907,(R u7 Z343 7),(R u7 Z343 7)⟩,(R (R Z1101 u18 18) u30 30),(R u100 Z2056 100),(R u57 Z2922 57)⟩,⟨⟨Z545,Z4009,Z545,Z545⟩,Z1224,Z2333,Z3319⟩,⟨⟨(R u7 Z720 7),Z4142,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1556,(R u57 (R u50 Z2493 50) 57),Z3521⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3787,(R u100 Z180 100),(R u100 Z180 100)⟩,Z948,(R u101 Z1889 101),(R Z2800 u114 114)⟩,⟨⟨(R u65 Z415 65),(R Z3934 u60 60),(R u65 Z415 65),(R u65 Z415 65)⟩,(R u7 Z1135 7),(R u42 Z2135 42),(R u122 Z3089 122)⟩,⟨⟨Z590,(R Z4047 u60 60),Z590,Z590⟩,(R (R (R (R u26 (R Z1310 u18 18) 26) u28 28) u30 30) u58 58),Z2359,Z3353⟩,⟨Z759,Z1581,Z2613,Z3577⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3663,(R u65 Z21 65),(R u65 Z21 65)⟩,Z787,Z1646,Z2678⟩,⟨⟨Z284,Z3835,Z284,Z284⟩,Z999,(R u101 Z1936 101),Z2859⟩,⟨⟨Z477,Z3964,Z477,Z477⟩,Z1184,(R (R Z2222 u105 105) u123 123),(R u122 Z3202 122)⟩,⟨⟨Z644,(R Z4076 u60 60),Z644,Z644⟩,Z1447,Z2421,Z3433⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3715,(R u65 Z62 65),(R u65 Z62 65)⟩,Z806,(R u50 (R u42 Z1729 42) 50),Z2722⟩,⟨⟨(R u71 Z328 71),Z3882,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1051,Z2011,Z2893⟩,⟨⟨Z515,Z3988,Z515,Z515⟩,Z1206,(R Z2272 u106 106),Z3304⟩,⟨⟨Z687,Z4117,Z687,Z687⟩,Z1535,(R Z2460 u64 64),Z3483⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3761,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z919,(R u100 Z1854 100),Z2769⟩,⟨⟨(R u71 Z365 71),Z3913,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1106,(R u57 (R u42 Z2070 42) 57),(R u57 Z2926 57)⟩,⟨⟨Z551,(R Z4014 u60 60),Z551,Z551⟩,Z1228,(R u42 Z2340 42),Z3324⟩,⟨⟨Z728,Z4148,Z728,Z728⟩,(R u63 Z1560 63),(R u50 Z2544 50),Z3534⟩⟩,⟨⟨⟨Z184,Z3801,Z184,Z184⟩,Z956,(R u101 Z1896 101),Z2807⟩,⟨⟨Z440,Z3941,Z440,Z440⟩,(R u7 Z1145 7),(R (R u42 Z2142 42) u58 58),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨(R Z596 u92 92),Z4054,(R Z596 u92 92),(R Z596 u92 92)⟩,(R (R (R (R u26 (R Z1314 u18 18) 26) u28 28) u30 30) u58 58),Z2371,Z3380⟩,⟨Z765,Z1590,Z2619,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3670,(R u65 Z26 65),(R u65 Z26 65)⟩,Z794,(R Z1654 u92 92),Z2682⟩,⟨⟨Z291,Z3861,Z291,Z291⟩,Z1019,(R u101 Z1940 101),Z2869⟩,⟨⟨(R (R Z492 u90 90) u106 106),Z3972,(R (R Z492 u90 90) u106 106),(R (R Z492 u90 90) u106 106)⟩,Z1191,Z2230,(R u63 Z3226 63)⟩,⟨⟨Z654,Z4088,Z654,Z654⟩,Z1473,Z2435,Z3439⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3721,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u1 Z827 1),(R u100 Z1751 100),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3886,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1064,(R Z2034 u36 36),Z2907⟩,⟨⟨Z523,Z3994,Z523,Z523⟩,Z1213,Z2299,Z3308⟩,⟨⟨Z703,Z4123,Z703,Z703⟩,Z1542,Z2475,Z3506⟩⟩,⟨⟨⟨Z141,Z3775,Z141,Z141⟩,Z926,(R u100 Z1863 100),Z2777⟩,⟨⟨(R u71 Z369 71),Z3924,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1115,(R u42 Z2119 42),(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨(R Z567 u28 28),Z4036,(R Z567 u28 28),(R Z567 u28 28)⟩,(R u57 (R u26 Z1242 26) 57),Z2344,Z3332⟩,⟨⟨(R u71 Z740 71),Z4158,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1565,(R (R u50 (R Z2563 u18 18) 50) u58 58),Z3564⟩⟩,⟨⟨⟨Z188,Z3820,Z188,Z188⟩,Z966,Z1905,(R u63 Z2815 63)⟩,⟨⟨(R u42 Z447 42),Z3946,(R u42 Z447 42),(R u42 Z447 42)⟩,(R u71 Z1158 71),Z2188,(R u63 (R u57 Z3116 57) 63)⟩,⟨⟨Z602,Z4060,Z602,Z602⟩,(R Z1363 u28 28),Z2382,Z3386⟩,⟨Z771,(R Z1605 u127 127),Z2639,Z3613⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3691,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z798,(R Z1658 u92 92),(R u100 Z2692 100)⟩,⟨⟨(R u7 Z304 7),Z3874,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1023,(R u37 (R u7 Z1962 7) 37),(R Z2881 u64 64)⟩,⟨⟨Z497,(R Z3977 u60 60),Z497,Z497⟩,Z1196,Z2256,(R (R u63 Z3233 63) u64 64)⟩,⟨⟨(R Z673 u30 30),Z4094,(R Z673 u30 30),(R Z673 u30 30)⟩,(R (R Z1496 u89 89) u125 125),Z2442,Z3449⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3746,(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R Z859 u89 89) u113 113),(R Z1788 u36 36),Z2757⟩,⟨⟨(R u7 Z339 7),Z3899,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1086,Z2051,Z2911⟩,⟨⟨Z535,Z4000,Z535,Z535⟩,Z1220,(R (R Z2325 u105 105) u125 125),(R Z3314 u127 127)⟩,⟨⟨(R u7 Z710 7),(R Z4127 u60 60),(R u7 Z710 7),(R u7 Z710 7)⟩,(R Z1552 u90 90),Z2485,Z3512⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3782,(R Z163 u36 36),(R Z163 u36 36)⟩,Z940,(R u100 Z1868 100),Z2793⟩,⟨⟨(R u1 Z395 1),Z3930,(R u1 Z395 1),(R u1 Z395 1)⟩,Z1126,(R u42 Z2126 42),(R u63 (R u57 Z3012 57) 63)⟩,⟨⟨(R Z572 u28 28),Z4042,(R Z572 u28 28),(R Z572 u28 28)⟩,(R u57 Z1250 57),(R u42 Z2348 42),Z3337⟩,⟨⟨(R u71 Z748 71),Z4163,(R u71 Z748 71),(R u71 Z748 71)⟩,(R u63 Z1571 63),Z2594,Z3570⟩⟩,⟨⟨⟨Z263,Z3826,Z263,Z263⟩,Z977,(R u37 Z1910 37),Z2833⟩,⟨⟨(R u26 Z454 26),Z3952,(R u26 Z454 26),(R u26 Z454 26)⟩,(R u71 Z1167 71),Z2195,(R u57 Z3124 57)⟩,⟨⟨(R Z621 u5 5),Z4065,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1367,Z2389,Z3395⟩,⟨Z775,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z2644 u113 113) u123 123),Z3617⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3647,(R u1 Z15 1),(R u1 Z15 1)⟩,Z780,Z1634,(R u50 Z2651 50)⟩,⟨⟨(R Z269 u5 5),Z3831,(R Z269 u5 5),(R Z269 u5 5)⟩,(R (R Z994 u18 18) u28 28),(R u101 Z1932 101),(R Z2856 u127 127)⟩,⟨⟨(R u42 (R u26 Z459 26) 42),Z3958,(R u42 (R u26 Z459 26) 42),(R u42 (R u26 Z459 26) 42)⟩,(R u71 Z1175 71),(R (R Z2219 u105 105) u123 123),(R (R Z3183 u30 30) u58 58)⟩,⟨⟨Z637,Z4072,Z637,Z637⟩,(R (R (R Z1391 u89 89) u92 92) u123 123),Z2409,Z3427⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3710,(R u1 Z42 1),(R u1 Z42 1)⟩,Z803,(R u101 (R u65 Z1692 65) 101),(R u37 Z2710 37)⟩,⟨⟨(R u71 Z321 71),Z3879,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1041,(R u101 (R u71 Z1997 71) 101),Z2887⟩,⟨⟨Z509,Z3984,Z509,Z509⟩,Z1201,(R u100 Z2267 100),Z3301⟩,⟨⟨Z681,Z4099,Z681,Z681⟩,Z1529,(R Z2456 u64 64),Z3463⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3758,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R Z915 u90 90) u114 114),(R u100 Z1850 100),(R u50 Z2766 50)⟩,⟨⟨(R u7 Z344 7),Z3908,(R u7 Z344 7),(R u7 Z344 7)⟩,(R (R Z1102 u18 18) u30 30),Z2057,(R u57 Z2923 57)⟩,⟨⟨Z546,Z4010,Z546,Z546⟩,Z1225,(R u42 Z2335 42),Z3321⟩,⟨⟨(R u7 Z722 7),Z4143,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u63 Z1557 63),(R u57 (R u50 Z2497 50) 57),Z3524⟩⟩,⟨⟨⟨Z181,Z3789,Z181,Z181⟩,Z950,(R u101 Z1891 101),(R Z2802 u114 114)⟩,⟨⟨(R u65 Z418 65),Z3935,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u7 Z1137 7),(R (R u42 Z2138 42) u58 58),(R u122 Z3090 122)⟩,⟨⟨(R Z593 u92 92),Z4048,(R Z593 u92 92),(R Z593 u92 92)⟩,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z2365,Z3372⟩,⟨Z761,Z1582,Z2615,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3665,(R u65 Z22 65),(R u65 Z22 65)⟩,Z788,Z1647,(R u100 Z2679 100)⟩,⟨⟨Z285,Z3837,Z285,Z285⟩,Z1002,(R u101 Z1937 101),Z2863⟩,⟨⟨(R (R Z489 u90 90) u106 106),Z3965,(R (R Z489 u90 90) u106 106),(R (R Z489 u90 90) u106 106)⟩,Z1186,Z2223,(R u122 Z3203 122)⟩,⟨⟨(R Z647 u69 69),Z4077,(R Z647 u69 69),(R Z647 u69 69)⟩,(R Z1469 u30 30),(R Z2432 u127 127),Z3434⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3716,(R u65 Z63 65),(R u65 Z63 65)⟩,Z808,(R u42 Z1730 42),(R u101 Z2729 101)⟩,⟨⟨(R u71 Z330 71),Z3883,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1054,Z2025,Z2895⟩,⟨⟨Z519,Z3989,Z519,Z519⟩,Z1209,Z2276,Z3305⟩,⟨⟨Z699,Z4118,Z699,Z699⟩,Z1536,(R Z2461 u64 64),Z3500⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3762,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z921,(R u100 Z1859 100),(R u50 Z2770 50)⟩,⟨⟨(R u71 Z366 71),Z3918,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1107,(R u57 (R u42 Z2074 42) 57),(R u57 Z2927 57)⟩,⟨⟨Z557,Z4015,Z557,Z557⟩,Z1231,(R u42 Z2341 42),Z3325⟩,⟨⟨(R u71 Z733 71),Z4149,(R u71 Z733 71),(R u71 Z733 71)⟩,(R u63 Z1562 63),(R u50 Z2547 50),Z3545⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3805,(R u100 Z185 100),(R u100 Z185 100)⟩,Z958,(R u101 Z1898 101),(R u63 Z2808 63)⟩,⟨⟨(R u26 Z443 26),Z3943,(R u26 Z443 26),(R u26 Z443 26)⟩,(R u7 Z1146 7),(R (R u42 Z2143 42) u58 58),(R u57 Z3110 57)⟩,⟨⟨(R Z597 u92 92),Z4055,(R Z597 u92 92),(R Z597 u92 92)⟩,Z1341,Z2375,Z3382⟩,⟨Z768,Z1591,Z2620,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3674,(R u65 Z31 65),(R u65 Z31 65)⟩,Z795,(R Z1655 u92 92),(R u100 Z2683 100)⟩,⟨⟨Z293,Z3866,Z293,Z293⟩,(R Z1020 u92 92),(R u101 Z1941 101),Z2875⟩,⟨⟨Z493,Z3973,Z493,Z493⟩,Z1193,(R u42 Z2236 42),(R u63 Z3230 63)⟩,⟨⟨Z656,Z4089,Z656,Z656⟩,Z1487,Z2437,Z3443⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3722,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z833 u18 18),(R (R Z1763 u106 106) u114 114),Z2753⟩,⟨⟨Z334,Z3895,Z334,Z334⟩,(R Z1070 u69 69),(R u100 Z2048 100),Z2908⟩,⟨⟨Z525,Z3995,Z525,Z525⟩,Z1215,(R u101 Z2304 101),Z3309⟩,⟨⟨Z704,Z4124,Z704,Z704⟩,Z1546,Z2482,Z3508⟩⟩,⟨⟨⟨Z153,Z3776,Z153,Z153⟩,Z932,(R u100 Z1865 100),Z2781⟩,⟨⟨(R u71 Z370 71),Z3925,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1121,(R u42 Z2121 42),(R u122 (R (R (R Z2998 u90 90) u106 106) u114 114) 122)⟩,⟨⟨(R Z569 u28 28),Z4037,(R Z569 u28 28),(R Z569 u28 28)⟩,(R u57 (R u26 Z1244 26) 57),Z2345,Z3333⟩,⟨⟨(R u71 Z742 71),(R Z4159 u60 60),(R u71 Z742 71),(R u71 Z742 71)⟩,(R u63 Z1566 63),(R (R u50 (R Z2565 u18 18) 50) u58 58),Z3566⟩⟩,⟨⟨⟨Z247,Z3822,Z247,Z247⟩,Z969,(R u37 Z1906 37),(R u63 Z2817 63)⟩,⟨⟨(R u42 (R u26 Z450 26) 42),Z3947,(R u42 (R u26 Z450 26) 42),(R u42 (R u26 Z450 26) 42)⟩,(R u71 Z1161 71),Z2191,(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨Z605,Z4061,Z605,Z605⟩,(R Z1364 u28 28),Z2383,Z3388⟩,⟨Z772,Z1606,(R (R Z2641 u113 113) u123 123),Z3614⟩⟩⟩,⟨⟨⟨⟨Z35,Z3694,Z35,Z35⟩,Z799,(R u37 (R u1 Z1666 1) 37),(R u100 Z2693 100)⟩,⟨⟨(R u7 Z314 7),Z3875,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1025,(R u37 (R u7 Z1971 7) 37),Z2882⟩,⟨⟨Z499,Z3978,Z499,Z499⟩,Z1197,(R u100 Z2257 100),(R (R u63 Z3234 63) u64 64)⟩,⟨⟨Z674,Z4095,Z674,Z674⟩,(R Z1497 u125 125),Z2444,Z3452⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3752,(R u65 Z71 65),(R u65 Z71 65)⟩,Z891,(R u100 Z1799 100),(R u50 Z2758 50)⟩,⟨⟨(R u7 Z340 7),Z3900,(R u7 Z340 7),(R u7 Z340 7)⟩,(R (R Z1097 u18 18) u30 30),Z2053,(R u57 Z2919 57)⟩,⟨⟨Z538,Z4001,Z538,Z538⟩,Z1221,Z2329,(R Z3315 u127 127)⟩,⟨⟨(R u7 Z713 7),Z4128,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1553,Z2486,Z3514⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3783,(R Z164 u36 36),(R Z164 u36 36)⟩,Z943,(R u100 Z1869 100),Z2794⟩,⟨⟨(R u1 Z398 1),Z3931,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1127,(R u42 Z2128 42),(R u57 Z3013 57)⟩,⟨⟨Z576,Z4043,Z576,Z576⟩,(R u57 Z1251 57),Z2349,Z3339⟩,⟨⟨(R u71 Z749 71),(R Z4165 u60 60),(R u71 Z749 71),(R u71 Z749 71)⟩,(R u63 Z1572 63),Z2601,Z3572⟩⟩,⟨⟨⟨Z264,Z3827,Z264,Z264⟩,Z980,(R u37 Z1911 37),Z2836⟩,⟨⟨(R u42 Z455 42),Z3953,(R u42 Z455 42),(R u42 Z455 42)⟩,(R u71 Z1169 71),Z2205,Z3158⟩,⟨⟨Z628,Z4066,Z628,Z628⟩,Z1384,(R u63 Z2392 63),Z3401⟩,⟨Z776,(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z2645 u123 123),Z3619⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3651,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z782,Z1641,Z2654⟩,⟨⟨(R Z270 u5 5),Z3832,(R Z270 u5 5),(R Z270 u5 5)⟩,(R Z995 u28 28),(R u101 Z1933 101),(R Z2857 u127 127)⟩,⟨⟨(R u42 (R u26 Z460 26) 42),Z3960,(R u42 (R u26 Z460 26) 42),(R u42 (R u26 Z460 26) 42)⟩,Z1177,(R (R Z2220 u105 105) u123 123),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨Z638,Z4074,Z638,Z638⟩,(R (R Z1392 u92 92) u123 123),Z2412,Z3430⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3712,(R u1 Z44 1),(R u1 Z44 1)⟩,Z804,(R u101 (R u65 Z1698 65) 101),(R u37 Z2712 37)⟩,⟨⟨(R u71 Z322 71),Z3880,(R u71 Z322 71),(R u71 Z322 71)⟩,(R Z1046 u5 5),(R u101 (R u71 Z1999 71) 101),Z2888⟩,⟨⟨Z512,Z3985,Z512,Z512⟩,Z1202,Z2268,Z3302⟩,⟨⟨Z682,Z4100,Z682,Z682⟩,Z1530,(R Z2458 u64 64),Z3469⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3759,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R Z916 u90 90) u114 114),(R u100 Z1852 100),Z2767⟩,⟨⟨Z360,Z3909,Z360,Z360⟩,Z1103,Z2061,(R u57 Z2924 57)⟩,⟨⟨Z547,Z4012,Z547,Z547⟩,Z1226,(R u42 Z2336 42),Z3322⟩,⟨⟨(R u7 Z723 7),(R Z4144 u60 60),(R u7 Z723 7),(R u7 Z723 7)⟩,Z1558,(R u57 Z2499 57),Z3530⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3791,(R u100 Z182 100),(R u100 Z182 100)⟩,Z952,(R u101 Z1892 101),(R Z2804 u114 114)⟩,⟨⟨(R u65 Z424 65),Z3936,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u7 Z1139 7),(R (R u42 Z2140 42) u58 58),(R u122 Z3092 122)⟩,⟨⟨Z594,Z4050,Z594,Z594⟩,(R (R (R u26 (R Z1312 u18 18) 26) u28 28) u58 58),Z2369,Z3373⟩,⟨Z762,Z1584,Z2616,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3666,(R u65 Z23 65),(R u65 Z23 65)⟩,Z790,Z1652,Z2680⟩,⟨⟨Z287,Z3841,Z287,Z287⟩,(R Z1017 u92 92),(R u101 Z1938 101),Z2865⟩,⟨⟨(R (R Z490 u90 90) u106 106),Z3967,(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,Z1187,(R u42 Z2224 42),(R Z3208 u125 125)⟩,⟨⟨(R Z651 u69 69),Z4082,(R Z651 u69 69),(R Z651 u69 69)⟩,(R Z1470 u30 30),(R Z2433 u127 127),Z3436⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3718,(R u65 Z64 65),(R u65 Z64 65)⟩,Z811,(R u50 Z1731 50),(R u101 Z2736 101)⟩,⟨⟨(R u71 Z331 71),Z3884,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1058,Z2031,Z2905⟩,⟨⟨Z520,Z3991,Z520,Z520⟩,Z1210,(R u37 Z2278 37),Z3306⟩,⟨⟨Z701,Z4119,Z701,Z701⟩,Z1540,Z2465,Z3501⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3763,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z922,(R u100 Z1861 100),(R u50 Z2771 50)⟩,⟨⟨(R u71 Z367 71),Z3919,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1109,(R u57 Z2076 57),(R u57 Z2928 57)⟩,⟨⟨Z559,Z4034,Z559,Z559⟩,Z1233,(R u42 Z2342 42),Z3327⟩,⟨⟨(R u71 Z736 71),(R Z4150 u60 60),(R u71 Z736 71),(R u71 Z736 71)⟩,(R u63 Z1563 63),(R u50 Z2553 50),Z3546⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3811,(R u100 Z186 100),(R u100 Z186 100)⟩,Z961,(R u101 Z1901 101),(R u63 Z2811 63)⟩,⟨⟨(R u42 Z444 42),Z3944,(R u42 Z444 42),(R u42 Z444 42)⟩,(R u7 Z1148 7),Z2170,(R u57 Z3111 57)⟩,⟨⟨(R Z598 u92 92),Z4057,(R Z598 u92 92),(R Z598 u92 92)⟩,Z1358,(R Z2376 u106 106),Z3384⟩,⟨Z769,(R Z1603 u127 127),Z2626,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3677,(R u65 Z32 65),(R u65 Z32 65)⟩,Z796,Z1656,(R u100 Z2690 100)⟩,⟨⟨(R Z294 u69 69),Z3868,(R Z294 u69 69),(R Z294 u69 69)⟩,(R Z1021 u92 92),Z1957,Z2878⟩,⟨⟨Z494,Z3975,Z494,Z494⟩,Z1194,(R u100 Z2254 100),(R u63 Z3231 63)⟩,⟨⟨Z657,Z4090,Z657,Z657⟩,(R Z1494 u89 89),Z2439,Z3445⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3724,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u65 Z840 65),Z1765,(R u50 Z2754 50)⟩,⟨⟨(R u7 Z336 7),Z3896,(R u7 Z336 7),(R u7 Z336 7)⟩,(R Z1072 u69 69),(R u100 Z2049 100),Z2909⟩,⟨⟨Z526,(R Z3996 u60 60),Z526,Z526⟩,Z1217,(R u101 Z2311 101),Z3310⟩,⟨⟨Z705,Z4125,Z705,Z705⟩,(R Z1548 u90 90),Z2483,Z3509⟩⟩,⟨⟨⟨Z155,Z3778,Z155,Z155⟩,Z935,(R u100 Z1866 100),Z2783⟩,⟨⟨Z386,Z3926,Z386,Z386⟩,Z1123,(R u42 Z2122 42),(R u63 (R u57 Z3010 57) 63)⟩,⟨⟨(R Z570 u28 28),Z4039,(R Z570 u28 28),(R Z570 u28 28)⟩,(R u57 (R u26 Z1245 26) 57),(R u42 Z2346 42),Z3334⟩,⟨⟨(R u71 Z745 71),Z4160,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u63 Z1568 63),(R (R u50 (R Z2566 u18 18) 50) u58 58),Z3568⟩⟩,⟨⟨⟨Z259,Z3823,Z259,Z259⟩,Z970,(R u37 Z1907 37),(R u63 Z2824 63)⟩,⟨⟨(R u26 Z452 26),Z3949,(R u26 Z452 26),(R u26 Z452 26)⟩,(R u71 Z1163 71),Z2193,(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨Z609,(R Z4062 u60 60),Z609,Z609⟩,(R Z1365 u28 28),(R u63 Z2385 63),Z3390⟩,⟨Z773,Z1614,(R (R Z2642 u113 113) u123 123),Z3615⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3696,(R u1 Z37 1),(R u1 Z37 1)⟩,Z800,(R u37 (R u1 Z1672 1) 37),(R Z2695 u114 114)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3876,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1028,(R u37 (R u7 Z1973 7) 37),(R Z2883 u64 64)⟩,⟨⟨Z500,Z3980,Z500,Z500⟩,Z1198,(R u100 Z2258 100),(R (R u63 Z3235 63) u64 64)⟩,⟨⟨(R Z675 u30 30),Z4096,(R Z675 u30 30),(R Z675 u30 30)⟩,(R (R Z1498 u89 89) u125 125),Z2448,Z3454⟩⟩,⟨⟨⟨Z87,Z3754,Z87,Z87⟩,Z902,Z1817,(R u50 Z2760 50)⟩,⟨⟨(R u7 Z341 7),Z3905,(R u7 Z341 7),(R u7 Z341 7)⟩,(R (R Z1098 u18 18) u30 30),(R u100 Z2054 100),(R u57 Z2920 57)⟩,⟨⟨Z540,Z4002,Z540,Z540⟩,Z1222,(R u42 Z2330 42),Z3317⟩,⟨⟨(R u7 Z714 7),Z4129,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1554,Z2487,Z3515⟩⟩,⟨⟨⟨Z178,Z3784,Z178,Z178⟩,Z945,(R u100 Z1870 100),Z2795⟩,⟨⟨(R u1 Z401 1),Z3932,(R u1 Z401 1),(R u1 Z401 1)⟩,Z1128,(R u42 Z2130 42),(R u57 Z3014 57)⟩,⟨⟨Z577,Z4045,Z577,Z577⟩,(R u57 Z1253 57),Z2353,Z3351⟩,⟨(R u71 Z751 71),Z1574,Z2606,Z3574⟩⟩,⟨⟨⟨Z265,Z3828,Z265,Z265⟩,Z989,(R u37 Z1912 37),Z2839⟩,⟨⟨(R u42 (R u26 Z456 26) 42),Z3955,(R u42 (R u26 Z456 26) 42),(R u42 (R u26 Z456 26) 42)⟩,(R u71 Z1171 71),Z2214,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z629,Z4068,Z629,Z629⟩,(R (R Z1388 u89 89) u92 92),(R u63 Z2394 63),Z3408⟩,⟨Z777,(R (R Z1630 u30 30) u64 64),(R (R Z2646 u113 113) u123 123),Z3620⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3661,(R u65 Z19 65),(R u65 Z19 65)⟩,Z785,Z1642,(R u50 Z2660 50)⟩,⟨⟨(R Z271 u5 5),Z3833,(R Z271 u5 5),(R Z271 u5 5)⟩,(R (R Z996 u18 18) u28 28),(R u101 Z1934 101),(R Z2858 u127 127)⟩,⟨⟨Z467,Z3963,Z467,Z467⟩,Z1182,(R Z2221 u123 123),(R u122 Z3201 122)⟩,⟨⟨Z641,Z4075,Z641,Z641⟩,(R (R Z1393 u89 89) u123 123),Z2415,Z3432⟩⟩,⟨⟨⟨(R Z61 u18 18),Z3713,(R Z61 u18 18),(R Z61 u18 18)⟩,Z805,Z1712,(R u37 Z2716 37)⟩,⟨⟨(R u71 Z327 71),Z3881,(R u71 Z327 71),(R u71 Z327 71)⟩,(R Z1049 u5 5),(R u101 (R u71 Z2000 71) 101),Z2889⟩,⟨⟨Z514,Z3986,Z514,Z514⟩,Z1203,(R u100 Z2269 100),Z3303⟩,⟨⟨Z685,Z4116,Z685,Z685⟩,Z1534,(R Z2459 u64 64),Z3477⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3760,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z917,(R u100 Z1853 100),Z2768⟩,⟨⟨(R u71 Z361 71),Z3910,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1105,(R u57 (R u42 Z2067 42) 57),(R u57 Z2925 57)⟩,⟨⟨Z548,Z4013,Z548,Z548⟩,Z1227,Z2339,Z3323⟩,⟨⟨(R u7 Z725 7),Z4145,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1559,(R u57 Z2503 57),Z3531⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3792,(R u100 Z183 100),(R u100 Z183 100)⟩,Z954,(R u101 Z1895 101),Z2806⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z3940,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,(R u7 Z1141 7),(R (R u42 Z2141 42) u58 58),(R (R Z3103 u92 92) u123 123)⟩,⟨⟨(R Z595 u92 92),Z4051,(R Z595 u92 92),(R Z595 u92 92)⟩,(R (R (R u26 (R Z1313 u18 18) 26) u30 30) u58 58),Z2370,Z3378⟩,⟨Z764,Z1585,Z2618,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3668,(R u65 Z25 65),(R u65 Z25 65)⟩,Z791,(R Z1653 u92 92),(R u100 Z2681 100)⟩,⟨⟨Z290,Z3854,Z290,Z290⟩,(R Z1018 u92 92),(R u101 Z1939 101),Z2866⟩,⟨⟨(R (R Z491 u90 90) u106 106),Z3970,(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,Z1189,(R u42 Z2227 42),(R u63 Z3225 63)⟩,⟨⟨Z652,Z4087,Z652,Z652⟩,(R Z1472 u30 30),(R Z2434 u127 127),Z3437⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3719,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u1 Z823 1),(R u50 (R u42 Z1732 42) 50),(R u101 Z2742 101)⟩,⟨⟨(R u71 Z332 71),Z3885,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1060,(R Z2033 u36 36),Z2906⟩,⟨⟨Z522,Z3992,Z522,Z522⟩,Z1212,(R u37 Z2291 37),Z3307⟩,⟨⟨Z702,Z4122,Z702,Z702⟩,Z1541,Z2469,Z3505⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3764,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z924,(R u100 Z1862 100),(R u50 Z2772 50)⟩,⟨⟨(R u71 Z368 71),Z3923,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1112,(R u57 Z2080 57),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z564,Z4035,Z564,Z564⟩,(R u57 (R u26 Z1239 26) 57),Z2343,Z3328⟩,⟨⟨(R u71 Z739 71),Z4151,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1564,(R (R u50 Z2562 50) u58 58),Z3563⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3816,(R u100 Z187 100),(R u100 Z187 100)⟩,Z964,(R u101 (R Z1904 u69 69) 101),Z2813⟩,⟨⟨(R u26 Z446 26),Z3945,(R u26 Z446 26),(R u26 Z446 26)⟩,(R u7 Z1149 7),Z2177,(R u57 Z3112 57)⟩,⟨⟨Z599,Z4058,Z599,Z599⟩,(R Z1362 u28 28),(R Z2377 u106 106),Z3385⟩,⟨Z770,(R Z1604 u127 127),Z2630,Z3610⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3689,(R u65 Z33 65),(R u65 Z33 65)⟩,Z797,(R Z1657 u92 92),Z2691⟩,⟨⟨(R Z295 u69 69),Z3873,(R Z295 u69 69),(R Z295 u69 69)⟩,(R Z1022 u92 92),Z1958,(R Z2880 u64 64)⟩,⟨⟨Z496,Z3976,Z496,Z496⟩,Z1195,Z2255,(R (R u63 Z3232 63) u64 64)⟩,⟨⟨Z661,Z4093,Z661,Z661⟩,(R (R Z1495 u89 89) u125 125),Z2440,Z3446⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3733,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u65 Z849 65),(R Z1787 u36 36),Z2755⟩,⟨⟨(R u7 Z338 7),Z3898,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1076,(R u100 Z2050 100),Z2910⟩,⟨⟨Z529,Z3997,Z529,Z529⟩,Z1219,(R u101 Z2317 101),(R Z3311 u127 127)⟩,⟨⟨(R u7 Z707 7),(R Z4126 u60 60),(R u7 Z707 7),(R u7 Z707 7)⟩,(R Z1551 u90 90),Z2484,Z3510⟩⟩,⟨⟨⟨Z158,Z3780,Z158,Z158⟩,Z938,(R u100 Z1867 100),Z2788⟩,⟨⟨(R u1 Z389 1),Z3929,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1124,(R u42 Z2124 42),(R u63 (R u57 Z3011 57) 63)⟩,⟨⟨(R Z571 u28 28),Z4040,(R Z571 u28 28),(R Z571 u28 28)⟩,(R u57 Z1248 57),(R u42 Z2347 42),Z3335⟩,⟨⟨(R u71 Z746 71),(R Z4162 u60 60),(R u71 Z746 71),(R u71 Z746 71)⟩,(R u63 Z1569 63),(R (R u50 (R Z2567 u18 18) 50) u58 58),Z3569⟩⟩,⟨⟨⟨Z261,Z3824,Z261,Z261⟩,Z976,(R u37 Z1908 37),Z2829⟩,⟨⟨(R u42 Z453 42),Z3950,(R u42 Z453 42),(R u42 Z453 42)⟩,(R u71 Z1165 71),Z2194,(R u57 Z3123 57)⟩,⟨⟨Z612,Z4063,Z612,Z612⟩,(R Z1366 u28 28),(R u63 Z2388 63),Z3392⟩,⟨Z774,(R (R Z1627 u28 28) u30 30),(R Z2643 u113 113),Z3616⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3707,(R u1 Z39 1),(R u1 Z39 1)⟩,Z801,(R u37 (R u1 Z1677 1) 37),Z2700⟩,⟨⟨(R u71 Z319 71),Z3877,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1030,(R u37 (R u7 Z1974 7) 37),(R Z2884 u64 64)⟩,⟨⟨Z503,Z3982,Z503,Z503⟩,Z1199,Z2259,(R (R u63 Z3236 63) u64 64)⟩,⟨⟨(R Z678 u30 30),(R Z4097 u60 60),(R Z678 u30 30),(R Z678 u30 30)⟩,(R (R Z1499 u89 89) u125 125),Z2450,Z3456⟩⟩,⟨⟨⟨Z88,Z3756,Z88,Z88⟩,(R (R Z912 u90 90) u114 114),(R u100 Z1847 100),(R u50 Z2764 50)⟩,⟨⟨(R u7 Z342 7),Z3906,(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z1099 u18 18),(R u100 Z2055 100),(R u57 Z2921 57)⟩,⟨⟨Z541,Z4007,Z541,Z541⟩,Z1223,Z2332,Z3318⟩,⟨⟨(R u7 Z716 7),Z4140,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1555,(R u57 (R u50 Z2490 50) 57),Z3519⟩⟩,⟨⟨⟨Z179,Z3786,Z179,Z179⟩,Z947,(R u37 (R Z1888 u5 5) 37),Z2799⟩,⟨⟨Z410,(R Z3933 u60 60),Z410,Z410⟩,Z1129,(R u42 Z2132 42),(R u57 Z3015 57)⟩,⟨⟨Z579,Z4046,Z579,Z579⟩,(R (R (R u26 (R Z1309 u18 18) 26) u28 28) u30 30),Z2358,Z3352⟩,⟨Z758,Z1580,Z2607,Z3575⟩⟩,⟨⟨⟨Z266,Z3829,Z266,Z266⟩,(R (R Z992 u18 18) u28 28),(R u37 Z1913 37),Z2845⟩,⟨⟨(R u26 Z457 26),Z3956,(R u26 Z457 26),(R u26 Z457 26)⟩,(R u71 Z1172 71),(R (R Z2217 u105 105) u123 123),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨Z631,Z4069,Z631,Z631⟩,(R (R (R Z1389 u89 89) u92 92) u123 123),(R u63 Z2401 63),Z3424⟩,⟨Z778,(R (R Z1631 u28 28) u64 64),Z2647,Z3644⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2267088 ok2267088)
