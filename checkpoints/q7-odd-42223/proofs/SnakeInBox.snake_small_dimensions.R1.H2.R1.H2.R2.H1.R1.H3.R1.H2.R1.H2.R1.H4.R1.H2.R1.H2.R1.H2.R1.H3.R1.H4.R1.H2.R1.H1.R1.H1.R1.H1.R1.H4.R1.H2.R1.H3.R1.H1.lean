import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1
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

theorem spliceBase {f : Nat → Bool} {depth n : Nat} {s base : Store4} (hb : Good4 f base) (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth base a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hb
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

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s2287748 : Store4 := (node (node (node (node (node (lf 155653) (lf 22542605918217) (lf 53332287348809) (lf 3227987)) (node (lf 5436088337) (lf 12953460911) (lf 436900847076114464) (lf 5436088337)) (node (lf 119307280507017) (lf 35738356211743) (lf 893005) (lf 119307280507017)) (node (lf 53330676293661) (lf 127008023060679) (lf 140203773386943) (lf 53330676293661))) (node (node (lf 11074084997) (lf 10994736874783114616866) (lf 15101272217) (lf 85772107743256)) (node (lf 5570224147) (lf 1499191) (lf 7181492323) (lf 5570224147)) (node (lf 120409073868947) (lf 106115691372719) (lf 1153052362330144976) (lf 120409073868947)) (node (lf 123705863938193) (lf 8560262142083443753096) (lf 3260675) (lf 123705863938193))) (node (node (lf 40134926082057) (lf 8707709976289488437388) (lf 6510321741) (lf 1409068)) (node (lf 1237015) (lf 106115288719529) (lf 1071984270166769830) (lf 1237015)) (node (lf 8117414157133615939732) (lf 4362584096) (lf 1040503) (lf 8117414157133615939732)) (node (lf 93469629776035) (lf 53331750363153) (lf 3211543) (lf 93469629776035))) (node (node (lf 112711552868493) (lf 1450033) (lf 69825364418591) (lf 117660227125306)) (node (lf 100615985488019) (lf 104466222637226) (lf 128108608430249) (lf 100615985488019)) (node (lf 12819112095) (lf 9445602264933595480224) (lf 8523833403) (lf 12819112095)) (node (lf 30239724216359) (lf 1761367) (lf 3326257) (lf 30239724216359)))) (node (node (node (lf 1204357) (lf 468400752277372936) (lf 5973401625) (lf 3244383)) (node (lf 10805715081) (lf 106114751766673) (lf 123710025113761) (lf 10805715081)) (node (lf 7969822186296669536392) (lf 34638576148527) (lf 15906480301) (lf 7969822186296669536392)) (node (lf 53330676293649) (lf 1646665) (lf 1153061708313116862) (lf 53330676293649))) (node (node (lf 13221601413) (lf 102815948431523) (lf 6376104027) (lf 109961363914776)) (node (lf 84672462880915) (lf 279253416822489110) (lf 59380608024612) (lf 84672462880915)) (node (lf 1286173) (lf 140200686117023) (lf 1153052362061512880) (lf 1286173)) (node (lf 123708011454617) (lf 1925339) (lf 3178761) (lf 123708011454617))) (node (node (lf 92919001325701) (lf 4228259887) (lf 15101305051) (lf 123156845821996)) (node (lf 47830836387863) (lf 105565532897448) (lf 860263) (lf 47830836387863)) (node (lf 2214846491) (lf 106115691421873) (lf 8523800679) (lf 2214846491)) (node (lf 3020202019) (lf 15101206733) (lf 3244315) (lf 3020202019))) (node (node (lf 918828892453707908) (lf 35737416605737) (lf 123710025195735) (lf 126456722931776)) (node (lf 963870386419851410) (lf 104466155389082) (lf 7449976939) (lf 963870386419851410)) (node (lf 12819095703) (lf 5167980613) (lf 999516) (lf 12819095703)) (node (lf 10846928735012546469922) (lf 4353854988144777773126) (lf 3227973) (lf 10846928735012546469922)))) (node (node (node (lf 1089541) (lf 128105521160329) (lf 5973286937) (lf 3211631)) (node (lf 14027202705) (lf 12953460905) (lf 8302034753247350751392) (lf 14027202705)) (node (lf 32437539397651) (lf 69823216705567) (lf 1648378493627318318) (lf 32437539397651)) (node (lf 123705863954589) (lf 3837319124235667931144) (lf 141304358772929) (lf 123705863954589))) (node (node (lf 1122313) (lf 59926672416811) (lf 6376087635) (lf 1277980)) (node (lf 1243008891726479364) (lf 531458844581478422) (lf 61029808365639) (lf 1243008891726479364)) (node (lf 414348759850500116) (lf 140200551866543) (lf 974899) (lf 414348759850500116)) (node (lf 2617548835) (lf 6241755205) (lf 3211535) (lf 2617548835))) (node (node (lf 110512261177481) (lf 7449600047) (lf 14832738461) (lf 1638472)) (node (lf 10256632915856673923090) (lf 279255615845777434) (lf 7047274537) (lf 10256632915856673923090)) (node (lf 2080595991) (lf 141300197744817) (lf 7986798647) (lf 2080595991)) (node (lf 3020201989) (lf 14027399313) (lf 3211559) (lf 3020201989))) (node (node (lf 1433759) (lf 11215908654132681343016) (lf 140202833862815) (lf 139651399532616)) (node (lf 396330512580509704) (lf 106115557073053) (lf 7449960491) (lf 396330512580509704)) (node (lf 35736342749213) (lf 13490495621) (lf 69827243663423) (lf 35736342749213)) (node (lf 100617059377319) (lf 122610110881991) (lf 3162443) (lf 100617059377319)))) (node (node (node (lf 2483200005) (lf 8560118009301034123400) (lf 123709622509769) (lf 3342703)) (node (lf 1812111379) (lf 3691405347) (lf 9445746396616225063072) (lf 1812111379)) (node (lf 102815008792731) (lf 106115691405495) (lf 17114718439) (lf 102815008792731)) (node (lf 88521223381137) (lf 8560262142083443769540) (lf 3187075) (lf 88521223381137))) (node (node (lf 40134925950981) (lf 130304812884109) (lf 122060556427418) (lf 117658213859356)) (node (lf 86321931657349) (lf 104465954168982) (lf 4353900032388126785574) (lf 86321931657349)) (node (lf 121506572230797) (lf 9371810785588751483038) (lf 811091) (lf 121506572230797)) (node (lf 3615787041520735256611) (lf 8707854109071898083468) (lf 3326223) (lf 3615787041520735256611))) (node (node (lf 9887797121271134789636) (lf 16040452267) (lf 69825498701911) (lf 2080894)) (node (lf 118207768879251) (lf 549471593488007194) (lf 7047028777) (lf 118207768879251)) (node (lf 6375596055) (lf 141300197728433) (lf 1007707) (lf 6375596055)) (node (lf 92370051022980) (lf 1522266157846519826) (lf 3195179) (lf 92370051022980))) (node (node (lf 2214731785) (lf 106114751783085) (lf 53332690051153) (lf 139653010145376)) (node (lf 84122774184073) (lf 35738356244527) (lf 1941613) (lf 84122774184073)) (node (lf 18143888220177) (lf 56630687899719) (lf 572024230804963390) (lf 18143888220177)) (node (lf 127005875364007) (lf 122060287959190) (lf 3293515) (lf 127005875364007))))) (node (node (node (node (lf 286725) (lf 26940786647049) (lf 6510288983) (lf 3277139)) (node (lf 5436219409) (lf 106114751766697) (lf 436900846807679008) (lf 5436219409)) (node (lf 6789122479188201341064) (lf 69823350956087) (lf 892973) (lf 6789122479188201341064)) (node (lf 35736342700049) (lf 14362935495) (lf 140754603065566) (lf 35736342700049))) (node (node (lf 13221568645) (lf 96218878664867) (lf 14564270233) (lf 92369177608216)) (node (lf 5570256915) (lf 34638307680279) (lf 6913024035) (lf 5570256915)) (node (lf 981871590655615122) (lf 106115691372703) (lf 1153052362330144944) (lf 981871590655615122)) (node (lf 123708011454621) (lf 876635) (lf 3285391) (lf 123708011454621))) (node (node (lf 9740061028098951421956) (lf 1433647) (lf 6510321693) (lf 102266124582956)) (node (lf 30238247673875) (lf 106115288719513) (lf 127558852591782) (lf 30238247673875)) (node (lf 8117414157133615939724) (lf 35738289045536) (lf 974951) (lf 8117414157133615939724)) (node (lf 1351717) (lf 1513254010118275088) (lf 3227927) (lf 1351717))) (node (node (lf 95118293049477) (lf 26941189365801) (lf 12913153249393756520478) (lf 126456320278586)) (node (lf 118209782145171) (lf 104466222637210) (lf 15638012073) (lf 118209782145171)) (node (lf 14966595743) (lf 9445602264933327044768) (lf 8255266875) (lf 14966595743)) (node (lf 56628003282983) (lf 52232641470535) (lf 3277119) (lf 56628003282983)))) (node (node (node (lf 1335429) (lf 468400752277356552) (lf 6510288969) (lf 3277151)) (node (lf 14026940553) (lf 12953460909) (lf 141302345490593) (lf 14026940553)) (node (lf 7969822190145161576584) (lf 34638576148511) (lf 1957999) (lf 7969822190145161576584)) (node (lf 87045020344130017658339344) (lf 44535120453701) (lf 140203706269886) (lf 87045020344130017658339344))) (node (node (lf 11074183301) (lf 129205167038635) (lf 6241869907) (lf 117657945423896)) (node (lf 1220629) (lf 531458844581576742) (lf 57181181870116) (lf 1220629)) (node (lf 51129505521691) (lf 105015911309487) (lf 1153051262549885104) (lf 51129505521691)) (node (lf 123708011454609) (lf 15705260236) (lf 3178765) (lf 123708011454609))) (node (node (lf 110511187370117) (lf 7449485359) (lf 14832853149) (lf 1490998)) (node (lf 47832447000599) (lf 105565532897432) (lf 7047274569) (lf 47832447000599)) (node (lf 2214846487) (lf 141300197744829) (lf 8523800663) (lf 2214846487)) (node (lf 24741763391493) (lf 14027432081) (lf 3326235) (lf 24741763391493))) (node (node (lf 253969) (lf 26941055115281) (lf 140202833862875) (lf 139650862661696)) (node (lf 1253401) (lf 106115557187757) (lf 7315742763) (lf 1253401)) (node (lf 14966579351) (lf 4899512325) (lf 8188166236) (lf 14966579351)) (node (lf 10847144907794660253730) (lf 4353854988144777773078) (lf 3211591) (lf 10847144907794660253730)))) (node (node (node (lf 2483101701) (lf 6789194545579406164104) (lf 15101272279) (lf 3244399)) (node (lf 7674638256168252833928) (lf 11879653521) (lf 9445746397716005191840) (lf 7674638256168252833928)) (node (lf 10404368998033204142098) (lf 69823216672815) (lf 1648386740300103726) (lf 10404368998033204142098)) (node (lf 106113677910169) (lf 3837319128084159971336) (lf 17248821441) (lf 106113677910169))) (node (node (lf 13745036271621) (lf 103915460059277) (lf 8255168603) (lf 102265050841116)) (node (lf 86321931657363) (lf 105015642742935) (lf 61029808136231) (lf 86321931657363)) (node (lf 414348759850500108) (lf 140200551866527) (lf 1007715) (lf 414348759850500108)) (node (lf 3422855203) (lf 7315628109) (lf 3244303) (lf 3422855203))) (node (node (lf 110512261243017) (lf 12819243183) (lf 1826911) (lf 1753174)) (node (lf 10256777044239291965458) (lf 549473243359494186) (lf 57731273269289) (lf 10256777044239291965458)) (node (lf 4228112411) (lf 141300197744801) (lf 7986667575) (lf 4228112411)) (node (lf 10773096719422698307588) (lf 15101206673) (lf 3227943) (lf 10773096719422698307588))) (node (node (lf 11678236816) (lf 11215841098488869093392) (lf 1144037465621479582) (lf 123159664394326)) (node (lf 396334361072549896) (lf 103916332482716) (lf 4501501009324950700074) (lf 396334361072549896)) (node (lf 35736342749209) (lf 13758931077) (lf 69826438225983) (lf 35736342749209)) (node (lf 127005338443943) (lf 122610110881943) (lf 3195211) (lf 127005338443943)))) (node (node (node (lf 4630683653) (lf 8560118009301034107016) (lf 123709622509721) (lf 3252619)) (node (lf 5570207763) (lf 3691405331) (lf 843875) (lf 5570207763)) (node (lf 102814874558611) (lf 106115691405487) (lf 16040911023) (lf 102814874558611)) (node (lf 106113677893785) (lf 7969930299079227113608) (lf 3195139) (lf 106113677893785))) (node (node (lf 22541666230281) (lf 6936768500368374268044) (lf 1810525) (lf 126454307012636)) (node (lf 10537345173) (lf 101167352037526) (lf 4353927054535982366758) (lf 10537345173)) (node (lf 121508719730837) (lf 9371810785588483047582) (lf 811059) (lf 121508719730837)) (node (lf 11208532131) (lf 1712209) (lf 3195157) (lf 11208532131))) (node (node (lf 86321394720901) (lf 12819226791) (lf 53332690001951) (lf 109963377180726)) (node (lf 100615985504407) (lf 4501284809600976371738) (lf 7047028777) (lf 100615985504407)) (node (lf 6375858207) (lf 7121298999747529801888) (lf 1007675) (lf 6375858207)) (node (lf 1368103) (lf 1810649) (lf 3309867) (lf 1368103))) (node (node (lf 3288473609) (lf 11879702701) (lf 53332690051105) (lf 3288473609)) (node (lf 101715094462613) (lf 35738356244511) (lf 893035) (lf 101715094462613)) (node (lf 35736342732825) (lf 179226167279687) (lf 572024230268092478) (lf 35736342732825)) (node (lf 1035923583082487970) (lf 118761685827734) (lf 3342667) (lf 1035923583082487970))))) (node (node (node (node (lf 286739) (lf 468400752277372964) (lf 53332287348761) (lf 3277149)) (node (lf 2951695242168969035784) (lf 97318390276241) (lf 436899747296051232) (lf 2951695242168969035784)) (node (lf 7969714099905612644488) (lf 69823350956079) (lf 7315497005) (lf 7969714099905612644488)) (node (lf 53328528744465) (lf 15436677319) (lf 140754603065534) (lf 53328528744465))) (node (node (lf 10000375941) (lf 102816082665643) (lf 123709622395033) (lf 1245208)) (node (lf 10134659219) (lf 30239992635415) (lf 7315431461) (lf 10134659219)) (node (lf 981886983952629915) (lf 140200686117047) (lf 1071986469257216176) (lf 981886983952629915)) (node (lf 106113677861009) (lf 181426532859980) (lf 3326211) (lf 106113677861009))) (node (node (lf 84122371432581) (lf 3288719403) (lf 6241755165) (lf 109962706092076)) (node (lf 47830433718291) (lf 101717107875993) (lf 130857387475110) (lf 47830433718291)) (node (lf 8117414155484147122316) (lf 35738289045536) (lf 974935) (lf 8117414155484147122316)) (node (lf 24741763391523) (lf 1513262256791060496) (lf 3277079) (lf 24741763391523))) (node (node (lf 112711552966797) (lf 35737416622125) (lf 12913288357932669026334) (lf 109964048269376)) (node (lf 118209782210711) (lf 855787295844155546) (lf 128108541313192) (lf 118209782210711)) (node (lf 10671579287) (lf 9445602263833815416992) (lf 8188166236) (lf 10671579287)) (node (lf 56628540153895) (lf 47834326425623) (lf 3350935) (lf 56628540153895)))) (node (node (node (lf 1335443) (lf 128104447402149) (lf 53332287234073) (lf 3318163)) (node (lf 11879587985) (lf 11879686289) (lf 141302345441441) (lf 11879587985)) (node (lf 7969822190145161560200) (lf 69823216705591) (lf 69826438324327) (lf 7969822190145161560200)) (node (lf 88521357631641) (lf 40136939708425) (lf 17249067233) (lf 88521357631641))) (node (node (lf 13221798021) (lf 1053944579064422562) (lf 8255152219) (lf 123155503644696)) (node (lf 15944596496403) (lf 531458844581576726) (lf 59380607778852) (lf 15944596496403)) (node (lf 51129237069845) (lf 105015911309471) (lf 1007735) (lf 51129237069845)) (node (lf 7084274890716363292816) (lf 6241787981) (lf 3326221) (lf 7084274890716363292816))) (node (node (lf 92919001391241) (lf 4228243495) (lf 15101305037) (lf 1523770)) (node (lf 47832446984211) (lf 101717040758936) (lf 7047274537) (lf 47832446984211)) (node (lf 4228128799) (lf 106115691389105) (lf 8523800631) (lf 4228128799)) (node (lf 3020234789) (lf 15101206729) (lf 3178785) (lf 3020234789))) (node (node (lf 148437157003280) (lf 35737416605713) (lf 140202833862871) (lf 117661166649416)) (node (lf 18143619768329) (lf 106115557187741) (lf 7449960547) (lf 18143619768329)) (node (lf 14966841503) (lf 1459208065542299652) (lf 884828) (lf 14966841503)) (node (lf 100616656707747) (lf 4353827965996922093590) (lf 3227975) (lf 100616656707747)))) (node (node (node (lf 4630585349) (lf 8560118009301034123428) (lf 14564384969) (lf 3285391)) (node (lf 1204243) (lf 12953460881) (lf 9445746397716005126304) (lf 1204243)) (node (lf 10404369013426501148690) (lf 69823216672799) (lf 16040943847) (lf 10404369013426501148690)) (node (lf 123705863954585) (lf 3837319128084159954952) (lf 141304291655872) (lf 123705863954585))) (node (node (lf 22541666164741) (lf 130304812884133) (lf 14967087323) (lf 105563585773596)) (node (lf 10268876947) (lf 855785096552431766) (lf 4353927054535982596166) (lf 10268876947)) (node (lf 414348759850450956) (lf 140200551833775) (lf 1007699) (lf 414348759850450956)) (node (lf 2886000675) (lf 13758931085) (lf 3260687) (lf 2886000675))) (node (node (lf 900812294115631236) (lf 11745452199) (lf 53332690034775) (lf 1835104)) (node (lf 87421443301523) (lf 549473243359494170) (lf 860233) (lf 87421443301523)) (node (lf 6375596059) (lf 106115557171361) (lf 1040507) (lf 6375596059)) (node (lf 95119098552483) (lf 6107619411) (lf 3309863) (lf 95119098552483))) (node (node (lf 1187857) (lf 11215908654132681342992) (lf 1144036915530088606) (lf 126458199326806)) (node (lf 396334361072533512) (lf 1564735) (lf 16040960235) (lf 396334361072533512)) (node (lf 53328528793625) (lf 112163609419908) (lf 572024230805094494) (lf 53328528793625)) (node (lf 127005875314855) (lf 122609976533143) (lf 3244363) (lf 127005875314855)))) (node (node (node (lf 4630814725) (lf 32438613270563) (lf 119311441666201) (lf 3187075)) (node (lf 1812127763) (lf 3959840803) (lf 876643) (lf 1812127763)) (node (lf 120409073885339) (lf 106115691405471) (lf 17114718383) (lf 120409073885339)) (node (lf 123705863938201) (lf 8560262138234951729288) (lf 3227907) (lf 123705863938201))) (node (node (lf 40133852274697) (lf 8707709976289488486564) (lf 6510321755) (lf 139648446742556)) (node (lf 10268876933) (lf 855785096552431766) (lf 130857454854342) (lf 10268876933)) (node (lf 6936696433977169445004) (lf 1581121) (lf 679987) (lf 6936696433977169445004)) (node (lf 11476967587) (lf 53331750395977) (lf 3227925) (lf 11476967587))) (node (node (lf 95117487743109) (lf 16040583343) (lf 69825498701855) (lf 117659958689846)) (node (lf 118208171548823) (lf 105016045559963) (lf 15638257865) (lf 118208171548823)) (node (lf 3468267126628559306774) (lf 9445602264933595545776) (lf 8523833451) (lf 3468267126628559306774)) (node (lf 30239321546787) (lf 1810629) (lf 3178801) (lf 30239321546787))) (node (node (lf 5435957257) (lf 106114751783081) (lf 436900847076180048) (lf 5435957257)) (node (lf 88520954929289) (lf 69823350956091) (lf 7315742765) (lf 88520954929289)) (node (lf 53328528777241) (lf 179227241021511) (lf 572022031244836926) (lf 53328528777241)) (node (lf 1035927981531652258) (lf 122060220711062) (lf 3178833) (lf 1035927981531652258))))) (node (node (node (node (lf 141839281831940) (lf 468396903785332744) (lf 5973401673) (lf 3211615)) (node (lf 10805715085) (lf 11879686313) (lf 123710025212113) (lf 10805715085)) (node (lf 7969822190145161576596) (lf 69823350956063) (lf 15906726061) (lf 7969822190145161576596)) (node (lf 53330676293657) (lf 15436792007) (lf 140754602934462) (lf 53330676293657))) (node (node (lf 11074117765) (lf 129204361732267) (lf 1794139) (lf 102264782405656)) (node (lf 10403111059) (lf 34638307581975) (lf 59380608024644) (lf 10403111059)) (node (lf 981886983952621714) (lf 140200686117039) (lf 1153052362329948336) (lf 981886983952621714)) (node (lf 123705863905425) (lf 1794253) (lf 3350935) (lf 123705863905425))) (node (node (lf 92918464454789) (lf 3288719399) (lf 12839366271999406604316) (lf 117659287601196)) (node (lf 30238650343447) (lf 106115288604825) (lf 1908841) (lf 30238650343447)) (node (lf 8117414157133615890572) (lf 4362469408) (lf 974903) (lf 8117414157133615890572)) (node (lf 2751766563) (lf 114912724066449) (lf 3195163) (lf 2751766563))) (node (node (lf 918820095555379332) (lf 35737416622121) (lf 12913288357382577635358) (lf 117660629778496)) (node (lf 963857191877664914) (lf 103366643761306) (lf 1925227) (lf 963857191877664914)) (node (lf 12819095707) (lf 1613893) (lf 999532) (lf 12819095707)) (node (lf 56628540203047) (lf 52232641372183) (lf 3178821) (lf 56628540203047)))) (node (node (node (lf 10872832132) (lf 128104984289445) (lf 6510288921) (lf 3342687)) (node (lf 14027071633) (lf 106114751733905) (lf 9445746397716005191888) (lf 14027071633)) (node (lf 1269787) (lf 69823216705583) (lf 69826438291503) (lf 1269787)) (node (lf 106113677910173) (lf 3837319128084159971396) (lf 17249067201) (lf 106113677910173))) (node (node (lf 7231862348606289805445) (lf 1417261) (lf 6241869851) (lf 139648178307096)) (node (lf 15944596496389) (lf 531454995955236886) (lf 1892455) (lf 15944596496389)) (node (lf 51129505521685) (lf 140200551866551) (lf 974947) (lf 51129505521685)) (node (lf 1335331) (lf 7315529805) (lf 3162383) (lf 1335331))) (node (node (lf 110511187435657) (lf 7449468967) (lf 15101304989) (lf 1572928)) (node (lf 47832447049751) (lf 105565532782744) (lf 7047274569) (lf 47832447049751)) (node (lf 6375612447) (lf 141300197744825) (lf 7986798679) (lf 6375612447)) (node (lf 2751766533) (lf 123709085524113) (lf 3326245) (lf 2751766533))) (node (node (lf 1433745) (lf 35737416572945) (lf 123710025162911) (lf 123158724870216)) (node (lf 396334361072549908) (lf 103916399599773) (lf 8255299691) (lf 396334361072549908)) (node (lf 1318945) (lf 13758963909) (lf 2089087) (lf 1318945)) (node (lf 127004935774371) (lf 4353854988144777674774) (lf 3342663) (lf 127004935774371)))) (node (node (node (lf 1409392645) (lf 8560081976655523119240) (lf 14564384921) (lf 3309935)) (node (lf 1543675923) (lf 3959873587) (lf 9445746397715736690848) (lf 1543675923)) (node (lf 87421711769747) (lf 96114251522628260181950494) (lf 17114718443) (lf 87421711769747)) (node (lf 123708011454623) (lf 114912455598217) (lf 3162371) (lf 123708011454623))) (node (node (lf 40133852209157) (lf 130303739076749) (lf 14967070875) (lf 109961632350236)) (node (lf 10537312403) (lf 104465954168998) (lf 4353927054535982596134) (lf 10537312403)) (node (lf 88521223397517) (lf 140200551833759) (lf 1007667) (lf 88521223397517)) (node (lf 3422871587) (lf 14832738445) (lf 3293455) (lf 3422871587))) (node (node (lf 9887797121270329483268) (lf 12819226795) (lf 69825498701915) (lf 1884262)) (node (lf 100615582834835) (lf 549473243359428634) (lf 860201) (lf 100615582834835)) (node (lf 4228112407) (lf 106115557105825) (lf 1007723) (lf 4228112407)) (node (lf 95119098552453) (lf 5839151123) (lf 3326247) (lf 95119098552453))) (node (node (lf 3288473613) (lf 97318524526761) (lf 1843297) (lf 139652339056726)) (node (lf 88520954929301) (lf 35738356244535) (lf 130857723322538) (lf 88520954929301)) (node (lf 53330676293663) (lf 1630279) (lf 572024230805094462) (lf 53330676293663)) (node (lf 127005875298467) (lf 122060287959238) (lf 3260747) (lf 127005875298467)))) (node (node (node (lf 10000343173) (lf 58827831877675) (lf 15101272265) (lf 3219847)) (node (lf 3422740499) (lf 3959840787) (lf 811043) (lf 3422740499)) (node (lf 102815008776339) (lf 140200686117051) (lf 17248886993) (lf 102815008776339)) (node (lf 106113677893777) (lf 8560262142083443769480) (lf 3252619) (lf 106113677893777))) (node (node (lf 40134926016521) (lf 8707709976289488486540) (lf 6241869853) (lf 1376296)) (node (lf 10537312389) (lf 104465886920854) (lf 130857454854310) (lf 10537312389)) (node (lf 8117288054694580748428) (lf 4362584112) (lf 549504032302579762) (lf 8117288054694580748428)) (node (lf 11476983971) (lf 53331750395921) (lf 3277077) (lf 11476983971))) (node (node (lf 95118293082253) (lf 8781505959783715651750) (lf 69825364451415) (lf 109963645616186)) (node (lf 118209782161559) (lf 105015911211163) (lf 15638257833) (lf 118209782161559)) (node (lf 10805829783) (lf 9445602264933595545760) (lf 8523833435) (lf 10805829783)) (node (lf 56627600613411) (lf 120960776175764) (lf 3309873) (lf 56627600613411))) (node (node (lf 3288604689) (lf 11879702697) (lf 436900847076180000) (lf 3288604689)) (node (lf 119307817394327) (lf 35738356211759) (lf 7315742765) (lf 119307817394327)) (node (lf 35736342732817) (lf 179227241136199) (lf 141304358756543) (lf 35736342732817)) (node (lf 1384489) (lf 1777753) (lf 3342673) (lf 1384489))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x19ee201840f0c55 0x19be33984070cdd 0x19bc201840b0cd9 0xfac29e82ac8cdf) (w 0x137c0fa82188cfb 0x16bc30e85dc8cff 0x159a340c06d04e6 0x169c2d246838ab6)) (q (w 0x186c2fa45a5800e 0x1a1600383a50b3a 0x1c2cec59f0b39 0x166c30f85b08b3f) (w 0x12a2343c00700da 0x1a2e24d8689839a 0xd02346c1810681 0x6f4116468f830e))) (q (q (w 0xaaa0dec241047e 0x67c039469183ca 0x1a56221847e8d27 0x169e03685a70b71) (w 0x10ec2b645b98bde 0x14ec15745ef89f2 0x19b234bc551096e 0x114c2ba466d8812)) (q (w 0x1a6e0bd83468d33 0xe942d8861f0be5 0xc342bc469d80da 0x1a8614885288d3f) (w 0x1a8e24d84c90955 0x1762352c2c70c9d 0x2d408445d98c3e 0x187c2e346a78846)))) (q (q (q (w 0x1aa613e80728b8f 0x1aae13e81f10431 0x1ca356c3210569 0x94e12986af82c2) (w 0x1ca356c1f10d59 0x7b415d431d863a 0x1ace2ad85688d63 0x155435ac5030acd)) (q (w 0x1ae61c083fa8d6f 0x1ca35dc4e30ca1 0x7c403946bd84ae 0x8640dd821a8d7f) (w 0xc9c19480728d83 0x1b16281856c8d87 0x1b1e0f8832b0569 0x1af2364c32f0571))) (q (q (w 0x58617182e702c2 0xc7235ec4590af1 0x8a4173431d8636 0x19ae186866a8d97) (w 0x1b36198833300e5 0xe92367c32b05c1 0x89436746d18be6 0x46419682e28d9f)) (q (w 0xab2367c6cf00e6 0x1b3a369c54d061a 0x14dc2bc46d580be 0x14b42bd46d78a62) (w 0x1f41c7457b8afa 0x6c40f4457d8722 0x15542b342018402 0xe1c27083828db3))))) (q (q (q (q (w 0x1b6e24d84a889c3 0x16662cc85f10749 0x1ca2f8c3d100e5 0xe7236ec2950502) (w 0x130a025c04b06e2 0x9fc039439d83ea 0x1b7e0b7834084ff 0x178a370c0db00e5)) (q (w 0x1b418b85b50c2a 0xa3c1638362862f 0x134c10345e3834a 0x14cc2b346e383ca) (w 0xca434946e58952 0x1a4e178835d06ca 0xaea348c5510d21 0x14cc25446e781be))) (q (q (w 0x104407846e98ad6 0x59409340f18082 0x78418482aa8dd7 0x1bbe0ed84b88ddb) (w 0x168e1d285a30bed 0x72c10545f78c0a 0x1bc60f682b68c0b 0xae207ec0fd0425)) (q (w 0x10407a46f3858a 0x1bde17a82b68deb 0x1baa37cc0df0571 0x37c1fd46eb814e) (w 0x1bf60bd83408df7 0xaea2fac5f50749 0x6041a346ff81c6 0x1c0e0fa82b68e03)))) (q (q (q (w 0xd1a06cc0d90151 0x126c25a470584d2 0x16c62d8806c8e0f 0x9e6144827900e5) (w 0xab2384c3790971 0x1a1a385c0cb0aa6 0x1592386c0c70186 0x156c35a470f8ab6)) (q (w 0xae412d86ae8d6b 0xf041c946af8576 0x13d627a85288e23 0x15a22fdc5fb0749) (w 0x1c562ad87138886 0x17a2356c2c10d59 0x165c00345e98c36 0x6640a345978c3a))) (q (q (w 0x15e236ac6cf0daa 0x11541f447178aaa 0x14410c445587aa 0x146c25f40518526) (w 0x8a40e0471983e6 0x754114823a8e37 0x30422983f88e3b 0x1c862aa85688e3f)) (q (w 0x1ca391c04d0125 0x1aa219bc335066e 0xc8403946a9851e 0x142c34c47258646) (w 0x1ca621a83f68e4f 0x1cae17a850b0aed 0x1afa396c1f1056d 0x1cbe15c82b701b6)))))) (q (q (q (q (q (w 0x14a2398c43b0e41 0xd82399c4dd0a32 0x1424293473585ea 0x15142a3865c8e6f) (w 0x16d630a85b48cbb 0x62c2d7861d0b99 0x117c34e418b80da 0x8ac17045cd88c2)) (q (w 0x1cee21d86b28e73 0x4341db802500d1 0x18421dbc04d0e46 0xe9428885f30c3e) (w 0x1cf622985788be7 0x44c003859d0b91 0x1cfe08982d88b3b 0x9ee146827b00e5))) (q (q (w 0x123a3a0c28500e5 0x1d0e23683cd0832 0x15923a2c0e30571 0x23412947478aaa) (w 0x94e0f28206811b 0x1a3a4c0470425 0x7cc12f459b8b36 0x16d62da806c83e7)) (q (w 0x12da25ec3810979 0x163c1b1474b8936 0x137c38c474d864a 0x1aae16086aa8e33) (w 0x1b6a369c2970da5 0x108c02546db8992 0x14627180508097 0x1cba345c4cd0d15)))) (q (q (q (w 0xbbc36a472f858a 0x1e2d080068dab 0x1b22d0c5b300d9 0x16dc03645af8b5e) (w 0xe962fc83a480db 0xf622d9c60307b1 0x18742d743d98c02 0x16de30f85ba8b5f)) (q (w 0x1b422cdc61f0b35 0x186c2f645bb8c3e 0x16f630d85bc8bdb 0x174a2e1c61b0b85) (w 0x186c1ec45d38c36 0x1e30a800687b3 0xe92036c60d00d9 0x17942d643a58c1a))) (q (q (w 0x172e2f285ca8b5b 0x175a2e7c5e50b9d 0x17942f045d78bca 0x179617786ce8bc3) (w 0x3a2fcc5070755 0x105c07441218242 0x2a2300c10d0206 0x14fa06ac0d5023e)) (q (w 0x168c2d985a5093e 0x47e22b84590bf6 0x3622d2c0470125 0x104431540d9816a) (w 0x19b43144603880e 0x102431646038c06 0xae2306c67b0ce6 0xb0c1ad827901b6))))) (q (q (q (q (w 0x1ca30ac31905d6 0x40c363861b809a 0x187605a80d701aa 0x3a60b280a701d1) (w 0x4c622181810261 0x82a30fc54d0555 0x16e41bf462d839a 0x7740e282068b73)) (q (w 0x19ee0ee870c8cdb 0x161a2e4c5c90225 0x78433d46c788a6 0x1b3e134833e8cf7) (w 0x1b4603686170a21 0x81a307c5cb0c1d 0x117434e474f806a 0x126c25c475188ae))) (q (q (w 0x15440f284cd0ea7 0x16842f6837c8eab 0x1af62a586bc8eaf 0xaec0b480a501cd) (w 0xbf435e40a5856e 0xc1c2d041698ac2 0xbf437e4759860a 0xc4618885788eb7)) (q (w 0xd3e15d834f057d 0xc423aec1db0e95 0x15e23afc56108ba 0xc423b0c14d029e) (w 0xd12188c56102b2 0x3ba3b1c26f0306 0xc462b087610622 0xcfa3b2c60708c5)))) (q (q (q (w 0xd0217cc26705f2 0x1da60b9876785f6 0x81a3b5c4a30971 0x4c104476d8082) (w 0x60c07a476f840a 0x71c25447718076 0xc5418985b08ee7 0x1dde2a3864a8eeb)) (q (w 0x3d23bcc187068d 0xab20bcc03b02f2 0x5cc1a0477b8616 0xd40e7820a8efb) (w 0xaac33d82ac8eff 0x7140ee82048cf7 0x167c01a8604838b 0x127c3b94605838a))) (q (q (w 0x1e0602083928ee7 0xd1a223c5f7088d 0x9d22fbc26f0306 0xc3416d47838bbe) (w 0x1e1e18685768f0b 0x15043c4c2fd0e2d 0x1e3614b86908f17 0x1e123c7c0d301e5)) (q (w 0x7dc25f4785852e 0x99c182833e8f23 0x1e5615382088f27 0x1e5e2fa849f0b3d) (w 0x12e23ccc5170b05 0x31c3bd479b8a72 0xa5c376477b852e 0x1e7612585f28ddb))))))) (q (q (q (q (q (q (w 0x8120a4c14905a9 0x14423cfc24f0496 0xd022ecc5d90c22 0x1a220a4c2fb0292) (w 0x106424c47a1893a 0x19e43388677079a 0x1e8e28585748cf3 0xc2618583090b41)) (q (w 0x1902276c4ed0a7d 0x1e9e31887a585e2 0x13ac08985cb0bf5 0x1a22089c2d305aa) (w 0x11642ba44eb8a06 0xbc41b045cb8a96 0x15342bc46898516 0x11b41fb47a98606))) (q (q (w 0xa341e587368f57 0xa6414d859a851b 0x32406286868797 0xf541eb86848e6f) (w 0x1e8627e87a08f5b 0xadc15c81f90dc1 0x15da0fcc2c30e4a 0x17b42fa47af8a6e)) (q (w 0x9fa3d9c37b0f63 0x5dc1a0427f8526 0xe523dbc3010f6b 0xde425a47b98082) (w 0x1ef61bb83ee8f77 0x1014385853d07d5 0x157c2ba44058196 0x1f0629c84b48f7f)))) (q (q (q (w 0x1f0e2ae855f0d39 0xfda3e2c1f7057d 0x170c06847c788a6 0x5f60be86948f93) (w 0x1f2e18283070d39 0xd1a3e6c533094d 0x1a723e7c26f0312 0x1edc17f87d18312)) (q (w 0x17d23e9c33f068e 0x15a42b383b3087a 0x1f5e2ac85688fab 0x1e5407947d9887a) (w 0x1f6e06580f28f2b 0xfea3eec53d07d9 0xabc25c80c106ee 0x7840ee86868fbf))) (q (q (w 0x1a1e1bc83ee83c3 0x156434e850504e5 0x17742b4856d0aae 0x13fc2b347e18b5e) (w 0x9ce13987e38aae 0x1f8421e84410bf6 0xc042d385af0bba 0xa1c29145dd85fe)) (q (w 0x1f863cd83e88a47 0x1f603e80790905 0x14642c1816d0b09 0x11b42c6858282db) (w 0x1f363e685668fcb 0x17c6399816d0be1 0x1ca399c41507ed 0x145425f47e7831e))))) (q (q (q (q (w 0x12f628a84bc8fd3 0x8b23f3c19f0fcd 0x8b6120823b0a0e 0x92e1258247096d) (w 0x1fae086815f0211 0x1fb616280db0215 0x165e2cb85e706d9 0xfea3ebc43f0fad)) (q (w 0x1a9a3f7c0df082e 0x36c15e47f181ae 0x9f43928073057b 0x1fce163828f851e) (w 0x159a3cbc49d0f2d 0x7023fac55709f6 0x1c4a12dc25704b6 0x340ec47138aaa))) (q (q (w 0x7c08547f78012 0x15408547f9820e 0x1ff60fb82ba8ff7 0x1ffe05d842307bd) (w 0x1612073c16501cd 0x15da400c3270a3a 0x200e2a483050a1e 0xfb2073c0a701cd)) (q (w 0x75c10d479b8f36 0x862402c285008e 0xada010c2150042 0x1f9a403c1f1066a) (w 0x1f9e1b2835d064e 0x1a12404c5550ae9 0x1f52405c36906d6 0x126c38447d58fea)))) (q (q (q (w 0x62424247098996 0x38c1fe480d8782 0x87e10f84f2901f 0xada279c4cb0ea5) (w 0x3a408c1f10656 0x1eca409c0bf016e 0x1d223d9c45908ae 0x1f041f6474983ae)) (q (w 0xfd41f9839a8f83 0x112422683aa8737 0xfd617b878c87e7 0xb823c6c22b05cd) (w 0x6fc0fd4815844a 0x35605a80d4837f 0x20020fdc4dd0979 0xa143a444bd8b1e))) (q (q (w 0x1d262a787c0850b 0x101230ec2c50c39 0x154c33e44058aa6 0xf420687108cfb) (w 0xb1c02681028f83 0x141c28a84f69003 0x136431645158456 0x18b60ea871a89b3)) (q (w 0x15a4280843d0d39 0x1c6e2aa87f50db2 0x205e28084410ad9 0x34a40cc4cd09d5) (w 0x206e07980f5012e 0x185a40ec11d05c5 0x9442ba461780da 0xbd438b481f8af2)))))) (q (q (q (q (q (w 0x8fc28485f89043 0xbbc08e86ca8bf3 0x187e186861e8d97 0x159a388c03f0e21) (w 0x8dc27b452d8a5a 0x179419d825b04ba 0xc7436682e702ce 0xbbc032805f0756)) (q (w 0x1af211bc2290d96 0x9ec2fc425b8aaa 0xb9c0b382370d96 0x8de11482ef05c2) (w 0x8ec27c81c30951 0x7bc316423b847e 0x17e61d885f28bcb 0xaaa316c71f0af1))) (q (q (w 0x194a297c53b0a5e 0x3ec15b454b8a96 0xaa207dc1f70f8a 0x187a154c2b10a62) (w 0x30c15742b1852e 0x15bc19d461f8536 0x1b2e136869c8677 0xfda38fc1c30db5)) (q (w 0xf9425c47c5882e 0x209628186da9047 0xaea413c0830d39 0x3041f7482981ae) (w 0x20b6066859a9057 0xcfa417c37907d1 0x32c3a4483185ee 0x20d606082ba9067)))) (q (q (q (w 0x120a41bc2fd0681 0x86241cc47f075a 0xf7a048c08b0122 0x75c10b8023003e) (w 0x12142148466803f 0x76c17a82b49077 0x20fe0ab80f2907b 0x1f92420c0c101e5)) (q (w 0x11f23f2c3850a32 0xec41c743c38786 0x137c28c84c0871f 0x131427084be9087) (w 0x2116274879c89c3 0x424046802b0425 0x1ca423c0490ff2 0x1140864849809e))) (q (q (w 0x213619b872e9097 0x19fa261c1f70985 0x37430d484f84fe 0x148a30dc107021a) (w 0x64c039452389be 0x7d43f94851834a 0xb140fa82b48fe7 0x215616282ba90a7)) (q (w 0x3a2a5c54b0cb1 0x215e05980b98172 0x216640f85f30ae9 0x190a42dc1690ca5) (w 0x2162321c64702d2 0x172c21e844109d2 0x217639086d908b2 0x2174329485f8aaa))))) (q (q (q (q (w 0x12bc32c8555082e 0x2186389863090bb 0x19523dac3070f69 0x1c4c31a485d90ba) (w 0x7d437b86bc90c7 0x1bde37b834090cb 0x14d441ac83507d5 0x199c22c81f510ca)) (q (w 0x219e2aa857690cb 0xd1a321c6b70c85 0x1714068486984da 0x1f8c3e8870490d7) (w 0xf5c3e487588fa3 0xde41f4871107de 0x96c18384230ca2 0x134420b865308b2))) (q (q (w 0x3ac32c86570c7e 0x195442e83ff0542 0x9540df47598c9e 0xd020dfc2e1056e) (w 0x1f2638b825588f6 0xad2331c7890cc5 0x66408142b58d7e 0x216c32646bf809a)) (q (w 0x21b620b865290b7 0x14d42b083eb0cc1 0x197c343866090df 0x198c437857905fa) (w 0x197c22c86528cbf 0x198641086f28cbf 0x11ec1a082f50de5 0x19863ac86610e42)))) (q (q (q (w 0x195c32886870ca5 0x1d442ef82728cc7 0x1cba139c45d00da 0x200c17a827300ea) (w 0xecc23d83470682 0x19d42aa85670e42 0x30406f866308b2 0x21741ff84230cc2)) (q (w 0x12e2139c75903fe 0x14d429c8579107a 0x133c1bc866187d2 0x105c33384230cca) (w 0x19a43ac82c507fe 0x1992331c27310ba 0x37c33384230d0e 0x19a41ff86630182))) (q (q (w 0x199a331c27310ba 0x9cc3318459082e 0x1c5c17a82b484e7 0x17440f4418d831a) (w 0x9cc32a46638b36 0x19d60f8821284e7 0x75410982770e81 0x1d0630885128d0f)) (q (w 0x1932139c2730cb1 0x20c2414759906e 0x1a740c483471043 0x200c40487b50a1a) (w 0x100c3908441087a 0x1d4a41bc55508b2 0x1c5c17a82bf03b6 0xfec1bb83f908a6)))))))) (q (q (q (q (q (q (q (w 0x20de41b86528ea7 0x18fc26882730ea6 0x1d4c06f88368ea7 0x22435747538c9e) (w 0x22606f8109020e 0x18e241bc1690c99 0x126c40c483d8e26 0x2176222869c9033)) (q (w 0x19023a9c7530ca9 0x10f41d987d10daa 0x1e4c36c87210876 0x1c4438d46d58f6a) (w 0xe0431b840b09b6 0x1ed43c983fb06ee 0x1b5431d863901be 0x217a31dc75304e6))) (q (q (w 0x18ee389863b0ea6 0xfe422987890c99 0x216c31d827301be 0x1f2231dc63f0c76) (w 0x3c39080fb05ea 0x1d4c05e80b50cae 0x55c1f540fb8c76 0x195407d864e82af)) (q (w 0x18ee415866081f7 0x198606b80b30211 0x37c04486b10171 0x1b0400740b9858a) (w 0x14c271827f0096 0x22405980b88dab 0x211c00740b9858a 0x37c37f88530d62)))) (q (q (q (w 0x18ea3a9c1f5058a 0x63231dc4cf06f2 0x1994029810b0332 0xb1422c84030c76) (w 0x1e2605e800e831b 0xe1402986a78d4e 0x37c04486fb0d62 0x1f2607d82c504e6)) (q (w 0xb1408386bf0d5d 0x75c00746af8176 0x190c34382770426 0x66403981f11022) (w 0x35c05d82c5021a 0x197a321c6af01b6 0x13402980731022 0x1abc06080db0c86))) (q (q (w 0x1f2407d82c504e6 0x19843f586d48c87 0x190c33780bb00a6 0xe1c07d82c504e6) (w 0x1382321c8610f92 0x1bdc23d88090a16 0x1d4c16281f50e42 0x138607d82730c86)) (q (w 0x35c06d86d50cc9 0x1164201818d0c76 0x9cc05c83870cce 0x218c33480fb058a) (w 0x199c20188648173 0x9cc27080b90ea6 0x2e632a80fb058a 0x196207dc1770ecd))))) (q (q (q (q (w 0x1ac435340b98172 0x63616280df0112 0x9ce29f8571096d 0x138628581db0981) (w 0xdd22b8c07f1041 0x5fc1a240298052 0x93c155434584de 0x197e0f2874a8c87)) (q (w 0x1ea2091c1670245 0x1554181872104aa 0x169a05cc0b90c96 0x14442f98619077e) (w 0xb8409182e684ab 0x2e605c864e8247 0x1f821dfc3670959 0x100620084d306f2))) (q (q (w 0x1952330c0b50f11 0x132438340b98172 0x7540f782168ccb 0xfe01f81e083df) (w 0x1edc3f186cb0fa5 0x2e605c86588cd3 0x19be2af84570af1 0x12da353c07d01e5)) (q (w 0x17fc1e146af849a 0x13621e1c5a70ea2 0x9640de45ff84d2 0x1b5627d85648d97) (w 0x82e02084db0415 0x43237bc0e307f1 0x45c0544707809a 0x10410440e181c2)))) (q (q (q (w 0x18c08d800e822f 0x1d2e11b81470282 0xd1a3a9c3cb0559 0x394039417f82fe) (w 0xa61da80288ecf 0x1c221dac1a51001 0x133432f47098a9e 0x197e177874a899b)) (q (w 0x1332200c54f0801 0x1b5c15644cd8aa2 0x1c2a0aac15502a2 0xafa3a5c54d0f5e) (w 0x140425347af83ea 0x44e1d981128f93 0xfa3e8c0bd1095 0x1c435403f8072))) (q (q (w 0xb6016800e800f 0xaa20bfc26f02fd 0x1386065874b09c2 0xe423a5c36b0721) (w 0xf541f447e1894a 0x14043e548018852 0x20ae1ea83ea9043 0xf7a3eec7dd0e15)) (q (w 0x18b436948478052 0x32c3ee462d8ac2 0xaa60ed82a88fbb 0xf162d785fd0789) (w 0x13fe28284ff0bf5 0x1c843f183b3088d 0x10a442245058db2 0xece36c87210766)))))) (q (q (q (q (q (w 0x19022fec03d0725 0x1012177c63105de 0x138c294440588b2 0x195c1c08652908b) (w 0x1e5e3cb84aa9097 0x55a429c5010ad9 0x14642c5415782b6 0x217e16782b890b7)) (q (w 0x1f723a1c58d0e85 0x75c01747dd8aa6 0x21c0a04047808e 0xdfc3f04861828a) (w 0x1eae20987aa8fc3 0x1a3a421c1f51085 0x61c1a3826d0bba 0xfcc3a187e490c7))) (q (q (w 0xfce23687ab0f32 0x1d0e17f8265067d 0x14d42ac846507d5 0xf5421483ea88cb) (w 0x11942b4856709fe 0x11962da85a70c16 0x1ec17f83010d01 0x13fe07983470682)) (q (w 0x9941a0830108c9 0x32c204834704da 0x197423b856f0ca6 0x10243a184648c17) (w 0x5cc0c186530196 0x197423b856f0c16 0x5ce1f986410c96 0x15c21f9c86102c1)))) (q (q (q (w 0x1de417a85dd0d8e 0x1952305c6490d1e 0x19761a3826d0bba 0x197632e81870ca9) (w 0x197632e868f0ca9 0x103c32a460b8c16 0x21a20b9c1730c16 0x32c23241838306)) (q (w 0xc043be44658ce6 0x60c43184648c17 0x3ac306860b0e86 0x61c27f41838a8e) (w 0x60c32386490196 0x192a0c1c0eb0c1a 0x185c289417382e6 0xfc442d838488cb))) (q (q (w 0x5cc2c6865c87e3 0x185e1d884a68c1b 0xfe41fe841507e1 0x1774060857108a6) (w 0xd1c34784ff05ea 0x16343248187081e 0x60a1f8c1730c1a 0x5cc1f8856f0b1a)) (q (w 0x53441f41738c96 0xde426784b8829b 0x214405c41838a8a 0x8c434040b9834e) (w 0xb4c0a4833f048a 0x1b92118c55b0ace 0x135c169c1cd0a06 0x5ce0ff817287e3))))) (q (q (q (q (w 0x5fc3eb88210acd 0x56c41343fd8aaa 0x5f424283af0aae 0x9243eb856d0ad2) (w 0x61c20784430ef2 0x13fe0f68686875f 0x8ce174823305c5 0xfac1f480cf0ead)) (q (w 0x1776281870e85d3 0xcfa18dc31b1029 0x150438b85770766 0x183617e83b38aaa) (w 0x1b521e8c3d10a51 0x134c08b46498aae 0xf40c280f2822f 0x19ce2ad853e8cbb))) (q (q (w 0x18b2343c5610f0d 0x1514329462d861a 0x1b1e1b783aa8d1f 0x1b5600b80970b3d) (w 0xf543d6880b0f91 0x1fe43fd470f87ae 0xd740d2831c8eaf 0xe41c9477d86ca)) (q (w 0x1a742d883bd0b36 0x105c0c640398e22 0x46c1f9418d80a6 0x944066803887e7) (w 0x128c250852f055e 0x115425d845b0a76 0x7941bc84010306 0x88201cc4db0a8a)))) (q (q (q (w 0xb6c2bb84f10bb2 0xa5c2aa82b103ba 0x44a16dc30d0a9a 0x15a404e842f0256) (w 0xb540a483410ace 0xbdc14b8547055a 0xebc346409d8ab6 0x4ae28187cc8227)) (q (w 0xd941af83230d51 0x77410e81b88293 0x91c2dc41b9893e 0x140c0e686e8843b) (w 0x12140c285a6875f 0x117412a85f30882 0x1006288861908ae 0x1592217c5610d3d))) (q (q (w 0x213222ac559087a 0xc72250c58f0bc6 0x12ee1b2835f0512 0x3fe42880ff0d59) (w 0x129a2dcc0790725 0x1a9a00ec6db003a 0x87410345d9830a 0x876020820b0dc6)) (q (w 0x81a129c04104a5 0x3ca102c20500f6 0xa0c166412f825e 0x16122f1c36106be) (w 0x19fc32b4619863e 0xe1625783848cff 0x195a1c3c4af070d 0x12fc32b45198a32))))))) (q (q (q (q (q (q (w 0x13062608656897f 0x7f2262c4c50cad 0x137432b41fd895e 0x139625784e489bb) (w 0x195a26fc4df0cad 0x146c32b41f583ea 0xe061c086568a37 0x195a0fbc1f70cad)) (q (w 0xe7432b469f8d72 0x7ce0f98656873b 0x195a353c7190cad 0x7e432b46b98f22) (w 0x5b60b6865683f3 0x195a371c7e90cad 0x17c432b41fb83f6 0x17962f286568be3))) (q (q (w 0x195a28ac5150cad 0x213c32b44c38986 0x148e29186568e23 0x195a38cc7f30cad) (w 0x12bc0df47878ffa 0x7be0f78656837f 0x195a257c7030cad 0x138432b47038f5e)) (q (w 0x195e421865689c3 0x1e4628e83270b11 0x11fa1cec4df0739 0x1daa3b0c45d0ec2) (w 0x110c2b6476b86f6 0x8a411b81228f33 0x64c13c4123801a 0xada3bec4bb0efa)))) (q (q (q (w 0x1ae60fb86b90e56 0x12ba395c0cb0da5 0x1d403947ab858a 0xd4415e86a88f5b) (w 0xa543924351858e 0x1ebe161835f06ca 0x12823a6c2c30e99 0x1c941b144a1864a)) (q (w 0x12bc02687248f93 0xd7419088508f9b 0x5c41a047e58f5e 0x1fba17dc2fb0fd3) (w 0x149a0c6c18d070a 0x105434f47f38522 0x1fee26f84c08d3f 0x1b723fec5190b05))) (q (q (w 0x16120c9c7e50326 0x94428947e58a32 0x14439284ae8a27 0xe0a028c1f50582) (w 0xb1432b871100a6 0x7e60d281f88caf 0x12f40b686dd0be1 0x6960d2870682db)) (q (w 0x168225ec2970ce5 0x17c630282090076 0x502302c3030765 0xc6a0b0c86102c2) (w 0x1f3433f431b85d6 0x7c407e86ac8ce7 0xbac3be40fd90a2 0x1c1e203882e8cff))))) (q (q (q (q (w 0x1df626d84110f01 0x19523c0c29106c1 0x68c32a441f883e 0x16462c886548347) (w 0x1952210c4210ca9 0x68432a45938b26 0x6760ce86548343 0x1952227c44f0ca9)) (q (w 0x113432a458d8b1a 0xf261e48654889b 0x1952236c46d0ca9 0x11c432a446b88d6) (w 0x122e245865488e3 0x1952237c46f0ca9 0xf3432a4487890e 0xf3e1e78654879b))) (q (q (w 0x1952244c4890ca9 0x109432a43d387a6 0x106620c8654884b 0x195220dc41b0ca9) (w 0x104c32a448d891a 0x6a60d486548827 0x1952224c4490ca9 0x65c32a446988d2)) (q (w 0x6560ca8654832f 0x19520c8c1910ca9 0x69c32a41ab8356 0x126624c8654834f) (w 0x1952247c48f0ca9 0x125432a44938926 0x12462488654892b 0x11ca24bc4970ca9)))) (q (q (q (w 0x11dc2ca447388ee 0x2e603780b888ef 0x5222cac58f0f21 0x153421741498582) (w 0x19562a68686885f 0x19720d2c2c70349 0x153c417440d881a 0x64e16181928cbb)) (q (w 0x3f2339c2c70ce5 0x15340aa40fd858e 0x6e60e481b882ab 0x1c1a129c4d304a5) (w 0x154c17444d38a9e 0x15262a4863a85d3 0x18ee21281a90931 0x1cc36e851b0a51))) (q (q (w 0x12640b181ab0d0f 0xf342954791891e 0x124c047848e8f9b 0x20561c08732811f) (w 0x20861e4844d091d 0xe040fd86c70731 0x7ee1e6841f08d2 0x209e1e781ab092d)) (q (w 0x9e2417c19700e5 0x20fe1af83650646 0xa9629d82a50971 0x1a0c9c1930f5d) (w 0xf2424c400782a2 0x1ebe22483aa82a3 0x9bc34e4843889a 0xcfc1a08429029e)))))) (q (q (q (q (q (w 0x17a42fa414f8e2e 0xa541b0484f86da 0x13740fd485b8356 0x1a1a0fdc3810e66) (w 0xe062c981ab032e 0x1be2343c43708e5 0x6a4085804f0e4a 0x582027c0df0586)) (q (w 0x1fd41fe4161823a 0x1446309851090c3 0x12ec1ae81ab0639 0x11b42c344bb85d6) (w 0x1f3627187cc8c27 0x20c41a0807f0461 0x8c60d1836080ff 0x72c131826b0e19))) (q (q (w 0x10412981170cda 0xf4c24b411783ca 0x98e1e6839e84a7 0x20c60cb81ab00e5) (w 0x1c5a431c27b0a4d 0x218437e48658a82 0x1b2e365823e90d3 0x522435c46d07ed)) (q (w 0x12aa0a4c7250356 0x1522437c1d106d6 0x125a438c40708b2 0x11b44138595105e) (w 0x11bc24b4595879a 0x11ac3fe4197832e 0x106620c8594904f 0x11942d8882d0d2d)))) (q (q (q (w 0x7143f1830100f2 0x1b3c3a182090ede 0x9a426881e5068e 0x7160d0807280f3) (w 0x1ca134c4cf0f75 0x35c05986bf01c2 0x38628184a68167 0x11922cac5bb0e81)) (q (w 0x7d43714697849e 0x2e403946cf89be 0x138c1e683a08dc7 0x7ce28d81f28743) (w 0x166a3a0c1cf0e9d 0x1d4c15580c303ba 0x16dc058474f8796 0x25e04b80d30b82))) (q (q (w 0x168438685ed0ed5 0x522069c0cb018e 0x164c1ae41498b26 0x52616082910292) (w 0xd8a2dbc4590ae1 0x159a2e0c5930352 0x17e41ca470d89d2 0xdf42f685108bf3)) (q (w 0x15ec29a855d07d2 0xdf622c84030d7a 0x17e2288c08108f9 0x1304263837d00fa) (w 0x11f40ed850b06ee 0x14d41f484b304aa 0x33c36b82ab049e 0x157c2bd855d0cfa))))) (q (q (q (q (w 0x11642a384030d7a 0x10c00181ea86fb 0x17541d88395007e 0x1b417487c30b52) (w 0x131c23e837d0b5e 0xddc25984c104aa 0xaac1f481db049e 0x14d42af855d0a16)) (q (w 0x15ec36b80cf019a 0x100c2a3867d0d7a 0x43201fc40508b2 0x172a021c0530846) (w 0x9ca067c5330962 0x33c1f442559046 0xaba067c4590a72 0xa8c1f5425584aa))) (q (q (w 0x19b42cd42738a7a 0x72e10182750396 0x76c15387bd0981 0x9d6288847e8407) (w 0x1a94151c29106b5 0x9d428083c285d3 0x1b1a1bec6490e8e 0x18943ff80bb02c2)) (q (w 0x137410182af0196 0x142c13984e70a1a 0x1934181864f05da 0x12cc1f74161861a) (w 0x33c2648255054e 0x100c22c803f04e6 0x5842f940cf8a8e 0x110431880cf0626)))) (q (q (q (w 0xdf421d8443087a 0x116420185470b96 0x155401f8313062a 0x9f442840cf8712) (w 0x32c415869c82c3 0x11f4274818b077a 0x151c3a3847f04ea 0xc5418184590806)) (q (w 0x1a720c5c03f0626 0xc4c18a82038e1a 0x136432042558aaa 0x2ec174865f0c7e) (w 0x1f42db81850c4a 0x193417a816f04aa 0x1164181864f061a 0x110421e843b0c62))) (q (q (w 0x172c01f87130316 0x33c32884030aaa 0x120c1e0820280fb 0x110421e845900fa) (w 0xc5418987130316 0x100c2aa85cb007e 0x18c417680cf0ca2 0x193c186864d0e26)) (q (w 0xa8a01fc03f0606 0x3341f5407d858e 0xf3429040cd87ae 0x62e2c98780819f) (w 0x80e20f83cd0931 0x1ca12ac6cd0c25 0x21aa139c1a7032a 0x1343e4427d8826))))))))) (q (q (q (q (q (q (q (q (w 0xa8e162821301fa 0x1bca153c7190ce5 0x2d400742e98696 0xef641e867686fb) (w 0x19c41e1c6b70c89 0x1741de870907d3 0x147c391800f00b6 0x7b42e080730e9a)) (q (w 0x84c10d81db03e2 0xba406b80db0202 0x1be41ac82a701fe 0x16e21182c50696) (w 0x40c391802506f9 0x86c0f682b30a3e 0x1f4392804d0426 0x16c07f82c50522))) (q (q (w 0x134392872e80b7 0xb141a8821300fb 0x694370810681ff 0x1692080c851058a) (w 0x3c10d80250a3e 0x36c07c86a900e6 0x21440f682c501ae 0x16c07f81f10202)) (q (w 0x943fc837c804b 0x40442881ed058a 0x9602d80ff03e2 0xde426785430f35) (w 0x58407e405b880e 0xacc33083b481fb 0xa8c1b181ed0e4a 0x3f401282c50522)))) (q (q (q (w 0x1ab44288102804b 0x75c1e140fd858a 0x3fe01284a10ce2 0x3fc00781d50785) (w 0x9410682c51052 0x3f207fc4a10ce2 0x432080c0d7016a 0x191a0b0c1a90842)) (q (w 0x1a5c3a441a58d6e 0x21c432c420d8f36 0xac25081610ca6 0x1fbc07f8025058a) (w 0x21c210dc2a7070a 0x1262151c2a7058a 0x1c941e982b3876e 0xb140ea85c10b26))) (q (q (w 0x3c0d48025041e 0xa8c21081610176 0x6920b0c101058a 0x940b0800f03aa) (w 0xa9c1c287ef01fe 0x196207fc21b0202 0x3fe27180ff0942 0x1fb400786a90d81)) (q (w 0x214416284230096 0x6341c381010d56 0x4040074161854e 0x83e19182bc8203) (w 0xb140dd828f0d81 0x16c1f441bb804a 0x86c0d286768437 0x1aa410c81db0942))))) (q (q (q (q (w 0x75c07e80c101b6 0x6340b081010056 0x6ec01282a7058a 0xf4c24c402581fe) (w 0x9603e80248057 0x3a03ec2770ce9 0x215c35f40fd9052 0x1b2409240ff8c62)) (q (w 0x203c0b384370d0e 0x106c06f80b30152 0x422059c2c50112 0x37c1628049082e) (w 0x10741c280b28203 0x1d1404481f103ea 0x1ac4080800f0dfe 0x2d4059c2c501be))) (q (q (w 0x1ac405987890ca6 0x2ce32982c501be 0x37e02681a70215 0x40605988370cb1) (w 0x1cc19c80b90c39 0x2e605a80a902ce 0x2f419686e30205 0xb1400781010092)) (q (w 0x7d42a781ed03e2 0x9405c80b310aa 0x21540fa854f03e2 0x14dc16b40b98166) (w 0x16d41a1824505a2 0x1a5422d80d10b8a 0x43c32883ff00b6 0x2d405487f10212)))) (q (q (q (w 0xbd407582a1012a 0x193405981f503b6 0x60402680750d92 0x7b405c833701fe) (w 0xb52054c2c510aa 0x3460c1853b0a66 0x44400384a30305 0x108c328805b01a2)) (q (w 0x3c00880bd0212 0x2cc07582a10152 0x19340fa81db05ea 0xcdc07f804d0d92) (w 0xb1442a81ed0172 0x13a438f40078de6 0x1d4026820d0426 0x1d241f7845b109a))) (q (q (w 0x9fc384837903b6 0xf8416286510cae 0x15bc00380db0182 0x2cc2018545098e) (w 0x7b4048401189c6 0x108c025839f001e 0x862025c04d058a 0x194438481db0526)) (q (w 0xf8416283870096 0x134059800701ae 0x36c1f086570097 0x213400880b3000e) (w 0xb1413f82188023 0x21c4261405b83e2 0x1241c18651001e 0xf84162805b00a6)))))) (q (q (q (q (q (w 0x21c435d405b8166 0x193419580918f56 0x35c162805b02d2 0x4432c800701b6) (w 0xbd4048405b8166 0xb141f585350af2 0x100c2a280070182 0x2cc008865908b2)) (q (w 0x4402587108023 0xb1402d8073009a 0x98a003c00701b6 0x1962008c053084a) (w 0x1904426804b8d6e 0x69c039807d00b7 0x1c21087eb021a 0x1774326407d858a))) (q (q (w 0xf7c32088110876 0x2c03e802d03ae 0x69c039810901ae 0x1c21087eb021a) (w 0x13fc02d400b858a 0x69c005800f005b 0x4243f5810d01ae 0x2e0038421058a)) (q (w 0x190402582c5100d 0x75411181c080b7 0x7c402d80fd03e2 0x1260058049058a) (w 0x1cc06d8195020d 0xb14005804d0092 0x17ea005c0070842 0xda40f480498bae)))) (q (q (q (w 0x12d41c8850f0a1a 0x101c2a4845f09e6 0x196424d84cb06f2 0x194442687870a96) (w 0xc4029804d01f2 0xf8416282a103fe 0x2d400781af0166 0x1902026c00b017a)) (q (w 0x196427f805b8d6e 0x37c085884d032a 0x3c0038421058a 0x13400580bd016a) (w 0x1f406d802c80fb 0x2c05e80b5001e 0x11d2016c04d058a 0x1a424883a70afe))) (q (q (w 0xa4c04983b70566 0xb437883d30842 0x1f406d80f709fe 0x2d405d800f009a) (w 0xf84162800b017a 0x1a72003c0070166 0x138c008400b8f9e 0xb60b284388023)) (q (w 0xd8c1ae81a305e5 0x164c4188362809b 0x28406583d880d3 0x12e412781e880fb) (w 0x164c3e64091896a 0x2a626d876c8143 0x1cd2059c4530921 0x15642fa40b58dba))))) (q (q (q (q (w 0xbd43f240b98aae 0x159428085fa817b 0xdc1c840d18c92 0xdfc14c859f1016) (w 0x143c2f6861f0556 0x115c2bb85f5049e 0x151c01f87510626 0x49a06bc40b09aa)) (q (w 0x5407a40db8012 0x57200ac36d0036 0x6e063815508ba 0x124206fc4ef09d9) (w 0x1c3a07bc4990afe 0x81406940f98a72 0xf2c12881c7055e 0xdec2f5874f0b36))) (q (q (w 0x79426687550c3e 0x3c2069c4d70a8e 0xc5400d40fd825e 0x6440e2401b82ea) (w 0x406209862c81ff 0x1aba081c24d03d1 0x1354070410784a2 0x27c1f640e18936)) (q (w 0xfb40ac8706813f 0x198c2ea83d700da 0xde425a824f0122 0x1fd42ca41098a86) (w 0x42e28186b708aa 0x4360bb81890b61 0x42a088c4290905 0x1efa085c0e106d2)))) (q (q (q (w 0x10b423e412f88ae 0xf2c0f441558866 0x10ac23e4159836e 0x155c2dd415d8862) (w 0x1f8c2dd415582aa 0xdac0ac853f02ba 0x5541c685ff096e 0xda408584b50716)) (q (w 0x150c26a849b01c2 0x44424241558816 0x5dc0c485a08223 0x175c3f185fb0222) (w 0xe2c1b481550ba6 0x38424d810b096a 0x5562a184d50816 0x1b9433481c903d1))) (q (q (w 0x174408681110a06 0xe2c1c685ff02aa 0x102c08584b5096e 0xda424d84d50a86) (w 0x41c19f40e181c2 0x135407082650936 0x37c2dd40e18a86 0x42e26a886e820f)) (q (w 0x12a0aac41307ed 0x3841c4838504fa 0x724084404b8ca6 0x13541a3826d104a) (w 0x42c3828709080e 0x1a72025c49b0096 0x19741f783d50192 0x16b42fd40c986f2))))))) (q (q (q (q (q (q (w 0x204c318405780ae 0x426175864081c3 0x3a085c28b0c81 0x197c1f983df06e2) (w 0x18c40acc2371026 0xffc35b88690c82 0x57639884110ca2 0x142c2dd87650ae9)) (q (w 0x98418385250fae 0xd0427c84fb0a02 0xf342718567068e 0x1944204840f02f6) (w 0x5862aa85410822 0x104432883ff02b1 0x1cc40b0863100b6 0x124202dc15d0c7e))) (q (q (w 0x162a0acc1a1079e 0x16342c4415d8d9a 0x193404e864b066e 0x12d4285815902ba) (w 0xddc22784c90936 0x5662a1846d07ee 0xd0417a858d0b0d 0x564318817b08da)) (q (w 0xffc23683f71096 0x194c2088651081e 0x21841a041598812 0x19640bd81610c7e) (w 0xbbc02d415d82b2 0x15a40a782fd0c9a 0x1b6427d85010f26 0x15542a0863f0d6e)))) (q (q (q (w 0x16e0ae81590cb2 0x1e8a0a7c4c903f5 0x138c22385250852 0x14042b483cd050e) (w 0x190436c84f909f6 0x5742aa805b0d6e 0x150420784110ca2 0x194202dc1590cb2)) (q (w 0x1024329841103f6 0xddc3e34159881e 0x149c28584b50aea 0x65c36e86d909f2) (w 0x56424d8593079a 0x194420783ff029e 0x193c20486530822 0x53e2aa854100b6))) (q (q (w 0x53c32c85910831 0x194c207805b0c9e 0x53e20886510812 0x15640acc4410cd1) (w 0x15b432c856708da 0x190435b85030e86 0x9a429c84d282bb 0x5cc31280110ca2)) (q (w 0xe1c03c850b0c7e 0x163432987e50b0a 0x151c150822f08da 0x15b203cc56f08a6) (w 0x140c3a1845502b2 0x1634047825482b3 0x1964209864d0876 0x57435b86830ada))))) (q (q (q (q (w 0x193c0ac822f0a06 0x189421080f682bb 0xd0438583d302de 0x161a07bc2f50d9a) (w 0x14dc2c680f700f2 0x159c32c864d0876 0x140c35b86830ada 0x193c0ac815d0ca6)) (q (w 0x3de26a865080f3 0x2ca0acc273092d 0x2042dc40b382de 0x5762a887de8103) (w 0xa2404983550d95 0x5961e6863a82c3 0x59e14582eb06c1 0x192a0b4c58f02d9))) (q (q (w 0xf340ac416d800e 0x5ce2a1866482b3 0xeca0bac429088d 0x5de2aa8803060a) (w 0x1fa0c4c28d0c81 0xe0203fc29705ee 0x124a0c6c3cd09ba 0x1c941ae419588d2)) (q (w 0x6960368782832f 0x5420d7c83b0905 0xbdc33541b784e6 0x188406586388377) (w 0x70417882308383 0x1624236847104f2 0x11b41fc41c18b22 0x16520e2c6670826)))) (q (q (q (w 0x159c2b484e9088a 0x11920eac55b0fae 0x19043f185f104d6 0x187c06581c50382) (w 0xfd428581d50c4a 0xc2c17a82b10dda 0xa5c15780c10d22 0x45c32041c183ca)) (q (w 0x32c2c986790d12 0x45e268844f0346 0x6ec08b81d50c79 0x133426881c10c5e) (w 0x79415782b10dda 0x151c14b869105ea 0x6ee1588658822f 0xe5c045802300a9))) (q (q (w 0x2ec24c83df020a 0x18c402ac421089e 0x152045c5910352 0x22c31a819d0b1a) (w 0xa5c15780c103fe 0x133408b81bb03aa 0x79415886ed07ea 0x22e38a80558a8e)) (q (w 0x82410385df0395 0x614076806d0b62 0x37a036c1e509a2 0xa5c184869d07b2) (w 0x15c43ca40ed8616 0x10f407641178076 0x32c30f86ed099a 0x11fc2a381e5055e)))))) (q (q (q (q (q (w 0x15420781171072 0x1b426882970d22 0xc2c15786ed07ea 0x79430f82970d22) (w 0x162a076c0550a8e 0x133428580ed08a6 0x3b614b869105ea 0xe8c2b184f10e7d)) (q (w 0x45c2d884650b8e 0x189208bc30b052e 0x1f408340ed81da 0x44430486070882) (w 0x41e06581af090a 0x119401d80830f29 0x41c23c856509d2 0x103c2ad806d022e))) (q (q (w 0x22c076862f0c3e 0xac437683f5099a 0xa5c348830b055e 0x151c26881e500aa) (w 0xa5c24d815c8077 0x100c036c65303ca 0x14fa045c4d107fe 0x156c24d875507ca)) (q (w 0x3b60f28297055e 0x3b6076842300d9 0x194401c886d00d9 0x22c2a384d101da) (w 0x189201cc0550076 0x2d42bc403b829e 0x1562c9845308de 0xd72036c2250c81)))) (q (q (q (w 0xddc270408b863e 0xa1c32040b58fba 0x41e0eb864081db 0x1902088c2350c81) (w 0x141c32041178a12 0x6be11782f282bb 0x19020ddc2410c81 0x18432041c1847a)) (q (w 0x196032864080c3 0x19020e2c23f0c81 0xa0c32041bd837a 0x75611486408397) (w 0x1902031c0630c81 0x8ac32041d78472 0x7b6113864083d3 0x190202ec05d0c81))) (q (q (w 0x1a4c320405f80be 0x82639c8640840b 0x1902106c27b0c81 0x185432042138e3a) (w 0x86e13c86408433 0x1902111c22d0c81 0xa143204225900a 0x8a611d8640844f)) (q (w 0x190200fc01f0c81 0x11c320422b8f1a 0x8b61198640808f 0x1902118c31b0c81) (w 0x148c32042338bc6 0x8de28a8640846b 0x190211cc5e50c81 0x20fc32041ef83de))))) (q (q (q (q (w 0x48e09186408477 0x190211ec67f0c81 0x218c320423f8976 0x136117804c8483) (w 0x19020b0c1610c81 0x40c25b416782ce 0x26c2d9422f8a26 0x9160e181ba8137)) (q (w 0xeaa046c08d0a4d 0x205c05c424d822e 0xe1435340b98faa 0x11a4249883107ee) (w 0x9462c984130892 0x31606280ad01dd 0x135c06981e50e81 0x1934084808a81a7))) (q (q (w 0xa840ff80eb059a 0xe408586590b1e 0x2f62c780bc8117 0x81212ac58f0fc9) (w 0x163c08581ff059a 0x18cc14b867a840b 0x5f422987fc84c3 0x73c1304263881e)) (q (w 0xc9c03a820504c6 0x3ac05e82550d86 0x163c30c85470542 0x1bb40d240bd8a32) (w 0x18dc319820b0ef6 0x8162a3807504c6 0x1bb412ac5710349 0x18dc319820b0ef6)))) (q (q (q (w 0x1b0c2c4845302fa 0xcf42078547040a 0x5a428c858f0c32 0x1e9416687e682d3) (w 0x42c04580bd02d2 0x7fc32c80eb0b1e 0x7e410c408b8542 0x82c12381a4817b)) (q (w 0x5920b4c3c10152 0x3b43e641658b26 0x2e3ec800a834b 0x200422383ad071d) (w 0x8161d8844683f3 0x129c0e881c90b2d 0x20c40b341c98952 0xb1c31f42478b26))) (q (q (w 0x98e217864c84c3 0x18c20d1c1a30c61 0x2ec318426b889e 0x6760ce86308177) (w 0x170213bc8270cb1 0x126c0e442798dba 0x80c0b7818d018a 0x140c2b5843b088a)) (q (w 0x1e4325418d8812 0x9ee2a6864a8393 0x217a0dbc421036d 0x7b427b427d8e06) (w 0xf4c14a852683db 0x1b441882328507 0xa1e22683aa850b 0x18c2080c5470201)))))))) (q (q (q (q (q (q (q (w 0x15542e542898896 0xd241e9852a8517 0x13f410f428d8e4a 0x1f4c133869c843f) (w 0x51e0a38630851f 0x88a149c81d0c61 0x13e414141d983b2 0x15dc21d850b0e8e)) (q (w 0x216c02a82f5092a 0x15042c983d30356 0x11b432c40558aaa 0xa8e2c686588507) (w 0x5d2153c1e909ed 0x41c017417588f6 0xbe407d800a805f 0x2e341850109f6))) (q (q (w 0x1f5c3fa881700ad 0x5e0988133002e 0x15043cf830f0aed 0x1f6414740578ac2) (w 0x11bc1fc40fb902e 0x7e42b440e581ca 0x4c62358658820f 0x3ee3fa87b701f5)) (q (w 0x139207fc0ff0c61 0xa3e293852104fe 0x11a107c2c3041d 0x1094027404780ba) (w 0x1762a980cc809f 0x6e2050c2910141 0x104437a40cd853a 0xa9629882a48373)))) (q (q (q (w 0x562155c4030b6d 0x158c10f4159884a 0x9a62a78268843f 0x15d2146c34b0519) (w 0x101c2a442b38a82 0x7624d801c857b 0xfe210ec4db0439 0x163c32c42c5882a)) (q (w 0xb56197865885a3 0x196216bc5810cb1 0x145c32c42e98a32 0xbc628e865885d7) (w 0x1962179c3250cb1 0xcd432c42f7863e 0xc2e19386588613 0x196218ac3290cb1))) (q (q (w 0xcc432c431b8666 0xc962c88658863f 0x1962193c4710cb1 0x161432c43298b12) (w 0xcc62c38658865f 0x11d2199c5830cb1 0x15bc23943358ade 0xce62b78476866f)) (q (w 0x18c208dc11b0c61 0x4643184137826e 0x4e609c86308233 0x18c208ec11d0c61) (w 0x194318434388a2 0x2de05b863080cb 0x18c2176c2ed0c61 0x664318419b8336))))) (q (q (q (q (w 0x67e0cf86308333 0x18c209dc13b0c61 0x18c31840bf817e 0x17e02f863080c7) (w 0x18c20c7c18f0c61 0x64431841a18342 0x5060a086308323 0x18c20a2c1450c61)) (q (w 0x50c318413f827e 0x4f609e86308287 0x19a092c1290249 0x4a40d740678252) (w 0x4a609481ac835f 0x4c413f84f50d8d 0x80c271848f02c6 0x23424c41ad879a))) (q (q (w 0xcbc12b807307a6 0x1ca046c2eb09ee 0x126c134425785e2 0xd2e28582e90693) (w 0x9021a8c2f1065d 0x9fc422435982ba 0x6fe16a81be84ff 0x6fa1b4c11b0455)) (q (w 0x5ac19b41bf85de 0x474173433787f6 0x48e17781d50246 0xb9e05d826b07bd) (w 0x33a1bec2d5065d 0x17c0a340cf89ba 0x50e02f81428703 0xe2e209828307f1)))) (q (q (q (w 0x12ba1c6c6b70471 0x13741e8438f8582 0x6ec3fb81268723 0x9ec2bb4397827a) (w 0xb60b5802c873f 0x3a0b5c2f30661 0x1b9c06c838503ee 0x125c19a804f0df6)) (q (w 0xc641e987d1024a 0x164c17987250646 0x22409d84210352 0xf4c24b8435066a) (w 0x6a417987250646 0x852027c5930326 0x1a82044c4df03ea 0x36627183cd0b26))) (q (q (w 0x49618a830b00e5 0xcca09dc28302a9 0xc2419741558506 0xb0c10782788327) (w 0x10d419a82d683ef 0x83e2f784970a4e 0x192a10ac029028d 0xcf417a830304fa)) (q (w 0x85610a82e684fb 0xb82184c847028d 0xc941b1433380da 0xb44197433585e6) (w 0xb441b143a385d2 0xdec0b94295852a 0x8743a581e0874f 0x30c06380cb040e)))))) (q (q (q (q (q (w 0x5cc17440c78082 0x4ec19483770a16 0xe8a0f0c2a30506 0xbcc1974207824a) (w 0xdfc22b87b0843b 0x421d6c77d08fa 0xf841c3863f0d7a 0x6a42c984968767)) (q (w 0x1cc436f8490876b 0x15e422983b50c9e 0xffc2038651079a 0x3421dac6bd0a86) (w 0x17342d385010c2e 0x1892068c46108be 0xd143b18491033a 0x1a121a2c41f0e62))) (q (q (w 0x18940b781a3018a 0x59424a81cf0762 0x1dcc36d84a70e8e 0x42c29384f90bde) (w 0xf341a2864f0b26 0x142c40c849b09a2 0x3162a188670a1a 0x202c07c809f0a7d)) (q (w 0x1c242be81df06d6 0x344062865106f2 0x1434287845308be 0x13442a188670af2) (w 0xea04fc49b0d7a 0x27e04f80c5876a 0x6a42c987310925 0x20421083410c9e)))) (q (q (q (w 0x143c229849b01a2 0x96c43385790a1a 0xecc32884cf06f2 0x20604f80c50a86) (w 0x27c1dd87f30c7d 0x1ac01e84630726 0x133c2c9803b0c4a 0x192c395864c80d7)) (q (w 0x194c3128725063a 0x1254209842107a6 0xbd438b84530926 0x1c2c312409f8a82) (w 0xa5c14184210ca6 0x193432584950932 0x49417b82f307a6 0x32c1f740c585ea))) (q (q (w 0x189207cc64b0c4a 0xde432584211066 0x194c0b58493080e 0x1ebc1d5813b0262) (w 0xba41758831070a 0x5961c4850b05e2 0x7140e0802700cd 0x1041f380fc804f)) (q (w 0x189431f86530efa 0xb0c16083ff0826 0x114c325843b0926 0x19342ba86550e42) (w 0x5940b385410aaa 0x19e285859306c6 0xbd4092854110cd 0x142c1e983bb00ce))))) (q (q (q (q (w 0xf3407b83cd0ca2 0x1c84214850480cf 0x164c1b081af0aea 0x19a07ec5550a82) (w 0x1a6424a40678792 0x1cec2aa85410b26 0x193407e87a700ce 0x19e2c983610a16)) (q (w 0xcba07ec3490ca1 0x17c039416585ea 0xbbc08c82e283bf 0x2ec21d81468233) (w 0xcce18f833284b7 0xae208cc31b0231 0x67c03942b985aa 0x67c10d8196868b))) (q (q (w 0xaca0cbc23b031e 0xd5c22985270a16 0xf3420f8203091e 0x14a41e982068477) (w 0x14058434985d2 0x1940a340b18006 0x133417443578686 0x122429343b38a16)) (q (w 0x149a1dbc361076b 0x9e21dec4950bde 0xf0e1688329064e 0x11bc06e81590ead) (w 0x83c24c40dd8836 0x108405d8214841f 0xb041ad421584d6 0xc5410d43cb8396)))) (q (q (q (w 0xccc039435f86be 0x63c1188072879f 0xb5410443d1833e 0xd26192834887ab) (w 0x5621ebc29109be 0xb0c2e04159864e 0x17bc0d683a087b3 0x123a0d6c1a500a6)) (q (w 0x1cb441843e58bde 0x5aa1f3c2f30582 0xf9c19a86a9064e 0x81a19ac2c1064a) (w 0xd42103c2d10722 0xd46039831f863e 0x97612e831b00e5 0x124c082828301d1))) (q (q (w 0x3a4175819281d3 0xf4c01183ab00e6 0x12641ba83270262 0x4fc15181510926) (w 0x2ec135819d0052 0x80a011c42105ce 0x67413580230546 0xccc0ef81468047)) (q (w 0x46c00740e98232 0x4fa0c9c123020b 0xc9c09882ef01b6 0x124c10a802906ea) (w 0x674151820302a2 0x108417380bb04d6 0xf4c193835081b7 0x4fe15184990926))))))) (q (q (q (q (q (q (w 0x77e0a380bf0325 0x1cc02f81a10286 0x193417783330232 0x95e12b82408287) (w 0x27407382bb0c95 0x64c1ef864d0826 0x5040a380630052 0x294325402984d6)) (q (w 0x3c406080c70716 0x76c0a784d70156 0x76c01486250152 0x189410580a904de) (w 0x9ac15182030ca2 0x194c17c87368053 0x304091838b0c9a 0x2fc3b880f1001e))) (q (q (w 0x71c0e780ab016e 0x12941e28394814b 0x1a0c17c87690a02 0x18c0c9864d0bee) (w 0xa40528141028e 0x9ac10186510082 0x135c312814f0546 0x13e41da83288053)) (q (w 0x19341a0868305ea 0x83403982f10666 0xa40b781910342 0x1a3c41a40298546) (w 0x2a409d81db0ca6 0xe541c984a506ee 0x95a052c4d70082 0x80c1e681910342)))) (q (q (q (w 0x10a421580a50ca2 0x13e42808447078a 0xbe43b4864b0ad2 0x193404e855b0d06) (w 0xa417785f70fea 0xa8c1358625029e 0xfc4011864f059e 0x1c40ac40238c7e)) (q (w 0xc9c24383588053 0x6241d540a585d6 0xbac0aa40b786b2 0x124c0478128817f) (w 0x2fc1d58449005a 0xa0c1c584131042 0x1b1c08b83b8805b 0x21c05b82eb0756))) (q (q (w 0xf340b181290262 0x59419f408f8406 0xeac22681b6817f 0x31e13b8237063e) (w 0x45e0b883010681 0x99c06384cd08ca 0xecc04e864d017e 0x135c3fa817f05a6)) (q (w 0xbe442e86b2817f 0x1fd43eb817f0c9a 0xbac421813e8253 0x193417d8128827f) (w 0xc7c139813e8253 0x108405f864b06fa 0x193c01182a30252 0x4fe2228852817f))))) (q (q (q (q (w 0x1bf20acc2f90d39 0x1fd4312869d05fe 0x45c09f817f0fae 0x142c3ae82e882cb) (w 0x4a416a837d056e 0xa8c016868f0c96 0x4a626b82cf02ca 0x5960988287011d)) (q (w 0x59441087af091d 0x8a0b2c41f079a 0x18fc32780bf0252 0x2fe17482348047) (w 0xa0c0aa825d0661 0xbbc08c83ce8253 0xf341f287cc82ab 0x6460d3825282e3))) (q (q (w 0x69e0b2815d0349 0x16520d6c4210359 0x1fd43eb826903ce 0xe1409d86530306) (w 0x1944063813f0936 0x7fc03f81ad0c9a 0xa8c32780db0046 0x8c0b682a10392)) (q (w 0x50a063c6250c9e 0x194a06dc26b013a 0xa8c016803d0fb6 0x3ac0ff86510d02) (w 0xd1c17f80db02f6 0x36c0bd86fd0c16 0x2940474143829e 0x3b4151817102ca)))) (q (q (q (w 0x3ac0a1841f01b6 0x1f8c102812a811f 0x140c2b385590d8a 0x17bc193848e81b7) (w 0xa8c17480cf04fe 0x1e404740cf879a 0x23e32780c70046 0xb8c02f81a103bd)) (q (w 0x193416a82ef02aa 0x4ae135864b0d06 0x7e41be86b30c99 0x4ec32983790696) (w 0x194407b8543070a 0x13ec15181a5017e 0xec325812b09f2 0x23c06380eb0046))) (q (q (w 0x3dc20f80ce8257 0x4ac01180db0992 0x19441a5832e819f 0xa8c01681a70ca6) (w 0x36e07586fd05ea 0x194c18b853502ad 0x1bf435a852d0ace 0x99413682a3005a)) (q (w 0x140c075803b0d36 0x8c327808f01b6 0xeaa011c0cf018e 0x6241ac83bd0262) (w 0x83a016c3b307a6 0x23e1e981910506 0x49410d81ab0059 0xcba016c325062a)))))) (q (q (q (q (q (w 0x33e19280c78766 0x492016c023005a 0x6a41928315011e 0x36e2268150811f) (w 0xeac052815d0119 0xc9406d83270262 0xbac3d7408d8046 0x36c04683290926)) (q (w 0x6a4210810b011e 0x8c192802d0c46 0x1b74210808e805b 0xb9a046c023062a) (w 0x135c2818421077e 0x23e0168625039a 0x1e84256843f1015 0x3341d7862900ba))) (q (q (w 0x18ac1ff868b040e 0x17bc22982830932 0x1b741e98527077a 0x6ac04686270766) (w 0xc9417b8315024a 0x73426b85030046 0x8a016c08f005a 0xb631f802d019e)) (q (w 0xf6202ec2f30c95 0xbac421408f8216 0x23e047864a819b 0x194a067c2f10439) (w 0x37417486510e12 0xf0c14081db0052 0xd8c0fb8279052a 0xb4192864b0586)))) (q (q (q (w 0xa604680230352 0x124c1e682830c05 0x1892016c3ff0932 0xb5c05b40298052) (w 0x1252046c3d30262 0xf4c04683bd019a 0xc54092821b0356 0xd8a046c023064a)) (q (w 0xd6412640cd859a 0x1224178824101bb 0x4c410d80cd1062 0xcc40758325064e) (w 0x2360118325011a 0x36a066c3250439 0xd2c1d58651083e 0x4c432980cd05d6))) (q (q (w 0x332095c3250506 0x234095883105e2 0x2340b580230052 0x2360148023064a) (w 0x76c054852f0cb5 0x13ac1038383098a 0x73426b85030d16 0xbcc14182d705ea)) (q (w 0xef2066c3150dba 0x1a2c1e982e90dba 0xc5409281ab019a 0xe8a066c503064a) (w 0x8c06685030d16 0xd22014c029011a 0x18fa046c4c70992 0xbc406c40298052))))) (q (q (q (q (w 0x68c1768360819b 0x149c2f780c48257 0xc54354832507a6 0xa416b81250356) (w 0xf6c24a40c58046 0x6ac19283d3092e 0x3160628023024a 0xc94084828505c1)) (q (w 0x5460e5823e8287 0xde429a818d0ca1 0x194c06580f907d6 0x150c19284530506) (w 0xcc40abc6250c96 0xb1c0a183d7011a 0xec19282910256 0x180c0ab4143858e))) (q (q (w 0x334094832902af 0x1a42e0806f05e2 0xc94095814302a2 0x1be148808d07ae) (w 0x2841c2813b0c05 0xf5c192802d0bde 0x1841d5402d858e 0x904295821102c2)) (q (w 0xc9424c85ef014a 0xf4c09883270522 0x75c108809280c3 0x194a050c2410a52) (w 0x107c052c6510696 0x1cc1e980610142 0xc9c0118291064a 0x194c1bc80f880c3)))) (q (q (q (w 0x114c03080cd0ca2 0x150c16383250466 0x1252030c02307ae 0x2943e683cd0bde) (w 0xa4419280610652 0x1bc01681e10046 0x574126402d8046 0xbc419483b70262)) (q (w 0xc94016883106aa 0x87a016c0230522 0x10ac223832f0a16 0x156c25e856b0762) (w 0x6bc326864b094e 0xa4404683250316 0x1bc1eb849b0a86 0xa0c0ab40618a06))) (q (q (w 0x20c417880cd0652 0xb1c01680610346 0x2341eb80c5064a 0xb601180290522) (w 0x149c194813101b9 0x122402683250522 0xd8c03882f10652 0xa44037802d00d2)) (q (w 0x3140148023064a 0x8e0148023066a 0xa603988490125 0x3a016c19902a9) (w 0x4f408d8601008a 0x48c08c815500be 0x2ec26b82d305de 0x45c17f869c808b)))))))))) (q (q (q (w 0x192409f87cf0fae 0x136221864b0d1a 0x135c169802d0089 0x2743264045809a) (w 0x114312404d8c96 0xeaa022c2c9009a 0xb8c1ab8061823a 0xb54177802d07aa)) (q (w 0x54c00b40698176 0x1f3c40b82670d3a 0x1a343eb8649068e 0x193200bc4430302) (w 0xfc400b80690016 0x8c02286250046 0x3ea005c63f0c9e 0x192c026815500ea))) (q (q (w 0xe6c40a401787e2 0xeac32883c706de 0x47407380310082 0xf5406082e301e6) (w 0x5540df82b905aa 0x562018c0eb05de 0x1f643fa88170ed2 0x5c018864d0bee)) (w 0x61c1f880eb059e 0x2c3278023081e 0x2f 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,100616656592961),(5,105564391587864),(8,905332388095271008),(10,97926238358055094761816089),(11,864783495887921180),(13,572010482681241625),(14,59380608065541),(15,574470677118281418454619693100),(16,8560118009301034123397),(17,1032288),(18,106115154387097),(19,584369360696268334557657661469),(20,515043811359191457726523973772),(21,9445723876415306342496),(22,6899807447228474556444),(23,59243600827223463181721644),(28,56628808704041),(29,1245273),(31,69825498636343),(33,7416419872882147139732),(35,7231884866604762177580),(36,162185079373900),(37,3800358077694717829152),(39,547234786479700772628913660000),(40,905329640255856742),(42,7932969249787014537312),(43,4685941401522220113956),(45,5973221401),(46,106115690905654),(47,79724055724060),(48,1053954475541356572),(49,77524495597596),(50,112709404557340),(51,591793676459808691567543181408),(53,2145671871515064375662945771939605448364009874182575210513),(54,102816082649132),(60,12885352493),(62,14647120164125271072791),(63,35738087776296),(64,5645275710784921067582),(68,6789226074625289781350),(69,58335319812791835864408089),(71,7121298980500169736236),(72,5963320608758734235036160794886178),(75,25993897505197871415336964),(77,1801489334743490581),(78,4362559543),(79,77379369892028441565323360),(84,328785315336847385),(88,151734953672725),(89,8117540284307367256097),(90,574442565386721367666364702745),(91,77380034087414431508209708),(92,3244129),(93,10268876828),(94,7121285486197787639852),(95,9445795908168538964012),(99,1153025966667653161),(100,160630891546948053393114602613965475487760),(103,1153027619761283198),(104,2576168109073719360588377139560464),(105,3800416628338231418905),(106,102815008759955),(107,21103969149529793270989619395068895248),(108,1071967225186164832),(109,1153040265621274720),(110,77380034172988325341937708),(111,531485786106380338),(112,10872856604),(114,972895729294237792),(116,544750443698892149406893965340),(118,11879653420),(120,328785314464317460),(123,1638505),(126,109958545596503),(127,95668316930076),(128,968343745315954743),(129,10846969271807239315490),(130,842262201163087900),(131,20273120522527921900874908835181543452),(132,106115557187628),(133,12953460780),(134,1765464384605634593),(136,130304812818476),(137,53330676260889),(141,102814740275228),(143,21103969179243074370805425244981051396),(144,986391133604241540),(145,102815276302364),(146,106115691053182),(151,572022031244861531),(155,88521089064988),(156,121506437898268),(158,6936696432327499284508),(159,630813),(160,8117414157133414563868),(162,8117414153834476961820),(163,8117414157133011845148),(164,869298094457823328),(166,396351403905458184),(167,729113),(170,842252303611559964),(174,15906725932),(179,9445602264933528240172),(180,1967594299905833852116760302698521),(182,92919000735798),(184,77379443782593026465276000),(185,7382818886),(186,3911137636723416375324),(187,8523358255),(188,3246811620502199762961),(190,436900846807261209),(191,35736879603729),(199,106113677910044),(201,842258351328165916),(202,77379370009135779463561312),(203,77378373745326616364810268),(205,106113677860892),(206,88520954478620),(207,106113677795356),(209,106113677393948),(212,106113677860960),(213,106113677795424),(220,328785314934104084),(221,8707709976288884260908),(222,584378427639960483573290598444),(224,8707709976289287110700),(226,8707709976289286914092),(228,12886392877),(229,106114751733804),(234,102815814148140),(236,3813553572380284487839487563431980),(244,129205167022124),(246,1071986469458272300),(247,70124191552760394246045740),(249,7010555477762724143206),(250,100616656707686),(252,19608263130766042024916703137822720028),(253,118210989703264),(254,819750800901554279),(256,10846928735012479344649),(257,1153042464376094816),(260,1058450378654703660),(265,56826413396897592673140780),(266,7379544394184964964380),(268,7121285486198257819692),(269,106114751643692),(273,465521676315952694070445441068),(274,8560118005451132543020),(275,6789163018731337588780),(276,56826007541490426420412460),(277,1058449279075696684),(278,855786743873511468),(279,4081436564332337578954449468059242113125384226),(280,106115422871596),(282,9445804952204318916652),(283,129205166456876),(284,842266049990410284),(285,5192881232731706867241125019598944),(286,9445602263284059414572),(287,77378373740823016268103724),(288,9445804952206936621100),(290,8707709976287272861733),(291,7121298999197102243884),(293,4353900032388126613551),(296,8080642288168784437344),(298,240188780625039931406190739486),(301,6936696431777206214684),(304,106115288473640),(305,102263104978999),(308,495452590436966473),(309,14831845404),(313,95668317397088),(314,436900847076179985),(317,12214853751),(318,5608485808177643266111),(322,42539210840644854047182072499346866220),(324,14832853020),(325,69826371133527),(326,71335183515813066667647072),(327,77380034168479227619557479),(329,986392784616775708),(338,3837386676579804274711),(339,1071986469458370604),(340,91813382119446),(341,572010484828872721),(344,69822948237350),(345,69827176546398),(346,57430765657765662059315344),(350,55617339782617703566205001),(354,122060220735638),(360,17248559230),(362,105015911309438),(365,314467599763850286837285593114),(372,16040050790),(373,16040943742),(374,106115557187612),(375,103916398542876),(379,106115691405438),(388,66498889973067737440878620),(389,106115691307134),(392,38387748600715076633305108),(394,106115691176062),(398,106115691405456),(399,140750039146622),(408,140752388079742),(409,846779546027933740),(411,67405658196827444154982497),(412,141300130111585),(413,7084410011900531949695),(417,14832738332),(418,869290396399943708),(423,1157531219388579990),(427,7564011834921724510236),(428,9445804951657180807212),(431,633883637721715637969776263212),(436,8670816494187637473308),(448,66497856775233633371127836),(450,13423403111),(451,14362927207),(454,842266049990615142),(455,869299193969451110),(459,2631784690891199453978831659315932156179873820),(462,108863933456486),(463,819724959357976638),(464,7969898771131109802080),(465,106115623796838),(466,222658218901580),(467,1468233958575226952),(470,1416241616779893615192824942443187785156599833),(482,3542139695506580029456),(484,14027432032),(485,58337681405931213911490604),(486,14027399264),(488,869297543224590364),(489,14026940512),(490,8670816494190054064172),(510,4685950412021083480093),(512,2576140874392781290742434960359449),(518,436889297707253777),(521,14564384864),(527,14564270176),(528,14563876960),(535,69825297080375),(547,3911142140323983622172),(548,14832853088),(550,14832738400),(564,122610245099616),(580,122609573568608),(581,141302210764896),(582,141301808111712),(584,8191345279406278180960),(585,9445732885817342558304),(599,855785096552456294),(607,130857454321766),(614,60480052191273),(623,15637749862),(624,574464024742419781414476505113),(649,1648386740300103743),(653,16040452198),(696,436900846807425041),(713,17248559200),(716,213862125879372),(718,27202085455049552476389380),(719,218255339962372),(721,220459195646028),(728,215507366297616),(733,216061149134924),(734,3252501),(737,3252503),(740,14610226646838981910546),(742,38387305910397901178519568),(743,3350821),(745,3252519),(747,3350823),(748,3579091737044815364113),(752,3350833),(756,3252549),(758,3252551),(759,1941725),(761,4095654622005155168302),(762,217710416576588),(763,35736879570961),(765,224307486343244),(766,31435318297265438485323793),(770,69825834000439),(774,69825834000443),(775,2875675),(781,534855083523274103454310801556),(783,531454995149824019),(801,4353931535042644164655),(804,876636),(810,69826370822199),(823,572022030372397118),(832,1807988108998335512592),(833,884795),(834,3911115109376611991556),(838,53330676531229),(842,436900846807285789),(845,35737349365785),(846,3911115109377417396240),(847,118210990096486),(849,6912770084),(851,11745435750),(857,753723),(858,483373),(860,574459795568361208039364018278),(867,128657491828933),(871,129204898570342),(872,4095654622002202001424),(873,69822948237334),(874,1787947745307435021),(876,1040492),(884,59380607975460),(885,119859250946199),(886,531457195314110505),(887,6161744002556537618502),(891,999917878961954963),(894,35738288889881),(896,53330676416541),(900,56630687899686),(906,6510043165),(907,69826907979838),(909,572010482077253648),(912,1040476),(914,106115691372688),(915,1076482915011870838),(916,995415928669397190),(917,572004985391734809),(920,1810559),(921,122060220735686),(926,1004372544080232510),(928,468396903785242629),(931,8523710556),(940,102263104741408),(941,571992890763616281),(943,572022030372134943),(944,38387896309796549945917471),(947,968374536876777616),(948,35738087579673),(954,1765480877145907216),(955,1491063),(956,53330676416537),(957,531457195313979417),(958,360328107062009881),(959,468400752277266437),(962,4686022466316049661978),(963,828762947690086502),(965,69825297129531),(967,5638727773255976118991888419274760),(968,633895425929192633554361434208),(969,69823350825001),(971,31435392066224583753220100),(972,7248551965),(974,4095654622005155168305),(979,106115556016156),(980,572024229194113079),(982,11678236689),(985,38387305919409498479984711),(986,69825498456095),(987,53330676473887),(988,31435318297265438351237145),(992,3837359656632313913361),(994,122060220711065),(995,118761685827679),(997,38387305887873854989656080),(999,53330676359185),(1003,745501),(1004,794715),(1006,3247018808627530489881),(1008,6612335433154843613242178327060488),(1012,35738288906269),(1018,107),(1019,11275640979),(1021,1071965574308085862),(1025,572024229798092847),(1028,69826908110942),(1030,3579082729848782200849),(1032,842274297670394025),(1034,122060220735590),(1035,794701),(1037,688321261383786147337877004296),(1039,572024230804963375),(1042,6912581668),(1048,106114550341728),(1056,680091924392255496),(1063,3911115109379162546180),(1068,314473646569893875051563532364),(1074,8523595838),(1075,69826908110910)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2287748,get4 s2287748 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2287748 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x193c00b81130045 0x3a2005c63f0016 0xb541494017805a 0xbbc05d8016805b) (w 0x3c09c802e8063 0xeac1ee83690456 0xbbc09183430512 0x274029864d0062)) (q (w 0xbe05d816d0ca2 0x2ec32682ef002d 0x1a0c2b6843b002f 0xa9a018c6250f32) (w 0xd0c14483ab05d6 0x5b404e864d002e 0xc6018801789f2 0x2034124815b0d01))) (q (q (w 0x604380868d0d2a 0x7fc018840b0886 0x213c25340318c4a 0x18943cc802e808b) (w 0x183c2334017802e 0x4cc2018099022a 0x1dc2428481026a 0x1edc3ec86810106)) (q (w 0x1a3412484430e2a 0x5c0b68181068e 0x5e312803103fe 0x12fa017c2370755) (w 0x5c011403183ea 0xeaa00bc64f0016 0x64c0a283430512 0x137c11b8225009b)))) (q (q (q (w 0x132034c05f05de 0x7f4114822703d2 0x17c034849b0992 0xbbc0aa80e10666) (w 0x1fc165864d0246 0x3ac07681ff0542 0x137c1748030809b 0x64c1b980468063)) (q (w 0x3841ea82e30756 0xbbc0aa82d5005a 0x2c407a402d8246 0x1a74308807b045e) (w 0x16f42e988170b76 0x1f6405c87690496 0x19343bc83410fea 0x126c2648543005a))) (q (q (w 0x103c026864b0062 0x61c00581ff0226 0x5e32780170046 0x722016c03d0d39) (w 0x2c00b864f000e 0x19440258030800f 0x1e431281870392 0x155c2208044808f)) (q (w 0x159c2b681d10ab2 0xc424d84c9104a 0x1e402383890c96 0x8c32780070a06) (w 0x1e62003c0170016 0x2ec021400b8a06 0xcc40b18344802f 0xbdc176831f06c2))))) (q (q (q (q (w 0x18fc148803185a2 0x2c35a81cd0c9a 0x2e0038023104a 0xd741b2819f0249) (w 0x1160c783448087 0x1ad432682f70745 0x194a005c00b000e 0x11e06080cb0d3e)) (q (w 0x49410d805f072d 0x1c3d382f7062a 0x66c1af404b8016 0x72c311404d8086) (w 0xb443d3804d0086 0x18941308006809b 0x2c003804d00d3 0x8f438a864c809b))) (q (q (w 0x1c005806f85a2 0x13403486250046 0x17c1d481bc809b 0x494185834d0096) (w 0x2c00387a705ee 0x7fc37484f90176 0xb441b0804d09ae 0x66c00587a70216)) (q (w 0x13e4122404b800e 0x156c12d85650096 0xbdc092864d00be 0x1e9c168810b06c2) (w 0x12e003819b0016 0x193417b82d1018d 0xb0c025864b0e2a 0x18940268023000e)))) (q (q (q (w 0xb4408580428097 0x189403780438f4e 0x2c00380230096 0x13609b82e48097) (w 0x176420683e306f5 0x79c28985b102e6 0x14fc03e82af055a 0x16ec05f86110936)) (q (w 0x1fd440b84f90bda 0x1dec3ec85670172 0xc4326855b052e 0x18fc16087770c96) (w 0x42c16880eb0076 0x33c03940318086 0x1741b0818f033e 0xc40ff808b059a))) (q (q (w 0x3ac168810b0086 0x12c00580070f4e 0x114c198400b8046 0x1c5432682f702fa) (w 0x12c00580eb0076 0x1e00382d10046 0x8e281800b8db2 0x61401e83c10109)) (q (w 0x10e40880448063 0x116264805101ed 0x1bb432a866f0be5 0x66c00b404b861a) (w 0x15343ba8716802f 0x5e163801680a3 0x176394833707ed 0x1e42034c721000d)))))) (q (q (q (q (q (w 0x1be2c9844d0792 0xa32038c3810639 0x137c1c780890222 0xd8a03bc14901da) (w 0xba03cc28f0912 0x404037864d04a2 0x137c01180070826 0x91c14281f2805f)) (q (w 0x138432682f50212 0xbc32983830e56 0x8c076800709be 0x8c4123402f8b26) (w 0x42402a831d00df 0x1c01181010c9a 0xfbc2b987dc80ab 0x194c065837901fa))) (q (q (w 0x1504328802f00aa 0xbe325814f000e 0x15e428582f500f1 0xfdc07284530566) (w 0x1c2a085930826 0x1ac2e64055870a 0xaf4285824f0ae6 0x194c1bc870901fa)) (q (w 0x13e42dd860700aa 0x4fc2b387d70fea 0x52416080770f4e 0x19440768555005e) (w 0xbe31280070046 0x107c06c872702e1 0x1c2aa8541005e 0xbe2c9802301da)))) (q (q (q (w 0x15542b4843b013d 0x1cf424940558b26 0x10842aa85690876 0x6a41b182f504f6) (w 0x8c012800701da 0xbe0178593058e 0xacc28580dd0a4d 0xfdc229848908d2)) (q (w 0x8c003841301ca 0x1de3ac864e80d7 0x17f203cc16f000e 0x1f5c1a387cb0106) (w 0x1c2648341027e 0x226036825e8107 0x142c286808301fe 0xde4384826903b6))) (q (q (w 0x126c011864f0ca2 0x194c0b78007029e 0x8a2045c0790c4a 0x17bc21c82dd05be) (w 0xf4c0438241016e 0x15e4039850b08a6 0xbd4196832b10ce 0x155403580790116)) (q (w 0xe1424d802301da 0x1ae00385410992 0xd641e981ed0ecd 0xacc1d5850b02ba) (w 0xfec1fb845308d2 0x8c20980db01ca 0x5ec0414087800e 0xf406880c88107))))) (q (q (q (q (w 0x140429383bb0726 0x20c0fc874709f2 0xde4134850b0a1a 0x194c32786511006) (w 0x150424d814f0aaa 0x1ac04384c9000e 0x8c0768555070a 0x1cf201ec0070c4a)) (q (w 0x3c07186f704fa 0x1ae1c68731003e 0x3b42aa864f00ee 0x8c26f80070a82) (w 0x104c0b7803d03ea 0x2261958088810f 0x1a6c0af87ad0d01 0x3fc182827d060e))) (q (q (w 0x1fec285851b10ce 0x150432780870706 0xf40fa80230c4a 0x652043c02f000e) (w 0x104c06d83ab0892 0x24e1c1839c811b 0xf43678087011a 0x1d4068403d805e)) (q (w 0x15e4039850f0a1a 0xcb4195865310ce 0xfdc03c808b05ea 0xe142aa848d0916) (w 0x132400385410936 0x193417e864e80f3 0xb2045c007010f 0x5ec09f80f30fae)))) (q (q (q (w 0xd5c10980e0805b 0xbbc10483ab00ca 0x193c3288307005a 0x1c312814f0046) (w 0x207c286808b05ea 0x114c23482b30e2e 0x104c1fd83f70182 0x1c2a083850aaa)) (q (w 0x20c083402d80f2 0x19441bc82690a1a 0x126c0a785550c9e 0x194c26480070a82) (w 0xb6312802d00f3 0x193c306806b0c99 0x1c2a085550046 0x137c076841303ea))) (q (q (w 0xf401680930046 0xb6017802301da 0x193c325830309c1 0xe0c00386250ca6) (w 0x1f1c3d4403d89be 0x104c2aa864f0c96 0x12fa035c007070a 0xfe428580c10552)) (q (w 0x1ea4181845310ce 0x15042aa864f0c96 0x1ac26f8413000e 0xf403c862480d7) (w 0xb6017802d00d6 0x1ccc1cc84690d8d 0x7c4044403d883e 0x142c229849101fe))))))) (q (q (q (q (q (q (w 0x155401188670af2 0x3a035c0070a82 0xafc00f80e30246 0xf41bb84b903b6) (w 0xbbc03582f50412 0x1dc059878a807b 0x142c1d340798c9a 0x13e42fa85250bda)) (q (w 0x1b643eb87f5027e 0x1cc403c803d000e 0x150401180ed0c9e 0x107c1e68389000e) (w 0x132424d83e109c6 0x124081403d83f6 0x12dc2ba81b108be 0x1404292850b10ce))) (q (q (w 0x1a8c25384f909f6 0x13241c3839906ce 0x1c2a085550936 0x20e017864e8093) (w 0x1a04060807b01e5 0x1a6c0bb827d060e 0x1c011817b0dfa 0xbd417140898076)) (q (w 0x224177806b0236 0x1cc411c801f001e 0x1240fa860d0c9a 0xa8401e80830ca6) (w 0xbc312802301da 0x138c20f83cd000e 0xec4427401f805a 0x1594253801d0852)))) (q (q (q (w 0x142c286852509f2 0x192c3d4830310ce 0x132424d85410aaa 0x7ec327801d800e) (w 0xf341c4802301da 0xc0c05a403d89c6 0x1894329864b00b6 0x7c01e864f003a)) (q (w 0xb41c483cd09c6 0x1c017802301da 0xbc0b6864e803b 0x85200fc01d0542) (w 0xc0c325402d833a 0xe143e284530e2e 0x5b201ec0070a82 0xf4024c0070c0a))) (q (q (w 0x194c1818080807b 0x124003855502da 0x7c00e8083007a 0x70c3778216807b) (w 0x12624d84c90d46 0x9cc19d822d0051 0x3541d581210d4e 0x5b403f864d046e)) (q (w 0x7bc007836f079a 0xd9c00f864f0092 0xbc2a0801106ee 0x8c07684e3000e) (w 0x108402983a106e2 0xd02008c01d007a 0x1d6c390850102ea 0x1c34182fd0f16))))) (q (q (q (q (w 0x1c94027802a803b 0x46008863e803f 0x51c0a080630209 0x40432940298246) (w 0x164c11f864d0e56 0x8c166864b0216 0x44003802b83fe 0x12941ca402f8c4a)) (q (w 0x149c34e83bb00ae 0x13e427d85010fae 0x59c36c864d00ce 0x42c00884d7000e) (w 0x52c02a85930046 0x6e4078817902de 0xf60088041000e 0x8c024c31900dd))) (q (q (w 0xb640da80a8809f 0x1a1409681c7053a 0x1f5c359813f0fea 0x2b4057804f0c9a) (w 0x53c2aa8651007a 0xbc3128011000e 0x164c04f8360805f 0x1e9c13581a30216)) (q (w 0x189201ec023000e 0x20c2015c0070056 0x1cc434e82030486 0x1f5c188813f0fea) (w 0x2ac0bc80490c9a 0x1c2c980230a82 0x964013404f8022 0x149c1b788310356)))) (q (q (q (w 0x13e41ef82030476 0x12432686830e62 0x164c1e6802b009e 0x8c312803b0216) (w 0xbc20f80070aaa 0x98a013c011007a 0x27c249816708a6 0x9c21081a9000e)) (q (w 0x192c39885930046 0x164c00f402b800e 0x6a415082c3011e 0xac01180270842) (w 0xc3c2878866803f 0xff43f440278a82 0x5fc3eb80070d3a 0x1b6409f84fb0f26))) (q (q (w 0x1a2015c0070c9e 0x7c015402f8876 0x7c327402b8022 0x1b1c3dc8650807b) (w 0x1941e483b906ce 0xc1c10483c50756 0x10a4326886505ea 0x1404223801d084e)) (q (w 0x1c843fa85f709f2 0x9ac01186d90f26 0xec003862509ae 0x46008802b007a) (w 0xbbc3fa801d0c99 0xf431280230022 0xf3403c40118056 0x1c01e802d0052)))))) (q (q (q (q (q (w 0x4405d819d0842 0x7c011802b04d6 0x1dc0ba88648023 0x1c843fa8501010e) (w 0xac00882ef0db2 0x4600f8023000e 0x1e9c034843b0051 0x7605d819b0046)) (q (w 0x1e1432a84f10095 0x11040a0810f0c9a 0x1e9c00e80690876 0x15540cd85410046) (w 0x192c05d8011000e 0x1e9c038835a803f 0x7e00f86248053 0x194c20b86a70c35))) (q (q (w 0x2ec0cd863f04c2 0x192c0088007007e 0x88a00fc625003e 0x1bac09387870fee) (w 0x17c0a3813d0512 0xd6c19087250646 0x9405d80bd0216 0x8c3d3819b0586)) (q (w 0x193200fc01f0c4a 0x7c3258039003a 0xe1402e8308803b 0x18fc3298017082e) (w 0x8c3d38011000e 0x192c01f80bb0336 0x7c0038011003a 0x340ec40178c4a)))) (q (q (q (w 0x4f414481270012 0x1c94191805f028e 0x2ec085835b0642 0x66c16180250432) (w 0x189400b80230f4e 0x1b402681c48013 0x67c10d831d00e6 0xa2006c7a7031e)) (q (w 0xbc08583d1059a 0x2407581ff0046 0x73c25440178c9a 0xb6c27d849d0b3a) (w 0x19bc0ee80c30802 0xac4369842f0dda 0x103c011830d0caa 0x1504008801b09ae))) (q (q (w 0x48c326401d800e 0x8c00e801701c2 0x110434240178012 0x143403481c7087a) (w 0x34c3a0861f0152 0xfc00b81e5099a 0x1504004801109ae 0x100200bc64b000e)) (q (w 0x1954158842f049e 0x760038011081e 0x30c3c2807d0b91 0x1b4c00e84f101be) (w 0x15542a082970caa 0x7600380110036 0x187c0f583130559 0x1e5c29d849f0186))))) (q (q (q (q (w 0x7e00385410956 0x74c00281b3023d 0x15542a08023003e 0x3d2002c0070022) (w 0xcc15780850daa 0x8c38d81eb04e2 0x4400d840f0a82 0x219a001c003000e)) (q (w 0x150400183130c86 0x6407a4003800e 0x14ec25580130033 0x216420780050006) (w 0x4400385410aaa 0x17842eb85cf0bea 0x1f0406b40038bf6 0x17b41bf8003002a))) (q (q (w 0x17d423c847b0bd2 0x150400584fb10b2 0x1c01f8555081e 0x44034843d0882) (w 0x61423d80508007 0x3ba002c011000e 0x50200dc07d0136 0x8dc006835700c2)) (q (w 0x1942006c64d0f4e 0x3405580ef008e 0x13e427d885908f6 0x7400184d50016) (w 0x1a421d843d0882 0x155420785410046 0x2400b80070022 0x4c0794003867a)))) (q (q (q (w 0xdec00a82a50d46 0x1c008803f081e 0x64351400d8992 0x167c006836b006e) (w 0x6c29f82990536 0x16ec2f485ed000a 0x103c2a085a30bea 0x126c003803f0aaa)) (q (w 0x1a40088441087a 0x192c00480030fea 0x4f4053834e8007 0xd4c070800f00be) (w 0x137c35c80210e4a 0x1c2a081f5095e 0x1e9c16081970396 0x10c1e540058046))) (q (q (w 0x3616087a70632 0x176405887b30121 0xad406080ef081a 0x175439283cb031e) (w 0xe9403a81850b7e 0x8c3d3869d0b46 0x4420782c10542 0x126c00385410012)) (q (w 0x1d7c21e84410027 0x3432687f5004e 0x4431f80450046 0xf2a00ac0070a82) (w 0x19bc23f82f502de 0x44011800708ae 0x543a385010026 0x19343af80270fea)))))))) (q (q (q (q (q (w 0x18fc0228005001a 0x4420785410f4e 0x8c00385550012 0xd43c740058006) (w 0x205432840018002 0xdfc3be800d8ca6 0x44229845908f2 0x17d42f68859000e)) (q (w 0x10f400385410aaa 0x4e3fa80110882 0xeb42f687e102d1 0x115c00685f50082) (w 0x103c011845308b2 0x56003801109ae 0xacc40f82750da1 0x19243b08501002a))) (q (q (w 0x155420780130aca 0x4e00385410022 0x1a8c0f182011081 0x19441b684b9058a) (w 0x150426b840f0f66 0x116432984530936 0x3ca00ac0070022 0x5402081b9012e)) (q (w 0x17142f385d50002 0x103c2d18599074a 0x1c008845d08b2 0x6150801108f6) (w 0xd43bf814d04a9 0x4426b840f0046 0xb64051853e802b 0x3c0ea864d053e)))) (q (q (q (w 0x13e40dd81c100c6 0x1a1411084a7012a 0x8c35181c3038e 0x135c00385550a82) (w 0x10f41d285db0936 0xc2007c0110882 0x1040a6869d0ae2 0x5402c800f109e)) (q (w 0x16ac0008717103e 0x10f422087f50b32 0x4c08585550f4e 0x103c0038541067a) (w 0x1a401180090022 0x32000c003000a 0x142c145880908a6 0x15040088023046a))) (q (q (w 0x19bc3ce4003800e 0x192c181833f073e 0x1504008864f0aaa 0x428084fb000e) (w 0x193a002c0070db2 0x4341a040098002 0xc0c33788030b76 0x442a080090c96)) (q (w 0x140427d80050aaa 0x1032002c00b000e 0x4bc3e5827d0182 0x8d4001850b10ce) (w 0x13e419c80230c7e 0x1504000850109f6 0x4400480070c4a 0xe0b6863e8003))))) (q (q (w 0x2400282a10002 0x1f3c3da871a8003 0x3600880070f26 0x206a000c0090002) (w 0x1c6c2e1807b0556 0x10f42fa87790f6a 0x103c0c3850109f6 0x200c3908011000e)) (q (w 0x155400282a10c4a 0xc0008009000e 0x3400480050542 0x1a2000c00b0012) (w 0x80110886 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  intro h3 h26 h28 h30 h33 h56 h58 h60 h62 h64 h106 h122 h126 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u122 (R u121 (R u106 Z2975 106) 121) 122)
  have u114 := (R u122 (R u121 (R u106 Z2980 106) 121) 122)
  have u90 := (R u122 (R u121 (R u106 Z2982 106) 121) 122)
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
  have u67 := (R (R Z3904 u26 26) u90 90)
  have u97 := (R (R Z4021 u26 26) u90 90)
  have u39 := (R (R Z4023 u26 26) u90 90)
  have u103 := (R (R Z4024 u26 26) u90 90)
  have u50 := (R (R (R Z4028 u26 26) u90 90) u114 114)
  have u120 := (R (R (R Z4030 u26 26) u56 56) u90 90)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2287748 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z973,Z2228,Z3701⟩,⟨(R u7 Z343 7),(R u120 Z1217 120),(R (R Z2459 u64 64) u176 176),(R u7 Z343 7)⟩,⟨Z581,Z1559,(R u62 (R u50 Z2770 50) 62),Z581⟩,⟨Z774,Z1799,Z3257,Z774⟩⟩,⟨⟨(R u65 Z64 65),(R Z1046 u5 5),(R u106 Z2262 106),Z3939⟩,⟨(R u1 Z402 1),Z1341,(R u57 Z2499 57),(R u1 Z402 1)⟩,⟨Z644,Z1584,(R u120 Z2906 120),Z644⟩,⟨Z799,Z1870,Z3323,Z799⟩⟩,⟨⟨Z161,Z1128,(R u62 Z2343 62),(R (R Z3999 u26 26) u90 90)⟩,⟨Z493,Z1425,(R Z2643 u113 113),Z493⟩,⟨Z701,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R u60 (R u57 Z3000 57) 60),Z701⟩,⟨(R (R Z859 u89 89) u113 113),Z2029,Z3424,(R (R Z859 u89 89) u113 113)⟩⟩,⟨⟨Z289,Z1182,Z2401,Z4057⟩,⟨Z531,(R (R Z1495 u89 89) u125 125),Z2683,Z531⟩,⟨(R u71 Z739 71),Z1656,(R u57 Z3118 57),(R u71 Z739 71)⟩,⟨Z922,Z2170,Z3551,Z922⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R (R Z995 u28 28) u148 148),(R u60 Z2233 60),Z3753⟩,⟨(R u71 Z365 71),Z1222,Z2470,(R u71 Z365 71)⟩,⟨Z596,Z1564,(R u120 Z2795 120),Z596⟩,⟨Z778,Z1818,(R Z3262 u123 123),Z778⟩⟩,⟨⟨(R u65 Z68 65),Z1054,(R u37 Z2278 37),Z3948⟩,⟨(R (R Z436 u89 89) u105 105),(R (R Z1362 u28 28) u155 155),(R (R (R u50 Z2563 50) u58 58) u178 178),(R (R Z436 u89 89) u105 105)⟩,⟨Z652,Z1589,(R u120 Z2910 120),Z652⟩,⟨Z803,(R u101 Z1901 101),Z3351,Z803⟩⟩,⟨⟨Z181,(R u7 Z1137 7),(R u106 Z2356 106),Z4010⟩,⟨Z500,(R (R Z1442 u90 90) u124 124),(R u60 (R u50 Z2649 50) 60),Z500⟩,⟨(R u7 Z707 7),Z1634,(R u57 Z3010 57),(R u7 Z707 7)⟩,⟨(R u50 Z871 50),(R u120 Z2051 120),Z3445,(R u50 Z871 50)⟩⟩,⟨⟨(R Z298 u69 69),Z1193,Z2409,Z4074⟩,⟨(R Z545 u67 67),(R (R Z1499 u89 89) u125 125),(R u37 Z2703 37),(R Z545 u67 67)⟩,⟨(R u71 Z748 71),(R u50 Z1724 50),(R (R (R u62 (R (R Z3181 u30 30) u58 58) 62) u64 64) u190 190),(R u71 Z748 71)⟩,⟨(R Z938 u3 3),(R Z2191 u171 171),Z3635,(R Z938 u3 3)⟩⟩⟩,⟨⟨⟨Z35,Z1016,(R u60 Z2243 60),Z3820⟩,⟨(R u71 Z370 71),(R u120 Z1226 120),Z2483,(R u71 Z370 71)⟩,⟨Z605,Z1569,(R (R Z2829 u39 39) u56 56),Z605⟩,⟨Z788,(R Z1842 u164 164),Z3300,Z788⟩⟩,⟨⟨Z141,Z1080,(R u37 Z2287 37),(R (R Z3962 u26 26) u90 90)⟩,⟨(R (R Z465 u26 26) u42 42),(R (R Z1366 u28 28) u155 155),Z2606,(R (R Z465 u26 26) u42 42)⟩,⟨(R (R Z675 u30 30) u142 142),Z1594,(R u57 Z2922 57),(R (R Z675 u30 30) u142 142)⟩,⟨(R u1 Z814 1),(R u37 Z1910 37),Z3384,(R u1 Z814 1)⟩⟩,⟨⟨Z186,(R u7 Z1149 7),(R u106 Z2373 106),(R (R Z4022 u26 26) u90 90)⟩,⟨(R Z514 u3 3),(R (R Z1468 u30 30) u157 157),(R u60 Z2656 60),(R Z514 u3 3)⟩,⟨(R u7 Z716 7),Z1641,(R u57 Z3014 57),(R u7 Z716 7)⟩,⟨(R u50 Z883 50),(R u120 Z2056 120),Z3500,(R u50 Z883 50)⟩⟩,⟨⟨(R u71 Z330 71),(R Z1204 u56 56),Z2418,Z4113⟩,⟨(R (R Z570 u28 28) u140 140),Z1540,(R u37 Z2716 37),(R (R Z570 u28 28) u140 140)⟩,⟨Z761,(R u106 Z1753 106),Z3226,Z761⟩,⟨Z948,Z2201,Z3661,Z948⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1021,Z2254,Z3825⟩,⟨(R u1 Z392 1),(R u57 Z1250 57),Z2487,(R u1 Z392 1)⟩,⟨Z628,Z1580,(R u120 Z2837 120),Z628⟩,⟨Z795,Z1865,Z3318,Z795⟩⟩,⟨⟨Z157,Z1122,(R (R Z2325 u105 105) u125 125),Z3972⟩,⟨Z477,(R (R Z1390 u89 89) u123 123),(R Z2618 u179 179),Z477⟩,⟨Z687,Z1603,(R u57 Z2926 57),Z687⟩,⟨(R Z833 u145 145),Z1957,Z3390,(R Z833 u145 145)⟩⟩,⟨⟨(R Z272 u5 5),(R u71 Z1171 71),Z2388,(R (R Z4033 u26 26) u90 90)⟩,⟨Z523,(R (R Z1472 u30 30) u157 157),(R u50 Z2663 50),Z523⟩,⟨(R u7 Z723 7),Z1647,(R u62 (R u57 Z3111 57) 62),(R u7 Z723 7)⟩,⟨(R (R Z914 u90 90) u114 114),(R (R Z2086 u33 33) u42 42),Z3519,(R (R Z914 u90 90) u114 114)⟩⟩,⟨⟨(R u7 Z339 7),Z1210,Z2437,Z4152⟩,⟨Z574,Z1555,Z2753,Z574⟩,⟨Z769,Z1773,(R (R Z3234 u64 64) u191 191),Z769⟩,⟨Z961,(R (R Z2219 u105 105) u123 123),Z3668,Z961⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),Z982,(R u60 Z2229 60),Z3703⟩,⟨(R u7 Z344 7),Z1219,(R (R Z2460 u64 64) u176 176),(R u7 Z344 7)⟩,⟨Z593,Z1560,(R u62 (R u50 Z2771 50) 62),Z593⟩,⟨Z775,(R (R (R Z1813 u67 67) u97 97) u103 103),(R (R Z3258 u123 123) u125 125),Z775⟩⟩,⟨⟨(R u65 Z65 65),Z1050,(R u106 Z2264 106),Z3940⟩,⟨(R u1 Z405 1),Z1353,(R u57 Z2503 57),(R u1 Z405 1)⟩,⟨(R Z647 u69 69),Z1585,(R u120 Z2907 120),(R Z647 u69 69)⟩,⟨Z800,(R u37 Z1885 37),Z3324,Z800⟩⟩,⟨⟨(R Z162 u3 3),Z1129,(R u62 Z2345 62),Z4001⟩,⟨Z496,Z1426,(R (R Z2644 u113 113) u123 123),Z496⟩,⟨Z702,(R (R (R Z1630 u30 30) u64 64) u160 160),(R u60 (R u57 Z3001 57) 60),Z702⟩,⟨Z864,(R (R Z2034 u39 39) u56 56),Z3425,Z864⟩⟩,⟨⟨Z290,Z1183,(R Z2404 u39 39),Z4060⟩,⟨Z535,(R (R Z1496 u89 89) u125 125),(R u120 Z2692 120),Z535⟩,⟨(R u71 Z740 71),Z1657,(R u57 Z3123 57),(R u71 Z740 71)⟩,⟨Z924,Z2181,Z3610,Z924⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R Z996 u28 28) u148 148),(R u60 Z2240 60),Z3754⟩,⟨(R u71 Z367 71),(R u120 Z1223 120),Z2471,(R u71 Z367 71)⟩,⟨Z597,Z1565,Z2806,Z597⟩,⟨Z779,Z1819,(R (R Z3263 u123 123) u125 125),Z779⟩⟩,⟨⟨(R u65 Z69 65),Z1058,(R u37 Z2281 37),Z3952⟩,⟨Z440,(R (R Z1363 u28 28) u155 155),(R (R (R u50 Z2565 50) u58 58) u178 178),Z440⟩,⟨Z656,Z1590,(R u120 Z2911 120),Z656⟩,⟨Z804,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3372,Z804⟩⟩,⟨⟨Z182,(R u7 Z1139 7),(R u106 Z2362 106),(R (R Z4017 u26 26) u90 90)⟩,⟨Z503,(R (R Z1443 u90 90) u124 124),(R u50 Z2650 50),Z503⟩,⟨(R u7 Z710 7),Z1636,(R u57 Z3011 57),(R u7 Z710 7)⟩,⟨Z876,(R u120 Z2053 120),Z3449,Z876⟩⟩,⟨⟨(R u7 Z304 7),Z1194,Z2411,Z4078⟩,⟨Z546,Z1528,(R u37 Z2710 37),Z546⟩,⟨(R u71 Z749 71),(R u50 Z1728 50),(R (R u62 (R (R Z3183 u30 30) u58 58) 62) u190 190),(R u71 Z749 71)⟩,⟨(R Z940 u3 3),(R Z2193 u171 171),Z3644,(R Z940 u3 3)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1017,(R u106 Z2250 106),Z3821⟩,⟨Z386,(R u120 Z1227 120),Z2484,Z386⟩,⟨(R Z621 u5 5),Z1571,(R (R Z2830 u39 39) u56 56),(R Z621 u5 5)⟩,⟨Z790,(R Z1843 u164 164),(R u120 Z3310 120),Z790⟩⟩,⟨⟨Z152,Z1110,(R u37 Z2290 37),Z3964⟩,⟨Z467,Z1384,Z2613,Z467⟩,⟨(R (R Z676 u30 30) u142 142),Z1595,(R u57 Z2923 57),(R (R Z676 u30 30) u142 142)⟩,⟨(R u1 Z819 1),(R u37 Z1913 37),Z3385,(R u1 Z819 1)⟩⟩,⟨⟨Z187,(R u71 Z1163 71),Z2382,(R (R Z4026 u26 26) u90 90)⟩,⟨(R Z519 u3 3),(R (R Z1469 u30 30) u157 157),Z2657,(R Z519 u3 3)⟩,⟨(R u7 Z719 7),Z1642,(R u57 Z3015 57),(R u7 Z719 7)⟩,⟨(R Z885 u26 26),(R u120 Z2057 120),Z3501,(R Z885 u26 26)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R Z1205 u56 56),(R Z2432 u103 103),Z4140⟩,⟨(R (R Z571 u28 28) u140 140),(R (R Z1551 u90 90) u126 126),(R Z2722 u181 181),(R (R Z571 u28 28) u140 140)⟩,⟨Z764,(R u106 Z1756 106),Z3231,Z764⟩,⟨Z950,Z2203,Z3663,Z950⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1022,Z2256,Z3854⟩,⟨(R u1 Z396 1),(R u57 Z1251 57),(R u57 (R u50 Z2490 50) 57),(R u1 Z396 1)⟩,⟨Z631,Z1581,(R u120 Z2839 120),Z631⟩,⟨Z796,Z1866,Z3319,Z796⟩⟩,⟨⟨Z158,Z1123,Z2329,Z3975⟩,⟨(R u106 Z479 106),(R (R Z1391 u89 89) u123 123),(R Z2619 u179 179),(R u106 Z479 106)⟩,⟨Z697,Z1604,(R u57 Z2927 57),Z697⟩,⟨(R u65 Z840 65),Z2011,Z3413,(R u65 Z840 65)⟩⟩,⟨⟨Z284,(R u71 Z1172 71),Z2389,Z4038⟩,⟨Z525,(R Z1473 u157 157),(R u60 Z2667 60),Z525⟩,⟨(R u7 Z725 7),Z1653,(R u62 (R u57 Z3112 57) 62),(R u7 Z725 7)⟩,⟨Z917,(R u122 (R u106 Z2155 106) 122),Z3524,Z917⟩⟩,⟨⟨(R u7 Z340 7),(R u120 Z1212 120),Z2439,(R u7 Z340 7)⟩,⟨Z575,Z1556,(R u62 (R u50 Z2758 50) 62),Z575⟩,⟨Z770,(R (R (R Z1787 u3 3) u33 33) u39 39),(R (R Z3235 u64 64) u191 191),Z770⟩,⟨(R Z966 u67 67),(R (R Z2220 u105 105) u123 123),Z3670,(R Z966 u67 67)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z992 u28 28) u148 148),Z2230,Z3746⟩,⟨(R Z360 u136 136),Z1220,(R (R Z2461 u64 64) u176 176),(R Z360 u136 136)⟩,⟨Z594,Z1562,(R u62 Z2773 62),Z594⟩,⟨Z776,(R (R (R Z1814 u67 67) u97 97) u103 103),(R (R Z3259 u123 123) u125 125),Z776⟩⟩,⟨⟨(R u65 Z66 65),Z1051,Z2267,(R (R Z3942 u26 26) u90 90)⟩,⟨(R u65 Z415 65),Z1355,(R u50 Z2560 50),(R u65 Z415 65)⟩,⟨(R Z649 u69 69),Z1586,(R u120 Z2908 120),(R Z649 u69 69)⟩,⟨Z801,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3327,Z801⟩⟩,⟨⟨Z178,(R u7 Z1132 7),(R u62 Z2349 62),Z4005⟩,⟨Z497,Z1428,(R (R Z2646 u113 113) u123 123),Z497⟩,⟨Z703,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u60 (R u57 Z3002 57) 60),Z703⟩,⟨Z865,(R (R Z2035 u39 39) u56 56),Z3427,Z865⟩⟩,⟨⟨Z293,Z1184,(R Z2406 u39 39),Z4067⟩,⟨Z538,(R Z1497 u125 125),(R (R Z2697 u114 114) u124 124),Z538⟩,⟨(R u71 Z742 71),Z1658,(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190),(R u71 Z742 71)⟩,⟨Z926,Z2185,Z3613,Z926⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1000,Z2241,Z3756⟩,⟨(R u71 Z368 71),(R u120 Z1224 120),Z2480,(R u71 Z368 71)⟩,⟨Z598,Z1566,Z2817,Z598⟩,⟨Z785,Z1822,(R u120 Z3298 120),Z785⟩⟩,⟨⟨(R u65 Z71 65),(R Z1075 u69 69),(R u37 Z2284 37),Z3953⟩,⟨Z441,(R (R Z1364 u28 28) u155 155),(R (R (R u50 Z2567 50) u58 58) u178 178),Z441⟩,⟨Z659,Z1591,(R u57 Z2919 57),Z659⟩,⟨Z805,(R u37 Z1907 37),Z3380,Z805⟩⟩,⟨⟨Z184,(R u7 Z1146 7),(R u106 Z2366 106),(R (R Z4018 u26 26) u90 90)⟩,⟨Z509,(R (R Z1444 u90 90) u124 124),(R u50 Z2651 50),Z509⟩,⟨(R u7 Z713 7),Z1637,(R u57 Z3012 57),(R u7 Z713 7)⟩,⟨(R u50 Z877 50),(R u120 Z2054 120),Z3469,(R u50 Z877 50)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1196,Z2414,Z4106⟩,⟨Z551,Z1529,(R u37 Z2712 37),Z551⟩,⟨(R u71 Z751 71),(R (R Z1734 u33 33) u42 42),(R (R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64) u190 190),(R u71 Z751 71)⟩,⟨Z945,(R Z2194 u171 171),Z3645,Z945⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1018,(R u106 Z2251 106),Z3823⟩,⟨Z387,(R u120 Z1228 120),Z2485,Z387⟩,⟨(R Z625 u5 5),Z1572,(R u120 Z2833 120),(R Z625 u5 5)⟩,⟨Z791,(R Z1844 u164 164),(R (R Z3313 u124 124) u126 126),Z791⟩⟩,⟨⟨Z155,Z1120,(R u101 Z2304 101),Z3965⟩,⟨(R u106 Z470 106),(R Z1388 u89 89),(R Z2615 u179 179),(R u106 Z470 106)⟩,⟨(R (R Z678 u30 30) u142 142),Z1597,(R u57 Z2924 57),(R (R Z678 u30 30) u142 142)⟩,⟨(R u1 Z823 1),(R u101 Z1938 101),Z3386,(R u1 Z823 1)⟩⟩,⟨⟨(R Z190 u67 67),(R u71 Z1167 71),Z2383,(R (R Z4027 u26 26) u90 90)⟩,⟨Z520,(R (R Z1470 u30 30) u157 157),(R u60 (R u50 Z2661 50) 60),Z520⟩,⟨(R u7 Z720 7),Z1644,(R u62 (R u57 Z3106 57) 62),(R u7 Z720 7)⟩,⟨Z891,(R u57 Z2076 57),Z3505,Z891⟩⟩,⟨⟨Z334,(R Z1206 u56 56),(R Z2434 u103 103),Z4142⟩,⟨(R (R Z572 u28 28) u140 140),Z1553,(R u101 Z2729 101),(R (R Z572 u28 28) u140 140)⟩,⟨Z765,(R (R Z1761 u97 97) u114 114),(R (R Z3232 u64 64) u191 191),Z765⟩,⟨Z952,Z2214,Z3665,Z952⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1028,Z2258,Z3866⟩,⟨(R u1 Z398 1),(R u57 Z1253 57),(R u57 (R u50 Z2493 50) 57),(R u1 Z398 1)⟩,⟨Z635,Z1582,(R u120 Z2841 120),Z635⟩,⟨Z797,Z1868,Z3321,Z797⟩⟩,⟨⟨Z159,Z1124,(R u62 Z2332 62),Z3979⟩,⟨(R u106 Z481 106),(R Z1392 u123 123),(R (R Z2641 u113 113) u123 123),(R u106 Z481 106)⟩,⟨Z699,Z1606,(R u57 Z2928 57),Z699⟩,⟨(R u65 Z843 65),Z2022,Z3415,(R u65 Z843 65)⟩⟩,⟨⟨Z285,(R u71 Z1175 71),Z2392,Z4042⟩,⟨Z526,Z1476,(R u120 Z2679 120),Z526⟩,⟨(R Z728 u143 143),Z1654,(R u57 Z3116 57),(R Z728 u143 143)⟩,⟨Z919,(R u122 (R u106 Z2160 106) 122),Z3545,Z919⟩⟩,⟨⟨(R u7 Z341 7),Z1213,(R (R Z2456 u64 64) u176 176),(R u7 Z341 7)⟩,⟨Z577,Z1557,(R u50 Z2760 50),Z577⟩,⟨Z771,(R (R (R Z1788 u3 3) u33 33) u39 39),(R (R Z3236 u64 64) u191 191),Z771⟩,⟨(R Z969 u67 67),(R (R Z2222 u105 105) u123 123),Z3689,(R Z969 u67 67)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R Z994 u28 28) u148 148),(R u60 Z2231 60),Z3752⟩,⟨(R u71 Z362 71),(R u120 Z1221 120),Z2463,(R u71 Z362 71)⟩,⟨Z595,Z1563,(R u120 Z2783 120),Z595⟩,⟨Z777,(R (R (R Z1817 u67 67) u97 97) u103 103),(R (R Z3260 u123 123) u125 125),Z777⟩⟩,⟨⟨(R u65 Z67 65),Z1053,Z2276,Z3944⟩,⟨(R u65 Z424 65),Z1358,(R (R (R u50 Z2562 50) u58 58) u178 178),(R u65 Z424 65)⟩,⟨(R Z651 u69 69),Z1588,(R u120 Z2909 120),(R Z651 u69 69)⟩,⟨Z802,(R u101 Z1891 101),Z3328,Z802⟩⟩,⟨⟨Z179,(R u7 Z1135 7),(R Z2351 u42 42),Z4009⟩,⟨Z499,Z1437,Z2647,Z499⟩,⟨Z704,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u60 (R u57 Z3003 57) 60),Z704⟩,⟨(R u50 Z868 50),Z2050,Z3443,(R u50 Z868 50)⟩⟩,⟨⟨(R Z295 u69 69),Z1187,(R Z2408 u39 39),Z4071⟩,⟨(R Z541 u67 67),(R (R Z1498 u89 89) u125 125),Z2700,(R Z541 u67 67)⟩,⟨(R u71 Z745 71),Z1712,(R (R (R u62 (R (R Z3180 u30 30) u58 58) 62) u64 64) u190 190),(R u71 Z745 71)⟩,⟨Z935,Z2188,Z3632,Z935⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z1009,(R u60 Z2242 60),Z3757⟩,⟨(R u71 Z369 71),Z1225,Z2482,(R u71 Z369 71)⟩,⟨Z599,Z1568,Z2824,Z599⟩,⟨Z787,(R Z1839 u164 164),(R u120 Z3299 120),Z787⟩⟩,⟨⟨Z87,Z1076,(R u37 Z2285 37),Z3959⟩,⟨Z451,(R (R Z1365 u28 28) u155 155),Z2594,Z451⟩,⟨Z665,Z1592,(R u57 Z2920 57),Z665⟩,⟨Z811,(R u37 Z1908 37),Z3382,Z811⟩⟩,⟨⟨Z185,(R u7 Z1148 7),(R u106 Z2368 106),(R (R Z4019 u26 26) u90 90)⟩,⟨Z512,(R (R Z1446 u90 90) u124 124),(R u60 Z2655 60),Z512⟩,⟨(R u7 Z714 7),Z1639,(R u57 Z3013 57),(R u7 Z714 7)⟩,⟨(R u50 Z880 50),Z2055,Z3496,(R u50 Z880 50)⟩⟩,⟨⟨(R u71 Z321 71),Z1199,Z2415,Z4107⟩,⟨(R (R Z569 u28 28) u140 140),Z1534,(R u37 Z2714 37),(R (R Z569 u28 28) u140 140)⟩,⟨Z758,(R u106 Z1749 106),Z3211,Z758⟩,⟨Z947,(R Z2195 u171 171),Z3651,Z947⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z1019,(R u106 Z2253 106),Z3824⟩,⟨(R u1 Z389 1),(R u57 Z1248 57),Z2486,(R u1 Z389 1)⟩,⟨Z626,Z1579,(R u120 Z2834 120),Z626⟩,⟨Z794,Z1857,Z3317,Z794⟩⟩,⟨⟨Z156,Z1121,(R u101 Z2317 101),Z3968⟩,⟨(R u106 Z473 106),(R (R Z1389 u89 89) u123 123),(R Z2616 u179 179),(R u106 Z473 106)⟩,⟨Z680,Z1598,(R u57 Z2925 57),Z680⟩,⟨(R u1 Z825 1),(R u101 Z1940 101),Z3388,(R u1 Z825 1)⟩⟩,⟨⟨(R Z270 u5 5),(R u71 Z1169 71),Z2385,(R (R Z4029 u26 26) u90 90)⟩,⟨Z522,(R (R Z1471 u30 30) u157 157),(R u60 (R u50 Z2662 50) 60),Z522⟩,⟨(R u7 Z722 7),Z1646,(R u62 (R u57 Z3110 57) 62),(R u7 Z722 7)⟩,⟨Z902,(R u57 Z2080 57),Z3506,Z902⟩⟩,⟨⟨(R u7 Z337 7),Z1209,Z2435,Z4146⟩,⟨Z573,Z1554,(R (R Z2748 u113 113) u125 125),Z573⟩,⟨Z768,Z1765,(R (R Z3233 u64 64) u191 191),Z768⟩,⟨Z958,(R (R Z2217 u105 105) u123 123),Z3666,Z958⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1032,(R u106 Z2260 106),Z3868⟩,⟨(R u1 Z401 1),(R u57 Z1254 57),(R u57 (R u50 Z2497 50) 57),(R u1 Z401 1)⟩,⟨Z637,Z1583,(R u120 Z2902 120),Z637⟩,⟨Z798,Z1869,Z3322,Z798⟩⟩,⟨⟨Z160,Z1126,(R u62 Z2339 62),(R (R Z3981 u26 26) u90 90)⟩,⟨(R u106 Z484 106),(R (R Z1393 u89 89) u123 123),(R (R Z2642 u113 113) u123 123),(R u106 Z484 106)⟩,⟨Z700,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R u57 Z2929 57) u58 58) u185 185),Z700⟩,⟨(R u65 Z849 65),Z2026,Z3417,(R u65 Z849 65)⟩⟩,⟨⟨Z287,Z1177,Z2394,Z4053⟩,⟨Z529,Z1487,(R u120 Z2680 120),Z529⟩,⟨(R u71 Z736 71),Z1655,(R u57 Z3117 57),(R u71 Z736 71)⟩,⟨Z921,(R u106 (R Z2165 u105 105) 106),Z3550,Z921⟩⟩,⟨⟨(R u7 Z342 7),(R u120 Z1215 120),(R (R Z2458 u64 64) u176 176),(R u7 Z342 7)⟩,⟨Z579,Z1558,(R u62 Z2762 62),Z579⟩,⟨Z772,(R (R (R Z1791 u3 3) u33 33) u39 39),Z3247,Z772⟩,⟨Z970,Z2223,Z3696,Z970⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
