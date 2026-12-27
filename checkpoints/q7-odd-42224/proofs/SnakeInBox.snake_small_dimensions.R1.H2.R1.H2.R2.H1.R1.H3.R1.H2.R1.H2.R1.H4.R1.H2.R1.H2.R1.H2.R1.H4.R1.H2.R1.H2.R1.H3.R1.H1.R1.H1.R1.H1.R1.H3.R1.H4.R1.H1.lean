import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s2445857 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 16644882534) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3959840787) (lf 1585320401457348640) (lf 3359035)) (node (lf 11879456909) (lf 1564857) (lf 136905372803241) (lf 3424627)) (node (lf 15235113123) (lf 1925339) (lf 62129856946225) (lf 126454307012636)) (node (lf 129204227498147) (lf 14564368585) (lf 17114718399) (lf 1695811))) (node (node (lf 11074183301) (lf 101167217803412) (lf 15772475619) (lf 3539273)) (node (lf 46732801122309) (lf 46734412161093) (lf 9224444023324234498218) (lf 3473791)) (node (lf 125905424130211) (lf 8707854109071898083468) (lf 811059) (lf 126455112319016)) (node (lf 1062946280693907620) (lf 16846151899) (lf 3227907) (lf 16913031292))) (node (node (lf 110510650499205) (lf 105015911211163) (lf 1062975421309026468) (lf 3178845)) (node (lf 14631010459) (lf 125908377182341) (lf 132507057873069) (lf 16912449543)) (node (lf 8412526040113556504708) (lf 123709085556937) (lf 8523849851) (lf 16644407340)) (node (lf 16040452267) (lf 68725718556701) (lf 3293455) (lf 15034081376))) (node (node (lf 647199) (lf 3557138461) (lf 132506789404901) (lf 3408231)) (node (lf 1318945) (lf 128106595131529) (lf 9298240007367613317292) (lf 16107044888)) (node (lf 1333091880732508196) (lf 1531274456545771588) (lf 16846119099) (lf 139650057355316)) (node (lf 11879702697) (lf 8265136760400524181660) (lf 3457321) (lf 131955623329876)))) (node (node (node (node (lf 13020446852) (lf 138554572243056) (lf 13020446852) (lf 13020446852)) (lf 1532083) (lf 15101321437) (lf 3350935)) (node (lf 11879587985) (lf 1515681) (lf 9150666052579047833768) (lf 3219847)) (node (lf 55528088969251) (lf 6241755205) (lf 1657386792661942320) (lf 139648446742556)) (node (lf 1053944579064422562) (lf 16711885001) (lf 2089201) (lf 14228676692))) (node (node (lf 73735) (lf 1515701) (lf 1876069) (lf 3260747)) (node (lf 117110136283269) (lf 55530236715013) (lf 62129722712109) (lf 10469212167)) (node (lf 99517413531813) (lf 778319) (lf 2056403) (lf 139649252048936)) (node (lf 1433647) (lf 9224371956933029675162) (lf 3350935) (lf 13893173320))) (node (node (lf 109960827576452) (lf 855786745484361882) (lf 65427854647335) (lf 3440993)) (node (lf 88521223397517) (lf 1630279) (lf 139104396091621) (lf 11543085080)) (node (lf 10847144907794593103878) (lf 8855446076609906966728) (lf 8523833451) (lf 12080144436)) (node (lf 8781505959783715651750) (lf 139103053766869) (lf 3424537) (lf 15436734566))) (node (node (lf 1695889) (lf 1564735) (lf 136905372803303) (lf 3178861)) (node (lf 10625473221738958618640) (lf 647245) (lf 69826572574823) (lf 92369446043676)) (node (lf 1333091880732491784) (lf 121510599237829) (lf 1711436586065690716) (lf 12482895930)) (node (lf 132503030833321) (lf 1826911) (lf 3309867) (lf 125359358771296)))) (node (node (node (node (lf 78582687194285503361908741) (lf 139654889193596) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 3557072917) (lf 6913040483) (lf 3211591)) (node (lf 46730922074131) (lf 581699) (lf 16040960235) (lf 3441021)) (node (lf 55528357437477) (lf 14832771277) (lf 1007735) (lf 11274838056)) (node (lf 90673421184014633310388236) (lf 1794139) (lf 2072801) (lf 15302418532))) (node (node (lf 22541666164741) (lf 2039993) (lf 1603340847750594596) (lf 3227987)) (node (lf 116560313360516) (lf 117111747322053) (lf 62129722662989) (lf 12482723847)) (node (lf 125906229469349) (lf 1827023) (lf 1728691) (lf 13087637548)) (node (lf 4228243495) (lf 68725718605909) (lf 3514795) (lf 126457259802696))) (node (node (lf 95117487743109) (lf 1126002723126591642) (lf 13208400242012120989734) (lf 3539297)) (node (lf 720662262378037388) (lf 1035941177416278210) (lf 139104127590605) (lf 1597464)) (node (lf 15503532199) (lf 5704933395) (lf 17114833147) (lf 13893009460)) (node (lf 62125695672361) (lf 139103322218709) (lf 3277083) (lf 2031823))) (node (node (lf 2214731789) (lf 1564859) (lf 136904835915945) (lf 3408241)) (node (lf 123156108116112) (lf 1695949) (lf 69826438291503) (lf 10469531676)) (node (lf 8560118009301034123400) (lf 972894631594852500) (lf 139105000063196) (lf 125356808634426)) (node (lf 11879653521) (lf 17114587355) (lf 3309873) (lf 138553498501216)))) (node (node (node (lf 13221568645) (lf 101167217918116) (lf 6913024035) (lf 3408201)) (node (lf 29138736029701) (lf 1630403) (lf 16040943843) (lf 3359103)) (node (lf 55528894341157) (lf 13758931085) (lf 1007715) (lf 13892911144)) (node (lf 130303739125925) (lf 14832853203) (lf 1144052860462170336) (lf 16107724912))) (node (node (lf 40134926016521) (lf 136901614280873) (lf 128108474425541) (lf 3473749)) (node (lf 1261025489527668744) (lf 125907571875973) (lf 62129722466349) (lf 15301640199)) (node (lf 125905692565637) (lf 62128917192777) (lf 16712016057) (lf 123156845821996)) (node (lf 12819243183) (lf 68725987057741) (lf 3162383) (lf 139651399532616))) (node (node (lf 112711552966797) (lf 8389091381) (lf 1071984270166999206) (lf 3457381)) (node (lf 990879889489035404) (lf 1477224663142154248) (lf 9298240007368016167116) (lf 14227767320)) (node (lf 15503581351) (lf 1794259) (lf 17114816747) (lf 126455917625396)) (node (lf 11216124826914795126800) (lf 121510330736797) (lf 3326247) (lf 17047347326))) (node (node (lf 5436088337) (lf 2089151) (lf 136904835899593) (lf 3506545)) (node (lf 11476967587) (lf 1794255) (lf 9372026984762365821102) (lf 13892812828)) (node (lf 10994736874783114616866) (lf 1728711) (lf 14093884496544902398014) (lf 138550948364346)) (node (lf 1466419) (lf 53332690051105) (lf 3424565) (lf 16644866148))))) (node (node (node (node (node (lf 1335429) (lf 138553901154406) (lf 1335429) (lf 1335429)) (lf 1482931) (lf 12986944728738600452128) (lf 3473723)) (node (lf 10805715081) (lf 1564849) (lf 136904835670185) (lf 3252619)) (node (lf 8338730055520019054755) (lf 1053962173398220994) (lf 62129722499121) (lf 131951865233436)) (node (lf 129205167038635) (lf 16711885013) (lf 1148555359906676926) (lf 1597519))) (node (node (lf 13221666949) (lf 1515687) (lf 15504007331) (lf 3162443)) (node (lf 99516339626117) (lf 55530505183301) (lf 1941613) (lf 3506559)) (node (lf 99517413499043) (lf 1695823) (lf 679987) (lf 131952670539816)) (node (lf 1062946280693907596) (lf 14967070875) (lf 3252619) (lf 17046683715))) (node (node (lf 110512261111941) (lf 138001528610971) (lf 1062977070777794724) (lf 3318163)) (node (lf 14631256219) (lf 7822338331541218279556) (lf 139104127639781) (lf 17046683655)) (node (lf 1368103) (lf 132505178579145) (lf 8389615723) (lf 138550008840236)) (node (lf 12819226791) (lf 105181121517887267174711324) (lf 3326223) (lf 15301640271))) (node (node (lf 647215) (lf 8389042221) (lf 136904835916005) (lf 3457383)) (node (lf 53328528793625) (lf 128107668906121) (lf 1957999) (lf 2031640)) (node (lf 10920688686960707141640) (lf 1531274456545771540) (lf 9372081034554964132026) (lf 12482797626)) (node (lf 132503030849705) (lf 9298167940976811344028) (lf 3506473) (lf 16644735060)))) (node (node (node (node (lf 4630585349) (lf 139654083887216) (lf 4630585349) (lf 4630585349)) (lf 1466531) (lf 15101305049) (lf 3547567)) (node (lf 7674638256168252833928) (lf 1450145) (lf 9150666052578913616040) (lf 3375485)) (node (lf 55528894275619) (lf 7315497029) (lf 1657386792527724592) (lf 94569274638376)) (node (lf 1417261) (lf 123709622493385) (lf 2089185) (lf 15033172035))) (node (node (lf 319495) (lf 12416622761) (lf 59930162520133) (lf 3342667)) (node (lf 98966516703364) (lf 55531042086981) (lf 68726792478821) (lf 11274616839)) (node (lf 95119098552453) (lf 909391) (lf 2056371) (lf 98967589650476)) (node (lf 3288719399) (lf 1810525) (lf 3449251) (lf 116561655005256))) (node (node (lf 109962438189188) (lf 1126004372998078634) (lf 13208400242012121219142) (lf 3473761)) (node (lf 121506840682651) (lf 12027628456416746422278) (lf 132507057823949) (lf 12080021528)) (node (lf 11342766243) (lf 8855446076609906966672) (lf 8523833435) (lf 13087703092)) (node (lf 1450033) (lf 121510733455517) (lf 3473689) (lf 16107044943))) (node (node (lf 1695919) (lf 69823216705583) (lf 132506789404873) (lf 3211631)) (node (lf 10805813393) (lf 745551) (lf 62129856897071) (lf 94568469331996)) (node (lf 6789194545579406164104) (lf 121510599237781) (lf 16980599021) (lf 13893058618)) (node (lf 11879686289) (lf 69825498701915) (lf 3457325) (lf 126458870415456)))) (node (node (node (lf 9463472261) (lf 1387137825643986964) (lf 7181475939) (lf 3227975)) (node (lf 46732801122323) (lf 680003) (lf 15906726115) (lf 3473789)) (node (lf 29139809902597) (lf 15906513101) (lf 974947) (lf 13087604776)) (node (lf 97318390292645) (lf 6241869907) (lf 2040049) (lf 15435874371))) (node (node (lf 40134925950981) (lf 16711622825) (lf 1603336999258325028) (lf 3375445)) (node (lf 153933775577108) (lf 125907840344261) (lf 62129722662957) (lf 1695751)) (node (lf 125905424130181) (lf 1958095) (lf 137454121795762) (lf 109962706092076)) (node (lf 7449468967) (lf 53332555767885) (lf 3547567) (lf 131954818023496))) (node (node (lf 95118293082253) (lf 9224227823600260169882) (lf 128108608413863) (lf 3375461)) (node (lf 990879889489084564) (lf 1646665) (lf 139104127590573) (lf 13422362648)) (node (lf 11745419427) (lf 12470404363979179180050) (lf 16980599019) (lf 116560312827956)) (node (lf 62125695672337) (lf 123709890928797) (lf 3211553) (lf 16912449615))) (node (node (lf 3288473609) (lf 12819325103) (lf 128108608430249) (lf 3441009)) (node (lf 1335331) (lf 1679555) (lf 110620845065368920025317422) (lf 13087506460)) (node (lf 8560118009301034107016) (lf 990909030104334484) (lf 2089087) (lf 126456320278586)) (node (lf 16174686377) (lf 1144037465621479630) (lf 3326257) (lf 139653010145376)))) (node (node (node (lf 10000375941) (lf 101167217918100) (lf 15504023779) (lf 3424585)) (node (lf 46730922074117) (lf 1728707) (lf 16846282987) (lf 3383707)) (node (lf 55528894275589) (lf 15906611405) (lf 1007699) (lf 116559507521576)) (node (lf 130303739125901) (lf 16846135515) (lf 3162371) (lf 2031683))) (node (node (lf 40134926082057) (lf 16711622825) (lf 1062977070778040516) (lf 3490133)) (node (lf 1269787) (lf 125908377247941) (lf 68726792429645) (lf 15435874311)) (node (lf 125906229436549) (lf 53331750363153) (lf 16711884985) (lf 125355869110316)) (node (lf 16040468655) (lf 53332555702301) (lf 3211535) (lf 14227767375))) (node (node (lf 918820095555379332) (lf 3959791645) (lf 1044962122311188646) (lf 3506533)) (node (lf 4228128799) (lf 1477224663142137864) (lf 9298240007368016167084) (lf 15033171992)) (node (lf 1035923583082487970) (lf 1744981) (lf 17114816731) (lf 131953475846196)) (node (lf 97318524526761) (lf 139103053717661) (lf 3375401) (lf 123159530176596))) (node (node (lf 5436219409) (lf 12819325103) (lf 136904835899561) (lf 3539313)) (node (lf 12013838499) (lf 1925327) (lf 9372026984762097385646) (lf 116558702215196)) (node (lf 96218878664867) (lf 1827015) (lf 14093884496544365527102) (lf 139650460008506)) (node (lf 3959857203) (lf 53332689952801) (lf 3473717) (lf 138553766936676))))) (node (node (node (node (node (lf 1597573) (lf 139653412798566) (lf 1597573) (lf 1597573)) (lf 12550840499) (lf 1585320401457250336) (lf 3522875)) (node (lf 11879456905) (lf 1564833) (lf 9150666052579048063176) (lf 3449251)) (node (lf 1351717) (lf 1679437) (lf 1657386792662171728) (lf 16644276252)) (node (lf 129205167022243) (lf 15101272265) (lf 2089213) (lf 1695939))) (node (node (lf 13221798021) (lf 1564839) (lf 15772442787) (lf 3195211)) (node (lf 117108525670533) (lf 55531042054213) (lf 62129722712165) (lf 3539327)) (node (lf 125905692565667) (lf 663631) (lf 13651140118577370775602) (lf 16644374568)) (node (lf 1062944631225090188) (lf 14698569883) (lf 3285391) (lf 17047249022))) (node (node (lf 110512261177481) (lf 102816351084699) (lf 1892455) (lf 3375457)) (node (lf 1286173) (lf 8412634141899923931268) (lf 130307900350637) (lf 10469212184)) (node (lf 56627600613411) (lf 114912724066449) (lf 8389615707) (lf 139649520484396)) (node (lf 16040452263) (lf 123709890978005) (lf 3375385) (lf 15302516836))) (node (node (lf 9961593105864873607174) (lf 8389042205) (lf 128108608659657) (lf 3506535)) (node (lf 53328528777241) (lf 8560262142083443769540) (lf 62129856929895) (lf 16912449560)) (node (lf 1333088032240467976) (lf 1531270608053633044) (lf 2072701) (lf 13087752250)) (node (lf 11879686313) (lf 9298167940976811278492) (lf 3522857) (lf 138552693194836)))) (node (node (node (node (lf 4630618117) (lf 16913465468) (lf 4630618117) (lf 4630618117)) (lf 12550824099) (lf 8302034753247350751392) (lf 3178821)) (node (lf 1220629) (lf 104465954111648) (lf 1925227) (lf 3391869)) (node (lf 29140078370853) (lf 5167947789) (lf 16175194349) (lf 98967321215016)) (node (lf 3288703013) (lf 136903762026697) (lf 2072825) (lf 15033983072))) (node (node (lf 581639) (lf 16711622837) (lf 59930162274341) (lf 3178833)) (node (lf 116558702747780) (lf 55531042021381) (lf 59930565189677) (lf 11543085063)) (node (lf 125905692598437) (lf 1712335) (lf 1859795) (lf 102266124582956)) (node (lf 4228259887) (lf 53332555817045) (lf 3482023) (lf 123158724870216))) (node (node (lf 109962438246537) (lf 1126004372998078618) (lf 13208400242012121219110) (lf 3490145)) (node (lf 86322065875085) (lf 12027736546106338197510) (lf 132507057823917) (lf 12482723864)) (node (lf 127004935774371) (lf 1728595) (lf 8523833403) (lf 109963242962996)) (node (lf 62125695688749) (lf 139103053766813) (lf 3490073) (lf 16107823216))) (node (node (lf 13825851536) (lf 69823216705567) (lf 132506789404841) (lf 3285391)) (node (lf 15100813469) (lf 876623) (lf 69826572574767) (lf 98966515908636)) (node (lf 8560118009301034123428) (lf 990910679573217476) (lf 16980599005) (lf 116560715481146)) (node (lf 16174686381) (lf 69825498701855) (lf 3522861) (lf 131956428636256)))) (node (node (node (lf 10000343173) (lf 99517816152213) (lf 6778806307) (lf 3342663)) (node (lf 29139004497941) (lf 811075) (lf 16846266603) (lf 3506557)) (node (lf 55528894308389) (lf 14832738501) (lf 974931) (lf 109962437656616)) (node (lf 130304007577771) (lf 104576584825608357357961242) (lf 2040033) (lf 15436636262))) (node (node (lf 22541666230281) (lf 12416622761) (lf 13134568224772871192612) (lf 3391829)) (node (lf 153933305774088) (lf 112713432342661) (lf 68727060930637) (lf 14227767303)) (node (lf 99517413499013) (lf 1712209) (lf 8523800679) (lf 13892943916)) (node (lf 7449600047) (lf 68725987057749) (lf 3211529) (lf 16644636744))) (node (node (lf 112710479126669) (lf 3959857197) (lf 131407143526599) (lf 3391845)) (node (lf 990879889489084556) (lf 1477224663142154308) (lf 130307497500845) (lf 647192)) (node (lf 127005338427555) (lf 1745107) (lf 16980599003) (lf 123157382692916)) (node (lf 62125695639569) (lf 123709890863261) (lf 3211559) (lf 16913129596))) (node (node (lf 5435957257) (lf 17114325179) (lf 136905372803301) (lf 3457393)) (node (lf 2617548835) (lf 1794253) (lf 132507192090855) (lf 109961632350236)) (node (lf 1400875) (lf 990910679573102740) (lf 14093884496544902529118) (lf 131953878499386)) (node (lf 132503030800529) (lf 1843297) (lf 3375413) (lf 126459138850916)))) (node (node (node (lf 11074117765) (lf 828761849185206420) (lf 15772459235) (lf 3457353)) (node (lf 46732801155093) (lf 1859779) (lf 16040943787) (lf 3408255)) (node (lf 95119098552483) (lf 14832738445) (lf 1007667) (lf 123156577386536)) (node (lf 130304007577765) (lf 14832853147) (lf 3187075) (lf 2031811))) (node (node (lf 79791760605864921497911300) (lf 1531963) (lf 1062977070778040484) (lf 3539285)) (node (lf 10404368998033204142098) (lf 117111747289221) (lf 68726792429613) (lf 16107044871)) (node (lf 8412490009117514285188) (lf 62128917192721) (lf 136904768684216) (lf 126455380754476)) (node (lf 11745452199) (lf 68725987057693) (lf 3244303) (lf 14228774996))) (node (node (lf 647185) (lf 8389091373) (lf 1071984270166769830) (lf 3539301)) (node (lf 6375612447) (lf 119310502125765) (lf 8855504637150434525356) (lf 15301640216)) (node (lf 1384489) (lf 51132995625029) (lf 17114816699) (lf 16644472884)) (node (lf 11879702701) (lf 139103053652125) (lf 3408169) (lf 125358553464916))) (node (node (lf 9731940489) (lf 17114325179) (lf 128108474212521) (lf 3359091)) (node (lf 15235063971) (lf 1794243) (lf 1974385) (lf 123155772080156)) (node (lf 102816082665643) (lf 122060287918278) (lf 14093884494345342271550) (lf 13422362691)) (node (lf 3557187619) (lf 53332555735073) (lf 3506485) (lf 139653278580836))))) (node (node (node (node (node (lf 1597603) (lf 16644964464) (lf 1597603) (lf 1597603)) (lf 12148170915) (lf 1585320401323032608) (lf 3277119)) (node (lf 14026940553) (lf 12416589985) (lf 8855486620552901755048) (lf 3187075)) (node (lf 29139809902627) (lf 7315529805) (lf 1657386792662171696) (lf 138548935098396)) (node (lf 1053937981860438178) (lf 16711950553) (lf 2089209) (lf 14227767363))) (node (node (lf 7231862348606289805445) (lf 104465954128038) (lf 8634112179769926238370) (lf 3244363)) (node (lf 117110136348821) (lf 46734143692805) (lf 68727060930667) (lf 196615)) (node (lf 125906229436579) (lf 647239) (lf 2056419) (lf 138549740404776)) (node (lf 1062946280693858444) (lf 16846119067) (lf 3326211) (lf 13422420040))) (node (node (lf 92368641532036) (lf 138001260044443) (lf 61029808136231) (lf 3408225)) (node (lf 88521223397525) (lf 8412670172895966150788) (lf 139104127639725) (lf 11274616856)) (node (lf 56628003282983) (lf 123709085524113) (lf 8389615675) (lf 102266661453876)) (node (lf 16040583343) (lf 123709890977949) (lf 3408153) (lf 15435874383))) (node (node (lf 1433745) (lf 8388976669) (lf 128108608659625) (lf 3359083)) (node (lf 53328528744465) (lf 7969930299079227113608) (lf 69826572574827) (lf 17046683672)) (node (lf 1333091880732508168) (lf 1531274456545656852) (lf 8389501021) (lf 109963645616186)) (node (lf 97318390276241) (lf 9298167940976408625308) (lf 3244331) (lf 139652204838996)))) (node (node (node (node (lf 4630814725) (lf 17047683198) (lf 4630814725) (lf 4630814725)) (lf 1482805) (lf 1859683) (lf 3195205)) (node (lf 29138736029715) (lf 565315) (lf 109412288176133265261609002) (lf 3416479)) (node (lf 24741763391493) (lf 7315628109) (lf 16175194289) (lf 102265856147496)) (node (lf 7315234853) (lf 1117015867454554312) (lf 2072817) (lf 15301640259))) (node (node (lf 1122313) (lf 1515689) (lf 1603340847750594628) (lf 3342673)) (node (lf 116560313417877) (lf 97926090784102505085681668) (lf 68727060930661) (lf 12080021511)) (node (lf 99517145063557) (lf 1695943) (lf 1859763) (lf 11543273516)) (node (lf 7449485359) (lf 68725987057755) (lf 3490053) (lf 125357748158536))) (node (node (lf 9887797112474236461060) (lf 1126004372998013082) (lf 13208400238163494748198) (lf 3514795)) (node (lf 121506572230805) (lf 15503794375) (lf 132507057627309) (lf 548888)) (node (lf 11745435815) (lf 6107603027) (lf 8255266875) (lf 12080242740)) (node (lf 62125695688745) (lf 123709890928845) (lf 3522841) (lf 2031695))) (node (node (lf 1187857) (lf 1432179320012783646) (lf 136904835915977) (lf 3375473)) (node (lf 15100813457) (lf 12175328519692063703106) (lf 69826438324327) (lf 102265050841116)) (node (lf 8560118005452542083208) (lf 990910679573217428) (lf 16980484317) (lf 123157785346106)) (node (lf 132503030833297) (lf 15101321435) (lf 3178801) (lf 16644833376)))) (node (node (node (lf 11074084997) (lf 101716973625493) (lf 7181492323) (lf 3375433)) (node (lf 46731190542357) (lf 1614019) (lf 15906726059) (lf 3539325)) (node (lf 55528088969221) (lf 15906480325) (lf 974899) (lf 11274936360)) (node (lf 95119232770189) (lf 14967087323) (lf 1974497) (lf 16107044931))) (node (node (lf 40133852274697) (lf 16711622837) (lf 1603340847750348836) (lf 3424597)) (node (lf 153933775577096) (lf 125908377215173) (lf 68727060930605) (lf 15033171975)) (node (lf 125906229502117) (lf 62128917192781) (lf 16712016089) (lf 116559775957036)) (node (lf 11879702699) (lf 53332555767837) (lf 3326221) (lf 138551887888456))) (node (node (lf 95118293049477) (lf 3959857181) (lf 1071984270166999238) (lf 3424613)) (node (lf 990878240020267148) (lf 1477220814650114056) (lf 139104127393965) (lf 1695768)) (node (lf 15503515811) (lf 14698586323) (lf 16980598971) (lf 125356405981236)) (node (lf 11215841098488869093392) (lf 139103053717709) (lf 3227943) (lf 17046683727))) (node (node (lf 3288604689) (lf 1564847) (lf 132506789388489) (lf 3482023)) (node (lf 11208532131) (lf 1925325) (lf 9372026984762366017742) (lf 10469629980)) (node (lf 10994520702001000833058) (lf 1777863) (lf 14093884496544902529086) (lf 16644522042)) (node (lf 8855234388183685070992) (lf 53332690051153) (lf 3391797) (lf 131956697071716)))) (node (node (node (lf 13221601413) (lf 99517749035156) (lf 15369789603) (lf 3490121)) (node (lf 46732801187861) (lf 1613893) (lf 15772442795) (lf 3441023)) (node (lf 99517145063587) (lf 15906480269) (lf 811091) (lf 125355600674856)) (node (lf 792728653582860428) (lf 14967070931) (lf 3195139) (lf 16912449603))) (node (node (lf 92918464454789) (lf 94905178124557991190806554) (lf 1044961022799544484) (lf 3359067)) (node (lf 120409073885339) (lf 125907840311429) (lf 110016824868412175078228012) (lf 2031623)) (node (lf 8412526037914533249156) (lf 101553901283135817486237712) (lf 2056315) (lf 131952938975276)) (node (lf 12819226795) (lf 68725718556749) (lf 3260687) (lf 15033172047))) (node (node (lf 253959) (lf 8389091357) (lf 1071983720075411622) (lf 3359079)) (node (lf 6375858207) (lf 128107668906183) (lf 9298240007368015970476) (lf 15435874328)) (node (lf 26940786663461) (lf 51132995510293) (lf 16846250171) (lf 138550545711156)) (node (lf 132503030849709) (lf 9298167940976811344076) (lf 3424553) (lf 126458065109076))) (node (node (lf 10805715085) (lf 140200551866543) (lf 136905372803273) (lf 3391859)) (node (lf 11476983971) (lf 1925315) (lf 62129856946257) (lf 125354795368476)) (node (lf 102815948431523) (lf 15101272277) (lf 17114816735) (lf 13423370312)) (node (lf 3557187603) (lf 1585320401457348688) (lf 3522869) (lf 131956831289446))))))
set_option maxRecDepth 524288 in
private def p2445857 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x179630585e48bdb182c2f645258d0a149230dc6850c3516be34785ae8023193c008461f8c9e187a30ec6770ce9170633b86628b7b19dc30e448f8d36123a1cac69b0729149634085248b5f19fc292448f8cce123a1cac63f07290d4e318835280cb170403245a78b7a0192008c5af002100062d380008a1b1604248850d09f1227620d85329123001444e487984122242177c32b05dd09ee104827a90ef081c43c486f845e21ba0a4c02b02910d4e1498352867f0c9419f42af851e0aba01ec02900790b3601682cc859700b4165458384fa160a1a5c20710ed0b0e14b82c2865b0cb41a54349865a0d221f9c33107e50b1614b82c489ef0ccc27b44f9866613e227dc33309f5109e14e842685a30a64168457d866215f24b4c4e912cf1044226496584e20a324b1c2cf08ad14ae29580648b0715742c149618aee141c0e785750a0e037c0ea85bf8b7e09ba2cfc59f0001257e01f816a92bb0a9416b460583020682300c60b0c0906e634d8600811302240dc495b883e040a4acc0210161255e21889558a42084a4a9c313011519f634d867c8cd705fc12546258abe092a279c18102050bbe17784f30c4a1a24335495187d20df218ec31b063a068a4a7c209129b157c0c1824a929704543fb41ef83b6079c03641df83de077c036494984ca0964377494781820932453c12d088519b624b819e8b7f229c032452b8cda16fa127c569020a128c0d34249849e14ac1244945822a1cea4a1c31b07bd0e6e1cd839d04990b1e14b82c68bc3084c2f0816092830ccc197845c927f053c113493d87320e5c1be493b862a0c44172493984ee01b249bc119021a1c7a435c1f110d524d628d8360926707c40364931897a12dc3fb492f86020f7a496c3390a1511de20d845687cf11dc21d43e387ce0bd41f148a580862292495c11d02fe067a494c17f0205249e02281708d0f15042bc459b8d0e166c000492584720882491c3db12430d541b9491f846a0882315c62b05dd24761aa8370906304540b445f7813a0ed405c88310bed246e1aa838106dd246619d82d8922f192420342e180320b840244915829e244e1388226922313942fc490f876a0d8a46cc51b06c518d615288d88bef17dc31a886d8426148c1b145e190da1782486c84d0a15242e146890983d6077403645b983ae16e403249078b9e10ba439c0e5080d19662b485cf90e619622e4c6850b9116ce2d985ce920b0e0c1b745bb8b760192481c8190c312406208844a91ff029c10d48fd80b2069247dc05911a916b62d685e091f323b410d48f7890623d61c4853c91e708ac478c151044d238e09488e2902b08d43d2881491df08a410c450381ca025c1db840706c6140c28f843091db008405645df8d0a177a475c319088123a604b88c891cf08b410c48e58672101a313c62705dd238e115821891c3213c46548df817223762f086770b95236e418863491b3104421748d7854a10da46ac0c301ad234e1db88ca91a310442598430919f10cc28f8364919b039405948cb854a0d9a464c0e51189231e14f8366918b00ec05c48c383ca069a460c52708fa10f245fc105042522f6233843c917702741b2405580aa035245cc14b044d18a615d8440821f043c0b445a585de169431448b780b2069a45ac1bd01fe0622459c4b30321173632785cc913b2274099816f087a10fc18b8019058522c619c82d8915f106c167846508b522b612582490ac20302450c3c9114122ae1048271049922a61028218914f16fc3368606914b04cc0b748a385760db2450c35706e5227e20d82b708ca10fa44ec133058210fa311c3ef06b20df224dc49b0a65078e0f1806c8b3b167431182ee913710442184899867a142a2bec3a307e515ee2be85110af5225e3ae81150ff122560e281bb02e1224e34886378d0a18da448c06d04f705f413d488f856e10ea446c4e90a09222e293857091131894177427b84f6092a443c5570aba1662442c11d02d5220e0bf8250910309cc036487d849a21f41284855876a101a32fc8550cbd21fe417836490fb06fc036487b883610ea43cc123043d21de091821890eb158412948738cee1a4a438c5ff0425207e109881f086506e60dc806c90df07840a7817090db16b42fd45eb8cee17aa435c1e100d921a6285843710cf19c432ac68f0ca9219608f821890c7081c10c4861859e116a427c407109e18d23c4c7890011195e34286568ecb1d94004485f8ebe21762c6875c90b715d434c864490b3080c10c4857883e10fa42ac69b0cdd214e03282ef0b761a24312485187a20dba326c64f0c991a36346884f8d1e191a426c8270ce1212e28388498aea211e34c866e908b0b041b9484388f610f234cc69b0d31205640a8218908313a4283483f86aa14ca41ec3db0ae120ee1c1853c90730d5c29945ff8b6617fa41bc35506f920d605a88338bee20c634785c6905f16c42fe467d8cfa1492416c0a7043d20ae02981a68b8718542d4c0650b52170a414c05300d918ee075806c8b6316c431d40f9834e068c07c8188904f1a3c34648258ca6208e34d865e8b470004032859f0d1216ea2d0c0010b461682410c431103f17ec40ec6770cb1206e34786348bf3000417785a10d06189a2d5c5ab0bf1206634785f68b7316e434385ee902f09040d14815823e04bc00442ff85fe0022409c2b706d9) (ReplayFast.packedGroup 6 0x73c0ea874307f61fec2eb821304ae0414146870704ee24e402981a7033e036426289ec8baf153404e86c10bea17f434c85cd0c3e26a43db803b118a22c4071896f130a09a414643fb8fe207ec04e87d30f3e1b0408a82130bfa17ec2e685b1103a277446789e3055618ac4e785a887cf16543f882310ef21d7c0fd86e50fca02743ea85d707ce1fec1fd825504261d0c08289b1100613a44e089ab04d2242a4e0c6a10c3a142419c89a90f6d0fee2a6809d0fa61b042fa85fd0bf61a642e6861f0b5a18744ca89a90f6e00ec46288b102ce27041fd861505990f9e2ca87f103f602743e9879f0d8204541f38213096217f42d889dd13c126661c489991005175e3f286e504621de43af81fb013a1f543e9879f09460f9c3fd85d704aa084c12b8743020a1c1c2628909051a09dc49c8053033e03644f6c18913d3000c05845d78bf618744d4892d0f6d0f9e08a82130bc217f42fd85b1103a18744ee88cf13c610c428382ab0c4e104420a84ed0bae052202ac58d0eee01541f349df89d214d42ba43e787ce140e2c7880687cf1f8c371875d0b221fbc2c2880f0a9a07ec3e883e70a4e154c2aa856b02f2140c4ef81cb03a21d044f489eb84ae1c124f4c8b713cf04e4092868093bf1f8c371875d13ce02744ef89c493cf1f44082810d08821d0418c8909034d27164e2821293bf1b8c3f1875d013a039438289df020a110418c82bf13cb02c406c49df842617ec4e085ad1002264c4ed87b48a070c143ae809d0f9e1afc3cd87f9112e084c2fe85fb0b9a16c4326881d132a233c4ee89e3053e18ac4ef81d1039e140c3a089970b521c1402c80e306420cd420249df842617f42e689950bf618742fa869913be17824f1c4a5082610c24f0c2130bfa17344ca85fb0c3a17d434c85e10bb218ac4efc3fb016527761a783ad06c50fee07185a9036213b428483fb0af5176627384a50a0d0f9e3f186e30a9a1d740fd809d0f9e1afc3cd857109460f9c3fc8897042617d42fe85fb0d3217342d8881d132a233c21882ab0a26147c2088413082a0d8c1d6862b0bb227740e789970b5209b6136857893bb084c2fd861d0a0e17840d9814887cf1d74269830384aa1d02056c2b307cd015610187770fa208a42c2858f0436086440788070042153418185530aaa05e402a80ac93b70acc232843a80ab08a410187d1131203dc113893901860152181c2030432086c1818570909713a44254303804202b425181050406262407e812701ee14cc3fc822704d20c0c1bc845f1002261420889b90d392766423850693af154c261857093ab04ec093868092ef00144bb49d38866197432d85ff0b62084c29188ba93a300ec05a49cf81c602ca4e6c2691355272e1c487b292f700144bd4945821a25124e4c5fd0b6222ea186c0290169003645d800d061a013a4e3c5b3016927162fe89c38b9a02ca4e0c5fb0c3a17d434c84e90a6a14241fd857491d3184c3c682cb0426112c2e085fa91bf237c418462d867e167431648cb812e0edc46588e8937f195430c48cb8b8e206c46549bd89a2130c4c7c751131d26ee088843093731954218435f8672142433d86730cf216cc1af49b790ce141a4dac3f306f9267e4cf85089367025c1db83629363106c231843c935f08b429e49ad820a21624d5c54d130926a623c88f4934f088c22d4859845a21624d2c1370431071622b845b038a13e2434c1d109660ce443449a3875a0ecc31549a189c6141a4cfc6790c9a101a4cec41b0b7a187428585090946138c21d8457053e0b2416a499b87122666237853c930b14d4274857692fb186c3394975828605922f4c2a5119d174604680970e0e261406c801d044114ae002897c82f300144ba40bd80ca14ac2f485d102f202f411f499787d60fb44294995806a039c05c4993807605a24c8c35106c5240e109890305b5263e00380050cfd26362f286209317260c05c498981461a024c3c4b311ad261610d82070d09260e2de85ca93030cdc429435f8c36193401d8339118a0b6c1af8406922f03941db891711d125fe16782e692fb001c3b2497b800e19d24bcc03b116125de003878892eb001c34049178672172448b497383a2142a4b8c50b0bbe19ca4b7c3270b860b324b6c463083625ae21f843d062e0b0a444c2370435168e38b87110b451e96029819e8f4314a41b7479d8582009426c81a68c4b05fc31280068f3310742994795841a0bf23c8c0bf0ac222aa3c6c1fd03fe16823c2c783063a068c18c83728f070c6c18b83728eff08243a5c27d0aba092a398c4130cf91c4e38f84af0e451bce10682508da314c41b9469b8dd2045437f468f852e0dca02dc01f00b514360d1819f098213340038005027d0c0e0e3850c85a30cbc16842cd864e0b32165c32705950b3614882cc85970a441654007800e0c0a002c005060500263cc80088d131e3400446858f420022341c6d100111a063ce80088cff1d2c00446778f2a002233ac6f30011199e3c880088cc71e94004464f8e260022321c731001118fe3bf80088c631e1400446098f06002217ec2fd00110a6614c800885370a6c00442f385e6002214bc29700110a7614e80088003182400045f38c1217ca2ecc6090bb116de30485b680cb190c03243538d060d4a2ebc6830bad184e34186128c1f1a24444459f8d12167a305c6890c1d)) (q (ReplayFast.packedGroup 6 0x16343bc85870ef615045298771121a072c19c83b504621a2c34a84470d321934387840708f603841468269130a1dcc0a8816d026204b451c874694a716343bc84af054a28dc51f809d0e8d24362ca876f067216343bc83b50b0e1dec2a08a530ee212bc4864a538b2a1dbc19c858d0ef20ed42c3877b0a82294c486c90d0ad1294e2ca876f06720b4c2c68779076a161c3bd82310d9a1ac43b187690946129c25b872d026e1d1c4a4809d14821c3c01d8a8d020a264c2fb85dd0bbe039c071881b0ce6294c2768508951b08c43b589b110561dcc49c84e9121603841af4a4188f6079409681731056110c00c8048888f16543b7858d0ef21a543268a430d22186c34b85e50d260ed42c3877b0a821ac43b1876902be14f41c48767067200ec52083ff05b623843b882a1094e111c0e78996888f1874223468d8ad21a341ff49018a6a13a44804a8b8862041408a88ef0e8d2a2619c8404950f26c453aca7508752a161bb845a8baf12942eb4a8386aa0db2540c4e9130a15ec2a4899694ff265c4b782a305a929f61e4836e94f7152c2ba4981867a260221ac51f086929e604a88c894ef045444d4a75804a0b0a539c3390a1129c625985069163206c1b14447867200ec284899d02ce22c4223877294df197c2254a6d83a2264a2e1c09d0b8529ae1c0881294d3008c14e488984062222533c5bd0c952996092813905fd298e20d845a94c314c41b74a5f8aa614ca4e9c38106e1270e1c18836919708e446549118c220b2a1a1c343064107d60de81f491f3046c109466b841a19aa0fac0ff030d078e0fa81e2919704a4454487f8406199647c88588bd321643af45c3822a170c290851f10fe084a084c5950211170e08a89d288eb113422581470b8504263f883b701ca025c23a87fb02121c9c2408483101217a43db41098fe211d43fd88cb0f6e11fc404846f1006039404b810914be26ca084c4110fa61e7c3608515069e0d444e186650cb62444219842f022e042425884a50bf1244620882ad0556244416586110b3e04244d64911889e112c0a2891088eb1fc423a847908f620243db89170e4d170e2e182ca94bf27fc31e4a5d86da0dbc52dc0230589182e10582968b6b0abc30585b4826f08dc4d28137044214bc103844100461d9252cc339007612bc52082a50a3210bc4df82da94af15d41a6c8470a09057e35885370a72161c2ca877b0ede15041da815f0ece00ec52083390ee2118c3b982d109d214d442d83e906fa2384298834d096e1cb44d28747013a236c487415f8a8211e423787710ee612bc20885690d161a4434988230cae18740af843094ab17243244a5386ce2774150885294a312f44dd4a4f86ca236e46d80b4949b080c116873910b2086c0918a2090b7216c1ff4a4b8b2a1faa524c5950e71291e38080a30ced28de1da8a370ad129162de863894870cf40738854948312bc01d82a51481238619c85690d221a4c34a861b0c3a1934458850b0a0a0ffc0e781d509d2238251fc3b50ad21a4431b8657147d29061da83390ad20b6c30d8690947f08b410188590436041404684310a3e243a0afc4e90a6a141c0af844c947b1d3423787589477216409a8123001128e6131872c946f1a4431b8366946b0b3c3d6482b83d620aa519c0a30f11080610083510b5d28c60d981af02c128be209842e945b189c20a85a094571aa437888529453189c30982ca944f11ac512c42302ae1162467c65510360ab408b88ce8be317c40ec4a2389ce15da510c6fd01461a2250fc3bf143b12d42b44a1b8452080c50cc219027604dc0938642942f0c9419483fe942b0c9419585049413105450448c78946159c46384409427106c232843c85270c341498852821f139422540318062043a508c41f088103d60b480f502cd05260a48166935b278c4d684b10c1d283e25884a5085a18ac000835101220d92506c7d5000e001434249778f7a25da505c7cd000e00140044a09821210c2477c20311dd281e09a8688940b02345004a0380ae198a500c2030452086a4ffc5b3016527f614d829d0a6527ee0e785090a1606cc216816093f30cdc1d983fe86130d8c184836493c316cc4f049f78baa05224fac021001123b606282030452086c476821885270a4c147836493e7134c2b849f18a9a037405949ef806a27b607380b6872b0d3c1d683eb0729278601a80b481bb036c06e857893830cac194857484db15341f6826c84d7153413584ed0aed26b64f184370556183a445c88b0881267e02a869f8e4e163439243e78e320f9a292c5250d3d26660518135044123861f6896e8baf12c431343e7800a001c327405580aa20341f383fb8b2620221f3c77907ce0fec3f245d181ca0edc19c899e87f70fec2e881d10bad17a619c88e08baf21643a1813502461a122e8c22d0dca17442eb89990ff5175e37285950fe226b42eb87b700760a9419c82db0c32206c32a85e88baf16543f8854d045a1f4c3cf86c1071214f4237880309d214d420889c10286113433088230b82195433786a113c610c428485d70aea12c419e826b132d270611683890a7a11bc40184110406089c13485d710b2086c34e80210caa1a14218812309661d0a4ccc8590276049c34245d7935626621f3c3e707f7161c40843e78ef21d7c0fd86e50fca02743ea82310b2a1fc41f381cb03a2) (q (ReplayFast.packedGroup 6 0x2444c84ae983aa073c4cb44ff89fe13b420383ff01ce265a573c27304912b9627489b690d30a944344ae380ae069a554c579036a15d2550c5e502d12a5640d8827154129a640d886c8de7157c379483982fa067a2bec561017e0932129c20906aa270c4da857d0ac220e41cb8253020224ca520c47f0ec5044e08981070b4124a61068423023a24a2452c4cf0982283227ac183098213d42504869822221a23cec2bd0f39214614888a482bf11c40af44e186aa214226dc4db05ee13824b0c9c112c128ae11d8a408f3b007c3ce42a9851e0aa2396c32b0e5926061928980909714d442549978652265a022c22f0089229619488a4926714b45344891845e24ca157c28f055d158e00185628def1bdc51545a38d56168a312c20d0c4911f623e889082bf08cc0af494188ce25020f0c22f03c121260e788488c0b1314302495f83ce257a4edc2331549071e11981c6872b152c1ca44cb8836276a056c4cb015925be016896e9467165455444c988d62a52230c4c908c11dae0538a328a571dac29541798fa205e20e1c55f0385016e18c805a8c0b04943024ae19406036256dc7d9000a2b6a087c34f06a20004087415b81fe056a087c6150c560b2c0874adf85b22b764c180b695b71f64003866295b308cc47b4ad586aa1f8a190c051004a005c0c98199049a022c19080cb01811dde12c8ad504e21dda56ac263051a07943a046b189a6069a287c7d102a2106c02284670a1e078422c8681128213e435884910885123e247865294530294340449b82a2082c45c842304ee0d5424d845e86cb027415283648af709c4514434d869a15ea4afc12b12bd28a61048226808b21ac0224861958605b408e8680808b0544239804510c122961f58a288a1f22e4090850f127111f623e88a4808b14bc0a88473008929fe413856894c7119c531486f8c1620e2346c3390a8212bc2b4868d0d221a4c34a83ed0c3618743268505080e139c27680e714fd10b6085842c83c321bc0a781e115aa005c0b64ad789662344433888c950f106c22b81c505ee12445434ad580ce0124437416f8a1e01240b7491584122452569c0a50cfd29a61b68a6906dd111e223836094b7089c298837c91a3046446848d390760d541c1847b08e20b444e189b505ea0e5c4828a5b06d9213e07283b7109e025c4694ad187d2216a567c12f0d11057e0af853c85530a8c15485f8959b15042ba4acb904a112a564c01902d52b1e097868494df29bc2824ac586e20dbc18a82c4958705b400b81709173082c45c4ac180a6035255fc25904ba1caa022c22702e2011449c4933841209c4113814f12662aea547c53509d212bc547850704d219bc11388230286259a426c4af076a141c4268568865b0c4c1964a8f8a8212bc5474865840e2192492c0a3025e2492163c317058d2af62578aaf0cb6195c2d8869115412aee31d828c9573164c55bc58d10112ad62c987fe956716343f24ab18b1a1fc2557c4af11352ab61f68578954f12bc2a08aa692d314d44b44aab8b0e164c4054aa98b261fb2553c5690a6a13a4345882312cd0b7e22c82df08bd21461bf8850946b114c168489584160a622c0ca350db61f6c38e890d0fd1143e0b6808502dd11560608250813f027c04a86d8807f054423884550b0200fc28781708937126c27c41c788e214f40af8151038e05c444a850f02a225ee54285818a5e1084113858109f1057e0a8837702bd250620d813302420a6422d41c788e214f41bb803f82a211c44a0815f08b6149c2978423044e27f40e3803f00d91be637c897a954b11c429e48eb8fa2130c26881788387155c2b08a0c837f06fc0e18102863f0c7c4754aa3824e218a550c8d90ad12a7e08a81ff011e084a507c3650a3e10ba216c42d141e0d3c1b24a9d826e1dda516c33907fd23362098a2c8c1b13a4226459b812a2332157c59b0c1a0aba54dc1af0356113254cc10b0b411186230887a952f045421b4a9589ea10844b1407380e601d4285490586aa2412241c47109060b42549c61d0b9527664ec85769523024404d859e951f261427489d8937f10bc4df82d4951b11ec29e4a8b8a8215a4426888c94a7118c29e4a39895e29da486c2a50b85238608a816091630a7c1b9484989d614223b4c4830ec70e3429e472d89da139c42946b1803200940b746a3867222322b1c12b00ae069c0cf84970311057e238845c826f04dc2c98774826f057c09b876c890f0d9c223ca4505b5057e2c687790b0e1dec2a085950ede08c41c1853d02be1d9c19c844708f611c43b8877305a212bc2748535106e22341f48848888f16543b785870ef608c41c1853d02be1d9c19c83550b1a1de42a086cd0e1e00ec22384630ee60b442748535106e26d41f483970aea0db4351829f0c3e0b6a223c70f0ece0d543bc877b0a8213f43588771090e12bc47083ab077a0db41b786ef014a0b14305876505ea0bdc21185630a65057e2c687790a8208c43588769135223dc23787710e1e1dcc257841109d214d454586530cae1a643398960826f08c4366858d0ef204dc3b3838911ee14f40af870e826f16343bc85950ede0ed42c3877b0a8208c436686b10ec61da41698339121a294c3b88447143e15a425184a7096e140439681370e8e252404e8a410e1e07540e7899710b60ffc28a88b10c8d111e36685950ede) (ReplayFast.packedGroup 6 0x7d40c98195142506de02d82710412155c12581b70f2205e41ee834103ea061c2bd89e9050e01b404080d8849f09641328263153a1c143a0824f0683016c484424f893209c44a7879102f2016404e85150a22145c1a087ef121e18f431b85ff0d22093c109434180b609c44a7879102f2016402380ed07aa036406a8681004200541a0449980b609c44a7879102f2016402383ab076a1fbc07680d901aa1a04010801512120d060cf81a7048e0c4c0458878856b11bc1c3853d0447088c02d8387059e188c237845d08b61264211829d000a0ad41a082e48ea3023404e86b289c3138401182cf05621a0431181790416108c52f47358076145404e88db06c51c6618083c909ed1be64008ad50fc61ed41678331106e26d41d083970a660db41b786d78046182a359c9050fbd196640087b5115e1fe2318c8330425179e3f1870507b62032296c3eb07da265c37b86c107b61ad227bc7e50e0e0f641e58a0c88ef0f6c1e483d70df10cc6211852d059e0e0441b89b5072e24ca197c80109021ffa02dc05b0fa10c8e119853c85f318d4433850485e3082412540cf875615c202dc05b0b1a1f52035c0010c2901a604780990001016e3e8806900b61962034c5870fb1016e2a082f100d608ec27b832f0662270c3de805b151a1f1417c80ce80b70cbc19889c30f7a1504178806b09ee01a41c487a905f21f1423d82fb094612dc39a812d03ca28ac221805b034d0bee19c83b515150be625782fa85e301ac11d84f70f021acc197832306621f2423b84710f8a161c29e87d90b2a1f044e183890f7a1b5c3d483b50d1901ae0358718819f23dc3d4406b8fa2196417c87510dae0cbc19889c30f7a02742c682310faa0bc41da806b10822a5408a85c70f8a02d44d485e680d70be43a8858d0faa1b5c197833113861ef4131873504b22a740f78143046202740ae84f700d6128c25787c508ee26a4318815b0f5206840e580ce909b155c2b84843828607ba416c1130c4d1606093813b05350be62c687d502ba2164500802105f21cd42c0825d027a17a454e47cd854a12bc1b0874b912615a223bc46308ed19662ca87c08c6304e409286308c4b04ac57145e780761ea22c1c0a7140113de27b87d08b03098c3a88229140223bc55185808a5709c41048557049513de2c987cc86670a6c29942fb876a196431a42f990b204d4091863085e30be417d833105e20ccc2a3854109ee14aa23bc32f066611da2c0c0210c6113de2c187d8891f08cc0b6432d846a2192163c41f058d0c1625989b711a10b1e090884283bf235c32b8673067214120a6c46f12c5040e11c8864808f011c0bf88fd020605dc0a641c995ca226a0bbc1df099e068a0a6c17f0efe040c17b84f704e205fc47e8909033e048c07b8103063a022400181c90c762792081c003110609c431240ff8fea04543ac40cf8076059c46e80b4808f022447e817f0006220c484819f0246011c138862501620c7406c40478006220c0bf8909029a23f40cf81230a1a2bd404481a3058e03fc106874b0846040c11e80f301c203b431d80eb065a011c0d48273039219ac31284e30a7e0c1441680cf0fd21d5438e85810fdd033e0cf81050346128c067871b0e1a210436340cf833e04140d184a3031605dc35386dd0dce1b6436783b5109a15a434586910d32195c4f180cf15d2144c2ba417782ee1d5c3a98a590e9a25fc3ae417790821f9c3ee88410f761ad43c388a5075e221c04c808f0002168431585e713c6104c0bb848e910f221c19c88c515261412452c7bb0d6a1e1c222868d110f1f8c4bf87aa908302741da85690d2e1a442ff863710d920b63fb87e10eb61c8c370890d0f6625fc403482987561962081c8fd02fe000c4418103114a077c0d141038006220c0bf88fd125220b44068103033e17a607b81ef846215ea0cecae514ed040e001888302fe23f457a8929105a2034251819d03de072c3fd88090bd205fc10681151052058444381430cae040c339842310061dfc4208810905304542ee865514ee10c4401840f1051254641186991202277c1648950837706ec27c497f871225fa2c0c7db0b021b6c22d890d08de1eb2579c09d0dc5229641688a4925305fc47e8af2910f05842188143081e040a0f7c1ef0e4d20a60ab8102829b053449440898006220c138862500b202240f7c1ef1255033e0d1819f09460414218408982fe092400188830c4a0164335852901120834414890903461434443831706fe033a4a5c72312961d6a57bc7f9100e12bc4064af5824a1bcc0d24629824a1354314408986aa0e0c04446f3898a1bca47ec0031106016402980070abe21e2416c4d7098e001a286c1a3099e1432414c12310591bce26a80068113000c441820d011205540038425037f157c29940cf86da033c1b8408982fe000c441820d15ea0224092841f037e1bcc15d8007098a20a40d246f3883e04941b6844107b21314003408995ea05fc0018883158a02241b683d9019e1bcc003408982fe083400182c5062e0c5418c88fd034603f404480d5048614ca57ac17f0006220c31283d900b20db418b8af39212068a578c4af086d055615883d906d903fe07b80ff02aa1e940364aef804a0a5a497c2f7125d2bb6102821a910702fc2b08795110510b604e88f9085a084a1b1c09d06c5233e04d88ce95d7)))) (q (q (ReplayFast.packedGroup 6 0x10244da42a38b2a276c2b98535001a088c19882a307560d5400685350e2e1c44355871d0d1a1c9c1ed83c907ae1ba41f38553084214cc10482570e1d0cc62ca85730a6a003411182d306621c8411988d2866314d4006890506aa0db4011857304460b4c27e833108520b1417a89b505920a7c289878108e21c7419c89bf09931c4c19dc58d0e4d0cc600682a38f020a1e23884630e3d088e15181d9050e20ec19182230e290a8e39087b104661da2143c1d910760c8c1988714849f1c843fa823315190766238846f0e29003600682a303b20e0412741d983b20a8c3188807001a14d4400833b049f1ed40ec8719049e0a8c1078897001a0a1c04a825904c61c1454e874107960f64138894f02f10cee264846b059e20dc49d839702f1076612782a30ff2003429a880106b62b5431888070e6a1ed401d8719041e225c289852d06fe1fbc143808d06e60a7c219865d0cb61be42f2861f0676098c0b4816505ae06ac16681d90be61852143c03b050d1cd61c084c9059e20dc1b7836d00460ac4305868102f2108c1d085328e330a8c31886b3900e163c406463180b6093c15187f9041e225c006835b15aa144c28886310c4612bc04680950862096413187050cae2a743a087910d2209c40238569129e0eac0bc8681057a0dca318c20f049e0a8c44b800d06b614d42b9851709c21acc1bf87ef0e32179c04a863111911c662b98535001a0a8c27086b306fe1fbc19c815d049e13f4169848b007620343fc820f112e0d6c56a88010a26145c37c843308620a7c25183730ae202342938553042607142fe82c90c3e25e237cc5170cba196c2ff861f04260b6c046829f12411ace00682a3101a093c3fc820f112e0d6c56a85170a5a179c1e880950e6a1fba296c5130a2e0db438c836e89c320341ad8ad510021ed41c086f907a213841b642a3801a14d415186b30a5a2ad227ac4210abe13d238cc08d053e207a198c331059e269a359c2a3049e14d410785130a221acc07f87f50c4612bc3a8882908611ace00682a30a5b16542b982311076094c230c2591539114e414890485472ae4151859515610a8e00685730a6a1264359803b049e0ce423083830f020fd42c687fb022a094c54e82570f3e0d541d5833907ea0d6c2b985130e3213dc4da848d059225e431086190c36179432a8649132610cc1ff81d5039e0a8c2964253870607bc138845304a5118628b8383120a2a0c046829f05b618842ff8213022a11823c0c23110751cd607289c48d670c24237862984621d8a184c58d0f6d093e1848a9d04b20c2454e824f001a0d6c406862904ae179a32cc5530aaa05e2314c309153a14d41278801083600341ad8ad50606134c4f989d70aaa05e415d862906e6222c2f5c0210d010c2629a824f1002106c006835b15aa082429985570abe1584406817906120f64132870486130aec20d837304ca1c1405286810c52098c3a0424f801a0d6c29a857306121654118824f06aa0e0c41d89a905a2270c4da83a1072e0994359836d0e02029421c886e861308c424c824f88c620ea006c535001a0c2412787df046217ac3fa89a914961ec41b184988bd7027431184998b1a200a127c00d049e08c4184899b0f5600ec24c87dd1566045428984af0862096432e8a9d0bca25d40f744998ae6003418484fd0462266c2318a53056b0ddc543424f861213f400685730a2a145c04e824f0836118c15a82cf038a115c24889b10876041414f89c904250ad6127800d08c60c2427e8573150e08c41bb8a52849f0274184800d049e12642c685eb0c460ad43f446238a26145c08a84af1042084a2f5c2b50fe112660068499121a16543d64499801a16543f4424f813a003428b824f04260454118899b0f5e0d8c230c58d0ff5093e1fa809d001a14542fe85b1121e11842c6824f0ff511862378389088f08c429e4309801a14d455a800d0b1a057410785150a2e08c418488090fc202742238a530fee252c48682130f6617f415a85b1121e1fb2223c809070e0e243f687b306c70ed439a43098b260032143c517106a084a127c1150a2a145c04e890d04261edc3d685fd0b62243a0dbc82f0425003629a85730a2a145c40087e3013a093c406800d0e82043410985fd0bf616c42d6881d06c622ec1d5829f036e1fe428181938a26064a0dbc41b13ae118440381d113261ed416784650389003600687e3049e203429a8801041e06dc08288970836134c2208a13034e007c18f82c2836f1f8c127880d013a145428b82130bfa16c41b188bb07560a7c2c78807036e1fe426989e7111506de3f181b70fde145428b809d042617f42d88363061222ec2fd861d103a16b42e687cf13c602cc4ee899501c60ff44fd8292801b1f8c00687ef036f093c2c8880c832712cc4dd400d8fc6093c406809d0a6a20040ae820f0a2a145c0068a9d04aa1d040f6880703260d8c31e85ff0426041444b841b09a61104509829f0f6a00ec19c84468327016c0ee87e307560edc4cf863b0e0900363f181cb049e203404e879b0f9e145428b82710aae08241258175032612344a78741021a084c2fe85fb0b9a16c42f5899506c626cc1d589a313ae16dc3fc858f001a22cc403419384e21f8c127880d0412155c125809d0a6a200410785150a2e06dc38289b30c7a17fc2d982131192045444b87b50cb2) (ReplayFast.packedGroup 6 0x24c4c848878a9a2a7208bc117110d01d603a8406858b007c16242878c7214641434887855a10ca442cac5004a0dc2441c41114a1220608f8ace90fb047c09787888d1f0a6c34748798412092c113815b837a056a437c4d314210bbe55482ef0ae921ae2318a868f93047c09786808bd7219410d85eb04311e66211879888fb14bc0a8847d0f91008e011843e90cf00140038682906b0b3416b425384b21b92006c00d04a61b8a270c7510d02055c11344c385820ad609c844084a700342c384c3001a08c42c685930b2a0ad412983830dc213843724253801a164c12986e089c31b7436d86d91336138436942538b2a003436d858d001a08c415a883504b204dc29e899b0b0e165436e86d304a6138436c4835801a1b9215ac5870462164c2318a53135220ec15a48338e82133c260817882df05bc382482b82660484340482989aa13140bc4821800a001c333481f87960aea3f8c339137d079e4af81e7110a1a023ccc15708b51dde3cc82ba88fb119c23e44c38dce14d436f4363898e05e20b7c3cd07ba05e2026c4c3088100361b1800d009a1614406822f04ca1ddc0b78705029e18ea3ecc22f02dd1f5611f8175033d1f4605f87708f93054444a8a6289ef0d6c23b84f68f8b182c299841f052d05561aa838102a9013602683630e4901363e2804c801b00341b1880e8f8b0d8c006858b101d1dc600280070d11145e28b87e48edb095c383452d84b21dc228bc2590ed90cfe19f83fe8a27099437e42bb85820aec288c007052d112600380050ced01361b1800d101e1fbc02684490aa2157422ec4611019112604e800d06c6203c28a85170b0a20341da890f0c7a18dc13185ff0d221d04109810506c6144412c8265153a1c142b484a3057b20ac296404d809a00341b18089901e1624403404d86c61fbc15e87c5041e01343da833909fa00ec28987f9112e2bdc24584310cba196c32b85e50c3e19cc0b289790a0a050c164844909c61174400404d86c61f8c15e87c5101a099412c82630e0a2a743a080890d020b04052813900ae248401383d9079601340bc84c510550af60068363101e09e43f183810f8a0af440647c5801a0d8c2c2880e857b099412c82630e0a2a743a080890f22253c0bc868107b20af23e0c0070c7d1ef605283728ea3082c340424f876a093a1b1c5870ea20d8c0068259153a099438787088c47106c096843e86c7161c1b1800d0c450d8e2c3836288a7191c54443638ea2114c00687290f721ef41b187e68f7b00343c085370aca096413284c9153a1c2402382710f22253c56d83d9057a198a229c00d08a61ea62c386238b2a1fca229c00d0a2a1444229809d0ea215941da890f0c7a18dc12c82650bfe1a445558a9d0ad2128c2578587001a145c26487090ffa09c43c884790426253c56d81050566110a229c7510f5211e4237847f0b0e003428887290fce202c3fe8805095e188c51c808d08a51ea6118800d0ec6161c3f347518b0e00343a5c58d10211cd649b89450e151c66003829a80b70d54535404780b6011a0bbc05b02ed011602d80448de7016c379450d80b61432044c05b01111c4e02d8aba8e1f016c448463b80b618ea0f1c05b03c51be602d890a800b016c002400780b6001a318c05b127117ce02d887c8a5b016c43c450f80b62202036c05b00d901ae03582cc89c3145428883b50f9913263a282631021126e02c819f063a008406c440989aa102215ec0a5057a0dd2204c139057e110a111c05b0736088a1b2c25515390a8e12b8a9c844700144fe41f3853e0dd20b7c2590af62a72006c223001a203415184608283119c0b7400d844614d4400800d0e4a05442048141100e11b41518a9d03e6218418142a3881213220a0c2230a6a20040068725081205042b984fd0a1e1fe402d809d044614d4400800d0e4a054428a8517008a21ac3da82a506ca293c31e802f0bfe22fc0b541418ae614d42b282230fc613841698801001a1c9410782a30812050424d88068283054423681f302de05b44308ac30282108c542449b844610242648a9d0a6a20040068725054615cc3f184fd02a2095412b87410e0a07941bb886109361a044af812b014a05ac17089228993088c29a8801001a1c940a8857a8813088c006822f0e490a8e11185350fc62b5440082a3153a088c28182230fc60034392822f0ae614d42b284e105a62b5440084fd0a1e095c3fc87e30aca179c1b6852d07ce0b140828119062e0c64461874087cf0db4011836e8663016c43542a38412155c299842108460a8c1b6836f00461a02151c3c907ae05e2143c81d085d088e006853504461c8424c805b0a6a099412c870111222a72111c2a308e208cc111838902be0a1c54e833109fa096455c433182a207844bd432f83de2a72151c05b0b1a0034393826504b2098c374870f0e1608c40f7827102b218ec485428782a208cc0af8471122a00fc542416f8836250423e816e844714d414382231569093e3a5890e844714d414382230fbe00343908233049e145428988f70f620a941b28639103a10bc2578498850f0a1c00682a2850f00344ed82230e3613f428a8513088e0764231828706ca0a9431c881d099210ba111c223001a14d41988721065e0c8a198c00d04460a8e4ed85930e45088e1988535001a0d542b9822305a60a8c16889c3072e)) (q (ReplayFast.packedGroup 6 0x14dc4da4677850a0a0c28781a7011604e402545398a72229c43c4539808e14e433b46bb808e11e433bc4090ced03fe402806b07562c643ff87c70f261aec07f42f184e20bc2436c33d03aa142a390c6950cb62a2a09fc5b111b101ae58c87ff163a200c40086df00d6096c3ac87c70f261aec2c3880504ca096413187010ee61cf409f87df076a1ec439080ff8fea03fc43f47b1808e2c5a390c04701b219dc145863b027220e209fc04704b62c2c57e8285051618ec0be8677033e04e40958aef027e1b4458845ab8256076a083c5a7020e214a24cc3310519041e54989e280d701ac40040af818e2b9a035c25b09321f7c58c87ff0eb21f1c3c986bb0dbe02bc2c68587100620142a083b504b2098c3b9873d16261ec4007868d0d22192433987f5143e15a45218a2d0946129c27f8a2b132e1c840e78a72801f1ec436f808d16321ffc12d87590f261aec2d5861b0c6e0d9c4368093001e01ac387872080d7041c0358978962712643ef86df0b1a200c2c380ff046226a207fc25b0eb220142a08b190ffe1fd4257884101fe2b64390449996261dcc400825b0eb2096424c4b21883e2c7e10585329627096c3ac8b130e7a2c7413188029627297c3808b1310062c762c6880094bf029452f4b1b808e0f641e586770892015c57d4b198b26200255dc14b15752c5e02b8676962b18ec573817d0192068a1a9c00d06a52c4e12d82650eb12c46294824a8a8b15141d78568961f12dc4b9403183a200c200bc0170115008e11082190a5e008a55ac6550325291e3e387930d762ad42c68587071a200c40286df10ff1a343d84873815208823f5c3b710e515b62b2856c84b720042c388050b2a1fac12d87df045a080c10d858d156a200c2a0887f148e2a8c3fa8b0d895e28fa43fc0c510fe096e11682030432086c01088ff0e022c3433b873d01ee15ec12d8772961b04d409186769617011c33b89c980ae2722584cae701a92c1e4eb82c111420012379c6f31421274e15b89d2917b106c45e476d960e25243b64b078ebe097c3764b05800e0014581c29705360db2228c4eb028e11420b0c10d02c12b2e1e085690d2a025c2d8836693db00dc4f64a77801a10445658a768b9f173c44149e78abe279a483c9070ad12c060ea81cf10a5150e2a184ab0ad11dae3b586fa95ff011c3644afd808e015c3474435897a10d257dc1830682068a573c63b02fa2b9a453c47b114d06160c2824a81bf15dc06f857495f300840554af585ea0c0426e4ae5853e2b8e1c18a8294eb074453a4a5b90461a644b48901130a277c0a182c904d20fa452d4ae18b1a1d0256ec3550f052b3e07b80fb044d1e761018229044d0076010801d01a1009e02b80270f3a060c0cf481f86e2207c1b748c3898a230a563c83b07d2120c4e14ac5825a01321b1c4d706c52aee090816c955711ec41d4a9987b20f2c3b84a9382362a62545c5690a3210c219ac3350a0917ae3ae85eb0e492a1e3f487ad121a1c72542c7390f5a1fa453ec11911ad234e1d988d285af2b7416b48158406205253ac11102c129ae06d80b2905320a43a04a698146198a24ec49d03e9248e49187ee9213242438e49c1938215043e94a63825e247a18cc0e11189007e18c801e8a2329d421e42b187ce0db4158851094bf011c33b4a598012048c39f46838a52154c2aa8682949f02a43404a3b81521a224fdc355138626d41cb87c587422a0c1f387c493d3158429949e78ac20aea4f2c14312d1272605280d8938b00b401482d88f7b02943444405864a0c9c202413f827e00943de49bf81521a12202c40514ce0b624ddc36d07ce0a5a4dbc0a9001126ce1108219040e1daa442ca3b0e7d1e960fd8a9c88730db421c85328d070aec1b641f3811a07ca24fc0a50d05087610e83551109113e016802b089d109e12080b100421e92080c49f0202109a2fbc5f70e4925ae002800713f9008e011896a812312bc3e683bf01210c8617a8320807f08cc01f493983a224e2437c12510dd0cfe50b833e821f145408748e9801a23a227fc4e709fd269e0238ae09247080c491462388ce188a162c3190589268e1df84bb0ad1267e26a84c5131d233621e896b09aa131400244938262216204dc493084d02461528a0f085e024404d88cc8f8300143e049918bba05920a4c5c7016903d607a814892ff0a3c14a842e8bd7080c2f5497b802a05aa0f1c1e30f9205b24bac8b90d01252e09a81230d01251e093813b001125161488295089525060fa893b8602157c4a34939822212cc0e447c98f921c9249bc6e9025e19d2491c22d10b22224113802101ee1a22161c9230e0d007e00f82c29267262438249298e821c1402389889247028c3424435854a10d42b4490b838203e243fc22d10fd242608189250d11213e19c884e91fb028c00448e393fe194246ec08d111117de10185f6905b0814125462f8406238a2fbc22b0bd515b62b68054889b02744ee8aeb105901d604e83b51176191c07380750bed0cfe2d489970c5e0cfa0d8c1b108990d4e3c683530cf9236e1d588ba91a70aac1b348c3883a10f245fc4d70ae122ee40c8a688af3152c1f58578809b107402648b386ae29f2452c22110ca2b1a21ac6910cae18dc21a8360912723dc37a482f905e0d9a448c0a111f10c16274830483b7076c41c488b895e15a42e78a968127) (q (ReplayFast.packedGroup 6 0x2443f9855d07e2007415e86b70ede0fc404887f30aba09d4335868900ae0074435817d030604a43c58565032a1ddc3c88942825318ec1a08838803b1adc3b780910fe615741f882750cd61a2400e81990efd00761f880210682015c58a80d9003a09142d540918d6e1dbc1f887830252024437e827106822c5414640918fde02442bf875482531fbc04887550f16144c35b876f04121adc3b787db0eea1fb41f8878304e21fbc04887550f161504094871d129a15f43b8834109aa1c4c3f4817d0db6092c54385290f5211bc51c84450ca51ea63f788f50f0708c43f7477787e2015c06c8b09002a02fc03689530ee11ade3c584930d6d1dd627e873994661fba35bc2590ea916ae1f880d115f61f422bfc2650f151156238883a825315fc37e878b0252097c3b7412987e216ac3aa812908a916ae3c585130aff0fc40f2857f0ede16ac3f7823b12c916ae1f880470c762b9c06485ab0d1115fe35b82590f1514ae117828c87e30fc43aa849381221fba22ac2351151109e4a082f087e31e2c131873886e30ddc3ef421d8dfa143c029804701d603645848a210f7a109a048c6db01221fa411b8aa314021e0c477409186e208743ed82370f1610a41f884550a8228cc0488939095e1eb439c84930dfa0f042b4868b0712296a249c23706960314503852a88ab1fcc13c892287e31e2c10e87db046e28cc21487a901221d643d643718e3a0dc424987e886e31c742c3821d046e23dc3f984290fb61e2c3d6859301221fb210ec21d06e21fa42c387f3046e28cc1f889390e72080c10d834b14750fc611b871d02061dd210ec22d07e21ce4101834b04390fc6101878b04ce23fc37e421d870614f423783711476087211cc2390ffd0dc61c18371046e1cf43e682d108a90dc61b88463135d0dc61aa87cd05a2270c1f882030afe14cc3bb841f14760dc23e6c355135211e415b8371042e215c51d47bf8222261a3c5cab10fdd1e0e01086888eeb1a2444088728d6f1d5444088ee8c6f2bbc56444df90022794113418f88462c7a0b0c1d102c106360c7818d0a0d11161c489510eb1024615284af0d6e1e2c3df8541088a10bc26f851f0d221f3431b83b1012111161698541095e0a9456586fd088a1d54543863984b21c3c54e44458cb6187c37e890900762574164844512722932222c52b0dfa242450086570ce6288421180f70246117c52484e3088914ae11b852a89bf12bc2b483c10dfa0ec44d182a50d6e1e2c3df863511ae10bc51781050a3e183c04886110c7216f426f88348a57088447382071441137e169802f00761c74484847104761d540b981e51509136e4728a6712f1125601b891888ab0e0c4fd402784b212543ba401b8eea211400d802708aa08a43ad445589b620221cec17f008e1152013c8090036009c1ce875b09b7002424ac26504c61c0c023873e873b08644a38a590316136a013c20d0011006e402801b092a0bc200dc8050a5609c4013801b00420e7417a886b09bd0e76402852b04e2092401380a50181009e1248863004e14c43688783073a282a013c24b0a52009a435c341033d201640288458b1a201a402c4971012000c1048271108a20143ad826504c61c0c39f817d0c762722431c2c1062e1362422c229136e086a40bc20511cd009e3c18a0b09b20e6c4224025814a0b04012801909b60d04013480586360e6c505443f84c62022190c41b08c610fa123c0a311fa08dc52c8862848b0c4418d805701960d0424d81a7102e05f41238245064201b206ec3ed01ba100229bc38d06e107162c985370389146e1c0837c888b074428341f3876a0a9425781f30a36147c4834101888a0402007c8bd001d026e222809a900723cc007480191e2003a3ffcaa5001d1fd622288788fbf21ac007447d88fa003a270c4e1001d188e311800e8f331e6400741d983b2003a0a6c14d001d056e222815a8f8f276c00741418282003a022c045001d13d627a800e807f00fc007415f82be003a16fc2df001d1ec64b6800e838f071c007479392c6003a0e2c1c5001d1dce43d800e8eb3266c007473d94a6003a265c4cb001d1c06509800e8dbf26c400746bb944e003a33bca25001d14e64ce800e89f722740074489913e003a242c8af001d05660ac800e82af055c00742cf859e003a211c423001d05460a8800e88c7118c007446d88da003a233c467001d11c6238800e88e711cc007446f88de003a232c465001d11ae235800e88bf117c007445988b2003a22dc45b001d115e22b800e88d3111427d44218842003a20dc41b001d1126222848485a31114168428788d2003a12dc445091107ce15283b50f9a0a1c1b040ff813223e2035c1f305b5003e4008a4b0dbe2c74035825b0eb2200c132825904c61c043b9873d008e1ec407f831b001e1f7c1e58449092e13141a087f5033e2bbc4008a5f00d60eac523891c801f01ac07f831b0946096c3ac880304b21dcc131873d04ca1c043d883ab16320fd41ad809d128624bc400839d09b2161c573880501a215042b48841146e1a44082829f001e26a423c8281087e14bc2be40ff80d6096c3ac880304b21dcc131873d04ca1c041fa8b1b0fbe20042c380ff0a721e441ef453980d6200c12d875904c61cf4132870104b21dcc40085870f620fd417a83150622229c35d82d10cee14e429385290876) (ReplayFast.packedGroup 6 0x544264822b03c513263a087250eba04a41b2449f876a2af224dc2ff05fa0bcc1f28b0487ff162c403431388ba1d72139c2591019094e12986ca832f0d0439f41778d9a1b1457f849e80f3100403c83fe827729545444129845e05442bd40258aca096413284c90ef600943844117954629a4331813b044102be2a18a090ad21464217811705560e92048c1eb00a2069a012c091032e0d0401280af02522b6c2b080bf1612014c02b87950be504a602380590cc6008424d8015034e05f4189808b00d900960cb8341008e269c57380ed162a18ec06486e7017e05f413981290cc62b6c0bb8135027204ac26b880b0ec21ff43948811004a04fc3f34197832e0c6c3c88ada832f065c1a0851a832f09c42a88249032e14fa2a8c0bf0aa22b6a29fc341162a14fa2a8c047048a198a29fc04701a20084331451b808e280c0d341b7876a0274420851d036e236209fc3b5013a04542578595027e210228ac631127e01b2289c2670fc913ae287824a89c3223442389aa8927242c0d1448185ea0c0426c43c387860afc32043a387460fca1e2c357078a204a23fc10d03a211de4c9898d12f111d61018532889b01f40b5443d87d20d5428d403d8b6a00f2083c5a10349003e2c6800e80bb0174083442d80ba175a202c05d16010e9e02e862c874b01742fc432980ba1132193c05d0b7d043e02e810e864b0174216432380ba16e2154c05d05510c7e02e868c862b017454042ed80ba11d2174c05d10a50b6602e89ac8527017414942bf80ba1672144c05d0b490a1e02e860e84eb0174315423f80ba16a211cc05d0b75019602e80648377017431341a580ba169a05ec05d0179049e57987e2801f06943ae8659024e06940078557153a27ac2aa855712b22a7418183dd11f506964ea800f8b1a003c2aa852711d61964220843d056608e40d282690cb2149c2aa88eb08820afc00781270e4a155c14384e0834b1964293855511d6110415987b5087a0c5414f831f001e155c54e827503f615442a9853f04ae09542c787050e82201c12d82bd034e069419c828b037605d445a80d508be02ec164823f05aa16f4301400f824e15542c688eb1182003c16885510aaa14a415e838f07e60df2143c2890ad909d6477885c824f15542a985270576049c220828711de26f2093c5530aaa0aec16c82e904ea0bb409382f285db0a1c3ae427585d20f5c13a42eb940a2322174c58d0cb10b662aa85530a52008400283d706e502ae06280aa850f0b6417485530aaa0aec294847706e60a1c2ab8a9d145221bc12a8ae085d30a1c38242d98aae0a8a143c557026e154c2aa82bb04ae11dc571424789461a8a11cc58f04b508ce1a382e6842f286c39d858d0b261d0c586824680c70e941d3853280c313ac0e6850880bb1f3c02e87bb0a261f4c030847f09250186249851504661d3c28987d300ba1eec1da8a170c8e206c46e890e80bb1f3c1c1805d0a261f4c36a80610e2e1204191406180ba085c3d3803b042e1e9c3e785130fa60c9c192828705b1017610b87a70f9e08cc3a786d50afa0e0c11c87170076085c3d384930f9e08cc3a786d505da0bac174806300c20174194822d040623fc37b80e5080915f63e785350af90e7e1c189ae865711bc29e4217873e1f3c119874f0c52085c3e1832b045a29043e5421786aa1f3c119874f056e11e44d485370152085c42b86088c531f3c119874f0b5708b43ac439f8f9e08cc3a78587046e1f5c29a8758872f0e5c1cf836c8b330d5452e459788ca106c447432b8a261f4c1958327064a1a0a28dc2cf0a3516562578720838b161c0e24481890211c22c8c4b314f9103611e876c87eb0fd42cc438f87ea0e3a078c3f501e10f961fa83e487c30fd41f043df87ea0f7a1a4c3f506910fce1fa83f287c70fd41f1401d881a0072077c0ef00390fbe1f7801c878f0f1c00e43c5878a00721bfc37f00390e161c2801c868f0d1c00e43cf879e00721eac3d500390f4e1e9801c8b17165c00e440b881600721e8c3d1003915fe2ca801c89a3162c00e40ed81da00721c5c38b0039111626884ca87e30b3c22d42bd8b220072119c23104650a1e194832b0b5508ce36a82330e2e0fc41938445003a16343e982bd050e11bc23187cb0f4e1f0c257897912fa285215ec00d0b1a1f4c2bf862884670af411983f1001a19121c3c3870039191622a857f0f7518a641d87ba8aff111400e856508ff0ed450b85870c8a1f5c34c89c087e3111436a83f10f9e0ca41958327064a00342bf871708fe1e9c01d82d90b57185c34c8acd0afb161c3eb447f87e211142bf8717003a1f3c23f86290afa1eea23fc7cf06560c9c23f84790f961f0c2578a768aff00343e784810afe16ac3dd448186560c9c192848108f61f2c3e18683895e104453745ab847620ea2bfc01d0f9e15f6194832b064a00341da85870fae150442d45138b1a1f3a249c01d088b16543e743f18f9e0af62c687d284eb0e0c341421d8ce614120ccc4e90ca6195c34c867312c106565358aac803b1ce40ca8755140206543aa801d07e228ec09188ee832b13f400e83f10f16159413282590dfa1dbc02387bd032a0d0410e8689004b0d044e4863b162a00940be86d116220dca0cac3f10f1609643b782650dfa007454c80918306157c178401d89261e2c00e86fd04ca1d5200ec6b70ede))))) (q (q (q (ReplayFast.packedGroup 6 0xc04383870504760c0c0ae886502010c0e37f823b0df607cc44943018b1a1c12170c70503ea0abe2c6870683eb0964376418784ba010a080c93710e619d203dc5350822113c13684e904d62404115807b0596184c2164063845e0824138855705e2089c08082af03ea107403141018aae0bc4094810100c708242ab88ab030e018c06042af93e6082413888ab030e0e6c060427386fe20da115c3eb14f506d61d68360836306d40d8415583a622620a5c2730296010c115858d0f6a0abc1ed815512360d5432c818f14510abe1b287b50b0a163c403880f07b60abc39281d1060a016c3fc42bb871a0ac2115c58d045609ca157c557030d052e0a5827285532acc3f142738b1a1f8a0c3c22f030e095e138849883e301bc07581f112de2734146414b8b1a052c115c5830eb90896259821792e2264a0a5c3db05a6085c112883d0a52155c0078555029508961ed8add044a2c1c4eb822b05761a3c1ab856b164108ae1ed8b0713ae228438c8372844b163c57a83db09ba248424b82d30ad60f6c16280d705e2030a10bc58d014a010c10b829d04aa1d942ab8209107d085e15e8043042e09543fc8a9d001e107c106883e842f0d9408c808d0aae163c41e820d108a128c19c82170bf6207444d8423107d085e08c82130a4210c432b86730a16074400941858abe08340c241e987160f120f1c505035e0c8a03dc50700f614120e0c105118d06fe00784fa837b0084500418785e2082431d81bd122501f60a8847300f9026e1c0809a829f0c2c18382da80f701ec191414b86e60b1446a411d895e0472087c14312ce054205ac157084611ac1f8409b859e0fcc41b407f884206fa033c38d0655010e021873f15c21d0c03386c90e821cbc356807f0e6e0ed42c382310e8a150404d872b157e003404e8265153a1bac38781ef0e16050c0a5873b13521ccc01d80b50b8a171c2e585c90d32206c4138a950b5a192406e89dd143e129c202816681372b843a1874100fe1cdc2c387450a82019c444821704061d0403f82310cc901fe57087430e82026c11682030432222447f807f0dd603dc12f832e81371d04021873f15c21d0c3958abf04ca2a742c382310dd61c3c0f787450e16043c0a5873b013611e43b1414b8a8212bc53f814a821f019c36480430e7e1d04570872b0b0e1d143a182650dd62afc54e870f0e1607bc118835b0d5a0eac1dc8567021e1cec39a814b103204720a5c14304e219842ee896911c205640e58712823b2a7c32a8083086210dc50482af0a4203fa087cae10e561d0c13286eb00b6026e3a082310b0e019c04d82d107060d5441d89c307e60c041d08397127a207c36b8438813708c4043c4631075020e25788190caa209c54f8a09152e278c2a282a880ff02a4321406794921d02021c5930e810076392823510ca1f24527891e802717dc3928087003a004c3ae814f045e163c40682650e0a18ec07840138e4a004c043801d00861f8c0a7822f01062034033811d051a0d544ba875d0e4a00740a7863b0e0a004c043814b00fe0824151407f825608bc28a807f01221ac42b5809b0a65019e0a78043010620343f1822f023a1c4c03382090aae109a033c0670e81020e3ae822f021e09c4041410f88c21d72078c259051a09c454e4043844a010c406875d029e08bc041c265051a18ec38240438b1e1b8c3ae809d0296053c0a1822f100e010c54e82710412155c38982bd0b0a0a3403682f1049a1c14407807f076e020c0c380f10d62069c080806306c503c6082812d11761fe43308968810709c4104893a80871d740a5814f0d0208f412a87410ac627aa00ec725010e08bc00985f701061f8c3ae8127008608ac31886e301e209a413c8271153a163c08787f9038200743a041c1825a1134358410f900e203c2a6875d03f6003435f879b08220af44d586a50d3a1a842ff881b0caa16bc2e088910426234c192810b0c6a043a078c75d04e21172021c5f70eba082454e82550e4a021c117820b0ea218dc00985f70eba082454e8ac3008603c4297882b08821d04269827281e311242c7827280871d441048a9d008605ac0958302810717dc392822f010e004c0f1880d038207a4115820b0ea218dc041828d07b603c41e8422b845e089a0f4c1c10eba08bc2bd8227153a1d444af8302838320342c7811d8eba09c454e81fb04f2203c2a6863104d220341ad880703821a9430081e90e82095c38285e701d6014c06c822b145202ec08e87d484570f6c0758ac083d309c41b241e38bee078c39241e784e211820f1c7d90eb9070613482791356203a043c3310e49020e3a886d1004225ea03ec22f0c620cc44934067953a007612a875c80271c940f180130e8204a454e822f04aa17aa009c22f02a2079400e863110021d44095816b0026069c117801d0c6220043a881e502a204ac0b581e905c21e743ae8129153a1b8c139822f10021d440f28151025605ac0098015005e14bc45c81e908ce1fe423987b50252131c1b1828d033e2284070818903821f8c22f82a505920b5a00ec4fd03d2119c0f2822f02a2019c4af8751044e09e434081e7023a108c279808300fa021c27c845f06f20dec1bb81a7003a0d8c2b5856f00c60ea200ec4d907ea0c6c00e41e983ca08bc0a8886083c71c940a8880708da078c0f4822f10c1078e392880708da) (ReplayFast.packedGroup 6 0x163442c8123062e0b5c1c189ba862f04d4091829a843f103410f813505350c0618b831b06d9010e1b88042808f011c02142d78602010a0c5c2d70085052e0c5814a8187030c02144798d62010a239c8bf008511b6249804288d7130c02140918122010a1cec39d0085119e58a804288bb13d40214457914e010a0edc1db00850d8e1b1804288a32b14021444d9186010a225c18b093911264668042888f252c02144098812010a21bc50d008510d63028042885b19ac021442794ca010a211c6f900850d061a08042863b0c7402144218f0a010a20fc92b008510664a7804284f709ec021440d90ee010a029c0530085014602880428337066c021417b82f6010a0eec1dd0085060e0c18042830306040214403898a010a02bc057008505fe0bf804283cb0794021413d831604f20fbc18b03ed03e607c80428347068c021405980b2010a1f8c4d5008506860d08042834f069c02143e58982010a1f1c4cf00850f462698042825704ac02141238246010a09ac135008504e609c804283d707ac02141878fc220241e283d110160f8c403823707e22a7411b8203134a061a1f1c8070fee0f941f1804311de04d452c43f184e222a45768acf13e90f964d789cb07461c8c024888487c71fdc2a083b507461c8c02489310f6615a42e7846e87a3161c40343c58afe201a1d4c2710fe90e8e40383a30eb60f141d4870287470e8c3818639156d0f1611d8865124a00221d4c80715720e8c3ad825f153a099c4658042874709941cdc845101105f60be8042833f067c021439786c21b9203bc33d0a1201dc201437b857e19a425f43798a92288a1b8c4c509aa282a1b5c6f300850d963db805b0fc9019603285f086c31634371435983a229c204dc57301350ad6259897280fb01f415a434d904e206c155893513450d2e1a58042868727cc0214331899a010a0d7c50b035e1412197c4e906720cdc411869904560a842ba85190a92112c1438910854313a419c833d066e0fb41768417132e2144228424595da2a720f6c5930fc1011e0f688b700b2011c3408aef00420d0c12280d0824b04940214007800e001414c429d88460a72112c11103a20ce4112420f882214944ef412d825a010a001c0030047164c37040038476000c36588f70da607cc36e835b047604c423d88f70045000e1ad82650d8a15cc36c823b000626a42c98a8d0da61b8415082fb06e1000e2c3820f0dba1c3c09b85930dc207cc00180450da50c0e241883a860308dc1a5857f06060c0409a82f305fa160c1f2430186b608844d9830086070d2c1f1899905c50c06054836b09350b8e17982fd07bd0ad623e880082cf0ee450e4079955201e411c414588320514306406b80d6164c3ad407b856a010a035c57f0d96217c0b3870d0b0e1d84180854d05c61bb4035875300f60b4c1da81f30eae0a842b4882700d61d4c2c3876100f60b4c17186ed02ce1c340f98757054208ec33886a3028305440a042a1894612dc515804282cf161c3b083010a9a01ac3a9807b067213f416987490d5e00ec42f83b503e61d5c18382c90fbe14d4274885b065e0b6c15082a702ce191c3388a430d4621241814167876a0ce429a84e910b60fac1f6881b104e2bac2b484a7080a0e940a28166865f0ed42a686170c32186c34c88270c9209ac50f856914860c0a183c3b512f2136c30c861b01c6209c3248673143e15a451684a709fe0fac2028a7286030c0454e4303894e265a180c3010e1a161c3b082e30dda01ac3a9807b0e921abc11882710af61e440a1885f03e61d5c0b381cb03a20a34021899f1629059e1da85410076059c2ee85e30bbe209c3268673143e15a427f8a7286030b8c38786ec85c701ac3a9807b067207d2035c07b0b0e1d8419c82d307060d5417187470a9a01ac118873d05a214d427489c307d2216c1f983ab0f890b8e1c1858700f60b4c035823104e215ec104883b0e7a2a3451a815b13860e8c43a83f285c3124422b42d788f608ec0f28623025a05cc00c87b083eb039404b88e30fd507c61da856882db12bc496416b83da010a03dc74d071201ea035c57f00f61d5c42f86cb0b0e1d843a486af0b261d6c257854103e61d4c0b5831f075e0ee41d5833904621f1c386803b02da01ac07180e70e5a0d341aa8905150609a44dd86d702ae089a035c03b06722a2432886490b66186c03588c482db0eac03d83e907f2270c54182c9053e0b5a0b5c75b00f61a8c337835512a103ce56986ec80f7164c03d40c38a6214a41ac824b0cd627f40c18409000902be1da881b0caa209c5758545015d01ee3ad874d088e28f423c8757046216343af85870afe1d842a08411095e296c329868b085e15a414f83ab076a2a0c3a940498a820ed40888434800309d407980008007159420680c504b2057411d825d03ea010c0f2857f00f604142148003095e151c3b080490cde1a2c35185690e9a0ed43b4875280931d8429a823b0afe208c34c890112d209ac13681f1028605ac0b68a5b05c6012203dc4af155e096432986570e921d8441186990ce61a8c03d400382020b8400183010186097402181e500ae04ac336862481870c042b2823b09fa08f455f81e500ae04ac312819f0902136445a831b018605ac00a80d68603096433f42e18476040449288650b1a1a1412e862f00850406382857f05c2)) (q (ReplayFast.packedGroup 6 0x124a188c3d900b2036207ec0fd0ff1062e02b8666823f03ac03640fd8afe0c441e787dd092e16343fd811f0e3e164c09a89310fee08dc3c786b90a82062c0f886930c3a03f43ac87ae862316340b987fa823f047c42c42178672085a08fc12f023e199a13fc34d04fe135a028c0bf1042199c0c180570345005e028831b0622005c0d3409182720fc4048404180820d1404544d782fa092a26ac865137d133e02980570a1e133a269c1fb02521de2268c5710aa603e210fc0a7022e087a267c42d0d09124e16280d88923124c2488820899b2a7412a82d68993098416b44c786b6052a262c0bf1155130e1ab829c8983014c06a44bf814a0a6a005c211001602e2128c17f073a02fc128424584ba099c0538244895b0d541808598877700ec08a809501ca29e446f83170b8e17241dd86550c92278c5748a88894307ec24fc383120a2a0c046829f12050f8607283168653027440d83291175070640d8a95038222ea06fc9d10b8a1a6406f40d1817e034a062c0c507c1030606280c08033034400c40d581aa006206bc0d70031034e069801887ab0f5400c43c7878e0062029c0530031015e02b8018814b029400c40a381460062063c0c7003103ae075801887b70f6c00c405980b200621ecc3d900310f761ee8018817f02fc00c40cb81960062066c0cd00310326064801887eb15cc1fa43f38ae60fca234c57308d112762b984f8804b1344012427f84fe009213cc2790049126e2c480248933161401244978b0e0092249c55b004912462ac8024869b1574012407981ba01e208ec13f02390bb622782ec865f14d419742a18a6a0a82107c535041d06d61df834c828304940a041458a6a051201ec34f0369002e005803c832f05ac0cb40af824a02ba1cec20d073901fe104807e890704d449443cd883a0f3223ac5931065111e09a844680870cc402140a98152298a239c2031005119e3da85930f65117635f85930d79008e01186e288b31e6c2c9879684fb09f4012445787ae11ca1b7c7250f92247a13ec27d083100ae13e8024805300a40158164843f0dbc530821e85cf0b3c17340d981b200621f4c019016a2624500404784b2098c023845d1539011e3fc811504b2098c13281b7153a05ac00c84a308ce011c3c8817887a7166c37143cf8b06006210ac2d704ca00643c8846081f703ec514821515f10f36201846a8797096416b434384c60b5a195c3cd00310c8e1ab855508e90a7610489e884370f2c00c42198a5e0a7410d802104310c1e1e788a28607056422c42b983ca0a3203dc2b900f50b863c88018844f089c0ac806c85bf164c00942dd882612b421842d780d61d72095c1e50256067a0edc12b03b50b1e39282af8b260b5a053c0a70031081e287824883d308b409a8207153a16340f4420795da205c010864f0bd2205a0f4c25d0e4d071e1aa89d283630adc0f4836a834306b4283418d83620cf4191418b83a2150425b81f10316212a078c0f104c60d020c5c4e90a6a1a2c34988230c3a0a84284417b8606270a039c0e700e602e20a9c00f0685052e130814b003101f6117807c822f0f4c00c40af82a605ec4ad4025901e02bc3b0858d004903f60e884b7125903b60768018815f1b9c057857f101d02be4078135015e099c3a540af901e08dc09a88150e52164c40581d10f461b0c00c81170ffa0444259818b011a029c53487e7040e086407e80f70b1a21a440887b9015e127c195867113420b7a0c5c889101d05ce1338134828328440bf820d13ce13ac0f581a0826705f403641218a9e1cc203ec07d0281021e20d800f11de160423a4063831a2aba00cc705055e161c09086ff026608c439e83870b261c0c031806b026a12dc00c86e903a21c242a080870df607c4349861d135224b437a41338afe04cc09086ff0b261c0c031806b026a12dc00c86e903a208c42a0884b07d226a437a82d105f6270c37d41218b261c0c00c86e900c601ac09a8121127204ce2c3870882431b1411881210eb21bd2090c0190dd2018c03581350222164c38181d11326177c339816d0afd018e2c380628203096409b40638d8a164c38180190dd21c2403186ff129204042a084af0d3608c435481ef028615fc42086fb00ce1bd401d80831321018e03181018032096437781ef04e208240ad88ac80c708c400c86e90b261c0c37886a908c61cf403183210d8a161c099857f0e120b2441d82dd0a821bec18386f480c7098c09c81250ce9006611d857f0032164c38181010dde048403187068243120c37a80190b261c0c08086ef0dfe12bc0e382710412161c38484df0cbe1a8a00cc57f055e0484170847d0dde205c0358263003212440c5401988f608ec09082e10df611f4377881700d6098c0f281730b0e1c242c9870309221bd417d84a308ae0b1c00c8674892308ec241c2d311250b8611d8aaa8267106c39e81c505c21b7a090c121026619d208ec115023912062bc83eb15520c9a1b5c12506d500960128810884b099c132842488fb096412e8425826a01aa1d1c5a101c6069216bc3a30e4506062128181094104d611682d7069611f447781350f1111f62c682d70b26061c1a58587111215fc10188ef143204d4342847d0cce12bc0f987b90a8228fa23ec105011a199c1da8abd0eb110362c9818686e31b4410f8372862f239452a88c485af) (q (ReplayFast.packedGroup 6 0x7de13180bb901a0af4024801303a2020403c87b500a212cc19c850b0cf616cc05d82d71402029c17586e281770204263880c810301e43da804909fa009402884b30fc602ec2a081f304c60b5c009815d12721efc12e848b0cae2a7413386910ce603b42b483590756138c114857b04e219dc0ac828d126601b404080d881771f8c03c87b500920144406801310d20af2042c2cd12de18441f689f9050d01e603c8267010a009402480bb00a224e416c826100f102ee042857f010a011404283df017608d416b40bb804a14d40288049082213a416988d105be2b5a042c07904ce0094406808501760af41cd822904320c8c04d40bb80f223b4042c4c900f301e42bf802500f203b405d804909fa0144145801302ba24e412e8a9d05ba15ec138815702b20a3449981f701020214110834701b22bbc20582e685bb08a4145406380a2012401284e90ca619bc031428b868602ea03cc0790092009405d8051051624e413182d98b560b5a145c07901760d0c11b823591ee07a203cc0bb00f2098c1e782d680f3012405d80250d7e1e6c2a0805109661f8c1da81f10d161a4434986950d32195c30e864d00260444587819314a22824436835905ba0cdc28f84ed132e1b8c1278a9100f102ee05d857f017606ce15e880c817702ec1e780bb004a012402881b3046a24e4126c23100cd08d605d802503660b5c006804905a6014411a8ad709d21044182828b11a108d6033823b067506ce02880bb004a0124406801312720dc205dc025009202ec0d9823503d208dc02889390eb108d611b8865046906ce0288049004a02ec25981b3127207444778229140224cc10c8157159e0b3c2bd845f04d22a74271854d06b2276455a8670846b16340fcc2c3114906ce0f4823510ca24cc1b740bb872e02ec5598049004a0e5c02882d702320034259809d03f224e42e1828f055606cc109851d0a4210c4329865d0cb6195c34c85b30b6219cc0ca8995061a2774396835883f30e5c16980bb063a011205dc049004a014416b811909661e6c35f880d0fc6049c1cd801303a2170c15682ab0366084c54f84cd03f214840fe82710aae093421880bb0ca6195c1ca86730bb20e920d9c119096617f42fd85b10b5a207430e89dd02c228241ac82d9036627da1cdc051004a012449c8012808b16340228726863b014416b8119001a009402484b315ae13a4208889b05bf0c14145c33d066e194c0e688230d322404227894504560b2c11fc6110c2a0a1c11f854907da277a024c28b00920f12145c0490b15078e11a84d515d900064ee80008093078c13380490735078e0f18049073615941e7818680930a2c133859303c601241e787e280930b7c0f180250516150402884bd0b2607c402486910f6a195c44183e88517163c0c841e385ae098c0f141ed814a00220f1cab90d65013e0f687e2804b013c01280cb888e23ba064c4470441009601282d6818f038c07383fd03c500960128265063900ae0648248804b013c065831d004a014414580c70936125c403813f04b21f8c54e8341005509fe0528680818f032c1458051063a013c01283e3027e096454e8231018e0d343f1820904fa09fc068817901d61a04052831087c708c404443df8462004a1d1c21b141505d641386551515032e24b86e2805700ac146802b01d6032a03bcaeb00ee0e8c200404f863a099c0ba804f092e09e43ce81571266280218ec49709322032103c267079d06461fd880c82eb0b5c24c849701f9013e24c831d004a014424d828b0222125c3cd86e3101a2bdc403888304ce074432e86570bda1794348867304ba15141ac81550a162a7427283370056081c13a81750b6e0644018804e8147028c17f431d80a20b5c145849901fa0c74468865d0bca095453a884315390c762c9843e8517125c00941e983d21c920f1c1e30a1509fe01580bf049909464588432848702fc0bc420d91360142103c34d1059062e13282d681fb098c40640d184fe01b2065c49100d9031e1a68344812b039404a831680a3124c3fd80fd0eae099402880fd0eae124c13187fa80a3124c3fd80fd0eae14b41ef831d09ae124c07e8051050a0a2c075806d02fa092405f80cb0192031c2608437120a0fd2028c3df063a135c249818b07ea05ac06880a50cce08340bf82510ac201441f180590345034618e831100a2086c068405182d620842af818307ca0e740d1805100a6081a0c5c31d0486062c10d83d910420c062af818305e1090e18e820d02fe094429485610abe208402c83d904860d0414681a30a760c02260c1db083e199a1efc31d01fa1d5c24987fb07be0a1414580eb00da14b4248c34d085a05f413f82490196032406386d115de067a1efc4930ff603f43ab852d063a0d34015842d09820c741888491005610b40c5821b0832208218ec4930ff6135c3ee80fd0eae1fe436e8259153a0b8c142828b01d601b40be82490192067c26e81a285c709c41188422802f014c06c8019017e0f7c18e801702fe0b8a26ec4a3020a06da26cc1e50a55062e0c584c1814a199a121c50f09b2090c260418b8316036226cc0530982036405f80a5073a199a26bc57f0ff1124e2c687f886e30f6c1aa891b013602942aa818f05f90d16106825081ab02fc26080d50a1e066e0cd82488637014c036421f814e087c08b83710716) (ReplayFast.packedGroup 6 0x191c34e804515520fac1d3840701c20b8a011c051010200f4000813500d6045400a83b5004a150401181f3095e222c36981f102ea0a7c34886710cae28e4218846f081e0e240a682cf09c60cd41724001807a0004132804781960b5a000c565002a00941fa86e30d7e1e6c04083b500a2011c16b80b500021a7205ac565002a00941fa804705ae1b8c35f879b01020ed402880b50003206c41381b5119e2bac2a180c9011a000449940b58aca005401283f5008e0b5c3718081076a150433085c70c8e03240468933132a03bc4e884fd0d7e1e6c00a802500a21ed405a84110a6a037417684ef09e20cfa077c015004a150402884bb055628da064c229007a0322023c4fd002a1b8c35f879b01020ed4012854106b601440068259022a049c48685c300ea06dc45d87b505560ab421584ab0b8e177434e8045032a120451881bb11d2011a040c35b00ba005604080150afe1f8a00ac57f021603bc01e86e3002604bc00a811b05ae225c04e8111027b00942a08051095e15a434b86910bfe195c4ab4015802600f409780ef004a03b41d581030906225c16b810b077e0ec411e86bf0f361b8c2a0856500a2162c4038af70b860ab41ae813308220052099c051004a10c432b86730ca6003434c867d03fa07fc1d284e712c10056028803d025e03bc04080ed0756040c24182d70dc6004c2e1829f068224343da80b100ae008400a8385059e067c1198132825f042c54e83cb007a032a08dc0ed040a120c08183d5078e05e42af81830496111c140822082070364069805900ae02fc0bc81030d0103be085811b031600941388209078200f40288229022215ec0a18aa701dd046e54e825f007a0a8c16b81350365043e13884228157016405540f78aae09ea077c42301de089a05dc52906ae0e72040c10f01ee0b5c076803d022e02041c5810b04b22a7405c80a504e2106405d8345098a09fc14d82ba821f00f408c810f05ad020601e808105ae046609a8a0104520d2c5274081810204462bf83fe8103043c0068081004a042c2a0805109fa12bc12c8a9d022228e4016c4e90ca6195c53b86990ce600b44b04111807a09c420c80ed022e02040ae857f09160444188824301a5044601e82710832009413f817f0cee1e64124849d06ee033425681dd0345043e132810b8afe06ca081c55f073903de01e80ed043d039e029863081731e841a280b8817714a42b082b0817303641ba8057052d02ae0e184ce810b0294342401d826a0072040c57f002501e653086d7150501ce49e806f87e60df202ec02500a200bc2a0805d058e07a438886ab0e361b1c25782d703e20274006868b0d2e1a4c0db8a37049e1a642d9861d0236042c155834f06a2065403983a50b460de40d685d880bb00bc2b2803d002604d4157823b05ae017403780790252145a03cc051001a12bc012856509d21a8c33785171046043c2bd406f80ba2b643d54063895e14143388211137100de01b80e71316125202ec00d00a212bc0128541000607c404e868b0d2e1a443498a37049e1a642d986570c3a0a3c155834f06a20c340ca80730e5a01740d08576808b0ed42a080751176171c323869d032a0cfa017c69f007a01440f28013026a0abc11d82d700c611c42c686c10f3e1f9437284d3008a1edc152833900de0b6c017815102e101be04e862100de1862022c013008a018e00982af047601442c687e50dca018c42788f70f6d018e01e813505ae1b9404e80250f3e1b04274805104760214152833905f212c4252808101560034012805103f601e4136826b00c5020601b80e7010102ae54e80a984e2245408f84d8810b2b643db40818172260c16d4079813a1a9434e806f8bfe206c32a8325141d018e11582e880930144208802509d2226c0e486530cae208c34c8673120225142278a9b045622341658337067a08fa01fc35501360e041e488b307ce02aa01ec08100c6009411b803f0092014401e893902ba097454e881703de2bb401081570279018e1a1803d810215fc0248051007e07440888081004a12cc01e823700c60ce415a866f0cf619c433986990bca195430d819301761b9401d897902c6050c3ce857b04d218c454e806f09c209b4135896e807b012401f805105ae00f41ad8063029608943724063810201e4184403f810215fc0548085010208dc12280a9010a07a404082370092014401f833903e61ad4101806308e211cc0a8828310fa123a031c049004a150402884b309d214d40318a8f14ae1a640e681d304ba0fb41938984807f012401280a90a8202140f48081046e01e402884b30f5607c434588230d32080c26f826904ee26143ff847102a2057c1bb803f08b502a6040857f010a07a4040823701ee11540128079010a02040f480f70152012402884b30d4619bc1aa83830b1a25440f1888681530cb4054863e81ef02140f4808100f22acc07b832d10b204bc31f40f7809202140f48081046e01442c686e5109e040c0fc4085868602042bf8081010a0b5c03c8025009201441ef80bb0e4e1edc19c8ad708a90216042803d85ae01e405d803d0f6d02ee2c68080810b15fc040403d80a20124012833915ae0464259879f0fca0a942c881df0cb6195c27684e70c3e16c4326867305aa00f40aa80848103020405d825d153a07dc16b8229140223bc2bd80f7149d)))) (q (q (ReplayFast.packedGroup 6 0xeac028803d0002002c3f28119101a01ac0208025002a0644251830f094a0f0c2a583eb0726006c39380b5026e07ec10781fb00a2045400a80010fca09343db803b0672127a00dc051004a08c400087e5003204dc0fd820f08a9002e005801d0036014401285350a82000401e86b50fc6013c09a806b095e28e412c819880370144005801d004a14d42a0803d02320b5c00d84af14720964016401b807a046416b8259153a065c13880290b2608c400d802b051900a601e8119100e085423a82710832017200ec037003a002c00a80250a820144020803d02320b5c006811504b2015c2578595027a15a40ba864d011e026434885dd0ce21a7432b802912c22824276859f01ba00ba02bca9d007a046402b801b042a11d202bc03d04e21064015805d0b2607bc02b815703d901760158807010205ac13f817f049203340d1401d803a00de000803d0fc604d4035823104b22a740f78159023e03c200ec0150772002c020803d00a2046416b8115003a00dc352869d0bfe1794014811c806f014400e84af001600f408c82d7022a003400a8025006e139c4f18acd0cae0fdc10e4037807a046416b800b00820054012801d04b22a741388209001a0ee41d785410512181c01b805d0d0e2aa4137805f01c6018c3da823100ca03c2031c051022a0054041845280bb00541dc83af0376184c028800b0082096454e8271041212bc08a83f7059a017411881ef0286018c0e58067851a0196075822680c725c4470405d802a009435f87b515d211da01bc03d02320054012821501350076028800b007a046416b8115008200541dc83af004a150422e856704b22a7401b84130862194c32e86990b66179400e8467007605a40b281ab13de02dc0718064803b00f408c82d7001a009400e8acd09c6093401e82710832046440382150d7611d40bc827f00560c4201bc45d00a20454006802504ea06ec309803705de1a9434e85ff0caa2824218806912a900de00a83f707f20074166846700762b7a00ec001087a013a005c015004a1504028803d0026017400e83df00d60abc00684af001615a434586930d2a208c34c861d0c9a00dc20884e9130a2234227850701ba063201bc01500820144157802501920c7c065400b808200dc0128013055e13a40288411002a0ee401e805d003a12bc035800d0a82000403189df14ae1a9434e833d07fa0ce42d986550862002c217403780a2004c15784af007a005402e801d00d600341ef80250a82010403380370826139c0318a5706721c5412c80471539018e01e801500ba007400982af00a212bc03583f707f2141403180ba806f010400980c9002a0ebc1dc82bf0bde004c02e83ab007a00741578051095e01ac01b86a50d4216cc30e80b9018e084405940c9807a1aac023847d026d00de00a83af07720afc2f781bb002601741d58051007a00740358037011e2a4c05c4037802a0ee41d782890c0e0f7c02e801300ce009401e801d055e0144257806b001a150401b86871552096400982af153a09bc09480e314d604ec38a40378376184c009801500ba0f7c01282af07da0fdc1fc82cd01920ba401b80cb83b220ea064c1af017727fc33d40b98026005402e83df00ce00f41578051095e11f454e81290e2a0ce405c865d0cae16cc33989ed02da06bc0eb40b980a20abc5728af0816b02ac01580d9068202140bf81a28153014c07c4047845e02a200cc03d03ca02ac20f8085003203ac03681db0d09006601e81e5083e08ec023828d003213dc120812b05fd02060818311043605e203ac341034500ae07583410a1e01b40be802b0345015e2c9803d008e0c441d14047807a02e406c838d00ae0b1434780bb06e501061b080470dca00f402080a704a605da020c03d14021b2c12c86cd04e2106402080eb068201b413d817d0a5215842108866808f000436c40458aca0004154404180820c4406980bf10cd01061ec821b10cd00e6028801503aa21b401c867b0bca20c2017c5d5047200d40ea80f4800300040208ab9002a0d6c000802f00a2009401e8041026a01ac08a800d0b1a1b043cf8047013a170c155807503f6084c2fa85fd0bf61a642e685b1103a011203ac051002a011c1ad8001005e00f4020813500d6170c15682ab013a00942c6879f0d82045454e81ef028601d404084130a9212944f181330cba148c438408183761e3410985e10bfa10142e689ce80eb00541ad8001005e00f4020813500d6011c04e80250b1a1b040288115001a152c1d689dd117618f42e3869d13c2065424040478082163400086e4808b09ac136899513ba278c1744041807a011c00a80510dc601041ad8001005e025c1db81151176171c1e940418002203428186e3002a0d6c000802f007a0094406804505ae049c0288897121a1ed40118a9d03f6084c2fe85cd132a00342fa869913e216c42e1804105560d741d583ad00aa03ac03681a902420a4a022c8ef1402048c4994041802a0d6c000802f00a21b8c4068025007a003408a8127121a170c45d87b50556171c34e899500462a740fd89f104d6084c2fe85fb0b6220744ee89e30525008e2ab80f7068a09c4262806d08321a041a0805301d601040bc4001804a005401e80510a820ed40408001026a01ac00681150046096409f809d121a01d40db8a9d1176116422e80ef0956) (ReplayFast.packedGroup 6 0x254081406985ae203400980690f6a1b8c01d8015024e1f8c1da80bd02220522000c27b000201b2034c80d05ae098c034852908c202f414e807f01ba02640bc406985ae01a412c8a9d016309c405e8533016e0bc43c980b30896030a034c20908c1014605f80b7002a02f407182bd01a602ec03d80510c16031a002c0690009005e10482e104fa03444bb80eb000307ac00080b1002d02564ac81a6810f145c3a9405187320312020c04f00a2283200ac015014e1e0200ac35b002a0d8400980b5010e163c3da82d7100e052c012c56501c6034c0d9802507560252012c00f07b615c200ac025101a098c012880d017a010405e80d9002a030606b8680802b203400a8024808303742618460802b118405e804101b21d4400a40498092029449040b58052030405a806306ae228407d80c6822b04345364025804a01ac053839e804b00944064091840608a413380cc804b009416b400181220002088c1c10001042e1838000820f0f34000407b80f60002043c087000103fe0e3800081f306c400040af815e000207bc139000103d6228800081e704b400040ef884e0002071c3d100010376414800081b311ac000404380860002005c00b06f5035e092800081ab0d9400040d382a60002066ca190001032e59080008187030c00040c988f20002063c1bf000103062cb8000801f003c00040bf888a000205ec41b000102ee3b9800081731c0400040b788ca000205ac489000102ce2428000815b2aec00040a986d60002053c4630001026e19080008133132c000408f889a0002046c5110001020e2248000810310e4000407d93aa0002026c04d0001016e02d800080d310240004067886a0002032caa30001018e475800080bf26a4000405d815a000202bc539000101462018000809f0fc4000404985820002022c43b000101062208000807f110c000403d883a000201cc331000100d623d8000805f04c4000402d85660002014c2b70001009600082030452081c50c401d84ba1d1a00dc07d00010056000841b08d605044f38332801710a4000c0010f361634000879b007a04d403580290f3d0006000800b0fc62acc01e800100161f8c09a802900d5002e00a801b003a00f408c82d702ba002c1518231001609c40f783a902b615840608248802b007401e802502320b5c005801500a21afc016880d0a061b8c1dd87b5003600b4406850305a60054028801d007a046416b8115001a002c02484a3005e0a8a016c03d023200a416b401b805a1634016824d007a046416b800b0036014401e802502320b5c00e800b002a0994360819107761eda016c6e30d7e014401e802502320b5c00e800b002a09944068503077600b43da402f807a08241388557109a10642168457044500b601e80250232002c01f8014803b00f408c82d70016004c1ef801d0b1a099400a80250e4e1da4168838306aa01cc03782f50b310076009803d02320b5c00e833b00530994005401b84ca1b92005c02500a2002c148879b08b216343cf84af00362404412897e803701440008787052a0a3c1488015049a1fc43be400b807a005401280510082002c022802907b6046400d82d703f600342c686bf0026225c016802f11360674329865d039e075441186990bfe051413680ff153e041a017c051082200340fd8025002a128c2b88529006a09b401740358d4a1a742ff86550072084a017c051094a12c401284e90a9a005413589df04562ba44cb89810a1200d4550867a805b00f4005858d008a0464009802900a21afc16b800d003607ec012854d00820054000802d09460d8c2b5839106ae063c13f88a1053e2a5c329865d0cae1a642ff85e50ce609b413580ff153e00bc436859f034a10541a9402d807a002c2c6804507b615c432c80590026057400d823d005213f400a802506e200b201cc08d04a100de0548630805b122c1a085710aa6149c236830309a100a62c6850280370f6c54e85570b1a21341a2836304fe035405f82850336035a00cc0a701e5002e0008015007a0094028800b0fca20340c8811900d6003400d80190e4e04540168029041a195c33986a3009100a6028802d082200f4000800b0fca0464406806b0322003400d80190e4e04540128231094600dc01487b7026e0e342a681fb06aa296c2fa8653042610cc046829f0a6d00b6028803d0002002c3f28119101a01ac0208191001a006c00c8727022a009400a82310d8209343db803b067200dc01c82170396073c01681370a9a07ec1c18355093e13dc039848d0592136c4bc80e101c6185c3108619051a06e434c85ff0caa09a454f8a090af202f201bc0150016064419c8041101a00f400087e5023201ac006801b00321c9c01d8051022a009436084a30962129401481370a9a07ec1c18355093e01cc16484770a022ba442d402984e202d420c84f68033009400a823100021f9400c8769003a04dc3db84e90a9a0ce4568817a8037014401e800100161f9408c880d00d606443608015004a006c0148727022a00dc10686530cae19cc197888c806f014401e800100161f9408c880d00d6064400d80290e4e04541d58041002a09343db803b0672085c0e5802d094204da016c80d046209c41048066805300340128015046200043f280190ed204dc3db854d067200742748ac714ad007611884548037)) (q (ReplayFast.packedGroup 6 0x16cc18c8422801700ec04e800b07660c2c0a78a4506cd002e00a84a3001a13a404e854d01be0ce4005831710b60384013848d084609dc1418036801700540fd809d001a0eac1d680550016038408f841706be23140d481d50b8e069440c82010226084a014c0150b1a07bc17080ab02b6010403a40238002007400f8025046201ac132801b0052008c04e83b504b20c5c09b80e1021d008e000806b04ca08c42c6851704e20b8420c8423004625da014c015000201ac13282310e360bec12c84a3026e00ac078401b8462001c01a804703ca03cc0f080ad011e047c0c4801b01ce067a013c01509d22ba4194867114e50096000806b000e00941318308804b0004003823100d616343db826504b204dc13882e10846016c011c04f0055007e000806b0b1a0644132825904c604dc118827105c2010c0158422803b0054000800705a208c400bc9c306aa0e0c41d806f00e60e8403c8080802700542a08167096a1a4c30e86a2800b005427488230d32051411583a4800300040d982d70002098c002826500390016132800706820012007c7270ebe04543db4005802a0b441bf8355022e042c1f38b0300ce2c141f782728003000424c86e3001e001c3da82d7000220340098005096e07440868216800b0054003801304ca13f40ae825b08c209e4003834d04120b8413d8419085a0344002811f0682014c02582f30692022a007c0010111002630c86470ce21a7400b40018046000400387b505ae0024007835b0dc6049c00f82610026013408a810d0ae2236c2ee401f800e1ed419c84fd06b607d400a80d301c6001c0b783dd007a023412d81e501e603d400f80c88047140c0044017802a14d4274822b06721a8c4e2850900c212e425481d3062a0ba44cb80db15110026014880d05ae098c403816b0072203416b826504b22a7413882e1083205e402c81a701ee0302000c7e30002003c00386e305ae1ed40098503004a2b5426480cb07b6005a000c01500121f943a9800704ca0b441c78263010e09c4170841912ee013c01580010a5201ba004c02905ae03f4004401784fe00b2004c015002e0b5c00380311012096c1328027002a0b441aa800907b2086c039804300460da4022400980920022018c2d7101a099402b827f005a0f6410d803102f1016e003876706021f0202bc03902d6082c06b80af0636069a018c10705fd00b6024868e805313f41fa401782ba004a003c0170b1a001a010c01509d200a2003c017057a014400b8499000e005c1b082d700261f8c0938021005a201c0fa80150f361afc19785c507a5008600a82d700261e6c35f8017001e00b440384e9004204340e8804d0ae20eac45d86610bba191c338814502c200c42848147065e0a843198076809b018c17084cc8043005400b802d001e038c069832b07ba05bc011807b0ea2008417f4029865e07442844021815e11a40c04007802e00a4007835500b603fc1c083c907ae01cc01180070a6601340108894805b163c00bc07d101a005c048818b002f01f400b401b84760ae200bc051002e203416b826305ae006c00ec46104e201b200dc0290716045c07c8375097e0db200bc051002d00661148a0100ca0b0a00bc313002e0d0c4064017802e0d6c13882e1083203740bc802b005a0004293807b01521a0200bc019002e08a450080650ed5005e00c87530a2e00643f2875304c609c400b82e1083225dc027802b0002149c02e83f480330f3c16980190ebe006c12a877904e203fc042818509ee035200dc02905a6006c054821b01a9006600c801d04c6015a00ec057003a09c41708185131e0f6402d4057805202a410d805a8033015c131801880af006412c80ff014a0a6c17982fd0eca0a6402b838100dd015e104827d069a25aa00cc01901fd008e293852f007a25aa00dc08501fd0056011858d00be008c053801b046e14f41c38593002a061c09a80690a260edc0b986e50f6e025c072833911ca191c325881b06ce0a7c04d802f03d2074402b405f8046006c11b805e803701fc01180a7046214f41c3801b00d601a4041826503221b9419d89170f6d020e011806b00d2005404f85930fca1eac36c87e10e360ef41f040698106008c05389af045a02f442c8a0100ca06f40518068810701fc01180a70afe08c429e801b00d6005405e808304c60644372833b0f6e04340e8847f042e0b2425181c505ee0232041c07f004615fc00d806b010602540c886e506761edc04c80d701ee1a1204cc33900760274011809b053e0b6c4e38620812b008c0808023014e08c429e80bd04e210641bb81c48107008c03f801500d61f9404180d701ee1e22041c023014e005405e808305c2040203fc02300fb08c402f406985320712011c02300a301f4477402380460af40344023802a1f8c37182d70026049c01180690b1e201c0e8810d001e01443da8115042e177425180cf117501460348023099a003c10480b0804701a415e80690b1e201c00980150fc61b8c0118051122e1ed2011c0150fc61b8c16b812700d2034c1d580e3012a008c3d2807e812b034c0b780150fc60eac2c7880700261ed419c803b01de013414f848680ff02f405b80b9008a041414f882f042501a640682d704c60b5c40681e705ae2034132880d002a0b5c034846100db03b4170841901ba05e41ea80590682) (q (ReplayFast.packedGroup 3 0x21644448065096e06f43b582fb0c7d000e02880018002125c000857f000201ac0018263072e000c00f800100d60984000806b04c6001c00286c10f3e08c4266800b001e1c9c2ed85df0ce60082005c915023e095a002c58d0001000e00a801f004a0ce4274801d000201ac006858d00161b3c35386e50db2150400983b505f6000c42d84a70d8e0fb41f58ae9050e06ec53985d30cde19c433c881b0c9a024c1328855000a044c0748033054e02840388010801700042c6801f004a0ce400e80230fca07d400a800100d600742c680230fca027400f80250f3e1b04118833900361c9c014813700161a8c270867b04d2) (ReplayFast.packedGroup 2 0x10afe000a000c001092e000a000c015000a000c00082030452033400382d10b1a0c2455c86e50f3e13a419c8009002e206c559800b02120edc2e880970fd607441b3864b03d20a7c30e802f048e00fa005c019000100160018425002a159400082030452033400383cf081a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2445857 : (runProg 6 (evenMask 217) (s2445857,get4 s2445857 0) p2445857).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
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
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h44 h52 h58 h64 h75 h91 h96 h107 h122 h128 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u76 := (R u107 (R u91 (R u75 Z529 75) 91) 107)
  have u73 := (R u107 (R u91 (R u75 Z535 75) 91) 107)
  have u79 := (R u107 (R u91 (R u75 Z538 75) 91) 107)
  have u27 := (R u91 Z1341 91)
  have u94 := (R u30 Z1500 30)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u107 (R u91 Z3041 91) 107) 121)
  have u60 := (R (R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have good : Claims4 f s2445857 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4159 u60 60),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u57 Z1254 57),(R (R Z2458 u44 44) u64 64),Z3589⟩,⟨(R u71 Z363 71),(R u128 (R u96 Z1639 96) 128),Z2691,Z3837⟩,⟨(R u65 Z856 65),(R u101 Z1901 101),Z2863,Z3975⟩,⟨Z1056,(R u107 Z2251 107),(R u128 Z3246 128),Z4082⟩⟩,⟨⟨(R u65 Z69 65),(R (R Z1340 u94 94) u122 122),(R u121 Z2525 121),Z3660⟩,⟨Z460,Z1723,Z2748,Z3884⟩,⟨Z894,Z1957,(R u57 Z2927 57),Z3994⟩,⟨(R Z1124 u94 94),(R u101 Z2316 101),Z3321,Z4100⟩⟩,⟨⟨Z180,Z1487,(R Z2592 u122 122),Z3742⟩,⟨(R (R (R Z647 u69 69) u73 73) u79 79),Z1758,Z2783,Z3935⟩,⟨Z915,Z2048,(R u57 Z3106 57),(R Z4014 u60 60)⟩,⟨(R u71 Z1171 71),Z2348,Z3388,Z4119⟩⟩,⟨⟨(R u7 Z315 7),(R u30 Z1517 30),Z2674,Z3786⟩,⟨Z758,Z1860,Z2805,(R Z3956 u76 76)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z2138 u44 44) u58 58),(R u121 Z3150 121),Z4033⟩,⟨(R u96 Z1213 96),Z2377,Z3512,Z4136⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),Z4163,(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73)⟩,(R u121 (R u91 Z1274 91) 121),(R u128 Z2464 128),Z3613⟩,⟨(R u71 Z368 71),(R u128 (R u96 Z1651 96) 128),Z2698,Z3868⟩,⟨Z868,(R u37 Z1910 37),(R (R Z2884 u52 52) u64 64),Z3979⟩,⟨(R Z1075 u69 69),(R u107 Z2257 107),(R u128 (R u96 Z3299 96) 128),Z4086⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u96 (R u91 Z1421 91) 96),Z2541,Z3666⟩,⟨Z486,Z1728,Z2757,Z3897⟩,⟨Z901,(R u37 (R u7 Z1973 7) 37),(R u121 Z2940 121),Z3998⟩,⟨Z1129,Z2325,Z3328,Z4104⟩⟩,⟨⟨(R (R Z189 u67 67) u76 76),(R Z1494 u94 94),Z2614,Z3760⟩,⟨Z680,Z1765,Z2790,(R Z3941 u76 76)⟩,⟨(R Z943 u27 27),Z2058,(R u57 Z3116 57),Z4020⟩,⟨Z1177,Z2361,Z3434,Z4123⟩⟩,⟨⟨(R u71 Z322 71),Z1553,Z2678,Z3810⟩,⟨(R Z779 u32 32),(R u37 Z1873 37),Z2811,Z3960⟩,⟨(R (R Z996 u28 28) u52 52),Z2154,(R (R Z3179 u58 58) u64 64),Z4054⟩,⟨Z1221,Z2382,Z3524,Z4147⟩⟩⟩,⟨⟨⟨⟨Z61,Z4167,Z61,Z61⟩,(R u30 Z1305 30),(R u57 Z2490 57),Z3644⟩,⟨Z444,(R u37 (R u1 Z1672 1) 37),(R u101 Z2729 101),Z3876⟩,⟨Z877,(R u101 Z1933 101),(R u57 Z2919 57),Z3985⟩,⟨Z1099,Z2276,(R u128 (R u96 Z3306 96) 128),Z4092⟩⟩,⟨⟨Z155,(R u96 (R u91 Z1427 91) 96),(R (R Z2563 u52 52) u58 58),Z3701⟩,⟨(R (R Z490 u73 73) u76 76),Z1749,Z2765,Z3907⟩,⟨Z905,(R u101 (R u71 Z1999 71) 101),(R u121 Z2944 121),Z4004⟩,⟨(R u7 Z1146 7),Z2335,Z3337,Z4109⟩⟩,⟨⟨Z285,(R Z1498 u94 94),(R Z2619 u52 52),Z3764⟩,⟨(R Z699 u94 94),(R Z1814 u67 67),Z2796,(R Z3947 u76 76)⟩,⟨(R u91 Z952 91),(R u57 Z2074 57),(R u121 Z3132 121),Z4024⟩,⟨Z1195,Z2367,Z3446,(R Z4127 u60 60)⟩⟩,⟨⟨(R u7 Z336 7),(R u96 (R u91 Z1580 91) 96),Z2682,Z3827⟩,⟨(R (R Z806 u76 76) u79 79),(R u101 Z1889 101),Z2824,Z3966⟩,⟨Z1021,(R Z2167 u122 122),(R (R Z3209 u94 94) u122 122),Z4059⟩,⟨(R u96 Z1225 96),(R u107 Z2420 107),Z3550,Z4151⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z1336 u94 94) u122 122),(R u57 Z2503 57),Z3653⟩,⟨Z454,(R u101 (R u65 Z1698 65) 101),(R u101 Z2738 101),Z3880⟩,⟨Z882,(R u101 Z1938 101),(R u57 Z2923 57),Z3989⟩,⟨Z1109,(R u101 Z2307 101),(R u128 Z3311 128),Z4096⟩⟩,⟨⟨Z160,Z1435,Z2570,Z3712⟩,⟨(R (R Z572 u28 28) u44 44),Z1754,Z2769,Z3927⟩,⟨Z909,Z2028,(R u128 Z3096 128),Z4010⟩,⟨(R u71 Z1163 71),Z2343,Z3382,Z4113⟩⟩,⟨⟨Z293,(R u30 Z1507 30),(R Z2642 u123 123),Z3780⟩,⟨(R Z704 u94 94),(R (R Z1843 u44 44) u52 52),Z2800,(R Z3951 u76 76)⟩,⟨(R u91 Z961 91),(R u121 (R u107 Z2102 107) 121),(R u121 Z3142 121),Z4029⟩,⟨(R Z1206 u32 32),Z2373,Z3506,Z4131⟩⟩,⟨⟨(R u7 Z343 7),(R u96 (R u91 Z1586 91) 96),Z2687,Z3831⟩,⟨(R u65 Z843 65),(R u101 Z1895 101),Z2856,Z3970⟩,⟨(R Z1046 u5 5),(R u107 (R u75 Z2211 75) 107),(R Z3234 u64 64),Z4063⟩,⟨Z1235,Z2439,Z3566,(R Z4155 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4160,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u121 (R u91 Z1265 91) 121),(R Z2459 u64 64),Z3594⟩,⟨(R u71 Z365 71),(R u128 (R u96 Z1641 96) 128),Z2693,Z3854⟩,⟨Z859,(R u101 (R Z1904 u69 69) 101),Z2875,Z3976⟩,⟨Z1058,(R u107 Z2252 107),(R Z3263 u123 123),Z4083⟩⟩,⟨⟨(R u65 Z70 65),(R u91 (R u75 Z1375 75) 91),(R u121 Z2529 121),Z3661⟩,⟨Z483,Z1724,Z2753,Z3885⟩,⟨Z895,Z1958,(R u57 Z2928 57),Z3995⟩,⟨(R Z1126 u94 94),(R u101 Z2317 101),Z3322,Z4101⟩⟩,⟨⟨Z183,Z1489,(R Z2593 u122 122),Z3756⟩,⟨(R (R (R Z651 u69 69) u73 73) u79 79),Z1760,Z2784,Z3937⟩,⟨Z917,Z2049,(R u57 Z3110 57),Z4015⟩,⟨(R u71 Z1172 71),Z2354,Z3390,Z4120⟩⟩,⟨⟨(R u7 Z316 7),(R u30 Z1518 30),Z2675,Z3789⟩,⟨Z765,Z1864,Z2806,(R (R Z3957 u60 60) u76 76)⟩,⟨(R Z993 u52 52),(R (R Z2140 u44 44) u58 58),Z3155,Z4051⟩,⟨Z1215,Z2378,Z3514,(R Z4137 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4164,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u121 (R u91 Z1276 91) 121),(R u128 Z2473 128),Z3620⟩,⟨Z386,(R u128 (R u96 Z1652 96) 128),Z2699,Z3873⟩,⟨Z873,(R u37 Z1911 37),(R (R Z2885 u52 52) u64 64),Z3980⟩,⟨Z1076,Z2260,(R u128 (R u96 Z3300 96) 128),Z4089⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u91 Z1422 91),Z2547,Z3670⟩,⟨(R (R Z487 u73 73) u76 76),Z1729,Z2758,Z3899⟩,⟨Z902,(R u37 (R u7 Z1974 7) 37),(R u121 Z2941 121),Z3999⟩,⟨(R u7 Z1135 7),Z2329,Z3333,Z4105⟩⟩,⟨⟨(R (R Z191 u67 67) u76 76),(R Z1495 u94 94),(R Z2615 u52 52),Z3761⟩,⟨Z682,(R Z1787 u43 43),Z2791,(R Z3942 u76 76)⟩,⟨(R u91 Z945 91),Z2061,(R u57 Z3117 57),Z4021⟩,⟨Z1182,Z2362,Z3436,Z4124⟩⟩,⟨⟨(R u71 Z332 71),Z1568,Z2679,Z3820⟩,⟨(R u96 Z798 96),(R u37 Z1879 37),Z2813,Z3961⟩,⟨Z1017,Z2156,(R u128 Z3186 128),Z4055⟩,⟨(R u96 Z1222 96),Z2385,Z3531,Z4148⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z1312 u28 28) u58 58),(R u57 Z2493 57),Z3645⟩,⟨Z450,(R u37 (R u1 Z1677 1) 37),(R u101 Z2732 101),Z3877⟩,⟨Z878,(R u101 Z1934 101),(R u57 Z2920 57),Z3986⟩,⟨Z1103,(R u37 Z2281 37),(R u128 (R u96 Z3308 96) 128),Z4093⟩⟩,⟨⟨Z157,(R u91 Z1429 91),(R (R Z2565 u52 52) u58 58),Z3707⟩,⟨(R (R (R Z569 u11 11) u28 28) u44 44),Z1750,Z2766,Z3918⟩,⟨Z906,(R u101 (R u71 Z2000 71) 101),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4005⟩,⟨(R u7 Z1148 7),Z2340,Z3339,Z4110⟩⟩,⟨⟨Z287,Z1499,Z2630,Z3775⟩,⟨(R Z701 u94 94),Z1818,Z2797,(R Z3948 u76 76)⟩,⟨(R u91 Z954 91),(R Z2086 u43 43),(R u121 Z3136 121),Z4025⟩,⟨Z1198,Z2368,Z3470,Z4128⟩⟩,⟨⟨(R u7 Z340 7),(R u96 Z1581 96),Z2683,Z3828⟩,⟨Z811,(R u101 Z1890 101),Z2829,Z3967⟩,⟨Z1022,(R Z2168 u122 122),Z3211,Z4060⟩,⟨(R u96 Z1226 96),(R Z2432 u79 79),Z3551,Z4152⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z1337 u94 94) u122 122),(R u121 Z2516 121),Z3654⟩,⟨Z455,(R u101 (R u65 Z1703 65) 101),(R u101 Z2740 101),Z3881⟩,⟨Z884,(R u101 Z1939 101),(R u57 Z2924 57),Z3990⟩,⟨Z1112,(R u101 Z2310 101),Z3317,(R Z4097 u60 60)⟩⟩,⟨⟨Z161,(R u96 Z1438 96),(R Z2588 u122 122),Z3713⟩,⟨Z599,Z1755,Z2770,Z3929⟩,⟨Z910,Z2029,(R u128 Z3097 128),Z4011⟩,⟨(R u71 Z1165 71),Z2344,Z3384,Z4114⟩⟩,⟨⟨(R Z295 u69 69),(R u30 Z1508 30),(R Z2644 u123 123),Z3782⟩,⟨(R u7 Z713 7),(R (R Z1844 u44 44) u52 52),Z2801,(R Z3953 u76 76)⟩,⟨(R Z966 u67 67),Z2117,(R u121 Z3143 121),Z4030⟩,⟨Z1209,Z2374,Z3508,Z4133⟩⟩,⟨⟨(R u7 Z344 7),(R u91 Z1590 91),Z2688,Z3832⟩,⟨(R u65 Z845 65),(R u101 Z1896 101),Z2857,Z3971⟩,⟨Z1050,(R u107 (R u75 Z2214 75) 107),(R Z3235 u64 64),Z4064⟩,⟨(R u57 Z1242 57),Z2444,Z3568,Z4156⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4161,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u121 Z1268 121),(R (R Z2460 u44 44) u64 64),Z3596⟩,⟨(R u71 Z366 71),(R u128 (R u96 Z1642 96) 128),Z2694,Z3861⟩,⟨Z864,Z1905,(R (R Z2880 u52 52) u64 64),(R Z3977 u60 60)⟩,⟨Z1067,(R u107 Z2254 107),(R u128 (R u96 Z3294 96) 128),Z4084⟩⟩,⟨⟨(R u65 Z71 65),(R u91 (R u75 Z1384 75) 91),(R u121 Z2532 121),Z3663⟩,⟨Z484,Z1726,Z2754,Z3886⟩,⟨Z897,(R u37 (R u7 Z1962 7) 37),(R (R u57 Z2929 57) u58 58),(R Z3996 u60 60)⟩,⟨(R Z1127 u94 94),(R u101 Z2320 101),Z3324,Z4102⟩⟩,⟨⟨Z186,Z1490,Z2594,Z3758⟩,⟨Z652,Z1761,Z2786,(R Z3939 u76 76)⟩,⟨Z921,Z2050,(R u57 Z3111 57),Z4016⟩,⟨(R u71 Z1174 71),Z2356,Z3432,Z4121⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u30 Z1519 30),Z2676,Z3791⟩,⟨Z771,Z1865,Z2807,(R Z3958 u76 76)⟩,⟨(R (R Z994 u28 28) u52 52),(R (R Z2141 u44 44) u58 58),Z3158,Z4052⟩,⟨(R u96 Z1219 96),Z2379,Z3515,Z4138⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z4165 u60 60),(R u1 Z42 1),(R u1 Z42 1)⟩,(R u121 Z1279 121),Z2483,Z3632⟩,⟨Z440,(R u96 (R Z1653 u94 94) 96),Z2700,Z3874⟩,⟨Z875,(R u37 Z1912 37),(R u128 Z2887 128),Z3981⟩,⟨(R u30 Z1087 30),Z2263,(R u128 (R u96 Z3303 96) 128),Z4090⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u91 Z1424 91),Z2560,Z3689⟩,⟨(R (R Z488 u73 73) u76 76),Z1732,Z2760,Z3901⟩,⟨Z903,(R u101 (R u71 Z1988 71) 101),(R u121 Z2942 121),Z4001⟩,⟨(R u7 Z1137 7),Z2330,Z3335,Z4107⟩⟩,⟨⟨(R (R Z192 u67 67) u76 76),(R Z1496 u94 94),(R Z2616 u52 52),Z3762⟩,⟨Z683,(R Z1791 u43 43),Z2792,(R Z3944 u76 76)⟩,⟨Z947,Z2064,(R u57 Z3118 57),Z4022⟩,⟨Z1186,Z2365,Z3437,Z4125⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),Z1569,Z2680,Z3823⟩,⟨(R u96 Z800 96),(R u37 Z1880 37),Z2815,Z3962⟩,⟨Z1018,(R Z2164 u122 122),(R u128 Z3187 128),Z4056⟩,⟨(R u96 Z1223 96),Z2392,Z3534,Z4149⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1322,(R u57 Z2497 57),Z3651⟩,⟨Z452,(R u37 (R u1 Z1678 1) 37),(R u101 Z2734 101),Z3878⟩,⟨Z879,(R u101 Z1936 101),(R u57 Z2921 57),Z3987⟩,⟨Z1106,Z2299,(R u128 (R u96 Z3309 96) 128),Z4094⟩⟩,⟨⟨Z158,(R u96 Z1431 96),(R Z2566 u58 58),Z3708⟩,⟨(R (R (R Z570 u11 11) u28 28) u44 44),Z1751,Z2767,Z3921⟩,⟨Z907,Z2011,(R u57 Z3010 57),Z4007⟩,⟨(R u7 Z1149 7),Z2341,Z3352,(R Z4111 u60 60)⟩⟩,⟨⟨Z288,(R u30 Z1505 30),Z2632,Z3776⟩,⟨(R Z702 u94 94),(R (R Z1839 u44 44) u52 52),Z2798,(R Z3949 u76 76)⟩,⟨Z956,(R u121 (R u107 Z2093 107) 121),(R u121 Z3137 121),Z4027⟩,⟨Z1201,Z2370,Z3500,Z4129⟩⟩,⟨⟨(R u7 Z341 7),(R u96 Z1583 96),Z2684,Z3829⟩,⟨(R u1 Z814 1),(R u101 Z1891 101),Z2833,Z3968⟩,⟨Z1023,(R Z2169 u122 122),(R Z3232 u64 64),Z4061⟩,⟨Z1227,Z2435,Z3563,Z4153⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z1338 u122 122),(R u121 Z2519 121),Z3656⟩,⟨Z456,(R u101 (R u65 Z1704 65) 101),(R u101 Z2742 101),Z3882⟩,⟨Z891,(R u101 Z1940 101),(R u57 Z2925 57),Z3992⟩,⟨Z1115,(R u101 Z2311 101),Z3318,(R Z4098 u60 60)⟩⟩,⟨⟨Z164,Z1447,(R Z2589 u122 122),Z3715⟩,⟨(R Z621 u5 5),Z1756,Z2771,Z3931⟩,⟨Z913,Z2031,(R (R Z3102 u122 122) u123 123),Z4012⟩,⟨(R u71 Z1167 71),Z2345,Z3385,Z4115⟩⟩,⟨⟨(R u7 Z306 7),(R u30 Z1509 30),(R Z2645 u123 123),Z3783⟩,⟨(R u7 Z714 7),Z1846,Z2802,(R Z3954 u76 76)⟩,⟨Z970,Z2122,(R u121 Z3144 121),(R Z4031 u60 60)⟩,⟨(R u96 Z1210 96),Z2375,Z3509,Z4134⟩⟩,⟨⟨(R u71 Z361 71),(R u91 Z1592 91),Z2689,Z3833⟩,⟨(R u65 Z847 65),(R u101 Z1898 101),Z2859,Z3973⟩,⟨Z1051,(R (R u107 Z2217 107) u123 123),(R Z3236 u64 64),Z4079⟩,⟨(R u57 Z1244 57),Z2450,Z3569,Z4157⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z33 65),(R Z4162 u60 60),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u121 Z1270 121),(R (R Z2461 u44 44) u64 64),Z3610⟩,⟨(R u71 Z367 71),(R u96 Z1649 96),Z2696,Z3866⟩,⟨Z866,(R u37 Z1908 37),(R (R Z2881 u52 52) u64 64),Z3978⟩,⟨(R Z1072 u69 69),(R u107 Z2255 107),(R u128 (R u96 Z3297 96) 128),Z4085⟩⟩,⟨⟨Z87,(R (R u91 Z1389 91) u123 123),Z2537,Z3665⟩,⟨Z485,Z1727,Z2755,(R Z3895 u76 76)⟩,⟨Z899,(R u37 (R u7 Z1971 7) 37),(R u121 Z2939 121),Z3997⟩,⟨(R Z1128 u94 94),(R u101 Z2322 101),Z3327,Z4103⟩⟩,⟨⟨(R (R Z188 u67 67) u76 76),Z1493,Z2613,Z3759⟩,⟨Z679,Z1763,Z2788,(R Z3940 u76 76)⟩,⟨Z924,Z2055,(R u57 Z3112 57),Z4018⟩,⟨(R u71 Z1175 71),Z2359,Z3433,Z4122⟩⟩,⟨⟨(R u71 Z321 71),(R u30 Z1520 30),Z2677,Z3801⟩,⟨Z776,Z1866,Z2808,(R Z3959 u76 76)⟩,⟨(R (R Z995 u28 28) u52 52),(R (R Z2143 u44 44) u58 58),(R u30 Z3178 30),Z4053⟩,⟨Z1220,Z2381,Z3521,Z4139⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z4166 u60 60),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1288,Z2488,Z3633⟩,⟨Z443,(R u37 (R u1 Z1666 1) 37),Z2722,Z3875⟩,⟨Z876,(R u37 Z1913 37),(R u128 Z2894 128),Z3983⟩,⟨(R u30 Z1094 30),(R Z2275 u76 76),(R u128 (R u96 Z3305 96) 128),Z4091⟩⟩,⟨⟨Z141,(R u96 (R u91 Z1425 91) 96),(R (R Z2562 u52 52) u58 58),Z3696⟩,⟨(R (R Z489 u73 73) u76 76),Z1734,Z2764,Z3903⟩,⟨Z904,(R u101 (R u71 Z1997 71) 101),(R u121 Z2943 121),Z4003⟩,⟨(R u7 Z1139 7),Z2332,Z3336,Z4108⟩⟩,⟨⟨(R Z269 u5 5),(R Z1497 u94 94),(R Z2618 u52 52),Z3763⟩,⟨Z685,(R u107 Z1799 107),Z2795,(R Z3946 u76 76)⟩,⟨(R u91 Z948 91),(R u57 Z2070 57),(R u57 Z3123 57),Z4023⟩,⟨Z1189,Z2366,Z3439,(R Z4126 u60 60)⟩⟩,⟨⟨Z334,(R (R Z1574 u27 27) u32 32),Z2681,Z3826⟩,⟨(R u96 Z804 96),(R u37 (R Z1888 u5 5) 37),Z2817,Z3964⟩,⟨Z1020,(R Z2166 u122 122),(R u128 Z3198 128),Z4058⟩,⟨Z1224,(R u107 Z2409 107),Z3545,(R Z4150 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1328,(R u57 Z2499 57),Z3652⟩,⟨Z453,(R u101 (R u65 Z1692 65) 101),(R u101 Z2736 101),Z3879⟩,⟨Z880,(R u101 Z1937 101),(R u57 Z2922 57),Z3988⟩,⟨Z1108,(R u101 Z2304 101),(R u128 (R u96 Z3310 96) 128),Z4095⟩⟩,⟨⟨Z159,(R u96 Z1433 96),(R (R Z2567 u52 52) u58 58),Z3710⟩,⟨(R (R (R Z571 u11 11) u28 28) u44 44),Z1752,Z2768,Z3925⟩,⟨Z908,Z2025,(R u128 Z3095 128),Z4008⟩,⟨(R u71 Z1158 71),Z2342,Z3380,Z4112⟩⟩,⟨⟨Z290,(R u30 Z1506 30),(R Z2641 u123 123),Z3778⟩,⟨(R Z703 u94 94),(R (R Z1842 u44 44) u52 52),Z2799,(R Z3950 u76 76)⟩,⟨(R u91 Z958 91),(R u121 Z2096 121),(R u121 Z3138 121),Z4028⟩,⟨(R Z1203 u32 32),Z2372,Z3501,Z4130⟩⟩,⟨⟨(R u7 Z342 7),(R u96 (R u91 Z1584 91) 96),Z2685,Z3830⟩,⟨(R u65 Z840 65),(R u101 Z1892 101),Z2853,Z3969⟩,⟨(R Z1044 u5 5),(R u107 (R u75 Z2205 75) 107),(R Z3233 u64 64),(R Z4062 u60 60)⟩,⟨Z1231,Z2437,Z3564,Z4154⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z1339 u94 94) u122 122),(R u121 Z2523 121),Z3658⟩,⟨Z459,Z1712,(R u101 Z2745 101),Z3883⟩,⟨Z892,(R u101 Z1941 101),(R u57 Z2926 57),Z3993⟩,⟨(R Z1123 u94 94),(R u101 Z2313 101),Z3319,Z4099⟩⟩,⟨⟨Z179,Z1473,(R Z2591 u122 122),Z3733⟩,⟨Z635,Z1757,Z2778,(R Z3933 u60 60)⟩,⟨Z914,Z2034,Z3105,Z4013⟩,⟨(R u71 Z1169 71),Z2346,Z3386,Z4118⟩⟩,⟨⟨(R u7 Z311 7),(R u30 Z1510 30),(R Z2646 u123 123),Z3784⟩,⟨(R u7 Z725 7),Z1852,Z2803,(R Z3955 u76 76)⟩,⟨Z971,Z2135,(R u121 Z3149 121),Z4032⟩,⟨Z1212,Z2376,Z3510,Z4135⟩⟩,⟨⟨(R u71 Z362 71),Z1594,Z2690,Z3835⟩,⟨(R u65 Z849 65),(R u101 Z1899 101),Z2862,Z3974⟩,⟨Z1054,(R u107 Z2250 107),(R u128 Z3240 128),Z4080⟩,⟨(R u57 Z1245 57),(R (R Z2456 u44 44) u64 64),Z3570,Z4158⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2445857 ok2445857)
