import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2460369 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 126458065109076) (lf 155653) (lf 155653)) (lf 1062946280693907620) (lf 119311374647496) (lf 3350935)) (node (lf 1302673) (lf 4362575931) (lf 141302345474265) (lf 3244383)) (node (lf 10404369013426501148690) (lf 98531217785703672605851654) (lf 132506789404873) (lf 16107044888)) (node (lf 55528088969251) (lf 778319) (lf 62129856716849) (lf 139650460008506))) (node (node (node (lf 1409359877) (lf 131956697071716) (lf 1409359877) (lf 1409359877)) (lf 12819226795) (lf 6510321755) (lf 3195163)) (node (lf 14026940553) (lf 11732417495893935505438) (lf 7181459491) (lf 10469212167)) (node (lf 414347110381682700) (lf 128106595147913) (lf 62129722712165) (lf 126454307012636)) (node (lf 10847144907794593103878) (lf 101553901283135817486237712) (lf 974947) (lf 1695811))) (node (node (lf 581639) (lf 35737416572945) (lf 123709890928797) (lf 3195187)) (node (lf 1220629) (lf 581699) (lf 4353927054535982596166) (lf 1695879)) (node (lf 4228112407) (lf 876635) (lf 130307900350637) (lf 15435874344)) (node (lf 32438613270563) (lf 51132995510293) (lf 1925307) (lf 1597560))) (node (node (lf 95118293082253) (lf 1368215) (lf 105784551419033653416149022) (lf 3260743)) (node (lf 1237015) (lf 125907840344261) (lf 62129454243881) (lf 17046757502)) (node (lf 123156108132496) (lf 6241755205) (lf 69826438291503) (lf 131952938975276)) (node (lf 1053944579064422562) (lf 531476438915366982) (lf 17114718431) (lf 14362992726)))) (node (node (node (node (lf 548899) (lf 123159664394326) (lf 548899) (lf 548899)) (lf 1433647) (lf 6376104027) (lf 3211535)) (node (lf 1433735) (lf 4362575917) (lf 123709622460577) (lf 3178861)) (node (lf 102814874558611) (lf 8486430125394151096454) (lf 1925227) (lf 94568469331996)) (node (lf 10773348923200854310916) (lf 1827023) (lf 508966138500743216) (lf 647232))) (node (node (node (lf 4630814725) (lf 15436021862) (lf 4630814725) (lf 4630814725)) (lf 8781505959783715651750) (lf 6510321749) (lf 3195173)) (node (lf 1204243) (lf 12819325087) (lf 59930162274341) (lf 11543085063)) (node (lf 86322065875085) (lf 8560262142083443769540) (lf 7315742765) (lf 11543085096)) (node (lf 1035923583015338118) (lf 132505178579089) (lf 811059) (lf 14228676692))) (node (node (lf 1630343) (lf 91882494582086001678942224) (lf 1008927827197264028) (lf 3195197)) (node (lf 46731190542357) (lf 1630403) (lf 130857454854342) (lf 14362402902)) (node (lf 10805829783) (lf 1794253) (lf 130307497500845) (lf 102266124582956)) (node (lf 10994736874783114616866) (lf 50583239688212) (lf 884828) (lf 13893173320))) (node (node (lf 112710479093893) (lf 34638710399027) (lf 140202833862871) (lf 3244363)) (node (lf 10256777031044682629126) (lf 125907571875973) (lf 66528037642341) (lf 12482723864)) (node (lf 3422855203) (lf 14027432133) (lf 132507192090855) (lf 12482797626)) (node (lf 59926672416805) (lf 119311441649815) (lf 17249059056) (lf 15302516836)))) (node (node (node (node (lf 1335429) (lf 14362280022) (lf 1335429) (lf 1335429)) (lf 7449485359) (lf 423388948615282714) (lf 3326223)) (node (lf 927837191354318982) (lf 1564735) (lf 9445746397716005191840) (lf 3285391)) (node (lf 120409073901723) (lf 468418346611163204) (lf 7449960547) (lf 13087506460)) (node (lf 11611185285) (lf 62127843418185) (lf 141303419347177) (lf 15033172032))) (node (node (node (lf 11074117765) (lf 17046683768) (lf 11074117765) (lf 11074117765)) (lf 35737416622121) (lf 6241820749) (lf 3162411)) (node (lf 1812127763) (lf 1144019321196232862) (lf 486445941139210276) (lf 524295)) (node (lf 720662262378037388) (lf 8560262142083443769480) (lf 7584194637) (lf 1597480)) (node (lf 26940786647049) (lf 6107603027) (lf 8121147495) (lf 15033983072))) (node (node (lf 40133852274697) (lf 97318457409680) (lf 69825498701915) (lf 3277119)) (node (lf 10537312403) (lf 46734143692805) (lf 130857387475110) (lf 15301927012)) (node (lf 12819095707) (lf 1794243) (lf 62129856929895) (lf 109962706092076)) (node (lf 129204361732267) (lf 120960776315076) (lf 2089087) (lf 125357748158536))) (node (node (lf 253969) (lf 270248416591036442) (lf 9371950412022486253726) (lf 3178833)) (node (lf 963857191810515078) (lf 125908377182341) (lf 66527500738601) (lf 13422362648)) (node (lf 6644129827) (lf 13758931085) (lf 132507192058031) (lf 13893058618)) (node (lf 3984766962290204688420) (lf 122060287959190) (lf 3187075) (lf 16107823216)))) (node (node (node (node (lf 1335443) (lf 131956428636256) (lf 1335443) (lf 1335443)) (lf 7449600047) (lf 14967070875) (lf 3227927)) (node (lf 5436219409) (lf 69823350956079) (lf 7181475939) (lf 3187075)) (node (lf 1286173) (lf 119310502125765) (lf 1941739) (lf 116558702215196)) (node (lf 1368103) (lf 53331750363153) (lf 8892402629997261095088) (lf 983104))) (node (node (lf 1105927) (lf 26941055115281) (lf 123709890978005) (lf 3326251)) (node (lf 10134659219) (lf 4362584112) (lf 127558718357668) (lf 1597575)) (node (lf 990879889489035404) (lf 745551) (lf 7315497005) (lf 14227767336)) (node (lf 468396903785332744) (lf 1744981) (lf 7986798679) (lf 15436636262))) (node (node (lf 109960357789828) (lf 1378133375235407890) (lf 69825498701855) (lf 3195205)) (node (lf 117108525670533) (lf 97926090784102505085681668) (lf 57731273498697) (lf 16107233392)) (node (lf 123705863954589) (lf 1679437) (lf 62129856897071) (lf 117659287601196)) (node (lf 102816082649251) (lf 990910679573102740) (lf 69826907979838) (lf 139651399532616))) (node (node (lf 647199) (lf 12550758555) (lf 6510329936) (lf 3293521)) (node (lf 1677901832) (lf 8412670172895966150788) (lf 62129453998121) (lf 14362001432)) (node (lf 11476983971) (lf 8707854109071898083468) (lf 9372026984762365821102) (lf 125356808634426)) (node (lf 130303739125901) (lf 119311441764553) (lf 3260675) (lf 17047347326))))) (node (node (node (node (node (lf 286725) (lf 131955623329876) (lf 286725) (lf 286725)) (lf 1062946280693907596) (lf 123159866687688) (lf 3195149)) (node (lf 1433745) (lf 4094124077) (lf 141302345474257) (lf 3277151)) (node (lf 87421711769747) (lf 98531217821735768159698950) (lf 132506789388489) (lf 983064)) (node (lf 24741763391493) (lf 909391) (lf 508967238281003088) (lf 548928))) (node (node (node (lf 4630585349) (lf 15301804132) (lf 4630585349) (lf 4630585349)) (lf 16040452267) (lf 53332555816989) (lf 3277083)) (node (lf 11879587985) (lf 11732696719620923834398) (lf 1876069) (lf 10470088732)) (node (lf 88521223397525) (lf 119311039013061) (lf 7584194667) (lf 131951865233436)) (node (lf 11745419427) (lf 101553901350691461298487312) (lf 974931) (lf 1597519))) (node (node (lf 1122439) (lf 62126769446953) (lf 123709890863261) (lf 3227955)) (node (lf 15944596496403) (lf 680003) (lf 4353927054535982596134) (lf 14227767303)) (node (lf 6375596055) (lf 12175328519692063703106) (lf 132507057823949) (lf 16107044904)) (node (lf 32438747488291) (lf 50583239802948) (lf 1794235) (lf 17046683715))) (node (node (lf 112710479126669) (lf 12819161239) (lf 105785658223678075989245982) (lf 3342663)) (node (lf 17044108140563) (lf 112713432342661) (lf 66527500755017) (lf 10469212184)) (node (lf 123156108116112) (lf 7315497029) (lf 110620845065368920025317422) (lf 11543707692)) (node (lf 1417261) (lf 423386199232135190) (lf 17114587327) (lf 15033172047)))) (node (node (node (node (lf 9518817198302440767492) (lf 125358687682646) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3288719403) (lf 6241869907) (lf 3244303)) (node (lf 1433759) (lf 4362575901) (lf 141302345441441) (lf 3309933)) (node (lf 120407060603027) (lf 8486466157489704943750) (lf 7449976939) (lf 102265050841116)) (node (lf 11611185315) (lf 1958095) (lf 132507192107241) (lf 1695808))) (node (node (node (lf 11074084997) (lf 139653412798566) (lf 11074084997) (lf 11074084997)) (lf 1450033) (lf 53332555767837) (lf 3211559)) (node (lf 1543675923) (lf 17114325179) (lf 486445941139456068) (lf 11543830572)) (node (lf 121506572230797) (lf 7969930299079227113608) (lf 7584194661) (lf 12482723880)) (node (lf 26940786663461) (lf 132506252353737) (lf 679987) (lf 14362001475))) (node (node (lf 1122313) (lf 91882494649641645491191824) (lf 1008927826794610844) (lf 3277117)) (node (lf 46730922074117) (lf 1613893) (lf 130857454854310) (lf 15033171975)) (node (lf 12819112095) (lf 1925325) (lf 1080994218402152652) (lf 11543248940)) (node (lf 10994736881380318609451) (lf 121510599237829) (lf 884796) (lf 116561655005256))) (node (node (lf 112711552835717) (lf 279256166205636650) (lf 123710025162911) (lf 3260747)) (node (lf 10671546515) (lf 125908377247941) (lf 62129454227529) (lf 524312)) (node (lf 2886000675) (lf 14832771277) (lf 140203907735787) (lf 13087752250)) (node (lf 59927477755949) (lf 122609976533143) (lf 17249059040) (lf 15435874383)))) (node (node (node (node (lf 1597573) (lf 139652339056726) (lf 1597573) (lf 1597573)) (lf 4228243499) (lf 14967087323) (lf 3227925)) (node (lf 1187857) (lf 35738356244527) (lf 9445746397716005126304) (lf 3309935)) (node (lf 120409073868947) (lf 468414498119122952) (lf 7449960491) (lf 109961632350236)) (node (lf 15369347237) (lf 62128917192781) (lf 141303419314353) (lf 15301640256))) (node (node (lf 13221601413) (lf 62125695688745) (lf 6241820701) (lf 3195179)) (node (lf 3422740499) (lf 35738356260913) (lf 128108474179749) (lf 1105984)) (node (lf 990879889489084564) (lf 8560262142083443753096) (lf 7584194605) (lf 13422362664)) (node (lf 57727649128457) (lf 5704933395) (lf 8121147479) (lf 15301640259))) (node (node (lf 40134926016521) (lf 131953275027600) (lf 53332690034719) (lf 3309887)) (node (lf 117108525670547) (lf 55530236715013) (lf 1908841) (lf 15435874311)) (node (lf 14966579355) (lf 1925315) (lf 69826572574827) (lf 11543371820)) (node (lf 102815948431523) (lf 120960776315028) (lf 69826438225983) (lf 126457259802696))) (node (node (lf 385041) (lf 279255615845777434) (lf 1843297) (lf 3211601)) (node (lf 13745439023113) (lf 7822338331541218279556) (lf 57731139051561) (lf 647192)) (node (lf 3615787041520735256611) (lf 15906611405) (lf 140203907735727) (lf 116560715481146)) (node (lf 97318390292645) (lf 118761685827734) (lf 3195139) (lf 983119)))) (node (node (node (node (lf 1597587) (lf 15033368672) (lf 1597587) (lf 1597587)) (lf 11879702695) (lf 1794203) (lf 3277079)) (node (lf 10805715085) (lf 69823350956063) (lf 6778806307) (lf 3219847)) (node (lf 51129237069845) (lf 128106595147973) (lf 1958123) (lf 117658213859356)) (node (lf 25841275035683) (lf 62127843385361) (lf 9445818464107209818288) (lf 17046683712))) (node (node (lf 73735) (lf 62125695672361) (lf 123709890977949) (lf 3178801)) (node (lf 10403094675) (lf 4362567728) (lf 129757741613220) (lf 13422878792)) (node (lf 1302559) (lf 876623) (lf 110016382146554406048989228) (lf 14362001448)) (node (lf 468400752277372936) (lf 51132995625029) (lf 2089195) (lf 16107044931))) (node (node (lf 1155085) (lf 1351829) (lf 69825364451415) (lf 3227973)) (node (lf 14295474325) (lf 97926681079912863791333380) (lf 57731273498665) (lf 983047)) (node (lf 123705863938193) (lf 5436448837) (lf 69826572574767) (lf 123156845821996)) (node (lf 129205167022243) (lf 1761367) (lf 69826371108926) (lf 14227767375))) (node (node (lf 647215) (lf 104466155389082) (lf 6510313552) (lf 3342673)) (node (lf 1677885448) (lf 1630279) (lf 66527500509225) (lf 15033171992)) (node (lf 93469629776035) (lf 1695823) (lf 9372022478413690945710) (lf 126456320278586)) (node (lf 97318390243469) (lf 123709622509769) (lf 3285391) (lf 117661971955796))))) (node (node (node (node (node (lf 548869) (lf 14228062292) (lf 548869) (lf 548869)) (lf 1062944631225090188) (lf 123159866671304) (lf 3326221)) (node (lf 1695889) (lf 4094124061) (lf 141302345474209) (lf 3318163)) (node (lf 102815008792731) (lf 127008023060679) (lf 128108541542600) (lf 17046683672)) (node (lf 55528357437477) (lf 1712335) (lf 508967238281003056) (lf 1597504))) (node (node (node (lf 2483200005) (lf 139653278580836) (lf 2483200005) (lf 2483200005)) (lf 12819226791) (lf 6241869909) (lf 3326235)) (node (lf 14027071633) (lf 11732696719070832476190) (lf 59930162520133) (lf 327687)) (node (lf 88521223397517) (lf 128107668906181) (lf 7315742821) (lf 10469965852)) (node (lf 15503515811) (lf 132505178579145) (lf 974899) (lf 1695939))) (node (node (lf 1237127) (lf 62125695639569) (lf 121510330736797) (lf 3277107)) (node (lf 46730922074131) (lf 811075) (lf 4353900032388126785574) (lf 14228185172)) (node (lf 6375858207) (lf 1695949) (lf 132507057823917) (lf 983080)) (node (lf 58827831861283) (lf 50583239802900) (lf 139653681987770) (lf 17047249022))) (node (node (lf 112711552868493) (lf 12752044182) (lf 123710025195735) (lf 3162443)) (node (lf 47830433718291) (lf 125908377215173) (lf 66527500754985) (lf 327704)) (node (lf 1335331) (lf 7315628109) (lf 110621361578709332567638062) (lf 139649520484396)) (node (lf 59926403964965) (lf 531476438915366934) (lf 1153061708313116862) (lf 15034081376)))) (node (node (node (node (lf 1106053) (lf 126458199326806) (lf 1106053) (lf 1106053)) (lf 3288719399) (lf 6241869851) (lf 3260687)) (node (lf 1695903) (lf 4094009373) (lf 9445746397716005191888) (lf 3211631)) (node (lf 120409073885339) (lf 1646665) (lf 7315742819) (lf 10469507100)) (node (lf 125905692565667) (lf 1712209) (lf 141303419363565) (lf 14227767360))) (node (node (node (lf 13221568645) (lf 16107110512) (lf 13221568645) (lf 13221568645)) (lf 26941189365801) (lf 6510321741) (lf 3227943)) (node (lf 3422724115) (lf 17114325167) (lf 486445941139456036) (lf 12482723847)) (node (lf 88521223348365) (lf 8560226109437932765320) (lf 62129722662989) (lf 524328)) (node (lf 22542605918217) (lf 132506252353681) (lf 64877763379250) (lf 14362894422))) (node (node (lf 22541666164741) (lf 132503030849709) (lf 1826911) (lf 3326269)) (node (lf 10182728842672787832836) (lf 55530505183301) (lf 1071984270166769830) (lf 15033491552)) (node (lf 14966595743) (lf 1794255) (lf 1080994218401956012) (lf 11543273516)) (node (lf 96218878664867) (lf 121510599237781) (lf 753724) (lf 117661166649416))) (node (node (lf 112711552966797) (lf 279256166205636634) (lf 140202833862815) (lf 3293515)) (node (lf 14429642899) (lf 117111747289221) (lf 62129454227497) (lf 548888)) (node (lf 3422871587) (lf 14832738501) (lf 132507192090799) (lf 109963645616186)) (node (lf 59927477723173) (lf 122060287959238) (lf 17248944352) (lf 15436734566)))) (node (node (node (node (lf 1204359) (lf 125359358771296) (lf 1204359) (lf 1204359)) (lf 4228243495) (lf 1810651) (lf 3277077)) (node (lf 3288473609) (lf 35738356244511) (lf 9445746396616225063072) (lf 3342703)) (node (lf 981871590655615122) (lf 468418346611163144) (lf 495455339820105770) (lf 10469629980)) (node (lf 15369281669) (lf 53331750395921) (lf 9445818464107210014928) (lf 15435874368))) (node (node (lf 13221666949) (lf 62126769446959) (lf 6241755165) (lf 3260715)) (node (lf 5570224147) (lf 35738289143856) (lf 129757943210180) (lf 1597447)) (node (lf 990879889489084556) (lf 647245) (lf 7315693645) (lf 647208)) (node (lf 216195324652584968) (lf 6107619411) (lf 8523800679) (lf 15302418532))) (node (node (lf 40134926082057) (lf 3959840803) (lf 69825498701911) (lf 3350935)) (node (lf 14295408787) (lf 55531042086981) (lf 62129454243941) (lf 15436144742)) (node (lf 14966579351) (lf 1925339) (lf 62129856929839) (lf 13892943916)) (node (lf 129204227498147) (lf 118761551593620) (lf 69826908110942) (lf 131954818023496))) (node (node (lf 647185) (lf 12819325099) (lf 53332622934096) (lf 3244369)) (node (lf 1677901844) (lf 8412634141899923931268) (lf 66528037642313) (lf 1695768)) (node (lf 11208532131) (lf 14832738445) (lf 140203773452463) (lf 117660227125306)) (node (lf 97318390292621) (lf 122060220711062) (lf 3227907) (lf 1695864)))) (node (node (node (node (lf 1597603) (lf 139653010145376) (lf 1597603) (lf 1597603)) (lf 12819243183) (lf 1810525) (lf 3326231)) (node (lf 11879456909) (lf 69823216705583) (lf 7181492323) (lf 196615)) (node (lf 51131384569877) (lf 119311039013063) (lf 16040943787) (lf 123155772080156)) (node (lf 56627600613411) (lf 62128917192721) (lf 9445818464106941382832) (lf 13422362691))) (node (node (lf 188423) (lf 35737416605713) (lf 121510733455517) (lf 3309873)) (node (lf 10403111059) (lf 1597507) (lf 1062977070777794724) (lf 1695751)) (node (lf 2080595991) (lf 745539) (lf 132507057873125) (lf 15033172008)) (node (lf 468400752277356552) (lf 51132995624981) (lf 2089179) (lf 16107724912))) (node (node (lf 9887797112474236461060) (lf 1343636) (lf 69825364451359) (lf 3211591)) (node (lf 14295408773) (lf 97926681115943859833552900) (lf 66528037642343) (lf 1106040)) (node (lf 88521290514576) (lf 6241787981) (lf 69826438324327) (lf 125355869110316)) (node (lf 1053937981860438178) (lf 47834326425623) (lf 17249067199) (lf 14228774996))) (node (node (lf 9961593105864873607174) (lf 35738222026797) (lf 123710025179345) (lf 3277149)) (node (lf 1269787) (lf 56630687899719) (lf 132506789404901) (lf 15301640216)) (node (lf 1351717) (lf 663631) (lf 1974385) (lf 131953878499386)) (node (lf 130303739076749) (lf 123709622493385) (lf 3293443) (lf 123159530176596))))) (node (node (node (node (node (lf 286739) (lf 139652204838996) (lf 286739) (lf 286739)) (lf 1062946280693858444) (lf 1794139) (lf 3162383)) (node (lf 1302663) (lf 35738221912093) (lf 141302345441489) (lf 3342687)) (node (lf 120407194837147) (lf 7896134315035445444742) (lf 131957033582792) (lf 10469310492)) (node (lf 55528088969221) (lf 1695943) (lf 508967238012370992) (lf 13422362688))) (node (node (node (lf 4630683653) (lf 131956831289446) (lf 4630683653) (lf 4630683653)) (lf 16040452263) (lf 6241869853) (lf 3178789)) (node (lf 7674638256168252833928) (lf 12819325103) (lf 55531981545509) (lf 1105960)) (node (lf 121506840682651) (lf 128107668906121) (lf 59930565189677) (lf 139648446742556)) (node (lf 15503581351) (lf 132506252353741) (lf 811091) (lf 14227767363))) (node (node (lf 1368199) (lf 62126769446929) (lf 1008927827197329564) (lf 3309875)) (node (lf 15944596496389) (lf 1614019) (lf 4353927054535982366758) (lf 14362001415)) (node (lf 10805829787) (lf 1679555) (lf 132507057627309) (lf 17046683688)) (node (lf 10994520702001000833058) (lf 46734747664404) (lf 7315628093) (lf 13422420040))) (node (node (lf 95118293049477) (lf 1531963) (lf 140202833862875) (lf 3195211)) (node (lf 47830836387863) (lf 117111478853765) (lf 57731273269289) (lf 11543085080)) (node (lf 2617548835) (lf 7315496973) (lf 110621361574202983892762670) (lf 12482773050)) (node (lf 33538393350181) (lf 531472590289027094) (lf 141304358904033) (lf 15301640271)))) (node (node (node (node (lf 1204357) (lf 131955757547606) (lf 1204357) (lf 1204357)) (lf 4228259887) (lf 6376087579) (lf 3293455)) (node (lf 1695919) (lf 11658630518499585654812) (lf 8302034753247350751392) (lf 3260783)) (node (lf 102815008776339) (lf 44535120437257) (lf 7315742763) (lf 10469531676)) (node (lf 15369281699) (lf 53331750395977) (lf 132507192074417) (lf 14362001472))) (node (node (node (lf 10000375941) (lf 139654083887216) (lf 10000375941) (lf 10000375941)) (lf 35737416622125) (lf 6510321693) (lf 3326247)) (node (lf 5570207763) (lf 17114325151) (lf 468429893160960036) (lf 12483354682)) (node (lf 121506572181645) (lf 8560262138234951729288) (lf 62129722662957) (lf 548904)) (node (lf 26940786663433) (lf 5839167571) (lf 8523817079) (lf 15033172035))) (node (node (lf 22541666230281) (lf 132503030833297) (lf 53332690034775) (lf 3211583)) (node (lf 10182981046450943836164) (lf 55531042054213) (lf 127558852591782) (lf 15301640199)) (node (lf 10671579287) (lf 1925327) (lf 1957999) (lf 13087637548)) (node (lf 102816082665643) (lf 121510330671253) (lf 7248511036) (lf 123158724870216))) (node (node (lf 918828891648401540) (lf 279256166205571098) (lf 9371954918371161129118) (lf 3342667)) (node (lf 14429708439) (lf 125907840311429) (lf 66527500738633) (lf 1597464)) (node (lf 6644097059) (lf 15906480325) (lf 140203907735783) (lf 12482895930)) (node (lf 2213825486369090469900) (lf 999917878962077846) (lf 3162371) (lf 16107044943)))) (node (node (node (node (lf 1335431) (lf 126458870415456) (lf 1335431) (lf 1335431)) (lf 7449468967) (lf 1827035) (lf 3211543)) (node (lf 5435957257) (lf 69823350956091) (lf 6913040483) (lf 3252619)) (node (lf 981886983952621714) (lf 468418346611146760) (lf 16040960235) (lf 13892812828)) (node (lf 1026915284114751620) (lf 62128917192777) (lf 9445818464107210014896) (lf 16107044928))) (node (node (lf 13221798021) (lf 35737416605737) (lf 105180088500219139439820828) (lf 3309867)) (node (lf 3025491222364862709779) (lf 4362584124) (lf 129757943210148) (lf 1105987)) (node (lf 990878240020267148) (lf 630851) (lf 7315693613) (lf 1695784)) (node (lf 468400752277372964) (lf 5839151123) (lf 8523800663) (lf 15435874371))) (node (node (lf 79174032212100) (lf 3959840787) (lf 53332690001951) (lf 3178821)) (node (lf 10537312389) (lf 55531042021381) (lf 66527500755045) (lf 16107044871)) (node (lf 8191210140627843104918) (lf 1053962173398220994) (lf 69826572574823) (lf 116559775957036)) (node (lf 129205167038635) (lf 120960574849172) (lf 69826908110910) (lf 13422755912))) (node (node (lf 253959) (lf 12819325083) (lf 6510329948) (lf 3260753)) (node (lf 13745371906056) (lf 8412670170696942895236) (lf 66528037642281) (lf 14227767320)) (node (lf 11476967587) (lf 15906480269) (lf 8855513644349823500462) (lf 123157785346106)) (node (lf 95119232770189) (lf 123709622509781) (lf 3252619) (lf 17046683727)))) (node (node (node (node (lf 873787397950718084) (lf 126459138850916) (lf 873787397950718084) (lf 873787397950718084)) (lf 11745452199) (lf 53332555817045) (lf 3162395)) (node (lf 10805715081) (lf 69823216705567) (lf 6913024035) (lf 1105944)) (node (lf 270231922305826828) (lf 128107668906183) (lf 1941613) (lf 125354795368476)) (node (lf 56628003282983) (lf 101553310987325458780586000) (lf 9445818463007429755056) (lf 13423370312))) (node (node (lf 319495) (lf 62126769446957) (lf 123709890928845) (lf 3326257)) (node (lf 84672462880915) (lf 565315) (lf 1892455) (lf 1105999)) (node (lf 4228112411) (lf 876611) (lf 132507057873069) (lf 15301640232)) (node (lf 1400875) (lf 46734814781461) (lf 2089147) (lf 983107))) (node (node (lf 9887797121270329483268) (lf 1564823) (lf 69825364418591) (lf 3227975)) (node (lf 954848892909928580) (lf 117111747322053) (lf 62129454243913) (lf 17046683655)) (node (lf 123156108132508) (lf 7315529805) (lf 69826438324271) (lf 126455380754476)) (node (lf 1053944579064430763) (lf 52232641372183) (lf 141304358756543) (lf 14362001487))) (node (node (lf 1187975) (lf 35738222026781) (lf 123710025179297) (lf 3211615)) (node (lf 10404368998033204142098) (lf 98530627489893313900199942) (lf 128108608659657) (lf 15435874328)) (node (lf 24741763391523) (lf 647239) (lf 62129856946225) (lf 12483231802)) (node (lf 792728653582860428) (lf 123159866687700) (lf 3326211) (lf 125358553464916))))))
set_option maxRecDepth 524288 in
private def p2460369 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf5a388c1cf03a619e4048401f8db2007a366c6cd0f091bbe34f86ee8d771b743a746b98d661cc235ac6c50f511aae36487108d471b5435a469b8d461a6a34cc6d10d311a5e37086968d231a9c348468f8d561a3a342c6bb0d090d5e36083568cef1afc33b465580721952164c04905910af635b82bc86170e1c1854307870e0c1a184c387061119e6360867886070dfc181430186fe0c0217fc37f05fd0c0e160830286030b0418042ff85820bfa1abc6b906ad007600e83568027004c1ab401b80360d5a00fc7bd003d1e163d8801e8ddf1bbc00f474f8f82007a398c785003d1c463d6801e8d6b1ee400f469b8e22007a34cc7b5003d1a5e3e2801e8d231cc400f468f8e9e007a342c79f003d19e63d2801e8cef1e8c00f46558d6a007a1a8c351003d0b26164801e857b0af400f4347868e007a163c2c7003d17fe32a85fe8c9b1954326463f8caa18fa31cc6550c7118be32a862e8c4b1954312461d8caa1872302c6550c090d0e342834280fb1a1403e400b8d0a002a336c6850cf117e634885f88cbf1a4434746598d2219da320c6970c8118b634b862c8c331a5c30c46138d2e184a324c6970cbd182e34d860a8c8f1a6c44145f38d3617ca322c69b0cb1190e34d86488c071a6c30146078d32181a318c6990c61187e34c861e868719b41a142598c8e0962320c64304b1183e32282588c17190412c407d8c1e01f2303c60700f917f6305807c801717f400545f98bf2002a2ffc5ff0015199e1c1866691af0b1446b476b8ee21daa288c4d70a2120e62778838834300fc0d04565870615921d0c37d07410b6e15f82da8ac70e0c2b145678706159a231c38108c511861c0846085bb0afc16e42d9857e0b62181c04106050c06020830085ff010417f439f86fa0e7a1d1c37d074503a601e80e885e70b1c17940578086015a078c04501e106a602381a88aef0e2c2bb446f871211ba17ac2c705e90bde16382f68af30e2c2bc4471871211c2185c2c906150c1e16483068af70e2c2bd430985920c2202cc04300b1054e1c481528c2f0c14264460d8c1a01f20b1c00b02c6185a328c5d70b0a08cc2ea8585028a0914150c651054117ce2f9800a923f13c427b8820923b025c0de491b8b0616242a9824510c524660ea8200922f10a42e4421d814608720dfc1bf0269245609a80bb0271244e127824d0121244607f8270921f07540bd46678686158c333869b0d1924361b983750405242e022804704c923ae3b888ea8907165c241859892130dac1b9859a920f151425e490588be116c431490391f20f0a314c62b0d3618a2328c65100f91836348860c90ab151c2cd42f9858e0be23b5c76b10aa1c2a480c5010ade167247fc56b0a7e166a198c04b066123f623483fb07e123c61d588f091f70ebc1e148f98b4e0efc25748f788260fb247ac0e107c9215e2a7885691e723cc27d84e30e8123ce39984e50fa523c626984e50b2a15bc3ca48ef855a0abc04848ed875e0f9a225c5030969111e2258349088d23ae3578090907b16fc3b5883c91d3038422683f091cf140426545ef8d3217bc005465b8d2e196a472c56f0991238e21785cc8cdf19bc1a148e187f20f4a46fc44107fa0f6246ec3990629236e14085cc91b30a042e548d7893a127c42048d588520f12458c2cf1161234e0ce84c491a30bf4262463b8c7601f2467c0db0e4d1826304807c919b125c26048cb846e0aea464c06d0409231e03e86710d32181a462c2430575230e1d783c49183064c12e48bf86e212ea45ec05509f606f40be884301f522ee27e84b69173032445348b780aa06f245ac39708f522ce13f82b68cd319a41a148b1892e12aa275c2cf09d612c2457c04b0379227605e889c915b12bc2d383c691570b3c1e448a985960f22453c05501f506fe10280fd037e09c2452c2eb0975228e0c181bc84fb09f415a466b8cfa17ee1a185fb0cd522860368206913f087c0bc81e0913b053c08b489b80aa03da44cc2e90971045613d85c3029e045244bc07d054a194630686910ca1225629585ca91270b9427f84b8912315a426446658a7a12d21f5c3eb065517c62f886650685144624b84ac82c71a6c2f9415f82be02040b144198a161444255415382a61064237488f875e0f92446c5ab078d222e2d285d8911310741eb488785ca12d2442c109017d220e333834291030a243ad487f88aa176243ec42908f521ee0e9820090f3062c12e48778b6216cc37f83050df11986348866090eb0c141f948738a6e172a438c2e5097121be24b84d7095d087610e814b012121b61c28387066121ae1d783c6885710ac1e446218d361882434c0d5017d18ce34d86328f531ea400f48678d8a1f7404848658ed61abc00f46358d2218d2431c07d0686182434d866690c30b2c1ea485f88820f4a42ec24310b7155c2c2485988aa11da42bc44d0ba92156221843b06ad214e21985cc8cc7036c12e46118cc6180603e86010c2121462178476909f0b2c1e3484d8a8a064c25b484b81f6012c0534849840e080c0bb81e0908f0eb42494845801e00640cb45f7801601f42f9869b0c1117d600585f70be9210e060825c9083002c1a185f50d2e19a231dc6070d3218ea41fc1930a0920f62dd85bd06ad20ee0ad8159012120e62788732906f1db43bc8773106b0b3c1e1435386a6007a419c2e507a1) (q (ReplayFast.packedGroup 6 0x24860c98920941f179c3f887230ec2064c12e80d101ae007c4fd84bb0b5606fc1b885bd0039283638e875b13762064490c25d01ae12ec25b85930a0622841794001927e256c2d285a30b6616c413583c7052a181c00089210ce201541d183149417208440a85e7104928262d782970bad13ae50084eb0f19281602a83128cd719ac21b44eb89d622542e585cd0a3e14cc219857d140a1e4a09ec04d133e19bc2f8861d0cae0b6c1e3886b0b560ecc0748141027a09b2503c71d01a2035c3664a058e9617a4386819313e327ec2d581bf00da16ec2de8936938b1e0c35887930b42246e4f884aa838b17242128a05133e144c4e281c48aab11cc2f64513886214c42e444a185860afc1e141c581f6013c02688a7123607141a186470be21a4c32e86730cae0e7c16d85830b120f1c4358233035e168c2d382ff098a159a0e2c0fb009e03d445389b50a26095425081c50a2a155450386070ce20e7c2c481b1035e05ca503c141027a09ca289c0fb009e013407a88a7136a038c119898d13b2050409e85ef0cae19c416d839f078e160c2d585129347268c16d491b8b5e260c4da88a701f6278c02788c71235271629585c90852109421889c5140b0df41c18582938b16844da89c5018a032c1e084ab058a27c624c8840938b16844da899f1409168624d89c489d70a14141857d0e9617b42f4870d08e613ac251819304ba030406880d70d7205942d088a98a3e171c45484ba8b4303ec027804d01ea0384453878708e61ac43c187890b92109421880e3046626344f888fd0f1d13ae141874b0d621e0c3c482850f2614ac2e484250862281c12e817d0322062c256852109d612c435c85a10b4e0b5c05489a6940f1e4c38686b10f061e2406080d101ae1ae40b28a05914e03d407d804d009e038c11981b1095a148425885a10b4e218c4ec89a681c716242c2839f0cea19cc33885f50c8e038c2aa8606940713fc25b4a01850223124ffc95b133e218a4fec7530d521d3443149fb84ba12ec060884e93f31f9c3d986cf10c527de11f872893eb014407d49f390d603a24f8c0e701e9228e02688a28c4f189c0c449db93b603e24f7c50310990d9e234849283e30bfc26241ef8926035c1d583a705e612ea02ec17f038207c40f7836700b927b623684670122018449749eb84aa16b24f4c469108e23bc2f249e7809a061c0de49e5837a059c0dd49e38b5e0a7a4f0c1a10375275605e8264930306044ea898093bf01b41bc49dd8aaa16124edc95d037525fe06280cb130e17d2296c52112fe14b432349d9818a038c07a49d7818a0f1a4eac2570be9274e2c28589042e231e463839e8e9f1f743a749d1847206f24e7c5b3111d27361d5849293970fec3c749c9914e0e7a4e3c23b04861d2a4e2c1810959270e06880d710c926fe0a080f48c5b0a6c12189590c0218b433d839f00aa24f44df81ba9383062c450801c937f059c0d049bd81a2035c37749bb8eb6064c40a45138a2609ca4dcc0550371107e20f8476936f03a407c49b5807a00ec07c4991932218224d9c45308ed26c60be825c935f0e8423d49ad86fa0e0c2c349ab809a03ea4d4c6070c1a19c434183a108c611e24d3c66f0be217fc32b82550f0a0b6a4d2c37d070211e21b1c3630791070e0e1819b02e5268e0268029037905ae0e0816b049606da4d0c99308c1267e16182bf078d267614a82b68003256c303860d0cae186c16d8001009a03a407b499b84620a4c15a49998cfe118214fc29f01e9265e12082b8932b050c07a4993876210241e24991930e17ca4c7c3af0766058e0b180e8853f050c14f498d8c0e182432b85f307660f141e3836105b5262e1c183810ba9262616182c50b59261e12a89858302126c47c85ac93070a742ad85d6930306040c385f3076616b425383c692ff148425882d50c8d25ee39b897a92fb0a5c2ec497b8026007400d869092f318b40d049778aae16d42ea45db88f216042ed45218a42126425649758762107c1e249738aa614842c2429f853e1762225c2e1089525c614b827c92df0b8427f84b492db05e4132496b84fe0aea4b4c5b71021259e0db819909952596045808104a5258e030805692c30a5c4a4474f80261d3a4afc297116525760cc80e104c924de3c58936924f004c493495b807a00ec07b494d929a0fca4acc299053617f24abc3a112ab17c43384953852e21fa4a8c1850959253e06080e101ed2536077846f07d9252e26484cf044e15e21c7c399071e250243fc5b710fd25262da85570bad251e2fe8649060125160cc81b8928713cc16788ac9253004c4944925802624924a0c45108b2218a49fc04f01f524f602a84f9037924ee0e0849f02e524b6009892c92730ecc1e24937803a006c00986b8926b035c06886ba926714bc27549318726218a497c139026a034408b492d80360074347492b84860ae213ec23704f924a600e801b10c9249e00e801b0d351d3e00e874e924b007400d86ba85a30b441e4492384761622490c37f0c220c0a486c1850379220e40a84f10e791f163d787e30d9617da11ac2350a46218a3e0c2bd0cee17da3dec5c100391ee620a84450f6b170400d43eb87d6123a3d8c491091e0eac2f447ad8f4a243410187a986e20f5a3d2c37306de0f5a3d1c105055209ea3cfc4990b591e1624d85ac8e9f006c35a4731858e) (ReplayFast.packedGroup 6 0x28444cd899d13e210c42128433038a0cfc1b380c1078223044fc85a506fa0dfc3f787150622097409c87c702fa07ec1d5886f12021faa2d2c8c10b4a27e230fc6a10e1e218a2d2c5a5058a26c425745a5936a218a1b3c51f13fe1fbc38a836713f214ec0c9868904ba187c31880d101ae19dc0b281c912210d9e28f8367077622b40be88fe86cf1afc1c0837b07060dfc1e38367094a169426083e10fd61f7c4f4c56f13d10d9e1e384a5059e16b43e385b307560d9c3ef48ff8d7e0dec12e80d101ae19dc45387c70756124c47f846713da09344e0433f8862109421484330b8e0cec19f850d0a1e149400080c1018a032c460871f0d9e04cc2fe85f501fa157e12a82708003256c00085fd0c1a188c2af85ad04aa27ce12b89ab0be927c62188425085210cc2e3851f0d961f8c3068a130c46143c2928815137624464fd855f8b560ecc48841c5940214ac29987930e9607144c085cc838b2804299874b0a561e4c0c986b10f061e2429885230a3e171c2198429084a1c3412e80c10c8a27c43cd400782e2172c2e4828105060a14214842508621e243c186b10e961c343c8855f038a1e5c48d80070f35246e359878b123614fc47f838d07561e1c02a831705960b3c3c9896d832612ea47fc49311fe09344f6491b9236124c248838d075610043c3805511360c5407082fb07e9246e233846d126e0fa6036892e838b172c14085c908620a0c3a584250abe10a40e2417187d205c43b3877312da283c3bc8a1f0b9a1d9c3b9843306ca1c2c4f9891b0a521d2250fc767143b23143be4a0f8a56149429a877d0b9a27ce508876f0ed21ab421484250eee179c3c089cb930a272643189c585360ada4c2c23105320ad24b6c3e902e21d9c374877305160a242e3870b0e9224843bc852b0a4a14d43be81cb018204e4030806700ae030409c806700da0be409980610ee6032c06287790a3e1d9c3b787690d5a1dc4357863902ca060424d8625134e23e42578103106e0b3c48988eb041215b42dd87810bd616bc1d589850b3205b428081b70ef6090415984c50bb20bec4b6845b06560fec3ba496d8cd21924431845f05fd18e63b787690d5a1dc42ff800b0cde096420383b112520f0c25285ad0b5e16ec3c041cb8e921dbc3b486ad127e0f141e4867f0b56169c1d883b3095219bc31c85ff02ca270c4d381390266040c03088eb041227fc0e5817301f603d40d78141057124863b3828913021d221f4c5cb02e21dcc1f4877d0ece0a2c144870b0e92246c3bc86e907d21df43b385c90852109421887770bce084e10987809237151449042138ede1da435685a10426031406583c11235084e2d085af0e921dbc3b486ad127e19fc453876d042619bc32385ff0152269c4ec86090532175c2a7856112d9269e4e1886500ce04e2109c7490ede1ab428484990c4a269c28a85d50bae084c4ca81c70c6718cc30449a78a9e15744b6c77b0f6314042ee46258ee2270c09c813300ce01b4432810b125117760d284ca87d3172c3b382890e920a2c385857d0bda17a42e48513084a1ba43b382430b0a153c2c4838d08e61dbc3b486ad0ee21abc07187790326097406080d101ae24fc43283e90ef61544323867313910fa60c981a509a205ec26581cd09fe27b4183848f07d2177413240e3848616144f385a101c603141e085ff083219ba071c5a10486279c49f88a701c603d20b8c1710c4a1bda33fc2d7030e22b2312c6eb0502173421486fb09d61c042f38a190e0913ae50086ea82e313ac0b888030fb61e9c361878d0502266c4ce8a110b96173430083650c4a19bc21084090ffa179c40385af12f918963c682810b96147c2e685290a1614943ab8a090ffe064c40385e70ffa10bc38c82bb056e08ac148825d0402030406880d701ea1ad4070896c868718f412542a38a760d0c3454171941a1e5c3c487830d620a8c2e585cd086610a41b284250e1a1e442f3879b0b5e194c33786250c8a031406583bd0bfe09542d6817104e209ac09f80fe8ca7147c29485250e9624843c942a38d621e0c3c4879705060a143a5870d0cfe171c4c087930a4a14d415187910bce1e6c2d78653018203140658987026617fc07e866f07620f0c20882cf089a116c3c389cb0f61194e1e283b10c890a8e359878b0d621e0c3c484730bd617444ba80c1018a032c09c813300c201b407e865301220824151804f08f602644f281bd0bfe12a4337899187620f0a151c97501960314151847708f6050c22980f90c8e015433983a08ca7041c2dd8936854718244c8807d0be6169431e865303020a8c0b5827292eb25d449f88ab0c8e19cc4d749818326097406088a88cff0a0c3a586b10f061e243cb85c90852109421887910bce1e6c2af8007800e191649f86470cfe278c2d789ff053a229c07a80fb0bb2013423083af10d603944d3455f8f12030406280cb078223044e240078d621e0c3c4893f13c616bc003829d0abe175a003c6090bfa229c07a80fb0c8a18640268981131a0b6c00389f2930312644c084ac941b0a044cd85cb0b9a10cc2148365084a28344ce8a0f1422284c50a85e71437285c50cc297056d285e36f87c310c5285636b87bb10c5284e36587af10c5284612082ba941f0e0c3f187ef1412179c3fb4a0d8a3e0a0428485290a1614945048a0b141a283c41787650e4e))) (q (ReplayFast.packedGroup 6 0x1d5c14188cb0f19017600084f709ca13ec27884d302e2017437e86f10dfe1c04375884d0dce038c12b856f11ca0bec43b83050df20ebc1f0827d089a0a442f240e38dd6038c12bc9710e09038e2f382730df5017600084f109f6139427b817101c601742e684d309e213ec27284f704ae05c42148425086209ac28f84fb09a60fa419f87870f361e441d589cd0b5e215c2ca433f9422266c4ce85a5067e25c42948a16867f27f419f876487d3147c27284d3082228444cd899d086e0fa43af87eb0da61edc2948862886f1d6c2948340882313ec3c388f10f210fa62b784cb0b2a165c1d6821b04a10d063f18a1284af05c43cb876110421f542e6882712e220bc3f886d908661c8c2e5851f140612d44b78195031e0b1c0688133021616ec00d405d800213c427d84e509ee05c42e6800109e213dc27d84e502e2038c12b826b0682147c2698433084a10c450687890f061acc3c387950e1a1d2c329805d1406024c25a844b032a063c0378915058d0d06506879284e710a42e6426b89e213ec27284f702e2172a12bca0d0f2d038e27884fb09ca13dc0b884d303c617342e58429084a10c428f80e304ae09ac42687e70f6609cc151833f10490a9639080d10d4509ce26987d1103e220c1d5856f0b2909ae5068257909a1e4a071c8210faa038c4134233885211ec1e1835b074105c614082830f261e1c3ca87970e961514071c1931405000600080e30ece05c40e5c8cb0e9105c6000877301c61734214877708661c2c21884250b961d9c3b787690d5a05c40e582130f0208cc50e42139422272a0e5c5230a4a1df412b8778838b12644a840ff80c204e2071c00101c61df43b382890e920a2c38586e90ee61dc43578171038a1ddc12b87790426149429a851f0b8e072c06080c5019604e4099806d00c203fc31289a7020623ac48981d10ada08042cd817d075623e441b4213800205c437487730e161d2412b87790ece172421284310466084a12bc8c104ae270a119c0010e1605c411985bb0c49095e0c580110ee6151442684bb13f6140c17983af06920e9c0368775092611ac49742338ee208cc24983a7107908ce00c87710d5e11a423689ed01e20ab40d18264838b1d9c144874905161c2c37487710d5e10a423d85c9071a0d7c28f89210ef214940e580c1018a032c09c813300da018407f8625134e040c47589130ada166a07fc1650c71038e000876705121d24145870b0ee603fc00086e90ee61d9c1218589071a16143b787690d5a05c428985c9085210943bb8493092a11340e286470c9e19cc11985af0bb20a642ab862d01c624fc0f78778846711343bb86e90ee61dc4357878108d227b43ba8401041216cc447830d01ce0e7c1528996838b1dc428485530f0211b423383e9125103fe29589210ef1000600080fe837f050c23b40ff8dee1bac14085cd086210940c186e30b9613ac38080ff133a1bcc376899b0d3a284443140ff8a3e1bac14086f70a4a14a437e86e70326230425b84bb01ae27ec28185ab05e601b40df4001800205c43c68a010f1a0a04401899d1422266c2e585cd038a232c07f421781ae034435a40ff8ffe1e344ce86c30fb628444cd807d0d16147c1b287570a76064c1a0850b0a1a282407f81ef8182230207fc6c30fb6200c508899d1336183433e81ef0ffa10dc07f896b01f606bc02a84c30f96280c40041ef8fb61b0c15d80fb035e01543e589a9140616cc2618800838b1b0c3ed807d0c6e17f4309836505021e9c292853710c6109c210840b081a1ff407f81e50392071413885a904ae033c0138025095d079612a8784838b07244f9827081ff1b143ee85af0b6616c440387fb13d2200202ec9b501fe01720e1c257076616b20e0c217042206da0c1c28510a505ae1088666827f1264255413d8bde189a003c23313b900060b88007038a00042e6828105060a143cb870d0e9626043c985250a6a04f420383b107860f1416780c10f0e04e4099806d01fa24dc208844d139a1e4422885bb0f3504f63588789094219a430c813d027e01c4027893f018a032c2fa89870b6626da09fc4a10f1219bc31f86690e961ac4431824b13ce04fc06080c5027204cc2fa806701fa059412a8181093605ac0b982730d72066414889d4827f1e5c3c484a113c61e6c4ba891b0f2104f6250813d018a032c2fa82550302126c0e1413d89420f141e4867f0b56169c1d984a9038617d2000c0070b8e10cc2128431000214dc29488cb0f121e0c358866f01fe0174027823913ca06f40f281830bfe095c0628271016203da07fc66901fe031406585f504aa0704138813f04d5017633786050cd2180411680ff018a032c02e85f481ff03ec07a88a7027900062188425085210cc00381c502e203fc00087890f061ac43cb870d0f221d2c3cd85af03de0a8c334897f0c8907be28f850b0a4a17543c9844d032607bc460433f8a162822000c5a5038a171c508899b133a000419f855e8b4b0e0c50487f68abf26744cd8a110862109450d40ff886210942148433000e07140b880ff0f121e0c35887970e1a1e443a5891b0182031406583c1118209743c9817d0a4a12bc1b3c669093617d207fc5c7038a28444cd899d06ce00062188425085210cc2e387530d521d344fe85fd0c1a143428785250c46000406280cb0bea03fc2af43678b8e) (q (ReplayFast.packedGroup 6 0x12c2016c51f005a1fe426cc78b068a172c1408a22805b0d3439b87f5150a1e2c3f484f10a3e1e841c3837b069e0e141a285cb05161c5c2d085c914ee125c2888a13095605f40c382cb14e2198c3f287dd09b20f043e4802d07f60cb43f0804b0dea03dc49f83a894ef29dc3f64a858a3e1fc453ec54514fa1d52541c8a70de92a06084867894ff08f44314a7d8f1629ee14485ca94af1cdc26987e9092e12fc3d0837b070a0e243fa85050b9629ac3ee8a130a2212ac2d085c914e2061c20e83c10fca12341fd87e10dea24fc52b4a7787160e1c2644a71922e172c3ee8a6b869a0d3c1a2828b0cc61c5a52fc387071613424b5c93b002e0044048810512d524ee53887bd802e170c0e98a5f14c629743de835904ce16fc3d18a7909aa29dc535822b031609741028a7302f6030428f80930332216c53d88211006209c4178797092e0a642da829b0b921094261855d127529ee0dd85c90b0a26b401d821914f6155c3ca88010f6e0a6c212878494f71c144df889690b71d1c3a0885b0e8529ae0e98a5f14d529e64898547040529de52f81d30b7e062c0ff822b05721e543cd89490f2d1ef62e187bc94eb13b40c382d714b129ce0ff817b0436094a538c1d3034a062c0bd4a6f8e721ffc278880494db038407a4a6b831607fa4bcc97912b122be45780a68bdf14ac2e4430f80460c3c2f74a69840607fc28f817d0959299e222837894cb208c295882c94c7063452d8204914b06342a488a494c31cf4121881894b7150452d4a5f8b8601b43de4a5d8316198a52dc5490039135626a8a5b103e13844104a5b89b613b441344d58e7e1d0c26a874094b314ac2584a57875203d252ac8311036179c41648dd80a62372529c133026e026c037467f819619fa49cc0c5127102de07280b694a301b41014a4f839a07fa48ec0991239293618483f49497064c3314a49859e27a2523c18f04b929162ec82190ba9290e02780f8948301f43494a3f83a2080a51ec53d096d28ee05580e89473183430d80e8946f14d421685ce946b27b42e585cd0a6a10844314a3380aa03e2486c4f31219274e0868136931f00fc4e946278582189a161c2c3131d288e2df85bb0b7a24a2266c0470092133250bc38707161332328c98b0ca120de1238836931b267c4c649d3935a274a1c7c2bf14450e061c0838e8f0b0e0c3c2464f86fa193a474c38111d10ea601e83a8920b0e0448247c18caa1f024a0c38112810fae1fd83ea8ca716e432946278702189a2f7c2bf0bdd16ae16185aa931f00f44c74a158fee285a49dc7ef1429187e38a861e92330a1447148b184aa24ea436c5411231136626c88b0805b00b4436444b8a86112a4c0c5011301085e06d8216925b1d5449649298ee224a2492c7f512490c2e024830a861301241844919831a2462518c1390266019c084869694531fe40098a28945f05e40d44a2d89c2090c0db4a2b85ca0f52514c7f9003a006c34b46538ca60f9a313c45508a2189a183c049060d289e07683f4944b042409b48d189b2125c46848f193da23c2511c2cd05a62102504c71f01ae2822510c3d507a60db417a4a1f850a1c3250ec0b907ad286e29985ca81e302f40784a138b6a0a64507c5610bad283606b86b890d70304165886a94131a64068871e93f70a2443949f987a60f4406a82c6881f103c080414f88b21762016c345070a0e1c016832881e3053c078402d805a0be2493c43311851c5e38b892693e710a42e488a904e50896110822502f522fe1c3838907e90dde1bb88be93e314fc48c49ed8a4a172a4f4c3c70b4e12aa211c42313c7114423b436789320d9a4eec4270b99275608e847a8bdf17bc32b82d8939b051423c49cb8422083426149a989fa21324d3c0db08820f5a4c0c5690c2d25fe2b484ca927b1dfc49e877d12eb13dc395493d89a61dfc3b3872b09e224f43bc496b826604c41ba806e927b0a244268748926313f4472492f812e11e2490c5290b9508d612385310469215620e8854923710a423b49158a4a0604420485f81b6217a488c0c5019617ca483c42510c523fe21085cc91e317342e58365084219a2474c457089e218a45bc2270bc921f62ab85d490ef0b7418b485785320a6c431485585960f5a41ec5230b9520de11a85ca8f0b156c2a988628db3014c1cd84df89be0bf418a46c5883a1732357c28905691a2e2b784d08b0316042eb467d875e0f82329c5a70981193e1ce89308c8b06c407d463f85fa130231cc4f3116d18c6121893c8c5b0e941bc41dd843e05e40ee462785fe19243344611898613040cf86108c4b03d447484768c23184417f433387560cca302c3d107a600d417a45ff87aa0db41e945f7809a031c07d41c58a4e07122d5c3b5076e21020edc1db02f50ea607380e50bed093e12783a910a9169616584b48adb16dc22a85d48abf14ac46c44eb8a6e254221bc193120d104621285cc87d3065434742a58e42035c152433f81da21d213ec0d104b9095e1ce887c82e310a446d405d88522162000c00109a613c427d84e509ee01743b987790ef61df43b6876f0ed21ab4426874902e210a421284310eee095c3c08767051209ae2e585290425095e1d587710bce15bc4e6859508ce150c29e892882e321343a485cd05121d9a071c6010a7214a4212866e80bb000427b84f109a601743ff8803109a) (ReplayFast.packedGroup 6 0x1d8c2a3853f1249296e00d86ee942f004c00d801d0d3127062dd82ea92d710fc49249558b7a0baa41ac1a5099d168e2d18834929f142c0b5494b929616c42d9880c929720442dc882892770f4c18c83d692270d8418848ef8556099245fc2eb097120fe09981370292026c0b0483b8036007a3fcc0130036007435547f58036004c00e86cc8fe30e342cd4475874211d2175c2f105d60d5c3f6c01b003a0b1a3f4c01b003a004c35147e185d6152425e47dd87e6253c1ea47d5889624921a7c445069d1f2607080f88f7b007434247b985ce03641ec47b589f613dc3ea47a1828203e23c5c0f901c20fca3b8c47b0812118a005c00b12d51d56005893a8e6f002c3de46f5801629e2360c00b14b51af60058a628b23002c4e040138016004a00dc00b0035152e00587b889b3002c3da401d8016007210ec00b04390eee00588ee8717002c4894091801602421c4c00b10750e1e2a2888686f7054c1f8434f81b20bb41ec434d87a200d41e9434587f220ca12cc03306ee0bca109c47706ba11e2047c03705e9002e0058736811b0bf41f040858a62173a016c0d700ce04da005c78b0d820214016857d011e094c121800b069a0d3c1a2828b05020a2438b892914461d5426c86f50426152c100400b870e0e24005808d018202e406a87dd11860fd43f0408d80161dc4016808d0bde1fa2046c8c10eaa0a243c5400b8ee21fd401685910152003c04684f70f421af41bd834d069e0d1420e85c707161f2438b8a5311821fa42d087ed0fba10942188a75001617d4334878b027e126414083bb04b216b23f6c66307ae05f43f2c2cb09611f26145878a87170d341a7834501aa03443ee838b0e2d1dc63c586c1918a00b233cc531086a173a2c9c215036d16461c383890b66164a046c34d011a19e43b8811701761b042c887e88d8300b43e485cb0a661b023e4c2830d8323043aa45918cf21dc4016889505021e2a2a5c7f5005a13dc3fc857d070e0d3c1a2851f0a9616142ab87ed14be252c0cc84ff0b2206ea33cc2670fea1bd401684f7068a288c13c87f90d8204243e4866304ba1f7406b81290cf205ec0cc87e50376015402787f10a3e14cc10287548fe31fd401684f70a261e841bd85c9122e16142c48425073e154c4aa47e5805a08ac11d81ff0ea91f263fa802d09ee05f426c8755047614cc0db85850332155c52f87ec8d8300b41a2834d069e1c5c1c2878a871710cc2e4438585162312109c02d0afa1b040468085069e0d14388806701ae081c460854a835b047423b402d87160e1401687f1042616542cc81ad04560d341a783450f1617ac53882ba8d0f10bc131c28d0b9906b61c58385005a1fc4109859904561e2c0d6875503e70a2415d41ad805a1fc41c2838b042616643c5822b0576084c3c586f50fea0d341a7834505020a2c4948717035a1f7453580db03e506b61c58385005a1fc42cc8737070e0e240d687e1117e03841f683fb14661f220d6c78b0502098c39b822b070e0e2c1d786870f9221343f481ad09921fb20d6c387070a13944f384970b5a06b40db81bb0302012c3f2832d015a213a0d6c19d0fca02b4059893901ee171c0d685108fcb1e8435e85f90c1d1a1e02a84fb0376066450b87ed05fa0c4c16582cf086e1fa22c9ca270fc1084e3f887f5107e1f943c5802d0d820d340468085069e0e141c4834504260a24140828b0eaa24a438b868704b6034406b8711040208142c9812f025a124a343c1f304b912ce11582b883e706440c58679021207cc13d826b84be02fa0f9c02d0fe20e141c581f303ee166c0988485026d084e3f887e504c6084c39b42638b5e098c2f387f884271f943f887a10d7a0dec1a6834f068a172c2e6836515021fe425987dd0866109438b821304d61d52109c7f10fca17345418a810ff20d9401687a10d7a0dec3438a8904251a1e2e683650f421af41c3837b069a0d3c1c483450fc20adc513829712521a1c3f4852504251a1e360808d010a064c12e820101ae1c42259c9850b9617341b2841d0f421af41bd834d069e0d1415d8241056e0a6c300868709661c5c4ee88630a162a2423085d489670d142594a8989a6143428585250fd2140c27e87c90c7e1fb2543c17d0cc52a0e11582ba950300b43f8838507120e2c2f3859b0bca08ac14882b4907f1e2c41f87f9150216fc3b8834d069e0d1413987dd0b9a246420e87170967036c33183d707a612cc01b832505e92a061a6834f068a29c61408a578b7e24a241fc4730f1600b43f88385071617442f5859b011e021452b87e90a0613f439b82510f9220fc12e80c11505295e115834d069e0d144fd87550e6e0aec140828b12521c5c53882b90522295c37a8843127d29c61a7834d068a0a04494828b0e2e27ec3aa822b0f421af415c82910532295c3318a710fba14d42928a7d9282246a52bc1f303160644540827a8b2301543e444d98316064433c402d8fe2147c53e87f50e6e1e2c3f487f1005a164428f8a8702fa06040c38a890fda136452b87f89513134c543817d0f421af41bd85010f92172c2e48a6b0fba0b3c2188425027e27a433485f5018a1bd2131c38707120e2c2d785b10b661fe43f687e10bca22fc13184d0950f134c1a6834f068a14443f685010962172c3e482cb051629dc2e487170fba107406d83d6950b06642684a77859e)))) (q (q (ReplayFast.packedGroup 6 0x27b429a84251391135625f84d515d20a2c1408881036a216c42eca090ef1216e25f85d10a562174573885a90bb14ac42e4ae9912a231439f4ae7856625223dec01b00261ef2572c05512192b8e17b8159001a00dc1c588a095a7170c3838729126a2b84569831c82d328444c286090c1605a40b681b895a7278c51cca2500da1362152c721054a1d7a4f0c9e513c1007e3aa801e94131c7c3ae8755141209740c88a390d312b4615f82c509552b2613d8ac7839e2ade1c48134953f090c4b9885694c301540dd401f95c609740c88a39003d28b62708243145a06f40cf88c7809e01544634737807600fc0dd42a58e6e0a9412e81910d4628e64f18a07944a01b42e184d893c710ec22184d8936f1354410849709d503ae0758103017d0e461c8890487cf0bec1f349ab8322062c35d495183862102440c289143520fe16082c509811fd61d7808c8c77125c26d8950863b1ca40c8818b0d2106d602e873d036a1abc02e875b00ba06d41dc863b155217642eb831d0eee0a042e6899d130a284456485ca863b153c2e885eb0eaa281c3fa841d063a17223fac75504221b340c88067005a04e4082810d02c20ae40518a61040e093c29f87f4863b230440a881b11061d542a787af0d96174428f85350a56142c40c825d02fa06440e086cd057208ac120831d120a2022202c18f096d0846084883f017d06d602e821100ba0a5c3bb81b5155205f438e8755140e09720dac05d1036017414b877715521c740da82110eaa281c460421185360a64440875b0b9a28444908431156d06d602e86fb05360a643d786cb0fc6220c40a81b5127e22b416a8211084a218c24c8525095908464618939115603d20dac05d0df62054441867f0f5e1b2c3f180c5036a10c42128ac6836b017437d8883102a23e406282970d961f8c2e685c907860acc25281b7037a16b4027816d0c822562066c10d12f500ce01982f280bb03344da805d080a08444da84290bb217242eb82b915a2128423d850b04620d7c4a0405d819a06d40be827305120a2c14b805d0e5624d6570825c80bb0974060829b053210a402e893f01ea24e44c588aa819b10a40da86ed0de62b4c37385c9155205c437186e90eaa278c4de88c10dfa12a42928535019a0f221bdc76306f61c920dac5d1036922ae01e8a388f0b04b4103467b819626aa327c0ed07e10dee3aa8934863f1d544de41b5863e0dec56981b4883f015427d81bc836b26d414c829b052e06d4394872f0e6a1cac2148aa9122e2b84460873f00ba24e420f847b0c9e14d42928097136e19a20dac9b50369193e214841f08ea218c2edc5250b9111d629a85c8836b10a414c829b052209cc48b82b31316017449c84a1083e11ec1af8475036a0a6414d89590c02186433d80e914660e8223ac5230c9d06d60278a4312ba06d21bdc29905360a5c37986ed0d3a1c0c37286e9085209cc554891705120acc37186e708f61d541af89bd11821bf429584f1115614940de809708e90c7e2f5831f06f6101614482b686f726d41bd82118e6a10a4108437b86f60ae411585d70a9e176c20287ba8bb710a42ec85d7057208c412089b5122e142c4a0835f08f5101621489170a3e2a7c2cd437b936a24ac39789170bb214c422885da863f1bcc376869d0e061b94214863302e209cc48b86e30dd20a2437389e30bae2b442c087550f0a142c4de88c10dfa13c44558535038211d2111c22310910c760a9837b080a0c7c18e859895c7034406b801e95c31c1c394875501a2035c3484adf816616b24dbc619136d08462c08210921b08dc48645db8572091c2ed4add844615ea56dc50b0ccd014e02981bc88eb18044a0867b08e91e16298878495b308542614a7f924229fa564c3650a162ade21283408c772aa438e42498c7609222edc2b9159211642ed42118422175a1b0c361156d2b561208ad495af0b9c34b4abd8b86170455e4ad584622852569c28904e5233626b88cc915713bc455458188b211da108c2b908f608442c04ad18572026423d4acf90de1e52566c28b056d0e5632785630cce1a541ca860095970a043a44ac98f0a175a563c3c106ce12ba2c0c09900fa160431e824890f7062c43d4ac585020a243bf876304ba1d540c886ba9567061c5594ac3831e065435d4ac18322097255fc18f032a1a8a55ec2eb07ad2aee01982f49573144c3c246af846e1aba55bc36509612ad60be84ae819b0f0c33480250766184c0664ab385ae12ba558c75d059e1d4254aca9504b92abe510803707a92ab6190830895570a9c0484aa98516214a553c49709b613aa552c2e50a060ca2551c09908f12a862258936953f0e3423d441f88a2107a346c68d0ac9059e0b384c4953b0bf41894a2f8716081a10fc21f145d24be49781bc95370bf43894a99850e232a54bc503096d2a560c781950d7118ce14588e284db16b4136827109320a4c31981c8928f0dfc4a34a9385161732548c1810be92a3e2fe8959151b08c415c4a8b82d60ae2481c199045606da455c2cf120622aa522ca450cce1752544c1a7054e09920a9c0ed017e054c5134a8185160a2414087250ec61dfc52e81910d7629e6076888486f703b41bd80be94eb00ac01b832c8b6f1c9c2db871a92d325a44184a5b8026007452d430386060c4a538c5bb0b7a0072535c5410975298e0f0820294bf) (q (ReplayFast.packedGroup 6 0x1c9406d86631586152c1eb437b86f618cc40d434d90460f8405089fb0ec61abc140828b0efe0d3439246af856e27ec3b183e101420dec40d82970efe0d34471872487c302841bd881b00060fe440886330e4a036c4fd87630cc626ac1f0828113ee1dfa1f0c37b103618cc39285cd12a61074108877e86f7028400183fd06f6217c392437b950202841f0800307fa0a5c3bf85c112d6170c1e882df12490286050880500062574416850306f621343b1437b8e8a1abc4ae882d00060a5c3bf85c30b821f52050c8051046028440d81b506f605c43bf437b8ba225a44fd82730c660dea050c8050142208a469c2ff11a502863a280a115521abc57b877f05021fcc36d87bf142226144ce832f8c021734212843113da19ba050c29715f61dfa015c2e5065e0ca40508057005621c211fc23f0e850d0629a83409503257c3bf4a3181b60f4a047c25d07ae1e94047494f8b9617341b28409129d26de06e80d50d750ede14083b692c3108402e479f8b961734490864186ca19aa001c0030c81168e42784ba876f0a244b0405d8a7214a433740038e8a017400183b70ec607ce11b81f2876f230406e80d50b821aec4528a3080bb000c402895d105a0edc40d805d0b6a09cc414828913521d8a1dbc7d70e062014133874500062bfc45c88cb136d000e32088230006206c4fd87d7076e1e7c15b8a81100a017421485a28f3f1d144fd87f30db61efc3cf828b06f71c941bd8a7915892a06145872506f62a04331479f85320a6c5088a34876f208c001881b13f61d8c2e88969080618cc0da8725100a0d361db8755088a01b41a7834c8007000c320c5870efd0ede2e085c312490d3635d80d31449000e00187d70e8a208c36e8aff076e20141fb88cb0ec617044b583d115d20d3439b8adb05e90ede38188b915f1000e3a287d7076e000c1f0caff056d000e4118aff118a1c0c40885d112d2015427983e115fe0a6414d870304ce1fcc36d87bf1422256403e869301f203941ef83dd1602175400185630c821e7a580c299053603941d483dd093605a21f0caff0e0611cc3f986db07c12bfe144828b15ed0f86279805515fe284415d824307c12bfe166831287c30a6414d8afd06290ede3eb8823076e2a9c57d8805056e0a2c392837b08822b14512873707ad0ede40886db0e0617444b480550fe60bf424b84f310ba13040ce85d30aba0f841da83b7071e0c4a57ec6070ce20e8a57dcaa915f327ec57bc72506f61d8c2e085c3124a0974221806d144a26aa0b4c1690b592bd62a184b495e7037406a86cc95e3170c1754aef8a162bb624e84c095d71d5410b88c095d30d344fc4adb86de062c0e9820495a314d442b4abb88120ed41f049df874e151c4ef4ab98eaa085a4b5c43912d52a3e21a82a294ff0aa45554a77806e0b1a4bcc29912f1296e2e085c305d60f42518c5c3003927f62e085c314b5036606980d90ddd27de2a5821093930a2446086e68d2b037406a86ee80831c3c482871a807f010401f84c48c5f18bc34a49a38a6a12aa4b9c8c513ee0aea463c8ed01f2015402788c681ff0e2407f495d8afa007c2d787450afa007c2d7824312ba1dfc14b8281056925762be801f0b5e0e1439285d112d222043b1837b14f226ac12e4935845e24d24a3c4ef14ed24d61448a7e872b0e0c1ca4367858a0d9a468c75514611fd62dc87f4918f01044a3485d8b72234242dc4fd070d1cde1b88aba8c8b006c163403b807600fc352824309ee06ea314c04501de02420b7c16f0b59135610088a1039e075c1ab8388812f26544c989fe803f13540da80970e861eec5548723139228442e689850b9610c4212801f15b6175a00fc7bb0fde1b5c14b88570efa14a400f876082d711d42e4842502d6126409f84ad078219120c4c28b13921c8a04bc097155222043948189032624d43958587852e07be14082b68313220455481b50e7e22541408ad30e55025e39b84d5036a11cc04b885b131624ac44084f70946090c14c829b03de26d433d8587037606f44f281890c5206822c3c5130486013c02a88c7151e16242c3865b0b8e268c25083c307622ae241ec95d01f107be14d82990a2622042e6883d142210944ff81ef13f9216e1c2824310b61abc15a8281136d216e1c28297110226da04bc1b510b6262c495851311020e1414b885d09ee090c04b485b8486208c53282b9070a1c9414b88950efe0a241bd85c30ec617042e48925083a01b45128ac48e6f1b941218737155222044b982b50502216a54fc2a50ef525ce4408aa9052e216a4b0c28b136d1cde26a87030a26090c48f898b0572090c37e809792e60a64121852b0b922b442d08589084a19bc31781a1037600ec04b8a9e89ab13544b084a3036a1cdc3a186d70fde1eec55487231392172c57485290a161d842eb801f052e1df24e4c289050227243b04ae98b9628442e68365084a215c35782a28e6f1cdc554894911020a5c394872b145b064c49a47378aae128c0da847309c2090c39b88811316252414c829b107e144c2c38585118e28b429189e515ce171c33d893902792b9e5088907920e17324dbc7630efe0dec460496189aa1c0444089611552216e37386e90dc60c7c46044d5897e06d426a87430dae1fbc3dd8821136e1d8455487231426216c14089c9803e1df223ac43108e9216e2e585cd1422) (ReplayFast.packedGroup 6 0x172420e81f48097151c29f851f0eaa05bc00185af036a25742e4841d084a10c4025810d020a04240098a1706ae195416484f10cfe0e2c0fb85d70a9e04a407f80c1117a292435186850a02132207fc755057a03fc5348499092e2a2a0fbc1050a7e151c0868357071604243aa80130caa0af40b78a1701fa147c00185af036a11cc4ae829b025202dc53484ab039e1c441e08389075a212a05bc98b0b52169c24c849706ce1abc06280b6825307f4094825c8097000c28f85c9083a1d540b785af036a257401680590caa1a6415e84f100960a442eb81f7026e030415c88bd02d507de03085c306ae29fa025c5c304f60d5c0fc8ac68087078c00185af003e06d402189e300960c740fb812b04f208120fbc0030b5e06d413080030b5e06d44f187550d21012e00185af083a24e425081b513c6110c3aa816f077217244c581f7024e04ac082896905f21954164869909e219fc23a852504ea17642eb844d0a9e09dc25482cf03821a141d582b9045609042cd890509021aac19583ef00961f2213ac0030b5e06d44f1844308760acc2e083570716080c103871102fa0eb445741f7800616bc0da81f704c3035c03387d512d107de00185af131610742e48939094206d44f184430eaa05bc1dc82f90caa0b2434c84f10cfe11d429281f70bb2175c2a7827709520b3c0e086850d3e0eac06082b90456166c24284810262258c19541f7800616bc0b7869909e219fc164841d127206d4148829b05320acc4ed804b00aa013c34287c107560cb40c08501036e067435140438eaa000c2d7801f008607d4082810912d21a420fac755005a1a4402cc0d1140d010e3aa816f000616bc0da804305220a6c14c82b30b86016406081f5020a04244b4869909e2242c3aa85c303ea04241648105058e0e2c07f8203040201840be8057083e06dc342819907560cac13283fb01e107d613d8137026607dc0fa84d480b3000c2d7867b13161d540b781b5127e03d407d88a701c2012c10f8059020a25a416486990d0a0eac11486ab11560fec1d9884f065508a6278899f11860ea42e385a080b3087c3aa802d00b209ea10fc0d111090166164868504ca0eac023821f058e1404196404382de000c2d781b50bb2175c226854f0086256c45e80590b8608a40688a38845300b43aa83b90d321a8c2e08229005a1d5417b8261064e1e8c1c5426180c21d5416481cf0e220e2413a84d104c2055a193c2c9040205f426489430a021a1217bc13502b60564388838b0405016600185af0bae153c3aa81b507720434082810912d21a6435184f108ea170402c822986ae13344ef850105ed016608289690212043400185af0bae153c2ec844d071608a4091812904061c441d680a70b32123c19380588087170c02142a583ee0972021c0cb018a030400185af0bae153c4c5875502de06d41dc8043026e00b4099806d00c2136417c8057136a0ae41648699057a08ac278847504ee0b3c34283ab0656122c2cd40438eaa041408489690caa000c2d7816f02121d5408289690d3211d427882bd0592032c06280c10bae17644c581b50452010c13b82cb059e0f0434285c907560cac29284a907f607043558905009e09040de427786f610641b38669152212ba114c755021204144b482bd05920e2c1a38353045103fe0e780ff0e2108a608280030b5e175c2a785d9089a078c13c827704ba080c0be8061038202441148199034e09840db82a507ea09042ae89050ff125a60068067032228ba45ec0030b5e175c2ec8a130aba1a7a3eac15902611a7e00185af131606d4239893f132a183404b86830862230c4d0416f82de0a2c34f8289145a0a24394416f85160a2400185af003e05bc4b487d50b861704225892c82df25a43ea80030b5e007c3a888bd02de150c29e896b8b8624b245ec003056622f20b7c055000613ec4b487530e9a1c243ea85af0bae25ac0be8195031e096c20f81b903821a3c1208a790cf603e43ac83af075205b40b7496b92d2000c2d785d90bae1d4c3a686a90faa007c0da825d11760304152893f132a264c509855d10c622a421885c892d3000c2d7801f13de23040608969114e1c4a4b4c7d5118203040c9875504fa035c45386848fab1f544a9c28915951f5600185af003e064c12e80c10502213428188a70ed91a7e140872a80670dc401942ef85c60bbc18fc9c905160a2414086e30dce0c7c37442ef856e2aa4371895d0e020b8c3ea8291052e1ba417786e711961b92177c69f0eaa27f422189df00da0bbc4b4834685c70b8c37b437b884a2642171c37b05c607bc37442e39552000c2d7801f06f61f5415b828905c50f8600a800d0ddd0b8e37186e70eaa26f413389fd00da110c4ef8a2505c60f821bdc7d506f61bdc14b86e915521b8c22189fc8fab000c2d781b50ded0dee37e837b052e000c2d786f70dd2007c4a9828905161f54373495392a61bda4b4c1091591254e00185af003e0a5c37488730dce2aa43eac6e313fa1d5403689df137a2894171c2e30ddd0dee1bd86fc8d5f262c323899914890dee1bd828b05121bdc14b80030b5e007c1f0c6e90dce1b8c3aa89fd137a01b44ef854715c604e21bdc6f70d3a1bb437985cb082214d4292885714221b921a6c2cb09da12c2050c1e3050e25ca001c34d076e0adc0508003069a0b9414b877f06f6))) (q (ReplayFast.packedGroup 6 0x10c421280cb018a26d414c829b08e62574124860d0c0e1824341868900ae03e40d881af0366018c29d850d0a16175426188c708c1018e1b384ae80af030413380e101e6015c031874d0e121d742f9821f04ba05941f440639182282202bc29b000616bc278836702d1012e00185af131600d600585cd0862172c15d80fb012a26d414c829b12ba09244ac867b114e06c40d7865b082227fc4f6850d0a1e263416d888d02e5002e145800b006a0106140870a806b00d4140800b12a6000c2d7801f036a0ee43958057002e062c020800102b204940254057800616bc0058281127a05bc3bc872b0cfe00d423a87690d5a262c4a9801f036a015c0be819110ca005405480bd0216040c1c581570596018c09381250712277c494853f147d018e00185af036a007c140800b02de1de44c587690d5a11d449e867f02ae0b3c3b683ab006a254c1dc8001083a1dac09585c90a1214fc252820302da074428e85d90bae23ac241859b089a070404980a70902241419083ef0ee9015e005828113860972020c0030b5e002c140893d02de1de433f803508ea1da4356898b12a6007c0da841d0ed604ac49c85c90a7e055c2528207095205b425940358006002c140893d02de1de42d7898b12a6007c0da80350316005c1dc872b10f201040008159025a012e1c4838b149d010633f84750ed21ab420e876b127217240ea89f102ae12a4481817a806b002c14089c3000616bc0b7877908ea1da449e86ad1316254c00f81b512ba1cac33f8ac110ca0054054815705960b3c3b6825d02fa01040ad815900ae0e2c02585d90bae0ae4226854f00d6147c1d585990b36140424580348097000c2d7867f13160acc0b681b7037a126c027804a808305f400185af036a007c140816f0ef2262c3b486ad08ea1cac49e867f0152055c167876d07560b2c4a983b9000204c420e81fd00c207ec2e48057094a05b42ec85d7089a153c241859b0a02120401ac32b0c9e0c2a005c03500160a24384400b806a000c2d7801f00160102025c29b053218244ac80030b5e24444bc85f501ea125c1d98ade8017042407e82890016030406b868f0e52000c2d7816f051201943ae874d0d52012c2eb88bd0a9e1ec43af404b800616bc4c581f701ea0ecc49c84250095002e14480030b5e042408681b50016170449684430272018c34780030b5e06d41d380030b5e05bc144875d0e9a262c4ae872900d2175c15c825d09e205f401b83790a3e01ae288816a80d3000c27886a9056609740be8037036e06f41bc804f0a3e1684288897880c705bc144875d0e9a1aa408480030b5e06d400b8389054e059400185af08ea262c144826704ba05f418e817509e219fc13280e101ea031447c85f902ae183c1e085ad094a1722005c2890212043400185af036a04ac092806b074e0dc403180690d1e002c15382890d1e000c2d7816f0eba11d43a686a9131606d412e831d02ea015c278867f04ca03c41f58ab100ca03140ab406b8512010a020c0030b5e00d4144801f00821ca2032c75d15621d441e484ef0b8e2922020c289000616bc0da804101ae019406b803104b9010614480030b5e06d402080c101a21a3c00b85c1016e01ac05c8225071204d421d8443003902e62e080170b8609ec00e81d908862ada05bc00302de0a243ae84f10d5216bc0be817502ee22b413d8ab10522175c45e854f11ce1d7a035c0410512034434785c1002e01ac11280b700c625aa05bc2a9012101ae02085c1018209ec0ee8a6d04c9010600185af02de0a240da804100cb04dc21d844300871704496404184ba065c00b81770b8209ec2e1801d00c61e8c5554035800616bc00f8043008200d2025c0030b5e13c433f8475036a11cc4ae829b03ee02dc56f40418a7e151c06f403580861c1c00185af008605bc38f84750d421c3c38a801f036a0ee4278867f00d600d40258015015202f4087811302ae0e2c16582cf0e260eac0328207040605f40e781d701221c5c0498379083a172429284a502da17642eb844d0a9e07044848599008212142408501014e2ab41f74065802a0e2c26c80650122073c100817d054e082400184f10d4216bc1328a8903321c840db85110566090429285d9008211341fd864e806b01ac001816f0e3e16bc23a86a10e1e1c540da847312ba00340c880cd040a081c0eb838b0276044438b83a71582030401a8379083a24e42e488c3078a07dc29283b1025101ae00185af02de1c7c278867f08ea1a843878715036a0ee407f83a700d6012c05480b902ae0b2c1bc841d0b92149425484a502da17642eb844d0a9e070415c822b0482166c02084810c9d05b600185af08ea13c433f8157056607dc0de81b7077e013c2d6895902da17d20abc37b06ce12bc48a84aa81730ee438a816f0e3e1c3c35080ff00d6012c0548015000616bc0da83a709e219fc23a837100ca015c0fa80c1017207dc2ec85d7117a11342a782770e420b3c38985010b320ccc2ca838b09160aa40ab41f7800624fc278867f05360a6407a8229115507d613582a504f501ae00185af036a0e9c23a847312ba00340c8806b040e0e2c09d825d018200d449f8379083a172446183c50a4a0ec442b8129917a1aba07fc5c101bf170c38b40cd832200bc12e404b81be21e434d4043800616bc00f80430a7e151c02580cd0a3e) (q (ReplayFast.packedGroup 6 0x159204bc43d13a5022e2a084b680b314ac3ff403585d62bd2005c00b011603cc01a82810f0100d604580f3001600d41458726806b04a4005808b0f861fdc36f80f3006a0a243b2875500b220742148131118220943a384f10cfe0ae44cb8939123608c448b85250a6a025c474816b02d203e2098c0d701a21a5a02cc75500b202e434b41298016022c41840bb90920184048408b81e60a042df8953025216f42dd8a230e56010403680b9006a0ae4495822b0efa151c45088490406164412d80890106022c110889f068e02ec1328161017a04c2020c28b008105ae1188429127200d4495891b0362015447c8233078619d4339867105aa17d430385a108a614943234169837e22aa0a4c015001a005c09dc2890d1d04ae20e85c8825303cc14085bf0efd048e18088ec8223032449340ff864a167a02cc9e300b103f62a185030b2903ce01a82b6819b16ec49240a787620f12049c4ed030a06da042c17f033a22c2032c8c50e7900ee3ef80a6806b002c01a803b0f020a4c14a80fd106100ee04280930076024c2be80650bda16ec01a829100161ab43b78a230eee10a445a876d0b92246c12b851f0a5611340a287790bca225c4b782090aed01960498085019a00ee1408295118a00ec39a872f00c90336148800b1216024c04285bb0b7a00d41dc86ad0ede288c4ba8aa90e161dac06682b312a601b439589db0002013c02a83890eda082444b8141028a03d44e780c10eea04dc23483fb113a0fc2066c03501e6024e01a8093019a1df40b88818819b024c0428035019a0a4c14a8110819b024c01a829100161ab43b7876914461ddc139835908520acc49e872b13b619ec49c891b08f6013c02a81450742225c3b68675042a112c2fa81b703021de2049c085006a024c3be81890dae0a4c14a80cd0232048c1ac84430b96147c07f82ba824716ec2de801314e220ea066c1830e45024e148890b010a16ec2de803501760a0414982950126004c4bd8a7100360b1c32a8677057a284420885cb0c020cbc28f805d142e25b4496409381760a0404985e712160ee41ac83a7019a048c5088183082217342e5861f0e1e1a8438a8057083a147c4f687090e3e04a42258401091904a62f3846d0bc204aa091c1830e0d03361d380bb0502179c48580cd0bc2172c28f8a830b35044e39488730e7d024e2f3890b0b7616f423485e50ae615bc08986291552024c1d681230e2e1b1409441238bce11a42f2856f02260384554854f07b60d6409186a10e2a1c1c39085b109ca172c208861f0a1a28cc30840bb8bce242c2dd8a2302761dd4554870b019a113423689cf01c2099444f80bb0e56254c0e5413b9446048c554870a82570e2c2cd41238bce11a42f280cd0ade011408940cd874e110c09440bb8a8e0e2c5284085810a00d43bf82810175021614880350efe0a4c14a80cd02460a040428744824711cc005890b0efe16ec2de8925102220b452a83a703061c942218129089a048c13280e1075e223c1f1894b05f61a2a091c77f0502104409185ca8253179424985730711048e28f85bd0b7624941d387f30db61efc23685e10b360e2c10d8763012201740498600819b00d43bf828105260a543a28291019a02162e58533010a1d8a066c46908e6002c48585bb0b7a24944168a550bca15bc2b981130c5203341c48443108d044e23488fd149903f6005878105021f0c3fb86df0822173421880570eca1e0414082bb0f02060c39382810b96147c2e6841d0f861fdc36f83b904561d1c1208001065e03f441241118502060c20885cd0b96107421484310a3e1f8c3d786cb00ae0aec3ad871d0d961ebc3f183b904561cf41208001065e20544dd8785118103fe208822b07721fbc3dd8723126a1d843a1824100020cbc41080fd9182064c3c240f3918a1caa032c41100ca038e41b82ba819b060c39240bb84e6206a042c57d0fe61b6c3df8a650a62148c46080c1127e241a01ac035001616fc3fb40778b6619f201ac00b077200d4159828b0512021423985bf0b82170c3b2872714521d5403680b90d2e0344084827d043e2304108813102fa0384412836b06da05240b0809f00ee1d1c31c8a790fb2204c1ff83af0b660f9c19540b981ae2b02042c03505120a2c148800b0b7e17042e180850dc220743b2872714520e243aa81cf04f6048c084825d03220d1a05bc0d7032a0972053c7ab0d8e218a042c5bf0b82170c40e87650e4e28a43aa844300da234409a80bb01ae1a5a025c431009501de2df8830809714e42e740358576012c00582370069012e025820f057501ae29a85ce8097012c4df804b04ce002c035893f12b6225a035c00b0069012e02580770282032c062800b057603e403584310b9901ae20885cd01820f0401a81b10366018c03488c10b7e2092034c5bf0ec9012e133800b009626d444b406588620212025c00b142200d62df87468017002c15b804b000616bc4c5800b052e1ab43b485cd084a10c401a829b00af24d415d403580960a5c00185af13161d2401a804b052e000c00585cd08621da43568299053616bc4c580c111821de44f68ae70e55012e00582b700960a6414d800b057626d4465823d0e6a1cbc2e680e30b95012e00185af036a002c55480571316012a02bca1115a5012e00580030b5e06d455482bb0096172c2e683bd0782) (ReplayFast.packedGroup 6 0xf4c1ea843905d5049e41581eb0dfe049c3ca800b100203543db81cb0ef623043af828904ae1732093c795105606d440b8741103e1edc09389fb03962a7a0f5c79503f21e540f681fb0e420374351882b0e82049c4af8a990ef61d7c45281ea83db07b43ca41f5824e1d020f6c82b0fd61edc36981ed0e420a2c2e682b713ba172c1b2829b00ae082c3af41ed8416198c3af8abf051221cc40f41b58f2a20a43db847303ea16bc0da88010c66072c390877b01b6198c11981ed041608b2119c473015d07d60fa882a845b0a243af41f58f2a07d440080830c661c820fac1f50f2907b60f6875f10e62afc40f420b83da09720fdc0db03f320040fac00b0dfd07b60c8818b0d4507ae2e185c10fd1066e36084ba82e717344b085ca824f049c5548800824f049c3198816824f2a643af881f024e0a2c3f587b70da628444f689dd02e61dec15b81290b7e20aa0b9c81f13da1fac3db86d31336172c29a899d10c5049e0f187b70e422a7c0e58083105503ae09380eb122e1e32093c0eb0f1a10a428f81270e9614dc29987930f2e05cc3c38503080a09cc0bb80b70d72034453c878f0b4a23ea0b9c1270e9603ac3c684290dd6054e2e681eb03da107a093c0eb0f1a10a435887890f06054c27d81730f261bac33f8939024d05ce075878d032609f421486eb04ba01540fa80c101ae03dc46a86b9037e0594161415381d61e340b9852b02a61e4a0b9c78703f21e5c0cd852503f614d40b941fb89e203ac3c6818705ae1bac06588ac833707ec3c941738f2e1e1c0f1851f01d61e3408c86b10f121e0c37581730f26064c281825d04fa10145064173885213c449c8157094a12a40b6817308f60e844ab86711366181a0b9c42902da24e40cd820b041a11ec1d086750ce617d4321817304aa0a3c2e6419b82da24e40db819b0bea19d44d741f981d61e3421486b10f121e0c3cd85af0dd624e40a9879309e219fc23a85db02ae12a40b68a7d0382175c107859282db013c23d80990379054e0c9825d018227ca093c475059e055a075c4730d621acc3c180db0dd608cc093874b14ba09740be819303221e4c35c84f1002203ac3cd85eb0452147c29585250a6a1e5c1c5816d0f0e2abc02a841f080606e407681530332083417d826511ba0a444a085d882db1e5c06d80ff083a111421e8937045a05b416581f910b21e3a116c5010ad2165a07fc3d307ae0c8c07f412781b608b411c879309e2049a11cc0db05ca0f5c20e85c90a3e14cc44385030f2d08b63c381e309f61bac06d812704c214e429480550d621e243c1825d02fa107c0f58239045a00443cd85cd1282108411f886284c3036c2e585c902ee095e20e8abc847f08fc119c5af046508fe3d085d90467020c3cd412783c61e4c09385370453172442a84b082db2a1c0b6404b9242012c208866881c7277433c80e2844b0b9c16f87ec84431d74437875e843b1cb43ca863b0f2508561ab801d0026006c16383d0842315640cf84c683fb01b409b8279020a1bd20fdc5bb0b7a2a820fcc3f903ef096c1ea41f581960b420f7c4e714c107762e08af083af14cc0e8c28d0b9d072e14b8281031106ce3aa86e68313000c2d785d90bae0ad42e5857f129d05fe17786f682d7172c2e6836515de0a8a0a3c55115d904c62748a58805b25a4033802d028e04e2069c80700161c12049c23b012502be06989f6815b035412e402181ea03e401080cf015e02b42d64129851628444ee8ad10b95049e3c9874b030a1cb2041c16b01b600443a287990e0616fc2de85bb07ae044c49288230f4a0b7c17683710fae0154486876314ba198c093817101050046008816b01b6044e1eb85bb12a900462df8011022629743318191024e0ff442f4127825205ac06d83d710be16f439b8171026e04e4078811702b6049c245847f002a024445b826482270044094847301b604641dc817702261d64373874b0d521d343a9875d0e521d242d984f10b9a172c29285350cd6266c4ce8a11076a102420681e507ca09b41d485a9030e12bc16582d311be1d42089c177002204a406d81311196044a098c7930e5a1bac29b84f1030a04c43f288de8263061427885370f0e015431d88950f2a1e5c2b78307150a06e2008c16b01b604c41eb83d307f21cdc2df817f0032004417a8349026e04e40a3811682ff05ac06d83d702fe00dc12e417f826216fc0b580db07ae0f4c1fc873705ea05c41a587a50106097205dc237047d020e0b580db0272065c09381611216020c05180ba826305ac06d83d707a6100c16f8a71026105de4a9874b05061d9a0bac9ed12421d720b5c445087a16fc2dd8a71003610740b586b911b621920b5c445087a05aa0b7c893031e06541644127855e0ab415580db02de049c39b82f506920d2c222836f026e045c00a8019043a298c0cb4127855e0ab41558291024e056c1c488eb03de1aca093c17514ba05bc12f80db07ae04c409380bf0592178c1fa417582de036c0cb83d7088a29c20b7c2ab052206440b7874b0ece1e4c141887282df254c15b413181b6198c0988403155d04c60b7843d088a04c40b5c5bb002504c60b78445087a1074098816b0d7105c604380eb058d05be33180db07ae00dc16f85bd0b760d5c322416d959e1e4a0b5c8db144505a620e88da826316ec00d412987ee217a079c3831482))))) (q (q (q (ReplayFast.packedGroup 6 0xffc40d84e50372095c25181e30f5e1b2c24f80fb0156009409e407f877e0c4c404873d07fe206c272838705f601fc1fa844d08c20fe43e786fb00aa16c40dc817d03de08ac12b80651032151407b80c1043a153c25d83cb022611fa10ec7cf0e7a1bec02a825700ca20642a2859b071a0c5c16584ba80ff0c4c40483bf08c20fe43e7873d0df601541ff881b09ca038407b80c1037205f40f7822b04ae019440c854509760b2c17883cb062e03b41c681130d9a166c28d821d00fe089c0bd44618e7a0ffc189881b09ca0e1c17d83bf1012019440c84610f9e1bec02a87dd07e6038407b80c107a623dc4e0894c88ff175440e44618a0600aa1c3c3ff103616c412b806510320efc23083870f9d118639e86fb00aa095c032881907fe151426381ef062a153c11587f08627206c1ff873d09ca10643e782fd04ae019440c85450fc61b2c37d8055062a0c4c1ad82cb08c205f425d4461871a015417e84e5083e06e4115820d0132166c57e854f01ce194a20cc3bf04ae019440c83878a060e1a1ffc3bf083211843e7873d102a136c03287e30d961bec02a84530f220ffc508881d1426172c2e68535083a0f5c15b82cb05362bf418b446187de205220cc81508320fbe3c883418e7a0efc3f187af0d96036c38e828b057627b415b823102520d041f7881c8833205440d83e98e7a0efc3f187af0d961e4420c83f91012114c4f684610eee0fa438e82b702520ffc40e44618b621cf450889ed0fc61ebc365899b133a172c304853507fe191c40e845b12f90fa61df83e904ad114e3c883bf04ae0a2c140871d07d21dda20cc791077e095c20c828b0502097438e8777032202ba20cc3bf0b9a10741e943ff8e7a0efc041871d05160aec118834107df16fc3bb43418e7a0a2c4f689dd142226741a085ca80cb01943c843eb81ba2b02032c3eb0eee0a0403243eb877e1cf412b83850e3a0fa605781910cc50f9e145879087c3067432e81f0877f0f843fe40af84ae1d5405786cc84af1bec3c8800b0ffa1d6c144873d10e60efc40a80db010620744b885cd04ae1dda1f2c8890b990f861f086fa87c706940bd43e180161e42093c12701aa28aa1dfca990e3907f607280f683cf06e40f381ba801b00340fe4225801a08921dec00d14ed0eee0068ae8876b0034398438b801a1bd21c4c00d13f10b1e00682c686a300341a84353801a0d4a1a3c00d068d0dee00683ba85db00341c54091801a024202cc0591005058e1768a66807b00f40b142bd87f20fb2116c6ef00af1aec0068057001619dc32a82bd06a608b406082170d360a2c4ee82bb056e03ec07a822b041e0a444df809501c20e2430082670b96147c02e82650d1e227c12d8200845b003402b800b0d6a1cc40b4838882770fe40154057801a015c355800b0d6a19dc32a82bd058e0dec36686330d36036c39883d5083a0fe42e685c90b0211dc23d8685051204ec228835f0732198c460817d063a1a6420f85db0459015e006800b0d6a015c145869b01b61cc420e844110b21b3202bc00d00161ad433b8655057a17342e5841d06ca2ba439880c1042e1a6c31982bb13ba03d407d82b70d9a083c073809507fa015c071868500aa09221c4c00d0d2e0d1c1a8835314ad0dee00683f7058e269c574869b083a2a4a1b5c5af0005087625f8adc82df12fc10e412782de049a110c4bf04410d5e4488126867f2a24093433391ca049a196c835024d0c9e42d8126864726a409343218c2e049a185c981024d0c264bf8126860b22ec09343019262049a17cc33f024d0bde4b7812685df280c09342e78f62049a16dc5dd024d0b564b3812685a312fc47942c39202049a158c893024d0aae43a8126834f069c09341a5834a049a154c305024d0a962b8812684ef15d409342758ad2049a136c4bf0a0909ae27f812684c31404093423f89a2049a11cc4cb024d08ce267812683c3132409340898ade049a043c4bf061501fe25f857a809312fc184404789fa049a022c4bf0a0d00e621280a68053192c1474017836e02540dc4015832629aa008c511005212aa006c6b30072099c044808700fe011c00b800d008a00541f0800b10ce1b74132829105620044459869a80730224043807f0092011c00b800d008a005447588ef0dc2099414886b9000616bc01c83f5089a17620a4c00b05dd00e6022804711de1b8400b8015001a099435c80030d9216bc148804907c2175c2a78acd0d3600e426886d48073011402388ef0dc209941488017002a003435c80030b5e175c2ae8a130bb2116c43f800b0d6e1afc08c80390b9a19042e5403980fe02240438017002a0034022804704ca1ae4005886711de1b8400182910d6e00e40a486a70cc6292c4cb817d0da2241429a8510821b00740f040978c5e159a018c349012e04340188a52845b08c4431420b884217220fdc533124507e611d88a283eb114422c83950cce10b423d41ed8506286a0f5c5d30aa611dc23c8421072906d614285cc8353038444d41278f2a07e4093879501061c840fa8795024e020c39081b5102e07b43a0828b14221fac3db85bb03d60ff41fb86ff0fa6203446285f700aa0aec15b882701f208ac11882910bce03841d485bd04ca059417587e90352089c48483d683db1e543a0812701061c8406e80d50d462a643af88a50b7616f43f441eb8b76) (q (ReplayFast.packedGroup 6 0x4c116410d8226049c39680d101ae1ae43aa810d025e052c3cc41178eaa00742c8806d12ca045c09a414b877204ac000413d831627c42c8412f825e04b406880d70d72062c0ac815b0122073409e82ed03fd04be097872c827b04b40ac815b0122073453940a3825a081c0518204821b034406b86b90eaa1d9c0c5816501820ee428f814b0f1e0ebc08684070b461e4c03a83af0f061ac429285350f3216cc1e384a505ae2542097c0eb0f31043628f80d101ae1ae40c5810d0f2e14ac3c984bb04a604f4030836d0039043606880d70d72062c28f83b90e5a1d543cc812f0f321d540e681d5021a1644176830101d60564000414b8a3e1cb406880d70d721d540c581b10f2e1e6410d82c302f207340ea810d0b2201b417680ef04ca05440a58135060303ac18942c38a3e1d54097c205025a04bc000421b81a2035c35c8755031610540758001025a056417682068363147c39680d101ae1ae40c5857d0a561e4c25d81b1025e0db41038061003a1e6407583fc827b1d540c5813d04a506c60c584bb080a06c410d825390da164210dc755027b259409e8061003a0ddc46480a30269018648781d504360814030825283630d2420b82f306360c941f6413d8836045a051c965014604f2093c113024e147c00580d701a21bbc3aa88d90dd1049e00581270456035c06886ef0eaa1ba414082ba827b073404841278016035c06886ef0eaa062c1dc8207025a04bc37280010e05044e373800b0e9503de15483e9065101d603a811280f30aa418588f7044901d64d2807500f21fdc12b812680f311a43f940758fe601e43f3807509e21cd203dc3ab03de0ffc154830b044a0ca203ac07503de1bcc0d887c680eb04f403a807b06021f1a03dc07b0fde04f403a80790fce0eac4c587f7077e03dc13082c3011208ac17687350ea6061416a40f7892e03da03dc0790fce0e0c1be852b0b0501e603d87ef0fe601e43e38465005506c6229873480f704f403d87c700f21fca03dc1ef05ca140c332807b089606c203dc41307a101e639a84530de501d619d8339066a01ec03c80750b5e16cc23087f6827b049c09e87f306220dfc234c5af13150dfe3fb85bb0b7a06c2188c341066610e2180c37f06fa262c18884690fed04f6093837f06fa0fdc0f787f30fbe1bcc3e38307027a1f9c277846c827b0c0409e8734860316cc180898b0fed11b618a80550e69049e3f7846d024d11a61658468805709ac015446d88da1f9c27487f288db11b426e87f288db134c01587c709f21cd2015c1ef005511ae135888688d30f4419983fb0b7606c2233c2a90579029621d80a50871044e089878888cb13740934461870e00ea229c37f06fa053a093c789135a090c39a402b824e00aa018c43d006100d61a4803484ff09fc4ce43a58b720232108c4e1042103f61d280fc803f0dac00f444988e617aa0b0c47302c1111e2398448880711cc201415f88e6057a221c47308dd1106239844680cb123c032443f8926019221dc49100c910e6246806488331254032415982b201921ffc46500c90ff621d806487f710e403243f787ee01921f7c48b00c90fa61fd806487cf11f403243e5891201921d6c3ad00c90f76243806487570eac03243cb88d601921dfc46d00c90e9e2338064870f11a40324341874e0192199c43f00c90c4e221806484af179c032421d888201920adc15b00c907be1fe80648363007400d80130ced06ae15482328227044c379414f89f6015418a413d86fe0df402a84e70629044e00587da81ef0dfc1c184c0815f26fc0a7407f8b9a108421689c51269019607b881500fe0efc39e82570fc61ebc365879100ca20740e5877707d6114c05789ed031204a438e406582261e4403f8065103204f413083bf066624ec20e85bf010601042e6413d90361e443e780f711061bec39e805502260efc12b887904ba05f40c8845303721b340cc8a21080603b41328291056d044e089877700fe0efc12b8af30316074c1f14113818201fc0328819077e1cf457986fb0226207404482e7114e1f3a089c07f0f5e072c3c840f780fe019440c832304ad01fe1df825700fe1c7406d81ab077e01fc38e80db04ba0efc12b807f0e3a297406d881b02fa064443786cd05960f5c20e854b0eee1734140879080ff0f9c07b880900ca1cf41df825703c61f8c3d7807f022604f437d8791142217dc0d880c115e603d40b283a88363095c0d5c1e31376097203fc07f10360efc12b886f059606ac0c58af307c901fe0be807f03570fbc12e407f80fe019440d873d01ee202427285b104ae078c3f187af0d96044c09e87910bd628442e886fb057617dc15b81ab0362131407c87a107ba0ea44f58896827b206c39e84e50b62067c4e584c304320ad43c8411393ba12742e68a8f0b9503de089819901ee1f3c39e80490df6015403f80f901c20fd413285df0bd5044e07b87cf0e7a1bec02a83db0fc607bc3c88453142208c415b80f901f61e8405588aa81ef206c20c88150f220d041f4407f8e7a0ffc03f84190f9e015437d407f8e7a0ffc03f819d033e0efc12b8a4b0e3a1e441458a110df603e407d85f7056e02ac3d087c480ff1cf41898809077e11841fc87cf0df601541ff881b09ca16c40dc817d03de08ac03f80f70986153c10e40f78e7a0c4c40483bf08c20fe43e786fb00aa) (ReplayFast.packedGroup 6 0x5560aa81ef07f21d6443f849482ab055406d817d145610ea24ac0830ec9110e165886e88771d8c430822082ab036c01880830eca10ec3ac83f905520aac1f68a3102aa110c10e443b883228c443f81ee883321fc10e440182aa110a1f9c3f707e50f66183823e87370ef41ec436b8a6a0e0a1a9c1490ff50d1e1a98351068e111c10a431587ee0daa032c41d00c90bbe2a58a06857310fc21d83ab080109f60f783ab083106ce1d5859481b31ba437181b301b103ae075870c848f115449784551545014e13e870d0006014c123428381aa03741a3405385121c2402984e309de0c8c38f405385121c241f582830d36014c1208706850721e437180c113e9014e056817d00a61c1a123c27d0e1a000c39184f50736091c02082890e12162428f852b0e3e064c0ee84ba84fb1c340a4871884b30cd434140198a1a142c0a5400f801e006406a83bb07ae07bc17a421789d214ac4f4416986521a320b0c28b05120a0438c875715d61dca0a5c4e30c7d04f60ad8090822f14cc14685ca816f12d41b48594805b1e340168757014707cc39c4061851221cc3ff4059833208fa017c2830b9500b615c851f005e1dcc3c6802d029601640c9832304b202dc16188c104fa12ec103821705e6018405181690692045a02cc2b90a3e1e340168059005e1dcc402813d011212cc39c87ff0a4a14d40a582810b7a16ec3a7824f0b9a10742658001068205340b042c383260bba0a5c719005e1dcc0a5880314021ce20a5c02d005e1dcc15c851f027a02242598633074e0efc2638341097d04f63d381cb100d00b639c8805092a1f2c271802f0ee60a0415c851f098a266c2e6841d06ca0b0c38c814b0ffe149409e8217005a1ad405486f7099626745088055071a03e418a82fd08c113361d4846082971f2c46080c102950b0e15c802f0ee6201424a87cb09c616c4262857d12320b0a24ac02f0ee60a0415c851f0d861e9c39c899b0b9a0d9426284950e3209fc5088377070627b43ff8193152d12560178773100a1ce415c82810b9a0d9426284950a3e27bc3ff8525099710743b9828113361b0c3d38001133a28441c182b70576108414b822b02b60564403859b0ae6024209ec77313361b0c3d3899d14220e0c15d8407045604f2262c773050223144014495850217344cd86c30f4e0eac5088421133a0e0c4f689ef0ffd0b0e14085cd06ca0ddc13f86c30f4e266c50882c308da0e0c32b89ed0a16143426182bb0dee06bc2fb887686ef0a144ee425985de096425d436b870e0fb2111c22304050ae6017877311b21e3208fc2a911ed00be3c6802f0b7e201c36187a706d61ffc171811f06ee0ae4249c71908ff016c39c42b98d861e9c2508ab9083a17242ed85350e7211fc23b825d02fa12540b682b9046225021bbc02f0b7e201c537836b8d861e9c57583230e32200c145836b031100be2df88070d861e9c0178803023e2bac38c828b12920dae14d80e2823f01642e485cb083a0a2c080c4a10e31016e0948acc805f16fc403837704ce1b0c39c8a1306d60a6c24a825d01822ae438c828b13ba124c15d8a1104560c04103887b0c46016c017811f0d6a02a408044958b821b0c3d381910326062c35a87ff0252125438c84a11572107453c88590ff50dae001873914260dac36187a70992175c2ae84c502fa06440c9818b0d6a1ffc28889970a6a24144a087fb0c9e289c1f48048898b097455c8acd0e31130614582ba8927147c14585ca86ef1134262878d0b7e124c40384c103262bac2a483770e32081c1458a8289930dac2ec44c785da166a262c44d0f1a18cc23b8719083a1282260c8050ffe16bc36187a70e721764094871908fe128225fc5bb0e9d12ce2f2837b0b76093c2de874e89431d5410b85c3147202e435a449b86ca142c15144958f1a0a5c3b986c30f4e1254094c28b13da04a224ac7190eaa085c23f85c30e9e0d042a3806d005a0de451282c688ff0c4c1fe847e82e71e3436187a709ca13dc27d8a6f10061f2c225849b02e61d3c203818905320a6c50885cb0636017424a417389ee200c3c684e514de134c27d87cb02e60eac24d82750a7a2a0c2cc417389ee200c53784e50f1a1b0c3d3849b02e6125224dc289092b0c8c3ab417383120a6414d8a11063605ca249c5c10b861d3a248c2a50b31123e2438806891b28f445f448b87f620ca244c2e5068a199415ec33307f628a203dc2a9057a098403d448780161e6a242ca530f5204da241c65b04a5120629985c888ff17043a7407f82921ce203ac07500fd05ce03a8172809701d4025416b80ea05aa23ec07512ad038e03a80e2825301d4094415780ea055a02ec07500b911ce03a8840865f01d4197446f80ea1e7a236c07515f9018e03a806288d301d442b446580ea24d2124c0750491118603a88aa86cf01d41b342a180ea0a82229c0751469104e03a88f0871f01d41c743ff80ea16aa1d4c07507510f1e03a8610875f01d44ac438380ea218a151c07505450dfe03a866a86fb01d4296433b80ea27fa19cc0750be10cd603a85fa865301d4323432580ea19ba18dc0750c010c0603a860c85af01d4304407d80ea01f2161c0750c0d094e03a8668846b01d42fe421b80ea08d20ffc07511ad075603a889683630d0420c417989ea1cca0a8c0030f31052e45386f6825f24dc093c01b003a))) (q (ReplayFast.packedGroup 6 0xf4a110c28b0f861b7c1108435142905c624788310e8e087406d82d90f3607cc279866309a202e441283d702fa0dc41dd81710596003c0f782ed10de0d241a5836f00da0e2c18384fd113e088c11f4489841e229c07d89bf00a2092217bc1ef0756140c1728aa5004e12243328a29010e150c17b405d86360172091c0e50245139e273863e8a171bc400587ca8a0f13c41678156888f111c3ff42018b1e162c100450584b62aba223c4470f251406199893689ff170c27e410d8306043438643bd8502287a1b8c18b077908561e883bb042a17141b7837103a60812056c36f06e60f42018c0ad006112862508030898f131c0184223844600c227eca3900610fae1f5803086470c8c0184327864e00c20f1c1e3108913d6487803082ef078c0bb408b811600c2279ca4b006102e605c803089b71f84018438b871600c226ac8c10061134652e8030899f229401844cb8d7a00c221bc437006113160f189c6897f1eb401842ed85da00c2259c879006107360e68030849b0934018449d83c6153224dc5410061019e033803083a7074c018406f83c601ba128c1e304a1077e0f181de840b08140184203840600c2036c06d006112562a48030840308040184207840e00c2245c53f006112162a380308317062c0184191832200c20f4c7011006002c3cb41e7809e27420ddc05500d206ec0f381e90b950bfe43d8030839f073c018407380e601c423186810d06192432f82ff0aca0e721bbc5af10f90406080803084c7098c3864169850a0ddc2e585cd0a1610d40b443b58756140c2cf419b833600c21a7c77108f10d0e2e588ff0b9a28441b2838285df01f41a1424f801a1baa10dc52f1245064e17e839c816f150c05b417f849e00c20b1c51f0a6612ec06cc1930061016e0ca826b113100360bf800d05120a0414580310dd20364371875507d60bbc377400d80b605fc34e86ed11c623fc2e689c50b961b8c20e807500620aec10d8701056e0a5c37480d9001a27f203ac0750575016e02d8459006205fc140828b0dd203643718755043a0fac50383b480b71164018817f0b9a172c20e851f00b61b8c15b82970dd203644fe87550b8628e403686ef02720d3c1f281628313284c14c818880b7172c15d82b704560a5c37486e50a3e1164018817f0d3a1bb402d86fd118221ec34a445983e61b9200ac01500610f1e2a28030873b16c4466439392ee13842ab8397073a0e4c22a8459078e12744a0862704210b8e0f78a17044a0b8a00dc33300350b0e1618030831b063401842c9803a004c00d82c8888f002c37e4375909a00c21a3c6f900161fea056c25d07d602b41e6834703a6170c223837306ea081221dc5330b09106622b847884b300e412c89a0880316bc22f85d883e303a401e861b093e067433081f08787032c0628366832f13cc167867f032e0f0a1f6c9ed070503de1d580f687bf0eac2588511059603de13080f685bb0afc24182dc872b0fdc1f6421984322b6209ec15902790e060d282e707b10dae11283d686c710bc23d42e386660f4216cc3f707a5009e0f7848a80470b64013802301f5091e00582e2844328442e789ed13ba0daa0fac5db0b9214d419241978b4e0ecc094c9a302ad044e218836280d313ec4dc404387f2010a01bc3f707a100c639480690ea21b9c3a581970ba2044c3ab81f5006e0a443ab8763006e015427d874d0d5200c409487090cc605f441e81b8806300dc14c829b0eba088438480db0cc600c42e08abd088a24b2110c0550ec616bc3a686a9051618cc4ee83850b9a172c50888a701f210d424d80c308da175423083df029d00de5668709006e198a0cbc1970ec9084e1078055048207ae3d081d4832f1b9c3a581130eae020c38480690ea21d8c39484fb00aa2b3445380f905220304070825d04ca05f44a241759086229a082c1a504c206aa07ec3ab087101a63a581130eae1d34354872901fa1c24319828b00d21d240fa8105057622cc2e688c50462090414a8427086a1d841c1815502e904160f7874b05161d8c3a686a9070e0fb417d82a90b6213942e582b705760a5414989c7048227742e6816b05ae10d4292832880d318cc0f7828b00d21ca207ec7290e961d8c08987570e9a1aa404180db0cc61d940be81f5006e00c414c829b0702112408287590ada115442c854f042611e420e8421071a24ec11081eb072a1d84284826105ce24b453a80fd032d0886272855d048e11a2082c76301b60fe408283d514560b2c1104381843a0d160f783d283eb1d8c3b285af0e961d34354874902ee0a5c0e5899b133a28442e585cd0bae176416b840906ca1574194406983ea1d64034848b068a1704199892c80d31d743a686a900d107d631987290e9a1aa41ed88c50ec205543ae806980b601a20aac3ab03de00ac0438aa4820b0fe41e9843d00870aa4155840107d900de06d8031006e063c0ca868f021212142228042806f10ec0aa875101b600c40be87630e9a1aa43ae84ef020a0fdc04187650b5e0e042e0892d088a0f5c1658037096204c424285d90bae14940fa810903820c721c0c7630b5e1d34354886f0a220b2c1eb841d0bb2175c2928561070211ea082c15501b612543b1875d0eb205f420c83d7059600dc39b887f10de121409c810501e2056c19f8090887710ec06d81dd07a910ee0aa80db155d) (q (ReplayFast.packedGroup 6 0x34c396800b0e72152c27f40df804a1a94397872d00eb0a2403a40d3802218cc39640838e5a1b940058633010502d614d846481670fe4515407385ca009c03940af85b210740da40838e72020c0084097843a004203ec1a3039a05ea01ec2fd036d00963a3803d0f361c140128385105d00f6008803d0e0a0094417879b0016201c44084f280a7030445340418cc6004201ec79b104a034c3a388310e0a0094417803d10621c14012882f0e8e090c1dc84f10dbe0e1400884d10cc60fac116817d0152088c0de403d847600c6297818509e214442c2852f030a024c0e081c50b42025c0d04021850a172a008c2210e4a1c3401081710e32074438f80df09ae16c438786a1002214ac29285350dc600f42e88a130e0e0104385807d0536170401883f703de1c6c3898a9b036e053c2e6805308d900c62e181710e321c5c01883d304b6085203ec1710e32010438583eb0e0e1c94386803d01be284c0e8871f002214d429280210b621c3c35089970bb21134482871b07ee0fc4327825f02aa0452020c70d007a0ef450c403d8e4e074438f80110a6a149429587250e1a00840b8871901be125c26b85b10e1e1a8438385bf0e16010450885cd133a266c1bf807d01e61024205840d0c6e0e7426181e503920bec0cc826f062a0a4438d88f504c9004638688d90e16039c0b887190e1a1c940e8871f01be14440be825d03ee059406086e3092e135c25582cb002200843878a130b92107401b871b0e0e24fc1d480f480431b8c0a0870d0042010439280df03a21c7c26b870f0d4200f412e85bf02fa1c1c39385111426149429a85c7065205b42c082d6807b1c343928021008205c438c81d10e3e037c24b85b10e1e03040fb80f501f60594383893f009a039c0578a13075200f405980b50b5905063868021008210840a140218dc61c3c0e8871f0e1a1c944f684130c2605c406f849709ae16c435082b7004208640a083430e0d074611081d1092a126c38b851f0e1a23642e1870a83a30744060822102e21c6406c84bb0dc60b9438988a70e0d074611084d4836f2aec1bf835d122504fe1fb8a5a81bf1c1c09f80df043e1c340c58707034a05ec0e981d081bf1c1c110821f0e1a06dc06f81d18e1601040e840df82e21c640fb85c107d61a6c06f81710e3209740be8725132e0c8c38f84f10e1e1a841ac823f017e03b42df871b0b6e1c9c20084c90bae08a422d81c10a4a0e0a11fc1710e32043c1768279097d06de10f82210e1a0c8c38f872509e205c438c81f70dc608fc02082b304ba17040be81b7083e066438982610b8608cc38b8031127508fe191871f0e4a15f438786a113da0744508870b0b9614d407381898b5e06242e6829b08d201f420486930ac61752110c70d03e61c1a10fc70d0e462204383870d0e4a1c8c0b887190d4213dc121821f07d6088412e84b302fa1a6c0de80a909aa1c7c111c4f70a5616242d08a590bde0d84187422184b607dc0e983e2843f1c2c38683bd1189084e2d7898283a31c3c0e5872711b2147c4cd832301121c7c4f68213056a090410f81d104ae0abc1bd83ad098d087e2e688d906ca267447f861e84271c3c0e587270b9a23641b2899b0d420a4414a81d103fb23fc508838283ef035406e80570d29074612b80890b7617942de8717077e12140cdc341098d05c6386800b0dc505560e9869a81cb0e64034841f041a0bba018c41d066604fc1b685cd006207dc072872501d601040a1c47708a2039e2df8726806300c4073413f83e61c32072c333083a0d64387872509e2176c2e685c903ea0ce4295864d0ce20394073c3bd0e1503961e684b30dc61c9420e826707d600c4147822d02fa02a40b6847b07420c3402a841f080603e411883db037e118205cc53703a101e606181fc80e706340cd402580e600940aa842d08f60d7c2e44073890e201c41881550e8e01cc41284f10a4a04fc2ed82cb083a10bc46783d6804b121c4038025104a01ce0b8874700e601e434b84b306ea030428188a70fb101e606e84d480e7035426a40258afa20c43a3815502e2084c403807901c213c4012807308ae1e6c3a3863315aa1c9c15d84d101720a0434b821f0f0101e640387c304a6184c3a380f5148603e40608055009a1f6423e836308f61c9c067841d09a202a456b83d680e71d1c3e1847910a211dc393841d01b60f5c1658073148603e402a847c80e71d1c36f80e501ce09743cd817d15aa279c031402590621d1c27888070f8615f40aa8213066a1a0c12986130c920884060807300aa03e4055807910a2033c01282d310de0c0a03cc14308c501ce40987c3106215f43ec83f911c20f5420e807908f611dc039847c84430cd4341893f114e03d423e834f028611e2109c17102aa108447f8477089e204c247874704260304259825d0f3606443198281045a1c9c53c87808427229c31283f90fb105c60b8874683ab039406180f482ab1d1c0aa817183e61e6a0aac79b0e8e05c4393828b057608c450889dd159a123c0aa881303aa20944f68221133a26fc3c080c105b2170415e41d5891e0fdc3a382f706461f6402480550f1505563a3823110620a2c50889dd159a1f0c36f857d07b616cc10981d5063605a42e685cb086a0c94292850d104a0554191814b0fb1084e3a386df133a26fc3c0821301821f642e081ef057a) (ReplayFast.packedGroup 6 0x18cc145873f0d9e0aec115823104822b342e580fd0a3e07bc17f87d103ee015400681ea81fb17342e5841d0a3e0bfc1dd40af8dfa18cc223811b10160fdc145873f015e2a4c20e88c512be014c4108219141603f43e8411b8c660a2c39f84470f661b3c15d88b3118a1734115823104820a5c14a88211416107421a8427046a0e0c2e585f70a1e075428f85f502ca09540fb8271023603fc45387d082cf034c22340e981d217d417e819d02ce06e2198c50305ca10da193c3f701590c761eb83d30e6e0fbc09c400d8522000c12e817d001a0c6602a83188143028454c87428637034c04b83d2843b0fe410e844307a90c6641e8068862b1cdc09c4313821204ca016c00b005908ee20a851904750c3e39f82c9851a21ca11dc373025d08de10c839483cf1c0c0058798831b097c12c82c903c105563b3812383a605ea049c7990b5e1e0c35884f1030a19fc0aa80930f2e13ac29b85c9154e11d44a384250f0e0ca41b383df0cba048c3c74093830a13c40f3867f0a5e24cc11d8093031a168411b839f131e19d44ec85f482e305640ad8170836709840d94105820a0f4a056c0ad0c090c0e08486b885f3035c06886b885ef113410c87f50f1d0bbe159893685c7056c157843e857b122c263415d83de0f9c2cd815d0b3d064e2a7819301110ad6137809082bb09b40444119823205720afc11902bd04d608c8440802304d40084137826e0042099c133002105660ac801082b7056c00842b386260042157c3fd0021019e033801081af035c00840d181a20042036c06d0021041e08380108207040c0084125824a0042085c10b002104260848010855b17442e242ab8ba217a2154c5d10af100962f2802485270efc0124283855a009213bc2af004909d613b802484df15cc01242638ad60092044c0890049097e2de802484b316ec0124257933e0962071c28b01c5094e2da8392848f16bc2ea40198b6600620a5c5b90295086e2dc84e6831b13b410d408d8b66023203ec18d00f90706123802c829305240164161805a1e32009c3d3144217fc1fd8012827b0a0c3d2412d80560f62080c13d002103be1998126819b0e9c01240a381de0f2c1f8406587f6049a030c5af03820a742eb40438086134c03085bd006a0332030c04309a620b403284e1056204ec23580d9136e1e942dd849c806b0d2c01a402d80c200942df80a3100a1ce412981010ee600b42aa816112320f1c00885cd083a0364000825d025a0aec115820684a70184012802d04ae07a40808161118a1ce20fec8d9050214d4292899b133a07f2080c7ff020207a4129855f0ee5094e03082238b7e0092080c061004a04042df877282030a0415b82810ffe00b4030802504ae1e9c3618295052627b447f8a370706284439c4061820201840b08739119604062e8802d0bd215f42248101044508fe02a88a701f202ac230423786b60d7c25842238b0e1dca080c2230a3e172c2e4828b083a0402111c1e9005a095c012800d03d208fc008828b005a095c01287a70d862b3415d82230f96122406084d508fe1ffa111c1e9005a095c11187ff047e004414582370b9908fe25083fd062617040934237804a1e9c361841d0942124a111c1e90a06036425b422184ae009210fc02703de0b941d58503154a199401a82c8843b0fe4130846705520aac22680e108f203e41c6833084330e1c0124215886214e42e441d18aa610ea0e6cae50f3105ce012882d0b7a297a040c82d0102009452a83ad098e167c1368088827304e4008413b831e21c2032c7d709f220b2021c06500861e62032c04309a613ec27284f7027601943cb878705ca0c9c2258665126e009c03bc68701cd019609d84f709ca13ec02184d30f0e1e343cb8375039a0c2c13a853d0cca1e3c03b83ab02e616641d582cb06160d541848357034e0c6409e8251010211c403288fa80ef1e5c185878f004a11541ab82fb00ed07363cb844b0f1a24dc0e88375085207320e8c44b126e1e340b983fd0b86000409e82a5034e08e20e6c5cd0393170c0bb417386ea00442198262827713c43c98043804a000c27d84e509e213dc021813b0fa105c61768491012104ee3d98821004a04ec0e48173004a05c42e082e2839305c43d986cf0c6601d40e580110ef217040938225090a1114036862c827704ec012417383961de209dc7b30396170c3bc4043804a05cc012800309ca010c1ed84f709f6134c09d87b50f3a0c1c1ab80350f7a170c0e5876c82770ac409d87bb0dae00ac03a80d8827711ac28f8a7b064d047e20e821d0b9a0a2c0084043804a000c27b84f109ca13ec26980430f9a203c363880b0f560d4c1728887064e19942a187f900ea009a082c43d0021010e012800309ca13dc27884fb027605c43e8882107f2041403d82f9008618cc34c811f0f72004209dc02500061394269817303920aa409d41c9804a05cc00184fb09a61ed41ba81c912e21db20e4c5c1006a170c3de4173800605240b94167893e059a0dbc57d02a229520d1c59f0b3609b415241a1853a0e0a0b8c793048e1ffa0aac4990a4e12b20a1c72d00161ce20a0c50b0f0d04561a3878e81e708dc262879681cf1e6406fc0eb0e59036e1eb825d059605f409840d381b60042041c6e50106034c396800b0c66010439c40d3804a034c39585870e59034e06f831d04b6)))) (q (q (ReplayFast.packedGroup 6 0x32445c806508ea00e449f847c810f1b943758013001a1bb434e822303fa1ba2032c4330bdd00fe19983fb124900c612c8924804313a42958217078612aa009c02100260c3c018402582861b92010c0130e5a00c4006828b0042088444a87428043004c3a2872d00620a2c3728143001a1a9444a8743013e088c39d872b05761734459822b041e107421a8427052a09240ea8021012a147c07d80c1018e0f5c07f825d06ce0b2c41c8ab48027021c018800d00ca004c11081028027021c00689fb0062021c0098065024e00fc2d8808901de009201fc087001a00c4145801309e2019404d812705760904118806b056e0a444ee89ed004a153c0448497007e20fc2618383035e1e82012c131010e00c401280810526057419981b102fe0462093c00d02071eec36b82230efa13041188241051601ac15b85cb052a14944ee83828137003414586ed0d3a088c03586e9142209fc4cd89dd07d90196006828b1129004e0188087001a0e140098aa700c9020612f812880cb04c40188087070a2954416809f00261c0c044838103ee040c12e81ef0366078c11d839a80272954018808702620034416809f1022004c24b80810a9e098c032821b0fad01960f783ab01360192040c0ef010101961888065087103be141827701220eb40db80cd030d026e06680ef01350206012825f04b20a4c52f819b024d004e0988a55010e20b404f8173011206cc1c081f7002609dc14182ed01020242009c131004a09640ae801282cf098411c414d8ed21ab41c1406b886a01aa098c08702c22aa401840b984de068a043c00d0062021c1108166810f003401886eb026205843cc84f10d6205bc04f878f010e107421a842701720eac0ea85f706ce13ac04d81ef0871026e13e83ab029a0464066809b036e098c097822502cb12141bc40b9801a1e6427886eb006204c40b0816f013e1e3c04384270d621e1c0c98055030a14dc0e28079096216841c7409f84320fdc18882590195021e0b7800d00621bac0988161017205940c981ef075609f421c814d019a046404f81b704c602241128087065506de15e817f025d064e018800d0dd604c40b0816f0f1e1e640b28787037205740c9818704be09641a0812e830f009412f825904ee06da0aec293019a0bb40ae848b030d06e63c3805307a506de2638187890a04ba0b2c33307f605920b7c00d0062059e3cb852b0042056e1118766826310cc06488c30f1e08643c186b1032e1e1c1f488c30f1e02f607a80e107e102ae2f7800c80b30a143b34031801a00c439689fb00621b943a28143012e034c00680bd01b61d0a018c031001a27ec0554031801a04c427880ab030a14dc018822102ce025c02c83ab04fa05640ad809104de05bc0c340598dd600c40b380970a6e06143c3863b0112034c16c830700b201a20b3c2210a6e13c40c281610c7602240b387870756061e130859d04560b520b3c537030a251a018c0f300621e5a098c0ab03ce1c0c0b0809701a60d14081c00d039a1f5a05ec221012e034c1e9804d03de0f940ac815b011e0ad426340ab801a040c055813102c2025c06983d3009a0f5c12e81ef02b2056c165873702fa0dc4048813710de02f414181a704c904c61dc800b0dda1a74098810902b2056c048820904461ba414082b705760a54120832e82630abc159812984b2049a057c0d7045902ae081800d025208840558161012e034c1e98131015e0132055c2210772059c0558787075604240ac815b012209bc26382bd090a032e12f812e8157032c0c386eb0f061ac402a819701f2229c21880ab0a0d032e11080cb0f0e0eac0db815902b60bb4048826f098e167428f851104c106de0b383b90211032e27886eb0f061ac416788ad018a032c4a385350a0d068e141802482cf0abc159816584b204ba098c097044209f41d581ef02b2056c21c8091019a09bc15e84c7090a24da094c00d020613c43cb812902c2025c06983d704ba0b2c0be8a5882531bac3c186b1020a05f4085c2230ece043412e410984460002082c4f10a561724212841d0b4211d433f83b9026214842e5837d07820c94239864d051e099c000815902b603ec4ec8091009e082416b410383ce040c0b081b7012e034c1e9804d03de02be1f2815902b6023c0574103801a079c0b0809701a609741eb882d14ca05f41a640ed8b4e0ecc5598128819f145c190400d801a1e4a026c0d30636025c1eb81ef06290036006828911961cfa006c44710461bf40068167096609740be8191045a03b4054873f07721b3c410891f048624ac46282810ef2042405f81bd01c2088c026804f01ea0ebc30980ce81db111c0068167096609740c8857d01da04141dd83d51442107411285c111b61de2076c6fd0206111c0068167096609740c8822d015205f439f83b90d9e03b418683f91016042c43480e101f203d4521804d019e1854309816505021de411183af10fd059632c82b70b9a0aec107842d06020e8420c410b82ce111c3d9810902161de414088d90b9a23fc1b282a3083a14241b540ed8dfa1cfc41187d108060f6c07680bf0212107c3bc823104820a0408dc99d047d040e223800d02ce12cc12e8191045a05f437e873f012e0c6c1eb800f03de1cdc3d283690fa20c7409b81390c62040c0ad8821015f024417681a2801b111c05787790dfa) (q (ReplayFast.packedGroup 6 0x204127800f04ce11d400381e900420b2c16787870756005c2e4841d0b861704097806d02c9005e00680050076000c0e087830d62093c27884750042005c004800f0102147c254805700a20acc15785c1025d015e0c582ff1206048a028c2f900cd0086278867f01da275c0ab4017800600140e0800900761e0c0078267000e07a40408017090a122c2e1812e802f02040048101000600140e0803b0f06003c133800703d209340e78203024a0a9c13d4007801a11d427888950a5617242d08425000d003e002824f001a00ec27880030b5e19fc0e086b10f0600243b38475004207a40288001083a0acc15785c90bb6173449c8197025e055c3c384a50952018400b800f00b223e423985f500c5005e35887830b5e0984185830906ae1e3c0cc82fb0cfa005c4824051800a000c0e0802103d2003401d84f1049e16bc3b387830d62002423a867f02020824028878700ae17242d08065092e12ac0e183c10bea0a7c07d804f046901960d382a502cd015e00280030382003401d87830d62093c27885af0cfe11d4028878700120404104802103d21d9c040851f0a4a015c24b81c302ae12a402c84730bea10441d880638b5a09a4445845d08b608d40f88a4280b3001400684f10b5e06740f28987002e0ec414f833a80af0eac130817080a3141c026c0c5114d0086002800303821e0c006803b09e2093c2d787670d6211d433f800901020414109852b0302172421280210782129c14f80f501f6070c02784cc8053064406b825c800f02040148081000a003431a83350932154c28a8007038d00ee0028003013d003e461803908e60ca41f040098006001412781c10e5a000c0b08433000a03240e086b10f0616bc00684f100ca230c2e481e90f1e149429a867f032e24e405383c90f0e0d9c19484730596197446980f6800700140a8800903de0fdc002800d0006025c04080d304ba0f5c026817d03220b2c080886f05ea023c1a4834b0559002618d8003800a000c02883f7049e002403d800e801300142d7800d0516257c5668a11130a01ac4f689dd136a0a6c01d846905ae0754004860b1311003e001800500a2093c00684f10d620fdc3c781ef0f0e015403c808d01b61e5c183808100ae01641f580c70d72035400783d713620d64165841f00d20c5c04c820d04960e8c336863c80af000c0028051049e003427886b107ee1e3c0f7878700aa01e403589dd00ae0f5c12e82cb02fa17dc0314057800a01440f7824f0182015a046c055001a13c400284970296217454e855d033a0b4c1c782cd07fe116c046405180a201ee20e83fb0666047c0da89370b821d9a028c003000a003404080bf00a20a2c4af8acd0b9627b403589dd1422261415d829b0a3e08ac17f814c80a302040018005049e16bc00683d300a2030405f80db0f061ac405680590ece27b403589dd00f6038449f829f070503862d7829d141d01ee3cb86b10f0616bc03d82e7148a1e3c2a7845f0bae24fc0d040518006001412783d300a2030402b895f00a61db202bc0570005036e00680e1012e036a070c00d0a56001400180e103de22542e4824f0516047402b40e1801a14ac095800d112a038402880ad87a217042e1822480a302041e980dd0712062c0e9808107a202b439b82048007001400680510e5a000c29585cb0b920a2c20e80db81a6036a070c31b00b30a2c02c40bf87d60e22033c1390266019c181408f839e0cfc15380f104f5014602881ef0e5a0c6c145800501020aec15b822b052e03f43954051801a1d1439984ef000a1a94397874301021b94396811f01de023c18381cb0e560fac06381f70d2209741eb800f02fa1cdc1ac82290a4a014408782790715014605f813701c20a2c56680f900a20622063c18b065a0e040e98200811f1d0c3a28733001a1cb408f808101de1cec24b826d0296153c06380ff0e56023c081822b05da0aec14581590099023e040851f011e172c1458ae08207165c1ee859881ff161c00240c7800a020418d83d305160aec4af81f70b9608ac063872a81df02041fb83d1064e0eec051873703160bb410340cf83ee1ae2063c51f05fd02c6002809f83821cb2043c321019e06ac11382a8810300340028151010e020404f87870592003429b84ef02c202be069825d02fa08a2043c00d0592021c0408161012707bc18d408181020ee4002800d010e002c0498142813f27ec00640878d0e00344fd80e68103093c002405f86c6214421781b50bee229c49f80f5037e172429a83a10ce6180c310805f024202c4207403184be00c202bc8a70f0d008e0fb825c8027034405740058026020c04f80050c66004a002c087013e002c0b08013001a020427889fb136a034c12e84b302fa064402b80a90446031c0118005057e0cdc19e8062804713c44da800b004614ac292853501de0aec15b8a1111fe08c423e89cd070503be00584f1004614d4292852b0502171c3be876d08f611dc0b6821d08fa113c3ba40c784ba05f400684f1061a0154034841f0a0a03e40cc820d0482100c070826507b60a4411f82b7037e10742e387e507ad008e10585c9096212b421684990906008a040c00b02c2034c12e82230efe004c06387d711b610741eb82df0101031e140830d0a0a0aec201823104820f6c08d409f8026026e073891902b50256217847b0bb6) (ReplayFast.packedGroup 6 0x93c0a8872d01be1a1c001c0d9000605d43c3404d87e6013416c400586b60a3449089dd0bee001202bc25d0182021c2e4404f800e01542ab883f05fa137c02786d9028e08441c84037806e1bb2027c007074a169c10d404d818206a2023c1530b9100ae003843312920ddc2e481450a4614c4064811104ad003e05980c107f210bc312400d80ae0de2005c0d900b20204063806100f60b1a003c0070016079c402400b8016003400381610866003c01581e903ae03640378011886617240558852801f001c0058025001a04d40af8108801b001c0b0824f086603242e485cd051a0364055400b801a001c0b08025001e00ac0f480110016019a008c007005607a4008801f83da056a007c00702c2039c214800b01b61732006c0070292058412787830d62007c027800d028213ec02a800f03d2144c00880f3090207e40e889e5084a01342394011800e058406c825d011204340d28154801f13ec2d7804700be06ec0cc823304720bec2a780350bae0b2c148809502fa0c62006c5af000e0584127804f02921ac43c1830d002207a427b851301221724212800d03da03cc0fd865103a2156c19c83290ce2003c038839e801b03d4003816101b2003401d809510d60452008c05b01ea001c027805f075601940538101014605dc036808d034a0b9c06381db003a08ec2c68011082e0b8a051c05b01ea001c2e685cb083a147c00080c700d901ee03d819100c1024628f853301fd022600982f8810f02ac2e6407f81a200ea037c0c1007501b600381490d7201042e182b309b1013e03f872c80830344189402b808e022411080b70319003607b800d01fd00460378091020e004200fc00702c209cc48b851f005603fc00f402b8d0e0a24073401f800e058413980f701b2007c0f480af01ce1e1c1cb89d4801b03d404340078056001c3df86ed057e0b0402780410f3a0034502872e806f0afc16080350f3900ae00387bf0dda00dc07e802a806f03dc00487830f760a2c462872e80570afc160802b0f3a1cbc01ac4fb140900363da87430f6a05e2003c007009e00d400687990e8a20b41c280a2801b097c04681a500da013c0068259034a02340bd825f003a02fc1998037024a09d411181de8147034c090406d89ea008a01ac007009e00d43cc8745105a03844624035800e00d2033c0db118900d6035804f006a003412f806704b20ccc097406b81ba01a2033c3d704b202fa006c04101060084006403581b2097c12c8023817e04bc0368062802f008c3964007806a01ac04681a502f6019c07e80a3051a173400b841d03b6076400382a90249028e067801680cf069404682ab001202c403e84f500ce0aa400e812507f6105c1fb80a3014a0242035c03500d603f400b80cf0142035608b8796819f034c04b80ec802f005c0e588810ef901ae1f5803b00d3035406740678042010608280f101ea048c06c813d0a32127201ac03501ee011c04681a505b605ec0208103054a170c0ef403581ee01ac07e8151049e011c2d78129006a0a342e685cb083a147c1dd80ef00ce0fdc0be80eb060e08cc0f081990a9e01a42eb8787052e1db201ac047006a03dc1dc80d3012e0b64076830702ee0d5c2378407025d04a639681cb03ee1cac08f80ec81fb05440418687001901ae023806b006a014409180fd025e106c1a88415143a21a2035c06b011e0252001c331000500d601a8002824f087c00140438086000a092c12d0005048e09d80028243291c00140b38166000a039c073000501f603e800281b30364001411d876a000a08dc4db000504662658002802b0054001410f82c6000a02dc05b000504162358002800b001416e40b7816e000a013c0270005040e246800281ff0b0c00140fd8cca000a015c02b000503de191800281eb09ac00140f18562000a023c047000503be182800281db2af400140eb83ba000a072c00502d5022e045800281c30edc00140db863e000a06bca3d0005031e2028002818b2a5400140bf85d6000a058c4cf000502be4f98002815b10dc00140ab9152000a053c44b0005027e00282a2813314f400140958972000a047c195000502360c780028103140c001407b85d2000a03cc543000501b624a800280d70bc40014067896a000a031c4bb0005018625e800280bf0dd40014059878e000a02bc2e1000501461728002809f000c0238089006a0632020c003008e28f201dc4d50005008631987970c6610bc45a8786802f1d9c0f68796801b07cc0754009800603640204007827e000a002c4a3000700140a880030f06001a001c0030c660022003c005049e1cb40068003001210bc1b185c90bb60d7c0068003000a002447184f1085e02ac040805f0bee11ec4da84230b02030c239818101ca001a004c00502a2005c16282bf001a00240b080d304ba1cbc0be84f1095d005e00b800d0012058401d84f1015d005e01080050076093c0028003136a013c2e3885908ee114400b82991519013e002800d000626d44c28a11138a114a01dc0830005008606f8002802f003400280030b9214d42c085db03ea0e0c30e8a43147624fa007c62b05ae013c12289e08013002400283b90382000c00680e70f0602541274009877202c2003c003000a06b44ea8451123a11f2001c005000607043cc800302c2001400181c10d621e0c006803b0012))) (q (q (ReplayFast.packedGroup 5 0x1244618115043229b41fa400d82c210cc37580c9000a230c08a821907d202f2001c0070f2e00140058221001e0584001800d0282012417b80b90202096400b843f05720eb431483f4802f0abc177400d800a005c1d58081044204742ca826304de094404e801b126e0acc006401b819a0b8a007c0070f2e1e6437580050016049c0248787046e1e3c17e872d006a0b2c007801780f20264065400f800a018c12d808d011e097c35c83d704b2006a005c0770007002c002800302c2060c0ad40038f2e1bac001872c80171e5c004800a800b001400e800f0142003c00e800501a9003e0038005003a003c127802d004203644a4828b05760a5c2e5822b04861cac28f82ff002d008614582bb0b960adc115851f052e1df41f5803b05fe01a2007c01d000a093c3c186b10f2e1cb40078161000e0544015825306c5003e0038797001e25dc226802100a2009c0f78073002a14041dd4021800e054426e86b10b6a01243c38395009e1e3a007c0070f2e155c2b68021001e1e3a00ec005003a00a405d8025000a007401481f30e8500a63cb872d01e60096003815109ba155c21d401d800e00140a885b5001205840a481e90d62155c26e82ab048e113406c802501be0974086808900ae1d9c328807d0b8210742e1810f020200741b4843e800b001c12781510b6a15f4002816102921e0c358802509ca00a406484330306214c49f80390b920f141468113013e169c2ae82470986175c0a2819f054100a60028025049e00a40a08053000e00140128151029201340b0824f00161394014814103760674023841d0f061ac412e80c502fa02a40198177009619ec2fa403382a2010408082a7063100a60028149001602040148089011a031c05380d70a3e00740e485ca8053001c00281490f06058401286b1049e002c10a80c5015200a43b38177010a1044490867b08e500a62e180a70b8224da005c16101b2016403f803b0052002c086808900c60bcc019876703a60d2408c404d800a05240b0824f02a2009406f8687117203242158141059602040564005800a093c02d8127009a0a242e5853900be2a6456689dd057626d439780b480bf001c0a882d1051224842e6811f077216d406982d903e600f6003872f0e6600f439d404d800a093c02d812700120164145895f057608ac01d80c100d603ec17f872b00aa1db2002c00702a2093c02d812700920ee43c384e30e5a015402f8047083a01343c782fd153a053c165800501a60f5a02fc0070e5a054402d824f024e1e1c02480d900b200ec003805509c6018c16583cf153a01343c7405b849e016c31989b5001207cc397807480b7) (ReplayFast.packedGroup 4 0x1d1402482371022015402182cb1539002600080030e0600b400c877f12320022000c00b000600b437281f3001a000c005802d01b6001406c8011044609742e686e500261074000807d02010046001802d01b6214c0b0400d8006002c01680db04e60582005c003001a1164003800d0016000c2d88009001e1bc427186e5000a012411b86f905fa036c4ee86ed118a0392006c0030022003414388cb057608bc11e89b513ba1cbc00c872b005e267402e400d800e0014005800f009208dc00180110b620a2c15d8acd136a083c16880190036005c01b85f700aa090400688a6802f001c14589dd0e5e1cac39d827f036a23640718435002d006e00382d100060a2c2d882bb159a083c4ee89b5000a1e74399876d0f9a0e142fb824104fe06d40ea8169046a10d42fa81ff033a130a00cc0050445005e00c809e8023000c004800b012e0a2404980d305b20ee449088cb000e0b442d8803d0b99002e0058633000500363d080f9018608d430c80e88017000c00482891196020a001c00b001a045c001400b8dd6002c0b0800d01920364008400b800e036400580030afa001400780450116046c12f8936801f03640288027002a008a006c003000a007c002800901b2042c0b0400b800a026a001c0070dd6001400781610016000c0648433001a)) (q (ReplayFast.packedGroup 1 0x7cc3a24005800a00043818003005a001c0588030800f002400180010e0600b40fb8007002a00fc1eb4007800e00140008703000600b4004800f0fae) (ReplayFast.packedGroup 0 0x18001000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2460369 : (runProg 6 (evenMask 217) (s2460369,get4 s2460369 0) p2460369).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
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
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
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
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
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
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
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
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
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
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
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
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h16 h44 h58 h62 h64 h90 h91 h92 h94 h122 h125 h188
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u27 := (R u91 Z1341 91)
  have u28 := (R u92 Z1394 92)
  have u96 := (R u92 (R u91 (R u90 Z1421 90) 91) 92)
  have u84 := (R u92 (R u91 (R u90 Z1422 90) 91) 92)
  have u76 := (R u92 (R u91 (R u90 Z1423 90) 91) 92)
  have u124 := (R u92 (R u91 (R u90 Z1424 90) 91) 92)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u126 := (R u62 Z3158 62)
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
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2460369 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4135,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z1124 u94 94),(R (R Z2273 u76 76) u124 124),Z3328⟩,⟨(R u71 Z320 71),(R u62 Z1504 62),Z2473,Z3753⟩,⟨(R Z625 u5 5),Z1788,Z2679,(R Z3956 u76 76)⟩,⟨Z868,(R u37 (R u7 Z1973 7) 37),Z2869,Z4064⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4154,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u71 Z1169 71),(R u62 Z2332 62),Z3443⟩,⟨(R u71 Z367 71),(R Z1574 u27 27),(R u57 Z2506 57),Z3897⟩,⟨(R (R Z674 u16 16) u142 142),Z1854,Z2754,Z3975⟩,⟨(R Z943 u27 27),Z2034,(R u57 Z2920 57),Z4082⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1199,Z2368,Z3555⟩,⟨Z440,(R u37 (R u1 Z1672 1) 37),(R Z2615 u179 179),Z3920⟩,⟨(R u7 Z722 7),(R u37 Z1885 37),Z2786,(R Z3994 u84 84)⟩,⟨Z1028,Z2135,(R u125 (R u121 Z3149 121) 125),(R Z4098 u124 124)⟩⟩,⟨⟨Z287,(R u92 (R u91 Z1375 91) 92),Z2404,Z3647⟩,⟨Z493,Z1750,Z2654,Z3938⟩,⟨(R (R Z809 u76 76) u96 96),(R u37 Z1910 37),Z2824,Z4013⟩,⟨(R Z1075 u69 69),(R (R Z2191 u44 44) u171 171),(R u125 Z3251 125),Z4117⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4140,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1129,(R u37 Z2278 37),Z3384⟩,⟨(R u71 Z328 71),(R u62 Z1515 62),Z2479,Z3810⟩,⟨Z631,Z1814,Z2700,Z3961⟩,⟨(R Z889 u26 26),(R u101 (R u71 Z1999 71) 101),(R (R Z2885 u64 64) u184 184),(R Z4068 u96 96)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4159 u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1177,(R u62 Z2341 62),Z3489⟩,⟨Z387,(R u91 Z1591 91),Z2560,Z3901⟩,⟨Z683,Z1865,(R u62 Z2762 62),(R Z3980 u84 84)⟩,⟨(R Z966 u84 84),Z2053,(R u57 Z2927 57),Z4086⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1205,(R Z2379 u126 126),Z3599⟩,⟨Z453,(R u101 (R u65 Z1698 65) 101),(R (R Z2641 u113 113) u123 123),Z3924⟩,⟨(R u71 Z736 71),(R u101 Z1891 101),Z2798,Z4001⟩,⟨(R Z1046 u5 5),(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64) u190 190),Z4104⟩⟩,⟨⟨Z291,Z1448,Z2414,Z3665⟩,⟨(R Z519 u27 27),Z1754,Z2658,(R Z3944 u76 76)⟩,⟨(R u1 Z819 1),(R u101 Z1932 101),Z2833,Z4051⟩,⟨Z1089,Z2205,(R (R (R Z3312 u96 96) u124 124) u126 126),Z4121⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4144 u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u7 Z1139 7),(R (R Z2299 u61 61) u173 173),Z3390⟩,⟨(R u71 (R Z333 u69 69) 71),Z1553,Z2484,Z3823⟩,⟨Z641,(R (R Z1839 u44 44) u164 164),(R u37 Z2712 37),Z3967⟩,⟨(R u90 Z907 90),Z2023,Z2896,(R Z4072 u96 96)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4166 u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1187,(R u62 Z2346 62),Z3517⟩,⟨(R u1 Z398 1),(R Z1603 u96 96),(R (R Z2567 u58 58) u178 178),(R Z3909 u96 96)⟩,⟨(R Z699 u94 94),Z1869,(R u62 Z2767 62),(R Z3986 u84 84)⟩,⟨Z982,(R u57 Z2070 57),(R u57 Z3001 57),Z4090⟩⟩,⟨⟨Z159,(R (R Z1229 u84 84) u96 96),Z2385,Z3610⟩,⟨(R u90 Z472 90),Z1727,(R (R Z2646 u113 113) u123 123),Z3928⟩,⟨(R u71 Z745 71),(R u101 Z1898 101),Z2807,Z4005⟩,⟨Z1053,(R (R Z2164 u105 105) u122 122),Z3211,Z4108⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z1472 u61 61) u157 157),Z2434,Z3689⟩,⟨(R Z541 u76 76),Z1758,Z2662,(R Z3948 u76 76)⟩,⟨(R u1 Z830 1),(R u101 Z1938 101),Z2839,Z4055⟩,⟨(R Z1098 u150 150),(R (R Z2219 u105 105) u123 123),Z3318,Z4125⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4149,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u7 Z1149 7),(R u101 Z2317 101),Z3425⟩,⟨(R u7 Z344 7),Z1562,(R u57 Z2493 57),Z3866⟩,⟨Z652,Z1846,(R u125 (R u101 Z2734 101) 125),Z3971⟩,⟨Z917,Z2029,Z2908,(R (R Z4076 u96 96) u124 124)⟩⟩,⟨⟨Z88,Z1194,Z2356,Z3525⟩,⟨(R u65 Z415 65),(R (R (R (R Z1631 u16 16) u28 28) u64 64) u160 160),(R (R Z2591 u113 113) u122 122),Z3914⟩,⟨(R Z704 u94 94),(R u37 Z1879 37),(R u62 Z2773 62),(R Z3990 u84 84)⟩,⟨(R (R Z994 u28 28) u148 148),Z2117,(R u57 Z3013 57),Z4094⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z1256 u26 26) u27 27),Z2392,Z3633⟩,⟨Z484,Z1734,Z2650,Z3932⟩,⟨Z788,Z1905,Z2813,Z4009⟩,⟨Z1060,(R Z2169 u122 122),(R (R (R Z3234 u61 61) u64 64) u191 191),Z4113⟩⟩,⟨⟨(R u7 Z315 7),(R u125 Z1493 125),(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),Z3694⟩,⟨(R (R (R (R Z571 u16 16) u28 28) u44 44) u140 140),Z1763,Z2666,(R Z3952 u76 76)⟩,⟨(R u65 Z849 65),Z1957,Z2856,Z4059⟩,⟨Z1112,Z2251,Z3323,Z4131⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4136,(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z1126 u94 94),(R (R Z2274 u76 76) u124 124),Z3373⟩,⟨(R u71 Z321 71),(R u62 Z1509 62),Z2475,Z3754⟩,⟨Z626,Z1791,Z2685,(R (R Z3957 u76 76) u124 124)⟩,⟨Z876,(R u37 (R u7 Z1974 7) 37),(R (R Z2880 u64 64) u184 184),(R Z4065 u96 96)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4155 u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u71 Z1171 71),Z2333,Z3446⟩,⟨(R u71 Z368 71),(R Z1578 u27 27),Z2541,Z3898⟩,⟨Z679,Z1855,(R u62 Z2755 62),Z3976⟩,⟨(R u91 Z954 91),Z2035,(R u57 Z2921 57),Z4083⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1200,Z2370,Z3557⟩,⟨Z441,(R u37 (R u1 Z1677 1) 37),(R Z2616 u179 179),Z3921⟩,⟨(R u7 Z723 7),(R u37 (R Z1888 u5 5) 37),Z2791,(R Z3995 u84 84)⟩,⟨Z1034,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u125 (R u121 Z3150 121) 125),Z4101⟩⟩,⟨⟨Z288,(R u91 Z1384 91),Z2408,Z3651⟩,⟨Z494,Z1751,Z2655,(R Z3939 u76 76)⟩,⟨(R (R Z810 u76 76) u96 96),(R u37 Z1911 37),Z2829,(R Z4014 u124 124)⟩,⟨Z1076,(R (R Z2192 u44 44) u171 171),(R u125 Z3253 125),Z4118⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4141,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u7 Z1132 7),(R u37 Z2281 37),Z3385⟩,⟨(R u71 Z330 71),(R u62 Z1516 62),Z2480,Z3816⟩,⟨Z632,Z1817,(R u37 Z2703 37),Z3964⟩,⟨(R u90 Z895 90),(R u101 (R u71 Z2000 71) 101),Z2886,(R Z4069 u96 96)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4161,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1182,Z2342,Z3500⟩,⟨(R u1 Z389 1),(R u91 Z1592 91),(R (R Z2562 u58 58) u178 178),Z3902⟩,⟨Z687,Z1866,(R u62 Z2764 62),(R Z3983 u84 84)⟩,⟨Z971,Z2054,(R u57 Z2928 57),Z4087⟩⟩,⟨⟨Z141,Z1206,(R Z2381 u126 126),Z3602⟩,⟨Z455,Z1712,(R (R Z2642 u113 113) u123 123),Z3925⟩,⟨(R u71 Z739 71),(R u101 Z1892 101),(R Z2800 u126 126),(R Z4002 u96 96)⟩,⟨(R Z1047 u5 5),Z2154,(R (R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64) u190 190),Z4105⟩⟩,⟨⟨Z292,(R (R Z1469 u61 61) u157 157),Z2415,Z3666⟩,⟨(R u91 Z531 91),Z1755,Z2659,(R (R Z3945 u76 76) u96 96)⟩,⟨(R u1 Z823 1),(R u101 Z1933 101),Z2834,Z4052⟩,⟨Z1091,Z2214,(R (R (R Z3313 u96 96) u124 124) u126 126),Z4122⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4146,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u7 Z1143 7),(R u101 Z2304 101),Z3415⟩,⟨Z334,Z1555,Z2485,Z3824⟩,⟨Z644,(R (R Z1842 u44 44) u164 164),(R u37 Z2716 37),Z3968⟩,⟨(R u90 Z908 90),Z2025,Z2903,(R Z4073 u96 96)⟩⟩,⟨⟨(R u65 Z68 65),Z1189,(R u62 Z2348 62),Z3519⟩,⟨(R u1 Z401 1),Z1608,Z2583,(R Z3910 u96 96)⟩,⟨(R Z701 u94 94),Z1870,(R u62 Z2768 62),(R Z3987 u84 84)⟩,⟨Z989,(R u57 Z2074 57),(R u57 Z3002 57),Z4091⟩⟩,⟨⟨Z160,(R (R Z1233 u84 84) u96 96),Z2386,Z3611⟩,⟨Z473,Z1728,Z2647,Z3929⟩,⟨(R u71 Z746 71),(R u101 Z1899 101),Z2808,Z4006⟩,⟨Z1054,(R (R Z2166 u105 105) u122 122),Z3231,Z4109⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z1473 u61 61) u157 157),Z2435,Z3690⟩,⟨Z548,Z1760,Z2663,(R Z3949 u76 76)⟩,⟨(R Z833 u145 145),(R u101 Z1939 101),Z2841,Z4056⟩,⟨Z1103,(R (R Z2220 u105 105) u123 123),Z3319,(R Z4126 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4150 u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u71 Z1161 71),(R u125 (R u101 Z2322 101) 125),Z3427⟩,⟨(R u71 Z362 71),Z1563,(R u57 Z2497 57),Z3868⟩,⟨Z659,Z1847,(R u125 (R u101 Z2740 101) 125),Z3972⟩,⟨Z918,Z2030,Z2909,(R Z4078 u96 96)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1195,Z2359,Z3545⟩,⟨(R u65 Z418 65),(R (R (R (R Z1632 u16 16) u28 28) u64 64) u160 160),(R (R Z2592 u113 113) u122 122),Z3916⟩,⟨Z705,(R u37 Z1880 37),Z2776,(R Z3991 u84 84)⟩,⟨(R (R Z995 u28 28) u148 148),Z2122,(R u125 (R u121 Z3142 121) 125),Z4095⟩⟩,⟨⟨Z247,(R u92 (R u90 Z1328 90) 92),Z2394,Z3635⟩,⟨(R u90 Z485 90),Z1735,Z2651,(R Z3933 u124 124)⟩,⟨Z799,(R u37 Z1906 37),Z2815,Z4010⟩,⟨Z1067,Z2170,(R (R (R Z3235 u61 61) u64 64) u191 191),Z4114⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z1494 u89 89) u94 94),(R (R (R (R Z2461 u16 16) u44 44) u64 64) u176 176),Z3696⟩,⟨(R (R (R (R Z572 u16 16) u28 28) u44 44) u140 140),Z1765,Z2667,(R Z3953 u76 76)⟩,⟨(R (R Z859 u89 89) u113 113),Z1958,Z2858,Z4060⟩,⟨Z1114,Z2254,Z3324,Z4132⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4137 u124 124),(R u1 Z7 1),(R u1 Z7 1)⟩,(R Z1127 u94 94),(R (R Z2275 u76 76) u124 124),Z3380⟩,⟨(R u71 Z322 71),(R u62 Z1510 62),Z2477,Z3756⟩,⟨Z628,Z1799,(R (R Z2697 u84 84) u124 124),(R Z3959 u76 76)⟩,⟨Z877,(R u101 (R u71 Z1988 71) 101),(R (R Z2881 u64 64) u184 184),(R Z4066 u96 96)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4157,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u71 Z1172 71),(R u62 Z2335 62),Z3449⟩,⟨(R u71 Z369 71),(R Z1579 u27 27),Z2547,(R Z3899 u84 84)⟩,⟨Z680,Z1858,(R u62 Z2758 62),(R Z3977 u124 124)⟩,⟨(R u91 Z958 91),Z2049,(R u57 Z2922 57),Z4084⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1201,Z2373,Z3559⟩,⟨Z444,(R u37 (R u1 Z1678 1) 37),(R Z2618 u179 179),Z3922⟩,⟨(R u7 Z725 7),(R u101 Z1889 101),Z2792,(R (R Z3996 u84 84) u124 124)⟩,⟨Z1041,(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R u125 Z3155 125) u126 126),Z4102⟩⟩,⟨⟨Z289,(R (R u91 (R Z1393 u89 89) 91) u123 123),Z2409,Z3661⟩,⟨Z497,Z1752,Z2656,(R (R Z3940 u76 76) u84 84)⟩,⟨Z811,(R u37 Z1913 37),Z2830,Z4016⟩,⟨Z1083,(R (R Z2193 u44 44) u171 171),(R Z3262 u123 123),Z4119⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4142,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u7 Z1135 7),(R u37 Z2285 37),Z3386⟩,⟨(R u71 Z331 71),(R u62 Z1520 62),Z2482,Z3820⟩,⟨Z635,Z1818,(R u37 Z2706 37),(R Z3965 u96 96)⟩,⟨Z897,Z2011,Z2887,(R Z4070 u96 96)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4162 u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1183,(R u62 Z2343 62),Z3501⟩,⟨(R u1 Z395 1),(R u91 Z1597 91),(R (R Z2563 u58 58) u178 178),Z3907⟩,⟨Z689,Z1867,Z2765,(R (R Z3984 u84 84) u96 96)⟩,⟨Z973,Z2057,(R (R (R (R u57 Z2929 57) u58 58) u61 61) u185 185),Z4088⟩⟩,⟨⟨Z155,Z1212,Z2382,Z3604⟩,⟨(R Z461 u26 26),Z1724,(R Z2643 u113 113),Z3926⟩,⟨(R u71 Z740 71),(R u101 Z1895 101),(R Z2803 u126 126),Z4003⟩,⟨Z1050,Z2156,(R (R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64) u190 190),Z4106⟩⟩,⟨⟨Z293,(R (R Z1470 u61 61) u157 157),Z2418,Z3668⟩,⟨(R u91 Z535 91),Z1756,Z2660,(R Z3946 u76 76)⟩,⟨(R u1 Z825 1),(R u101 Z1936 101),Z2836,Z4053⟩,⟨Z1094,(R (R Z2217 u105 105) u123 123),(R (R (R Z3316 u96 96) u124 124) u126 126),Z4123⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4147,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u7 Z1146 7),(R u125 (R u101 Z2310 101) 125),Z3417⟩,⟨(R u7 Z340 7),Z1556,Z2487,Z3825⟩,⟨(R Z647 u69 69),(R (R Z1843 u44 44) u164 164),(R (R Z2722 u61 61) u181 181),Z3969⟩,⟨(R u90 Z910 90),Z2026,Z2906,(R Z4074 u96 96)⟩⟩,⟨⟨(R u65 Z70 65),Z1191,(R u62 Z2349 62),Z3522⟩,⟨(R u1 Z402 1),(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R Z2588 u113 113) u122 122),Z3912⟩,⟨(R Z702 u94 94),(R u37 Z1873 37),(R u62 Z2770 62),(R Z3988 u84 84)⟩,⟨(R (R Z991 u28 28) u148 148),(R u57 Z2076 57),(R u57 Z3010 57),Z4092⟩⟩,⟨⟨Z161,(R u57 Z1253 57),Z2388,Z3613⟩,⟨(R u90 Z476 90),Z1729,Z2648,Z3930⟩,⟨(R u71 Z749 71),(R u101 Z1901 101),Z2810,Z4007⟩,⟨Z1056,(R (R Z2167 u105 105) u122 122),(R (R (R Z3232 u61 61) u64 64) u191 191),Z4110⟩⟩,⟨⟨(R u7 Z306 7),(R u125 Z1488 125),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3691⟩,⟨(R (R (R (R Z569 u16 16) u28 28) u44 44) u140 140),Z1761,Z2664,(R Z3950 u76 76)⟩,⟨(R u65 Z840 65),(R u101 Z1940 101),Z2850,Z4057⟩,⟨Z1105,(R (R Z2222 u105 105) u123 123),Z3321,(R Z4127 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4152,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u71 Z1163 71),Z2329,Z3430⟩,⟨(R u71 Z363 71),Z1568,(R u57 Z2499 57),(R Z3895 u76 76)⟩,⟨Z671,Z1849,(R u101 Z2742 101),Z3973⟩,⟨Z921,Z2031,Z2910,Z4079⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1196,Z2362,Z3550⟩,⟨(R u65 Z424 65),Z1659,(R Z2593 u122 122),Z3918⟩,⟨(R u7 Z716 7),(R u37 Z1882 37),Z2780,(R Z3992 u84 84)⟩,⟨(R (R Z996 u28 28) u148 148),Z2124,(R u125 (R u121 Z3143 121) 125),Z4096⟩⟩,⟨⟨(R Z269 u5 5),(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),Z2398,Z3644⟩,⟨(R u90 Z486 90),Z1737,Z2652,(R Z3934 u124 124)⟩,⟨(R (R Z805 u76 76) u96 96),(R u37 Z1907 37),Z2817,Z4011⟩,⟨(R Z1072 u69 69),Z2185,(R u125 Z3241 125),Z4115⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1502,Z2466,Z3746⟩,⟨Z599,Z1773,Z2674,(R Z3954 u76 76)⟩,⟨Z864,(R u37 (R u7 Z1962 7) 37),Z2859,Z4061⟩,⟨Z1121,Z2260,Z3325,Z4133⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4139,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z1128 u94 94),Z2276,Z3382⟩,⟨(R u71 Z327 71),Z1514,Z2478,Z3757⟩,⟨Z629,Z1813,(R (R Z2698 u84 84) u124 124),(R Z3960 u84 84)⟩,⟨Z880,(R u101 (R u71 Z1997 71) 101),(R (R Z2884 u64 64) u184 184),(R Z4067 u96 96)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4158,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u71 Z1174 71),(R u62 Z2339 62),Z3488⟩,⟨Z386,(R u91 Z1590 91),Z2551,(R Z3900 u84 84)⟩,⟨Z682,Z1864,Z2760,Z3979⟩,⟨(R u91 Z961 91),Z2051,(R u57 Z2926 57),Z4085⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1202,(R Z2378 u126 126),Z3560⟩,⟨Z451,(R u101 (R u65 Z1692 65) 101),(R Z2619 u179 179),Z3923⟩,⟨(R u71 Z733 71),(R u101 Z1890 101),Z2795,(R Z3998 u84 84)⟩,⟨(R Z1044 u5 5),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u62 Z3178 62),Z4103⟩⟩,⟨⟨Z290,Z1447,Z2411,Z3663⟩,⟨Z500,Z1753,Z2657,(R Z3941 u76 76)⟩,⟨(R u1 Z814 1),(R u37 Z1915 37),Z2832,(R Z4050 u96 96)⟩,⟨Z1087,(R (R Z2194 u44 44) u171 171),Z3298,Z4120⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4143,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u7 Z1137 7),(R u37 Z2291 37),Z3388⟩,⟨(R u71 Z332 71),(R Z1521 u26 26),Z2483,Z3822⟩,⟨Z637,Z1831,(R u37 Z2710 37),Z3966⟩,⟨(R u90 Z899 90),Z2022,Z2892,(R Z4071 u96 96)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4164,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1184,(R u62 Z2345 62),Z3506⟩,⟨(R u1 Z396 1),(R u91 Z1598 91),(R (R Z2565 u58 58) u178 178),Z3908⟩,⟨Z696,Z1868,Z2766,(R Z3985 u84 84)⟩,⟨Z976,(R u57 Z2067 57),(R u57 Z3000 57),Z4089⟩⟩,⟨⟨Z158,Z1224,Z2383,Z3608⟩,⟨(R Z465 u26 26),Z1726,(R (R Z2644 u113 113) u123 123),Z3927⟩,⟨(R u71 Z742 71),(R u101 Z1896 101),Z2806,Z4004⟩,⟨Z1051,Z2161,(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190),Z4107⟩⟩,⟨⟨(R Z296 u69 69),(R (R Z1471 u61 61) u157 157),Z2432,Z3670⟩,⟨(R u91 Z538 91),Z1757,Z2661,(R Z3947 u76 76)⟩,⟨(R u1 Z827 1),(R u101 Z1937 101),Z2837,Z4054⟩,⟨(R Z1097 u150 150),(R Z2218 u105 105),Z3317,Z4124⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4148,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u7 Z1148 7),(R u125 (R u101 Z2316 101) 125),Z3424⟩,⟨(R u7 Z341 7),Z1557,(R u57 Z2490 57),Z3854⟩,⟨(R Z651 u69 69),(R (R Z1844 u44 44) u164 164),(R u101 Z2729 101),Z3970⟩,⟨(R Z913 u84 84),Z2028,Z2907,(R Z4075 u96 96)⟩⟩,⟨⟨(R u65 Z71 65),Z1193,Z2351,Z3524⟩,⟨(R Z410 u137 137),(R (R (R (R Z1629 u16 16) u28 28) u64 64) u160 160),(R (R Z2589 u113 113) u122 122),Z3913⟩,⟨(R Z703 u94 94),(R u37 Z1874 37),(R u62 Z2771 62),(R Z3989 u84 84)⟩,⟨(R (R Z992 u28 28) u148 148),(R u57 Z2080 57),(R u57 Z3011 57),Z4093⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R u57 Z1254 57),Z2389,Z3632⟩,⟨(R u90 Z483 90),Z1732,Z2649,Z3931⟩,⟨Z754,(R u101 (R Z1904 u69 69) 101),Z2811,Z4008⟩,⟨Z1058,(R (R Z2168 u105 105) u122 122),(R (R (R Z3233 u61 61) u64 64) u191 191),(R Z4111 u124 124)⟩⟩,⟨⟨(R u7 Z311 7),(R u125 Z1489 125),(R (R (R (R Z2458 u16 16) u44 44) u64 64) u176 176),Z3692⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z1762,Z2665,(R Z3951 u76 76)⟩,⟨(R u65 Z843 65),(R u101 Z1941 101),Z2855,Z4058⟩,⟨Z1108,Z2250,Z3322,Z4130⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4153,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u71 Z1167 71),Z2330,Z3441⟩,⟨(R u71 Z365 71),Z1569,(R u57 Z2503 57),(R Z3896 u76 76)⟩,⟨(R (R Z673 u16 16) u142 142),Z1852,Z2753,Z3974⟩,⟨Z924,Z2033,Z2911,Z4080⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1197,Z2366,Z3551⟩,⟨(R (R Z436 u89 89) u105 105),(R u37 (R u1 Z1666 1) 37),Z2594,Z3919⟩,⟨(R u7 Z719 7),(R u37 Z1883 37),Z2783,(R Z3993 u84 84)⟩,⟨Z1023,Z2126,(R u125 (R u121 Z3144 121) 125),(R Z4097 u124 124)⟩⟩,⟨⟨(R Z270 u5 5),(R u92 (R u91 Z1373 91) 92),Z2401,Z3645⟩,⟨(R Z488 u76 76),Z1749,Z2653,Z3937⟩,⟨(R (R Z807 u76 76) u96 96),(R u37 Z1908 37),Z2821,Z4012⟩,⟨(R Z1073 u69 69),Z2188,Z3247,Z4116⟩⟩,⟨⟨(R u71 Z319 71),Z1503,Z2468,Z3752⟩,⟨(R Z621 u5 5),Z1787,Z2676,(R Z3955 u76 76)⟩,⟨Z865,(R u37 (R u7 Z1971 7) 37),Z2863,(R Z4062 u124 124)⟩,⟨(R Z1123 u94 94),(R (R Z2272 u76 76) u124 124),Z3327,Z4134⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2460369 ok2460369)
