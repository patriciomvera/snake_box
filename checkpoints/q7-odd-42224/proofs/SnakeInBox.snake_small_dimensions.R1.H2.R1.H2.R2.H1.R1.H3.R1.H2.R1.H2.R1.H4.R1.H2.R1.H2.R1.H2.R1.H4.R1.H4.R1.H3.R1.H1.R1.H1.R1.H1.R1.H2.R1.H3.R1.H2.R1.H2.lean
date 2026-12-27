import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s2478513 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 138550008840236) (lf 286739) (lf 286739)) (lf 12148056197) (lf 6241787981) (lf 141304224686305)) (node (node (lf 139271) (lf 16107724912) (lf 139271) (lf 139271)) (lf 11879702695) (lf 15101272279) (lf 3522869)) (node (lf 30238247673875) (lf 105015642742935) (lf 141302345474257) (lf 3457383)) (node (lf 10805829787) (lf 141300197744801) (lf 16175177933) (lf 85772107743256))) (node (node (node (lf 4630585349) (lf 105565330604086) (lf 4630585349) (lf 4630585349)) (lf 8486322021408760414342) (lf 1827023) (lf 3449251)) (node (node (lf 5435957261) (lf 15034081376) (lf 5435957261) (lf 5435957261)) (lf 62126769446957) (lf 1810525) (lf 3350935)) (node (lf 1253401) (lf 104466155389082) (lf 1612349146718330918) (lf 3506545)) (node (lf 35736342700049) (lf 13758963909) (lf 7449960495) (lf 131951596797976))) (node (node (node (lf 1122439) (lf 12482895930) (lf 1122439) (lf 1122439)) (lf 792726454291169416) (lf 121510599237781) (lf 3211543)) (node (node (lf 10134659219) (lf 126458870415456) (lf 10134659219) (lf 10134659219)) (lf 132503030800529) (lf 123709890928797) (lf 3539273)) (node (lf 720660063086346376) (lf 68723570745373) (lf 15638257833) (lf 3539327)) (node (lf 7084274890716363292816) (lf 1646665) (lf 132507192074417) (lf 126454307012636))) (node (node (node (lf 92919001391241) (lf 126456722931776) (lf 92919001391241) (lf 92919001391241)) (lf 33538393350181) (lf 118761685827734) (lf 3309863)) (node (lf 117108525670547) (lf 3825639445) (lf 6510338079) (lf 3359067)) (node (lf 88521223348365) (lf 4228309023) (lf 1630363545496281130) (lf 1105987)) (node (lf 24741763391493) (lf 8560262142083443769480) (lf 2072701) (lf 126455112319016)))) (node (node (node (node (lf 1106053) (lf 12080144436) (lf 1106053) (lf 1106053)) (lf 56627600613411) (lf 14832738501) (lf 17248952513)) (node (node (lf 1187975) (lf 13893173320) (lf 1187975) (lf 1187975)) (lf 12819226791) (lf 14564368585) (lf 3473719)) (node (lf 47832447000599) (lf 31339772813337) (lf 9445746396616225063072) (lf 3391851)) (node (lf 12819095707) (lf 1153027620231053472) (lf 16980484301) (lf 100065759117336))) (node (node (node (lf 11074084997) (lf 12214460470) (lf 11074084997) (lf 11074084997)) (lf 26940786663433) (lf 62128917192781) (lf 3178761)) (node (node (lf 5436219409) (lf 16107823216) (lf 5436219409) (lf 5436219409)) (lf 62125695639569) (lf 53332555767885) (lf 3473729)) (node (lf 18143619751945) (lf 68723839311931) (lf 130857454854310) (lf 3187075)) (node (lf 88521357631641) (lf 14295867589) (lf 1080995317913600174) (lf 98966515908636))) (node (node (node (lf 1122313) (lf 123157785346106) (lf 1122313) (lf 1122313)) (lf 1044931881915941000) (lf 118761551593620) (lf 3473689)) (node (node (lf 29138736029715) (lf 138553901154406) (lf 29138736029715) (lf 29138736029715)) (lf 8855301943827497320592) (lf 121510330736797) (lf 3260747)) (node (lf 972865490711134344) (lf 35738356244535) (lf 1974505) (lf 10470088732)) (node (lf 8265006124671624741008) (lf 99135754527523827993837576) (lf 9445818464107210014928) (lf 98967321215016))) (node (node (node (lf 7379382255801213173892) (lf 13423370312) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 90673421238059478307602444) (lf 53332287348821) (lf 3457321)) (node (lf 117108525703317) (lf 12148056213) (lf 1008928926708908190) (lf 3318163)) (node (lf 990879889489084564) (lf 106115691372703) (lf 68727060930667) (lf 1695879)) (node (lf 99517413499043) (lf 12175328519692063703106) (lf 17181941996) (lf 100067101294636)))) (node (node (node (node (lf 1204359) (lf 13893009460) (lf 1204359) (lf 1204359)) (lf 30239724199971) (lf 15906480269) (lf 3195139)) (node (node (lf 1302663) (lf 126457259802696) (lf 1302663) (lf 1302663)) (lf 26941189365801) (lf 14564270233) (lf 3391803)) (node (lf 118207768879251) (lf 35737953542185) (lf 15906414757) (lf 3260783)) (node (lf 1318945) (lf 581699) (lf 1957999) (lf 13087473688))) (node (node (node (lf 13221601413) (lf 123157516910646) (lf 13221601413) (lf 13221601413)) (lf 89464347826474012186542088) (lf 62128917192721) (lf 3211535)) (node (node (lf 11879456905) (lf 123159530176596) (lf 11879456905) (lf 11879456905)) (lf 106114751783081) (lf 53332555702301) (lf 3211591)) (node (lf 84628054252200188107210760) (lf 68723570860061) (lf 62129454243913) (lf 3416479)) (node (lf 88521223381137) (lf 56630687899719) (lf 62129856716849) (lf 10469531676))) (node (node (node (lf 22541666230281) (lf 12885450816) (lf 22541666230281) (lf 22541666230281)) (lf 58827831877675) (lf 1540282755513507910) (lf 3244315)) (node (lf 46731190542357) (lf 1482899) (lf 8265136760400524181660) (lf 3211601)) (node (lf 32437539397651) (lf 4362592303) (lf 1908905) (lf 12080021511)) (node (lf 2886000675) (lf 128107668906183) (lf 1024053) (lf 11274838056))) (node (node (node (lf 24740957921293) (lf 14228676692) (lf 24740957921293) (lf 24740957921293)) (lf 1062946280693907620) (lf 53332287348761) (lf 3260715)) (node (lf 99516339626117) (lf 34638307581975) (lf 53332689952801) (lf 3440993)) (node (lf 1302559) (lf 35738356228145) (lf 62129722466349) (lf 14362402902)) (node (lf 95119098552453) (lf 1925325) (lf 7449862207) (lf 13087637548)))) (node (node (node (node (lf 1597603) (lf 126455917625396) (lf 1597603) (lf 1597603)) (lf 100617059377319) (lf 778319) (lf 3293443)) (node (node (lf 1695919) (lf 14228774996) (lf 1695919) (lf 1695919)) (lf 35737416605737) (lf 1558297154291458074) (lf 3178813)) (node (lf 118209782210711) (lf 1531963) (lf 15839297700) (lf 3408241)) (node (lf 35736342732825) (lf 46734412161093) (lf 7584211047) (lf 116558433779736))) (node (node (node (lf 73735) (lf 105565599039546) (lf 73735) (lf 73735)) (lf 97318121824393) (lf 51132995510293) (lf 3326223)) (node (node (lf 14027202705) (lf 123159664394326) (lf 14027202705) (lf 14027202705)) (lf 106114751766673) (lf 139103053766869) (lf 3408201)) (node (lf 119307817394327) (lf 35738221912093) (lf 1621357445551800392) (lf 3408255)) (node (lf 123708011454621) (lf 127008023060679) (lf 13577312605488510992432) (lf 13892812828))) (node (node (node (lf 79791760605864921497911300) (lf 13893107776) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 129204227498147) (lf 122610110881943) (lf 3391773)) (node (lf 86321931657363) (lf 1532067) (lf 1826911) (lf 3424599)) (node (lf 981886983952621714) (lf 4228341815) (lf 15638012073) (lf 12482723847)) (node (lf 1351717) (lf 8560262142083443769540) (lf 2097384) (lf 13892911144))) (node (node (node (lf 9887797112474236461060) (lf 15033983072) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 3288719399) (lf 48933972287513) (lf 3309873)) (node (lf 6641530511650192507012) (lf 11437260579666835849238) (lf 12986944728738332016672) (lf 3539297)) (node (lf 6375596059) (lf 11806208975238779502624) (lf 16980484331) (lf 16107044871)) (node (lf 11342749829) (lf 1925315) (lf 210014103650366) (lf 117659287601196))))) (node (node (node (node (node (lf 548883) (lf 100067638165556) (lf 548883) (lf 548883)) (lf 6641602578041397330052) (lf 100344827939109294114897932) (lf 141304224686273)) (node (node (lf 253969) (lf 16912449603) (lf 253969) (lf 253969)) (lf 12819243183) (lf 14564384969) (lf 3359031)) (node (lf 47830433718291) (lf 104465886920854) (lf 9445746397716005191840) (lf 3506535)) (node (lf 10805829783) (lf 106115624206496) (lf 16175177901) (lf 92369177608216))) (node (node (node (lf 4630814725) (lf 12214362166) (lf 4630814725) (lf 4630814725)) (lf 8486322024707295297670) (lf 1958095) (lf 3482023)) (node (node (lf 2214731785) (lf 15435874383) (lf 2214731785) (lf 2214731785)) (lf 62125695672337) (lf 53332555817045) (lf 3375425)) (node (lf 18143619768341) (lf 35738222026805) (lf 1612345848116068390) (lf 3539313)) (node (lf 53328528744465) (lf 14295834821) (lf 7449927727) (lf 138548666662936))) (node (node (node (lf 1237127) (lf 13893058618) (lf 1237127) (lf 1237127)) (lf 1044931881915957412) (lf 119311307415701) (lf 3375385)) (node (node (lf 1220755) (lf 131956428636256) (lf 1220755) (lf 1220755)) (lf 132504104607889) (lf 139103322218701) (lf 3162443)) (node (lf 7969714099905612644488) (lf 95509714816837451367415836) (lf 16175145191) (lf 10200743943)) (node (lf 8264866511433774596240) (lf 57729796874309) (lf 141303419363505) (lf 131951865233436))) (node (node (node (lf 110512261177481) (lf 131954281152576) (lf 110512261177481) (lf 110512261177481)) (lf 59926672416805) (lf 999917878962077846) (lf 3375401)) (node (lf 117110136283283) (lf 33538661720085) (lf 6376087639) (lf 3277149)) (node (lf 121506840682645) (lf 106115691405487) (lf 16040960235) (lf 1597575)) (node (lf 29139809902597) (lf 8560262142083443753096) (lf 1711436585126035516) (lf 131952670539816)))) (node (node (node (node (lf 1204357) (lf 13087703092) (lf 1204357) (lf 1204357)) (lf 30239724216359) (lf 15906480325) (lf 17248821441)) (node (node (lf 1302673) (lf 116561655005256) (lf 1302673) (lf 1302673)) (lf 16040452263) (lf 14564368537) (lf 3506487)) (node (lf 47832446984211) (lf 35737953558569) (lf 15906709701) (lf 3441003)) (node (lf 12819095703) (lf 140750441808032) (lf 16980484269) (lf 102264782405656))) (node (node (node (lf 13221568645) (lf 13893025846) (lf 13221568645) (lf 13221568645)) (lf 26940786647049) (lf 62128917192777) (lf 3227913)) (node (node (lf 82209907429036952849055752) (lf 16912449615) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 62126769446929) (lf 68725987057749) (lf 3506497)) (node (lf 31338296188949) (lf 33539064504349) (lf 127558852591782) (lf 3219847)) (node (lf 106113677910173) (lf 14295801989) (lf 1974385) (lf 100066027552796))) (node (node (node (lf 22541666164741) (lf 126456320278586) (lf 22541666164741) (lf 22541666164741)) (lf 1400875) (lf 120960574849172) (lf 3490073)) (node (node (lf 46730922074131) (lf 138554572243056) (lf 46730922074131) (lf 46730922074131)) (lf 1499317) (lf 139103053717661) (lf 3342667)) (node (lf 972865490711117960) (lf 35738356244527) (lf 16175145161) (lf 11274616839)) (node (lf 8265006124671490523280) (lf 99135754527527676485877768) (lf 8892402629997261095088) (lf 100066832859176))) (node (node (node (lf 7379454313395251101828) (lf 1695811) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 130303739125901) (lf 48934106603593) (lf 3506473)) (node (lf 99516071190661) (lf 12148048020) (lf 1843297) (lf 3342687)) (node (lf 990879889489084556) (lf 864796144299262110) (lf 62129722712109) (lf 14227767303)) (node (lf 11611185315) (lf 1695949) (lf 17181941980) (lf 102266124582956)))) (node (node (node (node (lf 1335431) (lf 116560312827956) (lf 1335431) (lf 1335431)) (lf 88858040197222780681601030) (lf 1695823) (lf 3227907)) (node (node (lf 1433735) (lf 131954818023496) (lf 1433735) (lf 1433735)) (lf 62125695688749) (lf 8265118743802991411352) (lf 3473723)) (node (lf 100615985504407) (lf 35737953542169) (lf 15839592644) (lf 3285391)) (node (lf 35736342749209) (lf 1614019) (lf 62129856929895) (lf 109961363914776))) (node (node (node (lf 11074183301) (lf 126456051843126) (lf 11074183301) (lf 11074183301)) (lf 89464347826477860678582280) (lf 101553901283135817486237712) (lf 3244303)) (node (node (lf 14026940553) (lf 126458065109076) (lf 14026940553) (lf 14026940553)) (lf 132503030849705) (lf 68725987057693) (lf 3227975)) (node (lf 84628054252200188107194376) (lf 35738221977645) (lf 62129454243881) (lf 3473789)) (node (lf 106113677893785) (lf 98530627489893313900199942) (lf 62129722499121) (lf 13087506460))) (node (node (node (lf 40133852274697) (lf 13087801408) (lf 40133852274697) (lf 40133852274697)) (lf 58827831861283) (lf 1540282755513507862) (lf 3277083)) (node (lf 29138736029701) (lf 1532087) (lf 9298167940976811344028) (lf 3375445)) (node (lf 50031738724379) (lf 4362592287) (lf 15638012073) (lf 12080701492)) (node (lf 11208532131) (lf 119310502125705) (lf 696373) (lf 13087604776))) (node (node (node (lf 42334217707533) (lf 14362001475) (lf 42334217707533) (lf 42334217707533)) (lf 1062944631225090188) (lf 48934106505241) (lf 3309867)) (node (lf 117108525670533) (lf 1396149973103861798) (lf 12986944728738600517712) (lf 3473761)) (node (lf 4228128799) (lf 96716463925156082222497824) (lf 16175177963) (lf 15033171975)) (node (lf 11611218085) (lf 1794255) (lf 25636487262) (lf 109962706092076)))) (node (node (node (node (lf 873787397950718084) (lf 131953475846196) (lf 873787397950718084) (lf 873787397950718084)) (lf 127005875314855) (lf 909391) (lf 3326211)) (node (node (lf 927837191354318982) (lf 14362001487) (lf 927837191354318982) (lf 927837191354318982)) (lf 26941055115281) (lf 14967087323) (lf 3195197)) (node (lf 6715326495144419672198) (lf 1414164371881812010) (lf 129757942939812) (lf 3441009)) (node (lf 53328528777241) (lf 46734143692805) (lf 62129856897071) (lf 117657945423896))) (node (node (node (lf 188423) (lf 12482797626) (lf 188423) (lf 188423)) (lf 128104984289447) (lf 6241820693) (lf 3408145)) (node (node (lf 1543675923) (lf 126458199326806) (lf 1543675923) (lf 1543675923)) (lf 132504104607917) (lf 121510733455517) (lf 3424585)) (node (lf 119307280507017) (lf 68723839311917) (lf 16175145191) (lf 3441023)) (node (lf 106113677861009) (lf 7896134315035445444742) (lf 13577312605488242360368) (lf 116558702215196))) (node (node (node (lf 92919001325701) (lf 116561118134336) (lf 92919001325701) (lf 92919001325701)) (lf 129205167038635) (lf 119311441649815) (lf 3522847)) (node (lf 99516071190675) (lf 1532051) (lf 53332690034775) (lf 3473751)) (node (lf 1286173) (lf 4228341807) (lf 1925227) (lf 12483354682)) (node (lf 24741763391523) (lf 7969930299079227113608) (lf 2097368) (lf 116559507521576))) (node (node (node (lf 95118293082253) (lf 15435874371) (lf 95118293082253) (lf 95118293082253)) (lf 7449485359) (lf 53332287234073) (lf 3375413)) (node (lf 7822122132367603810436) (lf 1396149973036613654) (lf 12986944727638820388896) (lf 3359079)) (node (lf 4228112407) (lf 11806208975238511067168) (lf 15906726061) (lf 16107233392)) (node (lf 99517413499013) (lf 1925339) (lf 17249050865) (lf 123156845821996))))) (node (node (node (node (node (lf 548899) (lf 102266661453876) (lf 548899) (lf 548899)) (lf 1368103) (lf 14027432133) (lf 141304224555201)) (node (node (lf 385041) (lf 16913031292) (lf 385041) (lf 385041)) (lf 16040468655) (lf 14564384921) (lf 3408183)) (node (lf 30238650343447) (lf 35737953558581) (lf 9445746397716005126304) (lf 3539303)) (node (lf 12819112095) (lf 140750441922736) (lf 139104396091597) (lf 94568200896536))) (node (node (node (lf 78582687194285503361908741) (lf 13087719478) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 1384489) (lf 1712209) (lf 3547567)) (node (node (lf 3288473609) (lf 15436734566) (lf 3288473609) (lf 3288473609)) (lf 35737416572945) (lf 68725987057755) (lf 3408193)) (node (lf 18143619768329) (lf 35738222026797) (lf 13208364209916567142438) (lf 3252619)) (node (lf 53330676293657) (lf 117111478853765) (lf 110620845065368920025317422) (lf 92369446043676))) (node (node (node (lf 1368199) (lf 116560715481146) (lf 1368199) (lf 1368199)) (lf 1044928033423917192) (lf 120960776315076) (lf 3408153)) (node (node (lf 1269907) (lf 138553498501216) (lf 1269907) (lf 1269907)) (lf 7084346957107568115856) (lf 139103322218653) (lf 3195211)) (node (lf 972865490711134356) (lf 95509714830349899516968988) (lf 15638257865) (lf 10201653272)) (node (lf 8265006124671624773784) (lf 44535120437257) (lf 132507057856689) (lf 138548935098396))) (node (node (node (lf 110512261243017) (lf 138551351017536) (lf 110512261243017) (lf 110512261243017)) (lf 59926403915789) (lf 122060220711062) (lf 3408169)) (node (lf 86321931657349) (lf 4094074917) (lf 6376054815) (lf 3211615)) (node (lf 121506572181645) (lf 106115691405471) (lf 130857723322538) (lf 13422878792)) (node (lf 99517145063587) (lf 876611) (lf 141304224653533) (lf 138549740404776)))) (node (node (node (node (lf 1335429) (lf 109963242962996) (lf 1335429) (lf 1335429)) (lf 56628003282983) (lf 13758931085) (lf 1157563658807279808)) (node (node (lf 1433745) (lf 117661166649416) (lf 1433745) (lf 1433745)) (lf 16040583343) (lf 15101272265) (lf 3522871)) (node (lf 84023517438318590189256710) (lf 35737953558553) (lf 15906709669) (lf 3457387)) (node (lf 14966579351) (lf 1597507) (lf 139104127393965) (lf 105563317338136))) (node (node (node (lf 10000375941) (lf 116560447045686) (lf 10000375941) (lf 10000375941)) (lf 89462576903014139050622984) (lf 53331750363153) (lf 3178765)) (node (node (lf 10805715085) (lf 16913129596) (lf 10805715085) (lf 10805715085)) (lf 91882494582086001678942224) (lf 53332555767837) (lf 3522881)) (node (lf 84628054252200188107210772) (lf 68723570860085) (lf 130857387475110) (lf 3375485)) (node (lf 106113677910169) (lf 7822338331541218279556) (lf 62129856946257) (lf 102265050841116))) (node (node (node (lf 40133852209157) (lf 131953878499386) (lf 40133852209157) (lf 40133852209157)) (lf 32438747504683) (lf 990910679573102740) (lf 3522841)) (node (lf 15944596496389) (lf 1532085) (lf 139103053652125) (lf 3440973)) (node (lf 1269787) (lf 4362592315) (lf 16175145129) (lf 11275395112)) (node (lf 1335331) (lf 99135754527527676485861384) (lf 9445818464106941382832) (lf 102265856147496))) (node (node (node (lf 1155085) (lf 1695939) (lf 1155085) (lf 1155085)) (lf 97318390243469) (lf 48934106603545) (lf 3522857)) (node (lf 117108257235077) (lf 1499191) (lf 53332690051105) (lf 3375457)) (node (lf 990878240020267148) (lf 860289795624386718) (lf 68727060930637) (lf 14228185172)) (node (lf 12148056227) (lf 1679555) (lf 16980476124) (lf 105564659515436)))) (node (node (node (node (lf 1335443) (lf 117659824472116) (lf 1335443) (lf 1335443)) (lf 88859811084653856798556166) (lf 663631) (lf 3252619)) (node (node (lf 1433759) (lf 138551887888456) (lf 1433759) (lf 1433759)) (lf 35737416622121) (lf 1794139) (lf 3506491)) (node (lf 118209782161559) (lf 31339638497305) (lf 15839592612) (lf 3309935)) (node (lf 53328528793625) (lf 1630403) (lf 7584211051) (lf 10201194520))) (node (node (node (lf 13221666949) (lf 131953610063926) (lf 13221666949) (lf 13221666949)) (lf 89464347826477860678565896) (lf 8855446076609906966672) (lf 3260687)) (node (node (lf 11879587985) (lf 131955623329876) (lf 11879587985) (lf 11879587985)) (lf 132504104607919) (lf 105181121517887267174711324) (lf 3342663)) (node (lf 88520954929301) (lf 35738221977629) (lf 57731273269289) (lf 3359103)) (node (lf 123705863938201) (lf 98531217785703672605851654) (lf 62129454063665) (lf 109961632350236))) (node (node (node (lf 40134926016521) (lf 109964048269376) (lf 40134926016521) (lf 40134926016521)) (lf 10994736874783114616866) (lf 1540279456911376406) (lf 3326235)) (node (lf 46730922074117) (lf 1499299) (lf 9298167940976811278492) (lf 3391829)) (node (lf 10404368998033204142098) (lf 34638576148527) (lf 16175145161) (lf 12214255623)) (node (lf 1351843) (lf 119310502109321) (lf 17248887001) (lf 109962437656616))) (node (node (node (lf 24740957888517) (lf 14362894422) (lf 24740957888517) (lf 24740957888517)) (lf 1062946280693858444) (lf 53332287332425) (lf 3391789)) (node (lf 117110136348821) (lf 1396149973103861782) (lf 12986944728738600517664) (lf 3490145)) (node (lf 6375612447) (lf 11806208975238779568176) (lf 139104396091627) (lf 15033491552)) (node (lf 99517145063557) (lf 1925327) (lf 25636487230) (lf 13892943916)))) (node (node (node (node (lf 1089541) (lf 138550545711156) (lf 1089541) (lf 1089541)) (lf 127005875298467) (lf 1712335) (lf 3350935)) (node (node (lf 1187857) (lf 14362992726) (lf 1187857) (lf 1187857)) (lf 62125695672361) (lf 14832853147) (lf 3244349)) (node (lf 7896026202252887867526) (lf 1414164371881811994) (lf 1892455) (lf 3457393)) (node (lf 53328528777233) (lf 46734412128261) (lf 7584210991) (lf 123155503644696))) (node (node (node (lf 319495) (lf 13087752250) (lf 319495) (lf 319495)) (lf 97318121808009) (lf 12544200349672429617172) (lf 3457297)) (node (node (lf 1812111379) (lf 131955757547606) (lf 1812111379) (lf 1812111379)) (lf 106114751733905) (lf 139103053766813) (lf 3457353)) (node (lf 88520954912905) (lf 68723839311901) (lf 1908967) (lf 3473791)) (node (lf 123708011454617) (lf 8486430125394151096454) (lf 13577312604388730732592) (lf 117658213859356))) (node (node (node (lf 110511187370117) (lf 117660629778496) (lf 110511187370117) (lf 110511187370117)) (lf 837765199746654370) (lf 122060287959238) (lf 3227943)) (node (lf 117108257235091) (lf 837769598329962642) (lf 6510338139) (lf 3490135)) (node (lf 85837127663781805736280084) (lf 4228341791) (lf 7315742763) (lf 12885426183)) (node (lf 29139809902627) (lf 8560226109437932765320) (lf 1900760) (lf 117659019165736))) (node (node (node (lf 95118293049477) (lf 15436636262) (lf 95118293049477) (lf 95118293049477)) (lf 7449468971) (lf 14564384981) (lf 3391797)) (node (lf 7822230218758660702340) (lf 12819292327) (lf 141302345490653) (lf 3408231)) (node (lf 6375596055) (lf 11806208974138999439392) (lf 139104127639725) (lf 16912449543)) (node (lf 12148121765) (lf 1053962173398220994) (lf 17249050849) (lf 126455380754476))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 105565196386356) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 30239321546787) (lf 15906513101) (lf 17248952545)) (node (node (lf 9961593105864873607174) (lf 13422420040) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12819226795) (lf 15101272277) (lf 3424567)) (node (lf 47830836387863) (lf 31339772813353) (lf 9445746397715736690848) (lf 3211625)) (node (lf 14966595743) (lf 140750441922720) (lf 139104396091565) (lf 98966247473176))) (node (node (node (lf 10000343173) (lf 109963377180726) (lf 10000343173) (lf 10000343173)) (lf 26940786663461) (lf 53331750395977) (lf 3383707)) (node (node (lf 5435957257) (lf 16107044943) (lf 5435957257) (lf 5435957257)) (lf 62126769446953) (lf 53332555816989) (lf 3440961)) (node (lf 48929945346057) (lf 35738222026781) (lf 130857454854342) (lf 3449251)) (node (lf 53330676293649) (lf 13490495621) (lf 132507192090799) (lf 94568469331996))) (node (node (node (lf 1630343) (lf 117660227125306) (lf 1630343) (lf 1630343)) (lf 1044931881915957384) (lf 120960776315028) (lf 3424537)) (node (node (lf 1220629) (lf 131956831289446) (lf 1220629) (lf 1220629)) (lf 8855234388183685070992) (lf 139103053717709) (lf 3244363)) (node (lf 972861642219094152) (lf 1564735) (lf 15638257833) (lf 10469212167)) (node (lf 8265006124671624773776) (lf 99135754527527676485877828) (lf 141303419347121) (lf 94569274638376))) (node (node (node (lf 6198790635083801870468) (lf 13422362691) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 90673421238059478307651620) (lf 1777753) (lf 3424553)) (node (lf 99516339658901) (lf 11363464596172608667668) (lf 105784551419033653416149022) (lf 3293535)) (node (lf 720662262378037388) (lf 106115691372719) (lf 1941613) (lf 1695751)) (node (lf 11342749859) (lf 876635) (lf 140754468831452) (lf 98967589650476)))) (node (node (node (node (lf 1597573) (lf 12080242740) (lf 1597573) (lf 1597573)) (lf 56628540153895) (lf 15906611405) (lf 3187075)) (node (node (lf 1695889) (lf 123158724870216) (lf 1695889) (lf 1695889)) (lf 1450033) (lf 15101272217) (lf 3359035)) (node (lf 100615582834835) (lf 31339772715033) (lf 15637979301) (lf 3211631)) (node (lf 14966841503) (lf 565315) (lf 9298240007368015970476) (lf 10201096216))) (node (node (node (lf 11074117765) (lf 117659958689846) (lf 11074117765) (lf 11074117765)) (lf 89464347826477860678582308) (lf 62127843385361) (lf 3162383)) (node (node (lf 10805715081) (lf 117661971955796) (lf 10805715081) (lf 10805715081)) (lf 106114751783085) (lf 68725987057741) (lf 3547567)) (node (lf 84628054252196339615170568) (lf 33539064438813) (lf 1908841) (lf 3391869)) (node (lf 123708011454623) (lf 1630279) (lf 62129856913457) (lf 105563585773596))) (node (node (node (lf 40134925950981) (lf 138550948364346) (lf 40134925950981) (lf 40134925950981)) (lf 32438613270563) (lf 1761367) (lf 3195163)) (node (lf 29139004497941) (lf 1482915) (lf 9298167940976811344076) (lf 3178833)) (node (lf 32437673631771) (lf 4362592311) (lf 1908937) (lf 11543830572)) (node (lf 2885984291) (lf 119310502125765) (lf 1024085) (lf 105564391079976))) (node (node (node (lf 24740152582149) (lf 14227767363) (lf 24740152582149) (lf 24740152582149)) (lf 792728653582860428) (lf 53332287348809) (lf 3195179)) (node (lf 117110136316053) (lf 31339772698647) (lf 53332690018337) (lf 3408225)) (node (lf 990879889489035404) (lf 1581121) (lf 68727060930605) (lf 14362001415)) (node (lf 99517413531813) (lf 1794253) (lf 140754468831452) (lf 11543273516)))) (node (node (node (node (lf 1597587) (lf 123157382692916) (lf 1597587) (lf 1597587)) (lf 127004935774371) (lf 647239) (lf 3285391)) (node (node (lf 1695903) (lf 14227767375) (lf 1695903) (lf 1695903)) (lf 62126769446959) (lf 6376087579) (lf 3522875)) (node (lf 118209782145171) (lf 35737953443865) (lf 15570862244) (lf 3375473)) (node (lf 53330676293663) (lf 1613893) (lf 62129856929839) (lf 13892780056))) (node (node (node (lf 13221798021) (lf 138550679928886) (lf 13221798021) (lf 13221798021)) (lf 92919941079177) (lf 1744981) (lf 3293455)) (node (node (lf 14027071633) (lf 138552693194836) (lf 14027071633) (lf 14027071633)) (lf 106114751766697) (lf 139103322218715) (lf 3375433)) (node (lf 88520954929289) (lf 68723839311925) (lf 62129453998121) (lf 3383707)) (node (lf 106113677893777) (lf 98531217821735768159698950) (lf 13577312605488510992464) (lf 10469629980))) (node (node (node (lf 40134926082057) (lf 12885549120) (lf 40134926082057) (lf 40134926082057)) (lf 102815948431523) (lf 12617996333166656798742) (lf 3375389)) (node (lf 46732801155093) (lf 1499283) (lf 9298167940976408625308) (lf 3359063)) (node (lf 120409073885339) (lf 34638576148511) (lf 16175145129) (lf 12214919222)) (node (lf 1368227) (lf 128107132035209) (lf 17181769944) (lf 11274936360))) (node (node (node (lf 42334217674757) (lf 15033172035) (lf 42334217674757) (lf 42334217674757)) (lf 3288719403) (lf 53332287332377) (lf 3178801)) (node (lf 117110136283269) (lf 1396146674501730326) (lf 12986944728738600452128) (lf 3514795)) (node (lf 2080595991) (lf 11806208975238779568160) (lf 132507057873069) (lf 15436144742)) (node (lf 12148088997) (lf 1794243) (lf 25636356158) (lf 116559775957036)))) (node (node (node (node (lf 2483101701) (lf 102266795671606) (lf 2483101701) (lf 2483101701)) (lf 6715398561535624495238) (lf 1695943) (lf 3424517)) (node (node (lf 1140957193) (lf 15033172047) (lf 1140957193) (lf 1140957193)) (lf 35737416605713) (lf 122060556427418) (lf 3277117)) (node (lf 7896026205551422750854) (lf 1414164371814563866) (lf 1612349146718330950) (lf 3482023)) (node (lf 53330676293661) (lf 117111747322053) (lf 7449960551) (lf 126454038577176))) (node (node (node (lf 581639) (lf 109963645616186) (lf 581639) (lf 581639)) (lf 128104447385737) (lf 121510599237829) (lf 3490065)) (node (node (lf 1812127763) (lf 138552827412566) (lf 1812127763) (lf 1812127763)) (lf 132504104607913) (lf 139103322218709) (lf 3490121)) (node (lf 119307817394325) (lf 33538661785629) (lf 15638257865) (lf 3506559)) (node (lf 123708011454609) (lf 8486466157489704943750) (lf 141303419363565) (lf 123155772080156))) (node (node (node (lf 110512261111941) (lf 123158187999296) (lf 110512261111941) (lf 110512261111941)) (lf 1417261) (lf 122060287959190) (lf 3260711)) (node (lf 99516339626131) (lf 1482805) (lf 6510338135) (lf 3539287)) (node (lf 85837127663781805736230924) (lf 4228309039) (lf 7449960491) (lf 12886007872)) (node (lf 29140078370853) (lf 8560262138234951729288) (lf 17181769944) (lf 123156577386536))) (node (node (node (lf 918828891648401540) (lf 16107044931) (lf 918828891648401540) (lf 918828891648401540)) (lf 7449468967) (lf 119311441764505) (lf 3473717)) (node (lf 1237015) (lf 12819292311) (lf 123709890961569) (lf 3424615)) (node (lf 86441664369572614550798358) (lf 141300197744817) (lf 16980517101) (lf 16912539772)) (node (lf 11611185285) (lf 5436448837) (lf 17249050817) (lf 131952938975276))))))
set_option maxRecDepth 524288 in
private def p2478513 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x277e30485d893bb12e422546d78e6e1b5a4edc55113b307e412249d7874614fc28b49d583f20eac28b49d3869e0dd24e8c1e70a290ace159809a939f086c29549cd81da1122361c2c3056a026a307c60f0d860fa24e5c59909be17e20e5c72b0c2107162cc853311a902960e2808b0395028e05280a306f5180645a8601116127261ac82f4938f173c3ed49c58ba21f924e1c3a30a2527062cc85b6937f1b141f449958ab226ec4ca49bd92da0df24ddc5d30f0d26e607483658996111a1b1c36306c926de26f85f6936b174c41649b38aaa175a4d8c5d30fb526be2e787a2935b0ccc19187ea929712ac27d46fb92961bea4d5c5d3111526a62e887c4934f268c40989a58b9e20724d1c5d30ba222da4d0c1fd133f162c28a46598e6219624cec21b0489266e2e9879892cb123c4b24973930625ca4ccc3b908c1265e24885dc932b26443cc49938ab2264624485dc931f0e8c28b498d8ba6201a1b2c3650135262e10c83670605262614181850135261e2e9885a930b188c33f4983883a107c1f049638922258a4c0c1e7049125fe158809a92fb12444bdc5590bb925e62c385e88c4318843784977892225d62a785dc92e70f841ef8405086925c6320864f8e56193a33ac7310ce925be2c585e892db0b9c46b86a48cdf1cac337496b8b1617b24b4c1f30fcd259e2fd85de90e321c400d49658bfa177a4b1c5ff0bbd25863b68899013520f641e875b0035257e0fb82ea92bb153c2ef46718ca61c4c33842bf857e091a4adc8070bfe207232fc7130cbd256647f837491db083c47649578a7a175a4a9c5510bbd24ce1a488ee9237102428948d392a6246c1708765111221a449c85d9077a22442a887d511a624ca4aac5f311bf24b437648d3818e21a43b2888b08ce173c44a82e1111217ac2f48579081e237c46983fd111e1ed424d82cb05a20b3c413801b041e03ac3c9849303360c3c23280ff12920bda4a9c2e10bb525464748662929f11f42ed491b85a21d94434891b01ee0b3c00d49239246190a48dc2d10eca21a448d82ea929b1364346c68d08a6189436f494b8e6e1c5a4a4c12d0d071a0c39b8642928f021c1f486310e561b124a1c9430d05251647582f49287189c351837692831304223493f8a92175a49dc487127524f626585ea927712fc22349398a7a176249bc34f11db23b41ba49358d561bd637b86f4921b1754287844885cb122c2ee42e185c222542e8880d05ca21a43b2890c8e5f1cbc39886ee922f110c2ee42e585c2225443485cf11161744406876505c924462f188f70e3124062dc85f311e724b438b42e585a20b3c00d83ab01ee145c2ea844885c30b842ff885485c30b9440688f305c21e4c2fd85fd1222224c4478551034a1f5418b890092230b843c985fd111e06942fd889305ca20343b28869126a209c1868911069e245a49ac2e5122b0b2c40648ff8e6a17d2172c2e10f2617ec2fe85ff1126223c42a82e50bba24d448a42e58626069429e855105ca240444887d5041e23fa480c53d0aa222443ea8599054e17d41bd873592021cd248ac2e10f2617fc42a83130bfa223c0d285fb1126174c445847d111a245448cc4df0d5b1ab448c85f685cb14bc29e855111221f542cc82a70a421bec31386630d4608bc172837c85c317fc42a82e1126b0d3c47fc34d104e0b4c41f46ff8e4e1bfa479c2cb059a23cc41342e18bfe21542fe888f05c21d9444488690bf6121444985dd0a5e14f42a883bd11221f542cc85f50e76188437f88d508c2045441346578c4a1a32170c88d09be17dc39a86270cae1a8c47f880d0ba6222c2fd848b112624d422384a10bca132c3da8335033e0de41bb828f05420a9c17087f30faa057c0f9806d04e924d607487b5066a067c1bc82a1054e1fcc3ea858b03e6154428a48ff911a137c2fb873b0c4223fa487c4ad033e13d247fc5fb11261bfc3b2886905960b44413891b121e23fc29e855111221f542cc88d4926724341754931829a0c72497c52f0bb924b639b873492570c5c1bd492981ee0baa493c6ff0e4e1cea492c5410a51245e153837b1202245a491c4df1243189c36b8452923f137c27a491d83320df248dc1ed0402006a48cc6250e81245e341873505e617d4102820f0b2214a4448491586f60ddc15083350fe61ed42c58913899617b2487c5ff10aa0d3c2fe888f0a5e1774487880d0ba60c14445848b08fa1e4c446890b89be242a487c52f121d24463ea81f711fd243e3b2886911fe24360f6820105a2006a47fc51705d60b4416788fe921704242fb82f512131cec343c7270d0d241e23e85dc920b1cec481c7270db1240639b86a28d031894340467d8cfa1cc432248ff806a006a47ec08700b218bc39486288c731ad430ec0870c3a18e247cc54911f123ee2c181fd0a2923e62c1851491ef1cc439748f58916176a479c349107d23c639b86fa91df0c2c14c820f06e623b617988eb8d4623a639b868291cf155c2ec48e58e4e1a9a0aec15f02ba01d40a8814f11c7001c04386110e5618c230ac0070c27185430948e18c4a1ab236ac7310da9237e25b84c307f9237600383e90c261c9436348db897e179a46cc68305e9235e398867c8cef18bc394867687f30fe400d48d5841e1482469c4bd099a0ff2258c429096213ea468c4a709b613d2467c2a106e92336182830d0f0d) (q (ReplayFast.packedGroup 6 0xeb2026c04d11030c9c19c87ea809b22043e387cd0fae1f443ea87830692282406881990d461a9c3478647025a04cc0268053110a23be127831a910b2614126831a910321f443687a290fb03440cc887990f20d243f5883f0532015c1be89f1026521e61bb86a30d4e23a4323812d0266012c02b805110ce221c43ac601130a21c610382f290db1e143c5879305320d241ba86a30d5623a437a89e70f3e1db43ce84ad10d2067c27d842b0f4121a62fd88538a86175a412c7631025202e2ff87698bde28741c3838b0b8a0db6141836d01160b1a317c467065e0c3c44b886f069228240cc82990d461a9c3558a3711d2191c33388af0c02120c240888b1162015c3268131019a18bc3b489848c5f01c4216862e8fe317fc2ed4791865e0c3c1a48a0903320a6435188ef146e23a445988af0f22222c3e9c9c90f6703fc534479188f622c43b6c5fd12ad1d8e16887628ed3081c0ed822c8ec70b3c3924509861e225c4378057026604c428480cd1309180610582f28a1301c43178425085e10b445886010a111d863eb87d111c51cde43b889f0ee6238a12bc89904ae096c0078731802e1c92395c2d90726112a394c47b140d1c9e182893680371dec00d471f8eea1c7a38ec77f0e391c4e3a287128e231d5c388470d8ebe1c32385c7530e151c963b688708e131dc438447018eee1c0237bc7490ded1ba63a686e88dcf1d3c37346e18eca1b821fec76907f90e560238394871b1d841c643bf883e0efa1ddc41f07750ef620f83bc8d431da435043b7882e0eda1dac41707690ece20b83b2876f0e441db43b587220ed21d9c39107650ff63b183fc803300641fe400f801e0ff200bc01707f9006e440801a8e3f21e400d471d910a006a389c79100351c46412801a8e1b214c00d470b9016006a384c87500351c0643e801a8def1ecc00d46e98fa6006a373c7f100351b86434801a8d4321b400d43f787ee006a1cac39500350e361c6801a87db0fb400d43938726006a30dc6a10c3519563508654810f1ba404340078dd2001a36ec6e90dcd1b3638987108cbb1c9432e46b38e4a1aca357c72b137d184639586108d371cac34d461f8e52187a0bfc6af02fd19b6357866c804b1c9c01246bb8e4e1aea31bc7310c6d1a4639886908c5f1bdc31746bf8dee1b7235ec6f70d7d18ee38f863a8c671c7c319465b8e3e1c7231fc71f0e0118f638f86bc89331cdc24c45618e16158231dc70d0ac118de384856089331b8424c44038d9a100a0bfc65b02fd02ae31d80aa8c6718f4055462f8c7e02aa043c637010d187e31780868c3318cc04340258c3e0092003c619000d186e30d800682bb0cbc0ae4a078a6e281a4c2c03b130927b600789ec93cb022c4f243e988360fa250cc475143124ce192893291fb00e447e4a6b88da1902534c483133127be2be89ee842700f41094215807a0852219c4150865169620d85a489cf10642734059807201621dbc03f076d0ed601f83b4876700fc1d9410d80760432519c60714650eb61c983ac80d7010403540678082019a034c04100d110d620e8434823f010c08f411b8086046a10fc045043d088e022822289d3108427445a9884616a21dfc395077d0eee1ca83ba8443011411043bd872a0ef208ec043023902be02080ae94cf0ee429346418212114a31ac635010d072e0868007039619024c4c14d02d5184630880068e1f083c11846978d5e1a5a347c7370d1d1b1605a89888c27055400386130ca10fa61f485a50d8a1cac387400182aa000412a4a6589ca138c4a34a6383e6146a530c08d01160db246cc73711b1297e210841d0a0d29761dc84628c6b1c4c31a4a5b9092137c4234a598222117a52bc5910be9295624d845c86cf0da41b3809a94a70af44bf45cd884610742e644d7885616f2269c4d707de134a4ecc05f13b1294607f845e949f03fc526c4d908bd292e0fc851489b7136c2284a49820204ba315c7250c55291e29883b1148b0f1c521c4510dae1ada36cc1090336114c310c4f5027b188436c40af815e009c09e806892cf155c4b346cb8d960fa2520c5dd0bb615543064a3f93e20df251ec4b9093d28ee37884fa947312442ac806507bd28de186834906e628d64758a2894671554518c48d0bbd2616082810111c519a64c28668945f182c516c4810bb528ae30488e69453042417a4a278aa2145a512c2b9055e026a33bc677010d27e623d8a0c8c9b11ec4fc46478e4e191a312c6250c9918c631880868cfb0b9c33e81328c4f189c08488d8944715142eb4a218922176a311c6230cd1287e4708378943b17fc2ec46678e4e199a50dc53b0a29286606889f8942f24d427d4a158bf6239a509c23511cb0dec4728666942310ac0d283cd06f6283e47286ba941b10ac27d4a0b875e14aa504c32714111b1e36383e8941306641bb4a07834a0a9c18b8057046a04cc502c6690e3e1922501c11508c1280623b81a5025927fe24285da93f3066c4fc49fd891a25724fdc47913f3015c09949f7891e176a09bc13704811b2619283748c2f0fa430b86c893eb082c1aa82f28c971bdc32549f3874e145a4f8c8e50c8d27be12d827293a315044e849ed93aa07e412285150a2e102c01583ac93d714dc21583ca93d30ee429f852a93cf083c17949e5811a0ae41b6838893c700ec01e82f6926f0ccc49b49e18a92) (ReplayFast.packedGroup 6 0x202e099812d0096014443a476981a206641a48a090d4e191c4fd86a311d228a44f386ab0dea1a9436a85fd05c21cc423b88b90fa62302398c0d1026604b402580510e6212b427d843d082a0e3c43a473190ee227c43a464580ae11ec4f5407180321cc2026c825009a01c43e687cb0f4a1f94322880b0f9d19163c180d108ce08441a4819914121a8c35286a70d5623a436a86470dea28a409987dd090612043ea87df095a13ec1e2843c80e30134412807110021e143f483e910161fb21f4c30f0f4e03443f5846700ea0d2443e8a09091a120c35387fb0ff2191c0848a0080e301344128071106e1e2440f87ab07d2202c41043e9865e03442338317053206641be86a70d56191c37a813300ae209c2468483106229c44174071809a209403887a30f161e041e1880b0f190f0e1088349065e0a641ba86ab0dea119c1e1848d09061e743cd84ad033e247a1e1c349065e0a641ba86a311d2279c3cf868f0c021aac37a892d08ce1e4c1e1879d09020eec1798205125a17d42c8852c87870d24197878f095a067c27d84f5084e10ac18d85f509ba09441f44071904a29e4038415d84162a0a038c15d00e20cbc3d787c50bfe1da2038c15d08ce01c454285ff15261ebc25683c306ab120c548885c80e3057418784670f8a1df444188ab01a201c42468483118a22fc256819b021204b43218645151a23a432c835515160bda542c15d08ce1da4038848d09062a1454784ad1523137c36c47698ed21eba0aec8391016213a038c30f08ce057453d88950efa220c45588650c16182446288cb0a6e01c20aec0d1061e119c54888950efa220c45580570bb214bc03888c509022a6445f407180ae034418784ad0336193432186450c9223a432c862302be076c038815c952303442338a910ed22a5a54cc10914ed2a5e084830f10aa2a5602b8a769523119c5428481151e1da41e1c19b095a0344187875d10a2215c42a80570c9a190c32286490c8e23a432c86d50c461bc40af843d09f601c41e181db02bb27d40ae4a8f8ed2217a542c76910b929e614c807508ce29e42468483150a1eb43df87bd034a28da542c299061e03440cc837d0d461a9c3238133025a0424423887311360d245424a79853201d4187846710fa1eb43a387b10f6a0d2402b83750d461a9c474868f125a191c51487bd09021efc0d288790262032c06a81050c270c6c18e85f7049e125c309404d904a01345478a9114f220dc3f8882094f30c3c53c84770bb62a4c432860b11892a4e2ff85fd10bd2a463e787f10fc92a3e3d187f10f1929e64ba8a78951b190c32288e90cb20bcc3008a8b82be081c038815c849b09344714a899212279a53eca7714fa042442e4a878da61bb421e84fb072e10941f14a8580a2012c47488749507081c4c24a7d86b229dc09980ff0c8623a44f38a6910c129e653c87af0fe21f1253cc0d114fa225443285db0c1618244628a7911952a063458a7f8d7e115253ec5db14f703442ff85fd0bf6215442f886314f312b40cd864d147710ac3238a3a94ef04bc32188e9139129d614e85bc94e716f4537c6670e350e4602b86630d6e076c1e583cd0722105c1cd898504160a4411941db840e076c1184933882e18e41db404d904a01d402687e9106e1f2c3c4881f0f5624cc23c8477104e29b44184933862e0a640cc837d0d561bd435386470d4624b4068812d0266015c413893314e60d345374a738bfa20c4538c4ad123d29be2fb84d909be140c418493381fe20bc4ae85fd106212b452684f4809b01d4108804d12661e9c3d687810f4a1f1414c834908f211dc1ba87b50f7e1a8c2fe88e90bae279c2a287c0926708443b687830fca11e423b8a6f0fa91db63b688010fd61e141a48a0908f211dc35187f30ff623a42fe888593ce175c2a287fc8edb0a6444287a30f160d241ba86a311d2279c3cf876d0f3a11d423487930fa61e6a442c47908ee2204427883f14da2122440c29903320df435188e908ee11e449988851101228e26c85f6910b11b444288bf0fa62322442c46d08ee272407f854f0bae17f445c89991181220644a888f0eda2242108c30b061a1e0a03ac8810f4e0c943d6404d809a01d43d387ad0f021e9414c834906ea1a8c4748a2913ce1ef43e987c080eb0f0445187c70f9a1f5c3e887830fca0d2450480d103321a8c35286a711d21a3c32c8647025a04cc0828a7300ea221447e821105e501d603a8a7094e701c4538c15f095a29be3ef8a6d8bfa2572451c8a30f0a1e8c3c5878f0e861e5414c834906ea1a8c35588e90d1e24b437a89e70c021e7c3b688690f3a1e84256819f096213ec27a831b09c213742fa84310abe251a451c0d1033221c43f5834914121a8c35388e90c8e28a44f3812d0ff21ff407f899890e30d3c0cc80d105320df4353864702660144025812d0d461a3c47488a3110622ac42788711109228e068819905320df43538647025a04cc028804b0d4623a439b8871108220ec30089848e6f0664068829906fa1a9c323813300a2012c09686ab0dea1a9436a86a311d224cc3008871020a040453687370bfa175c2a288a310f62612536c0d1095a13ec21e8415071e2612026c04d0f4e1eb43c087a50f6a1f1414c83250692015c1ba86a30d4e23a433389e70f8221a43e18537046a0764503c53d137f145c28a89378816))) (q (q (ReplayFast.packedGroup 6 0x17fc42d830f0bfe2a4c2fd885110ae11dc43183c30ce20d5418781e310ae21443ae87af017a28a44f389c910ba218407f8a6910aa015c215817905520fa44fd80c702d205bc0a6806d063a1a4405543e98c8619243478633063a01b44c4417980ae0c3c4e4810508ee21d449980d50c2502f623b86850d161a1c1f486910c961cec329831d0bee05e424b80bc8ce30c3c0f188570eba066c0ca81a30c6a021c30e86530ce61ad40008a2913ce272442e83b710c203fc080812514d221544f586b70d1e24b418e85f7092e0552000c6850d0e1a4439d831d063617dc2fa84970abe00021e1c30f0bfe17ec43181e3152611dc42b88510eba0f0c338834506ab29ec0688355095a29f4024804b00a221d44748687150e1cec2a285f50b322182338c30f03c611dc42b88510eba1a7434f86b307d228a44f389c905e621741db886101fe0404103861514d2012c06a88550c2704cc37289ea87d31a2c34386f50e7617dc2fa84e109ba165431a8617086212a427d43c3833606540d183450d3618c20f1c20b0b3a034e17989090be902163c6804d8bfe17aa003c04d000e268a041c4810bad001e00385d31089001e10883230692001c4cd80850ba61dac43788970fee1b240ef86a305ce23a4347892d019e034c0414085869219ec46b88e90d4a28a44f386c906ee0dd43fc87fd034a0a9c3fd83c30ffd001e191821104be266c04283e90ba61eec06782e703c6001a1f4c3490cf6235c47486a51452279c504837706ea1ef43e081a5054e1efc3e183c3890221a2042c2111336097c1a4832302b602142fe85fb0ba60fa435188e90d1e24b44e482f306360c742fb85f50202041410582070abe125c0aa867104a90136108804d116e1e8c427881d0d9a200419286130f8a29e40cc80d111020f0a309c15b0c261e8a041c9c90202020a309c3490d921a8c4748a29125a184c4e4874f0bee0404082849702aa139c32a86ea8c270d2436486a311d21a9c323892d0d1e0c9445b81a508ee22ac441877d116e202c06580d50107184c04188748ed3120c2eb46cd8d9a22da38ac057054e14dc50845a5872e14f40fe851684fb17d418f827d0abe021c38a85a48d9b0d243d182110d9a1f140cc80d114121a8c35388e90c8e28a44f389fb0fa51b36366876d01be1da23b6c169018a1da6167871c8dcb18f4324404d92d60132366c07d01e205ba027c5370856013c1cd83cc8c5f0b3c300c2d10e3d14261688724817b055405e810102590fa64588931116904362148946810b162c2f7400786921dac43788970f760c9c50486a311d21a3c49689c910ea0bcc18d85f502020214103855f000e19cc12a404d809a04341f4850910090fa61f485090f0d0fa61f487e70a1303c40b7802f05d5140e35d86f508710fa610883490d921a8c496868f11d21b34354410d842201d408687ad0fd621143c5819914f203443b683c390e221e2086c075009a007400482110692140c2fe85fb021a1e143cc878f0e861e543c0879d0f420f0c364876d033e1a8c355874f11d21a3c37a815102a60bcc18d84b1040e094446e410d8bfa01d408687a70fee2a141f4876c821b14241a485fb0bfa28ec35188e913ce28a4496868f00ea0c6c4e489e3049e03fc08081050dca1da408688af14d222ca281c34900ea013400e80090422140c3c287990f020f0c364876d10da1a8c47489e714461e7a281c34900ea140c3d387f7033228241f480d10eda1a8c43c88e91109142653c862f0f75140e1a486c90d4624b434788e900ea0c6c4e489e30bee093c080810509b21b942818a790c5d140e28185d70a9e04360cc83490d921a8c03a88e90c021a9c32386ab021a142423b887c8dcb1ec4309450985321eec44587910a11043603a88b10f7e220443e404d809a084408687eb108a1e2c1a782990bd617f42fd8849109a0694548410d82b608441a486e50f0a1e3c3a186c90d4623a449688250bfa0432412c3490d921a8c496868f11d20c940ad85ef0ace1d3c4e48825017e05dc0f086128dcb08443724a9b8bf61d262a185d88dcb0d242f585fd0bf628ec35186a70d521aac474868f125a191c35d86f50dca1b343f987490ff61ffc4b8c1a508711b361a4860113ce28a44e489e30bea17dc08081050d9905f600b80190dcd04363ce89c90bee1d3c0be84df09ba02fc0aa897102192a5e534880c95230dec35186a70d5623a447886470d761bd40e2884b087220fc51482f50f66211a21cc47700ae14dc21589fb079a10e427d46e58692279c51489c913c60bcc2fa85f701fe0404082820b0d9a1fe453487fc8d9b106c0ad8299064a1d3c18d814d092e09440b5815500da194c32786cd0c6a1b942d28051034218cc21884e694771b243fd87ff12630694153837a904b0a64192874f06ea0534352816b0cea01b4134474f85320c941ba831d0d221a923a4c3490fee22c44458299064a069423d837510f21a8c063868f126205a239bc8e913cd1b2614c86c8809b08441768825009a01d43a7875b0e921d141a48a7911021cdc43e43558bfe2a4c2568467061e0d5453d4a19833612b423b8a3b143121d61ac830f10ea2722547c2d10e252a36241889495170b4441e4a858692066450486a30d4a1a9c35588e90daa191c37a87309507006400b883c94e3006400b86f68fa722fc46487d31129) (ReplayFast.packedGroup 6 0x12c63ec8aa281431f343ed8aa90f9617ac3c187d10e961f5c2ff85fd0bf61f3c3ef87e3042206942e987c901422aca1a4c5910a51057e4e48683140102860d2847706920c9c06884ad14121a8c35286ab11d21a3c49686590dea0bcc18d85f70bea057c25884fb04fe157c050840295671e9432f832515631f1c16782d10dd22abe0788aad83f60baa437c10909be21ba32fc34906ee1a8c474868f125a2724179831b063a29e42fb85f50202041413f81d1092e055410a865f0ca52aae2fd8730955326c4553c2cb0f912a8e0078019002e1ba253cc34d000d00060008a7915452a96165881c954720dc1658aa28787066c256842b078500962468024954722dc2e9881c89af14dc26b4aa18b3217ca54fc4f90b6217e254ec5bb09e217e21aec35d0bed2a5637a866a920314cc2cc890094af295c2944a918b32001c47985b8951b0a342d44a7d8af217b253cc00114f221143cc882d0596204c53e85ea950f278445a4a85869a1b22038c00f00e12a0e1a68a0894fb0c542ff85fd0bf6216c45888b506460a9c0d2869f06fa22cc35186a7125a199c44288af14fa07640ef86710fed29f645a885b054e0c541f48a7b80da222a53cc5d30689183e134826700f20944307862c86d30e2c1c38369144905e642c817894e314b44524a3b801e29c2508c1df07d116962d2846093d3164429349e38d4624b42fc45038a5e153c29e883f10961664281499b83be26f24c4c6a3125a22121a2c3450bd525c62a7883e926316242bc80aa922b2054442c34d136d02ae40880aa91031ed416780df0dc121f60d281990f7d21e64158019001e005c3884825862e0a9c0d2882506f50d1600085fb068a20d4438c2cb10350d160008345103e0b2c402486f88ee280422988518dae190a281c42b0b761c8c38d87210c4a140a1a2c5ff00020d1441082cb12b5169608c84e908b90f0e1e185ba88731bd439043458b4a0d1421c480b8a7a14521a2c2a7068a0b2c2fe8817102a0d3426f86ad10150d161a2886f07222142437c34d054e17f440586a3104a21b649680071181214615388910b320d342fa87351015209635586f50d4e1aec323831712e1202e18b85fd06f606943c84345862e17f429e806d122a11e41a281d90a2e0e5c1658817069a1c521a2c53d062e0a9c2fe805708f214dc11a866b0cce1af438d834508561e46165881688730c5c15385fd106206941a6837b0d461a9c355892d0c8e1aec37a8007087220cc41387910fa726dc41747918a8a17ec3a7476d8a4e14ac3aec28b0b511d3e1dc89e90a4e0a2c2d4821f0ac6074c28a45a58ba61692398c5490bb11bae2f986e5920a1142366c4a309521b2a359c5670b2216e234fc34d0d3b0dd434cc735000d19c629e899e8b4b1e24276c2cb0f0d0f0e39086f509f50ed63c98391890625d21b6c63d0cb60d162de85bb0ace16442898527072e0ebc1e3406d890600962a285dc800f16642fa4001800e01b445b87a3109e00942e9800083c7186435983b4810b1aec38d407389062572000c81d00e6213c4328085118a00044f088ca810b176c18784670902123445f889502122a52000c5ab109e2194176800104be0e2c1b6838680030d6418788ab11061df400089e712722322012c5d312b60094039c0c701a20bac3e2876d005f00bc0b7402590ca0c3c1ac86091196078c30588c508ee22ac441877d010a0d1451489e713920bcc45f88c901fe04041038a69112a14dc2158391125a17dc2fa84dd0b2a0094039857108050e4623b830f0c8601dc1c84345853a22ac441877d0d121a2c343865b0c961cec03b85f70bea137c2ca88bf080615c421485bd0a5e14dc54685dc810b219430588c508ee0d6430488cb061e22ac441877d1002000451489e713920bcc45f88c901fe04041038a69112a015c2d2853708560f3435b86b90c7a24b436a83c30bee13b421e4001861e0d640f184770d1623a4343864b010a1cec03b85f709c2187c04386350d3219cc3298345000101b6003806d009a20e2319c00f1505184e04386350ce6194c12a8155063d100e26e84e1128d01de02881a30265009618789c9020211dc039887503c20092039c29d00a2068c21881330c9218cc039806f11b9009618789c9020a21d430e804b0d9610a42548077073a009420143e980ae14dc11a4085895a066c18781e308ee190c36986ed0c2612c427a84fb0d0e137439d85f50b2a1384218894680db001c042806d07d217aa309c47709d60c3c0cd873082fb003c0be43e98bfe261a036c35900d902ae00c8017001e1c2a036c06d01550d562408956815702ac2f542658afe17ba0bcc019002e003c38640ab861e17fc54985fb10b61d7442888570fda218c23b829d03c602ac1aa8a2913ce2724179885d10c203fc080820714d2215402b8537085605e41e186230cb618cc11a82650b790f0e21584770de6192439e84fb13f617d425184a901aa165446e43558d121a2c343863d0c961bd439d84390bee17d442a84df0b22166442e8861017b0ee42a2852681570c3c0f1829d10ae21443ae8195034618740558a2913ce272443a885d1266218407f812503c229a442a853713d608d433686c081570a7442b88510d121a1c32d873b0bee17d426e84df09e216442cc859510ba218436585710b7a14bc29b8a6710a901b61ac825f0bd6)) (q (ReplayFast.packedGroup 6 0x31407580db107925c652d88450b9e25c252dc1cd100a17444b8caab109d073607e80c501c603dc41e40fd81fa213c2e881cc908f121c2ed40fd81fa25c442385ff107217f442485fb109a03f42158a5b0a7a212a2f8c47b062e17c252dc9170f9a0a9c07e852f0b3216ec38b88f1038a0b5440f484790a2211a21cc4ad085611d40cf843894630ec437548518bd215e459c85ea81fb03f43c582e5108f21142e981cd859e201207ec0fd109e2d5c2ee40fd908e073407e85dc8be306941538057085614dc09986490c8e196c35386f10b760dec2f884f881fb04840068015018a11f416780fc908f245c3e68317146119062ff8838839b211c5ac884d16a6073448b87cd018a031c3ac883b1082190440f85d90bfa17fc4248a5b10720694153885115ca17cc3a088e10c4a0dec0998abd06a2012c0814ae58b221664572884a90a3114c428812c8c83211c0848b530c821a2c17a834f1463287441c4641908e042448b87cd018a031c32586bf025e190402b85fd146220fa5adc533041e166417b8b1f0a412d662ee8b571696213a5abc0c50b9e17444228805088607b428b4b558bfa020a5a9c4670bb9245e2a889169673210c25c8b38922f245c2ec4b51833604b248bc0c516a220142e885d3109e21142ff85fd0bf620e4424884d16a6145c48b80c496a7031c0ec803303e6079c3f589ad107a0a8406e878b062606944de4b5183ee2c5e06280c3059e2c5c28b4b4f86da1cf2382c3b10e092d362bf85e8969717ec2ec4b4993ce23ac1bd4b47814a000259bc6bf0e05031606288450ba62cdc4024b4586160d3c5764b438bfa27725a0c5cf109e2cf62fe85d8948f15442ec49dd8bd617a425b8b3a927712fc2fe85ea887313ec21c85bc8e2b11ec38a490d8c7a1bca319c317054e0fa2287cb2f06f903163ad8b37100a1744427890d072e0e8c1d5883f0a1e12e449d844708ce122c23e878b108e0eec062884b0c6621344a6c5fb04c918ce42388490856296c52340c5900a1d6c29e852b040a075c58e82dd103e03141848109093e253417b450f921a2cdc40285d1109e2cec1d1883f0eb624ec2878515101615242a883bd109a1f3431984a1087e132c3d689dd0fe220e24eec84908560c44153819f066a0df435586f509f613dc23784d908ba211a319cb3d088d143e59b890d0a1e210c1d48633100a174442785dd087e29f2486cb37100a174442789dd16761464289890d0bd12cfe0f581ff07f12cf62ea85e69677210c2bc85890c652a061d88a80966b112416882cf16692ce62638632966f0bac16881d5040220f2320c84714b6190259ac3ab07252cce0cb837696630cdc194880495170ca45454a1f8322287a597c65b0d512ca6165832310392c1623e845c858328a45828a6a85670b041594b27869e0bd248ec91d16552a9639a8a78923b15244658aa51652182c4328b27054e066418b8b0d0c8e1a9c48e837b066a0d3c596881c96532a9429e854f1192225423c8b290d7e174c40e8a2d117e0ec422a8109165b0b2c41b4b29954a28b4381854f112a14f446488bf07621524465852f0b32147a31cc8f103890ece290851f041a18e41d94aa5918a2a9441b8b29165715443f24b298a92232c187854f14322252552c8c50a92232c256819b08ee03442a887e5154a2ca45954aa5862a2a92595c4fb08562c9a594c6f90c4a27ec593c54f11292c962328b2396162c860c1811a963f18fc34440cd809603340994b1d85aa0b5c1c94103820e040c47147058a6a083c18585230e0a195c4f34b1b88ee18845354b1983fa0bac16882cf0a322c5e01a883c8b2f211c1d8847900ae1b0436f870507920f2c22a85230a3e0e6c1cc842f0206041c1048596957f191c3784a8b866e0cec19e88050fd61eb455f81fb03d22a2a58ac60905752c4e26f85f296230c3c57a42bb85760e2a587c52b0a4e0a2e145821e8abb0c7405f831b063a15740aa86550d952c3618b80d1033227ea585c46508ba046c2ea818b070d2c262a78b07891a1772540ca8105ed2c1635f868a926f202c49b8516960723cc2dd495592aa13ca580c2eb15ff0b4416781fd04021b9a57ec8c1145e22ea57dc2d10dcd2ba63e080f115d12be63d580f10e212476153891c95ef0c3c18b882095eb0d644854af386ce0e1a578c80d0a8a2062577c35915db279c575c909000d12660a9849895d31f0406f870095cf0edc1e54ac381e2037c3924357820a0d5a050c6af158602844a34ae5843a14a255fc2eb05a20b3c55f432d86520cb44034ae38b4217d2570c17706392b7e3df80df01e21c7a56ec415083213ca56dc2d10e212b6636b845495af055418e415d85e6057417a435786ae0bd246ec0cb11b92b564568019001e005c38e4ad3834a0dda568c34d054e0c8c1ba4071913201c2567c5870b1a2b2a566c57f0b122b2e4548019001e005c00d4ac98afe1ffa563c57f0f852b1614e82a70fd92b0e1b0835f0c612b0606f8abf81e220f255ec051034204ca55dc3271573067c1bb46c781be03c438945978c22185431885970d8d2ade25184f4956b00ec01c8130956710041ff843c9553105420c84f884fb279c13e474f8a7e1d3a551c64b02650d2e14a834b06e9126625184dd093105d60b981750bed280620d84190be50d76270835c8cb30d6c050c59d0be9000600080a10fc9) (ReplayFast.packedGroup 6 0x17fc168870c98172a4c4624c09905a0c244094c0797960c345df4c058626216a601c5d31005300641b830903ee20725fbcbf717b6174c0fb878697ff260411148cd919a1e225fec58b0a352fee2e7879897f3173c5fbc9930f312fd6431831310352fc64c985cf17e12fce42f860911852fc642d860911692fbe45888b70f76137c2598b8297db0b2c4164beb8b9e23125f4c5cf16592f9e165883497cb137c5f1c4ad17052f3616b8bcc97c30c4c4c34bdf862621925dcc5dd177217625eec85d062620525edc559051e09242ee8bd987aa145a5ebc10906b20bec48489b697ab2f441848bbe97a720bc184881497a3173c4094bcf8b9e22625dcc48d0c192ede5db8bb910412ede1898bb6979b1c2c189870c9797173c42d4bc9918a2f1e2e788b0978b22fc5e1c5cf115d1b6625686d8978320dc5dfc5cf10590bee1ac82fa977b119c5dd8b8b10b61e34236885c97772eec5de88b108e222ba5dec47708da22e25ddc7990f3a11a43cd4bb9900e0c243c64bb7919a200a5dac5fd135d2b5e3298ad6976701ac0a44bb1828a009c0a44ba997521f3c189878297530c4418a878c8b870f4c3e783050f950f4e188830710410dfe3ed87df08d21f72146c2d5072902c612180b1048907c610d85470bba0dfc16b81f106060b54021852b072a0f4c4ed41f18a8e17745d7883b04360a34295804707a6091412385c303e12d9e2e8881686ff0b5c5d441f185aa0b4c1bf839516ce07c404582c8975f086c4924bad83f2079c5d5c3950a552ea6036854704362e9416a89ed07292e9e45885d3102d2e9610d8a3b8a8e14aa1e9c3d307751ee63dc8a3a97470cdc5cf4ba18a8e17725cfc2a706220dd22cbc3b108de137c2cb4b9d80ae11ec0994b9b93ce28a43cf4b998fd2077c3e544a7894e137427a42bd885613ca158c2bd05620d9c04d811306052e5e08a847f08c1060e0a58183028d14ee29d88fa8b0b13342c285ec836f06dc0d5809a972b11f42234b93834a0df25c8c59f128d2e3623e8b8c971f1cd45694b8d932617742a383bd17012e2e30585de91c7082c10388e29713063408d4a81821211cc5404b1f963e148a5c3c8e10dbd2e160d289b7026218943a04b838bee237c27a4b8188fa2c142308b19031a111c5bfc49b09d12df608483b108a9020e30380828c23032c06a8610928303d44a04b7b8c72198a069c52b0a4e08142c880d296f303a42264b77925a001a5bac5510bb92dce29e85dc96bb181c49f49278b32249a5a0cb5d09e528c60db81ab06ce2d02271c4e30b3228c25b8c59d0b2a251a5b7c92d0bed2db61bb89f102612dae013803304892da6215853113812d9e146836a96cb120c4bd4b6387320f1a042c4810bb9015602a842f16be02142dd4b618b320d441068927800e249c2924b5f8a620ec41e54b5d827a11425acc0ef16692d5e275860c968f2d1c2fb4b538e7617da5a3c90508ad2d0e19d8374968328941c24b3b875a162420485ec9673145c28a858907592c9621584f89293252417a4b1988c211740c680c102350b8e37c86f111c20b8c1be4b178bf223cc3ac4b03840a0a843934af38b6217d2171c6670c8e04cc171823495cb24d427c4ac1877e120c1de483f87e215e4316c80b107e144a03cc61f0c5a01e252dc3970a2527762c589dc947f0d442ce8297160617e2511c34f05e527760f9880a92ff0d4414b837a8d3724341e343438c621a6c1a1497181fe0bd24a2c3b10dc924ae07684490056051a48dc4b9088d245e1d289cc821b10c408647698aaa1da2476c0cf0c9921462388ad312421a8a420c7350cc920fe01b83ac907b15642ec483b8a8e17623f5c34f0f9b25141bd475b926a0dea3acc42b0a6e16ea394c42b0cd11c0e2448a228cd311d427d4665834a24aa320c6fb0a3d165e28f87030d7e1142281c50315e60d9c0d5897f0709140e0db82bd0715125614e83e8868b19a41f441cd86160a9c1a788ec81fb0c5c1538199147e2c32062c665039a21142e7884f1686165c33281cd108a031407e8ac10f5a296c3c58971109a245c3e6884908ee0d1458c85d912721fac297854f10960a7441f859907850d1624a8a5b0f16031407e866515821eb4424819b0b2e073442285cf109e0b7c4b8884d122e1f342ff8839014a0a9c18b83450a06246c26844958cca073442285cf109e125441e86408b2f19940e688450b9e213c06280fd1582296c48b8b3b092a17f439444958cca073442285cf109e031452d875b092a20e42f589dd0bb2176c49c849b0a9e0b2c1de849301862c9224ac665039a211424a80c501fa2b043d68a5b0f1625c442689170f9a1d6441d8841107a27f45a0883f0a5e14f4586884b145a18942cb483d94b61e2c48b87cd062e19940e68845018a03f456087ad12e221344248a19107e153c1748b168e5317fc2f28b468ccb20142e8884f01fa245c3e680c50cca07640ef87eb0b16146401a8ae48ccb20142e8884f0cca1fac2c585e9100a20f42a7883f0ba2213c4b8884d14b61e2c48b87cd018a031c2fe85ff0e522122332c805107a153c41f85d3108a174442789170f9a296c3c5831512e2213406280c7053a0fa433288d705ce0ccc3208850907b20142e9884501fa0314061883d075600cc28b47298e5220e2572c0c31079296e07e80c514b620142e9884501da037441e4a5b81fa)))) (q (q (ReplayFast.packedGroup 6 0x16de2a885b68af7233408b87c9148e154448388130b9e256c1b783dd0782159c2bd8bf10b6f086c4e889ed05ae2eaa2bdc567022e1f245238551120e204c2e7895b034a20741ee842b08f604ae09584fb06e312842f6412b8b321bb4379892d0cb6001c1b885ba822f0f7423d8057062e0c5429b8807022e287440e812b053a1f9c4f4875308560f042d5844f18320eec40c85b70e7e1db435e857b14b60f32095c315022e1d4c1ee8537085611ec1e08b8d025620541dd8c190b6e2d3c40c412b862a0c5c4038117143a20742b383dd0a6e015c483881314b612ac215847b079a1ae435d86d50de204aa5c6c315062e201c08b8a1d103a0f7429b8057085611ec2de87170e3624b435d89eb075e16dc4f4c815120e2f422dbcc19162627a440c4117971a16dc18a83dd08f623342ea8b730ea60f0440c83bd0b32306440a8461022e10ac3a984eb08ba169416a84d909360fdc4aa84ab102630fe1d58444971b16dc18a8b8d07b930f63ac871711e214825eac4df16492e365c68c19102a253c5e845b7862a0c5c40383dd12b620742db8b8d927220622dbcc19102a253c40985990a6e11ec2db8717125a001c1a38b8d07861ea45e9c5eb0bd212f44984b8d851e0e122dbc537085616dc2b385e887bb0f745c68bd30f920c5c5ea84891026173c4ad8c358a9e1762604c54f13212f561ee897517192f4e18a81211752153c2ee8a1d0912271c3f24b8d8faa0c5440643dd8242017c1ee880d0ba22c1e44a89958aa228724b4c551120d23360908c3500be26541e08c35024223342758c3d143a2c1c61f88030ea625a42e78c09171a2f4c1dd85ab0ea62754295876d040a085c1fc8bd705b603124b4c121119a30f450e8b0712d230645e9890717a930fe09088cd187a28742e88b06987b154461acc2910060c3c3e44c2986120c543e54b07960e207260cc5310b32165a375c8cd0dd615440fa82eb180f00d428b4bcd8a8e2f32375c8cd0dd60b3c38682d111991bae0fb830d0aa21baa5e6c4870bb900ae2d585571456239c2fd802b179a23342128c0705a20b3c4ea8711061a303a5fdc5d1100d2f3616a802b059628ac5fd8bcc980b1ebc18987a897f700ac1658a2b11ce17ec41e85cf17de155c4ea402b91ce17ec3d1802b17b52f8621681a709f52f7e21684f88e8b00dc225413d827a115a015c2cb11ce28ac02f8745119a2f7c3cf85570bba07dc40585c70b7e160428b82490a4e00ac1dd847d07592f7e3c48a2b0f1a0d3c47385fb0f46181c3ce805f0f261d1428e83bd17f62e043cd846f128b137c4a289b697b321643cb830d10552ede26f8450919b2edc466878c960f1e8c1848836932b209c184880c92d3206418488328ac3164c1288560929720c4186885e8db311ec21586d8907b2f7c40e472f86621eba095c94b025610f2375c2eb059e0b4428b80350e211b660cd84b309f61cbc2f14425906e0c3443243dd90aa0c4c40643d5848600a4123423d902e0c4c42f405f932a1b6402f823d1326174c604423d932a1b6402f8bb7047a264c409423d8b9e156450e881c80bf265436c8c051832265458386d9180a2f8440381a50ea625a441e899317de0f5423b8559089e137c2e7881d0bba17ec40d86eb17e20efc2cc8b130e7e1bd427c842500be08f45ec405f80be1d4c58e83dc80bf017c1d383dc97c31b644ca8c051326174c5f746eb84360d2437543d587aa2f7616980c487ab15642e78b650bba2f745f08807103a22143a088e1184e0c943f381f304920f545fe4be193262f82613c34d034a0de2610c5d31035301641e8559143a264c4ca86d91842173c6024c219346204a602c559143a308440e4bef980a204a583c6d90ab22c1c5f74bf190320c4c4304bef902e264c505c5d311611bae50586ea842707441094bdb8ba21e1a4cac6d91329101e20384348db31b642ac81f717720b3c1688517006a1c4a5dec48d12f52ee617581e503ea2a3a5c5c2cd15151b6616586d918521b642f08bdb17e22d942ac8c35177207dc16680c506b22e2c4c98bbd115e2fbc61382ea971715645c54bef8f7622c40cd8bee977317842d58559177130d62e786d898030b445fc82cf0e3d2fe60788bf88db32f6c5b28559186a264c2ec897b177a304c2468c0b180230f450e885d09be1b643d782eb05a20b3c078870c971712345c54c3d917e137c53582cd1206031439d8359136d30d62ac8821143a20da5edc30d17b6264c5f64bdb986a0b2c5ed4c398b9e22fa61ac30d186a30e261dc5cf106d30e64bd848d186f0b2c4184c358596137c0d2846d061a30bc2568b8318670d34618c2cd018930be16882cf0e222be45fcc1f505d52fc62ac85d917f22fc460f4c2d8b9e22d25fccbf9185a1e842fd87a2985b2fe41868c2d0bf62f9a616c30d165930ae46285fb11852fe65fc830d059630a62e789931059309e1678ac297b70c345b2882e92d32f6c0fb8968984b22dc2fd88b49847217415087f897ef216c15087f692d320f45fb8bdb12d21744610c3131326174c6094c1f983e18242ff88ca983f218c2fd8864983b181c305886292d3264c40989691036306e2fd89a498332d945ee49699832256c15089689833264c5e84c178ba220da60ac4a11705304e42d85ff116d30461ac8006981f1c34304801a981b111c22280e30725300660081f503ca) (q (ReplayFast.packedGroup 6 0x153c44441bd93fe22740de88a118a2318e510888898c327642e548ff9112122447f498387b2260c1d380668677107c210833b18bb2c1447f4c5198ba0b1219dc2c5113a3144450833b18bf222462ecc190b950cee5c3833b10b2316e2a78a1c98a30cec42c86b111ff174c44c433b8b960cec16282a70b322f3c3fa88ff12de22b25e7c3110666256219dc33b165f20ac47dc34d17b922a659785ba86770cec2e5c8a50b9314f4628433b869e0b1418882a707e60fd41f58533039a16642e88c59066a22b434387b9189a1cec38d88a0837b123c0de42c5867622a420e84230a9217242fd88ad18a6023c19d88a9083a108c2a485cb013217243048bcf11f60b125e7c8a9067615245e7881103ee14525e7c8a90846107419d85490b9217ec5c3c5d111592b361a78c049573077c17349df866a2ae22e6c20f05f115360f481fb0d4106f60de8a5e8677153445483f307ea2b342c185810a92314445287f5044a026404789df10b20b1414c833b0b9a181c45085dd08ce2e1c18b879705ca2f3a5c3c41f0842173c44c8b0505ca264444e879711120ec426f8b93170e114258dc4df1635316618389e68a9b15343ec4c5780ca260a62ac41f0132108c16582cf0a4e088a2a6c54d11520fcc1fa8c55159a22b262ac55718a202642e8881105960b3c1114c51883e108c2934a23860a288a2a6c8a918a222b42a681f718a71744408454d8a9a239c2e3824298a30fcc1fa8acc946f066451b4c4f899a12f400c4c4d8bfa312e26285ea988f13342c485ec988b241c4c883ba9747123424083ba953b276444948ff91fe2e8a1e9c3d3100e0c2c4014a4f91d224b459385a9949e17da142c2850b511c6e353871b153a0dea620c5d111950f8e2e8881a87b70f8c1ed8545077d2efe40d82a70f912d1e3ef82a7118529ce1f4842b14e52be63c3881b101a0fa43e44adb90be218c42a8c1910c127162c6857d003127063ef87d50fba1f2c3f0878309be0ec40848b4691e7001c47989c0881b1f7c3ea87dd081a1f823e9c81b000e20623a2c7d310611b0e4e287c88b83174443245a7890a12441dd44118bd2103c2f5440d98321f8a1c0c35905e50b0e25c84c710f106de274808b030e01ac0a141b382b606ae168807f02d7080415a407f85d60b3c57c402d805a06440d981b90f1220c403f83470702311441b816b105a11dc2558b8309be0b0c417416b835606dc07a816b05d50b0e4a78bbe8357200c016807f070206dc2f58c1682d71d1415a407f805a1d5c41581ab0d8618241c2402d962a00b41618c46805b311c41587570b4e06dc3618609070e06240b5802d00fe103420885490a25169e0db81690b4e062430483868b4f1d5c41586c3188d15ce03e8274836f06dc62642b5859e2b6a12ec1a300a204c20dbc60918961d5c415825d035606dc36185a7070a0a1c2b9856484bb312c6208803056a2c541c582cd059e176412e85c50b82159215ac2b5071531066208c16989b2f04620c6031881312e26484bb10f1312616d8710988f18241c54c458c06310e2f58c418bd2161425e857510f1309e2ba85e8980b1ab45694bf38c1a176a573c4b3033e137c2378b8291cb2ca434f46b18c16211a2c0c5810ae62b52105c537054e015c18b847906f62394353820f0416081c32386bb026604c406a861102122614358842f15cd1a0e098868305f123964728232869308141a4465f82ae127a154c30d0cbd015615480548e2b0c5c38a4ad186222b42050ca0101410576187815c80ab14dc02a485189be21421e1c47907852dc620d8b70821b1054086494986122522471c03d11c51f3618287cc820700ec0814a65883229925a4c30b1691057e186815e880710642014b39801a2ce24f6c225000121be186886e8ec31d2c3b0412b825627b25d6c54117592df62358b7c957b0c5c55e472b85b61caa4ecc30f13b11bae09086ea96530ca45944933807e24ca5f8cc1d17e52b0e07a8ac28d8f039c3634acf8afa2b3a5d5c57915992b262c58ac882fb1fd40be4ac1808e2b021dfc047077d0ef602383bc971b17ec4bc49db81820522140c0ff032205120c1c05b13b609241408222823f016c4958183023d2d3e1d1844894b715f42f449f1821211c45a843c7885614c41e3494392860bca4f4c9f1025927661078a80939f022c030811f029124de4068c1910292336353837a8583137c160462d925a17ca1eec90516250f4623283d108bd04ae2a989d8822f04841ee8117025618b45d488cd1389169658289370936169249bc47d088a0eac58e48cd943a17fc29e87e118321f744a789b08de715e42f4462d82560c4c2a8862d120e261c2a88a1d134518b61ee83c1119a18b41dd8ba48c5b04ac18983dd0c5a217460c8bf08c5b154450e857b143a30642e888be8b7b149c3b683f10ac618b21ddc047077516de2e788c88af7174446440b1816201a4122412b822e0f741e088cd0f9215ec095852f0a62241c40c821b13da0b5c5d689368af71d4c1e08815077630645d288188257045c3e4875307ba0f044668551025620541dd8c19139e2062095c1170f9215444838813148e0f74215847b0b9e256c40e836f034a15ec09585e51262162c3f382a1087216f460287230e42238437a84f909b2127c0ab80c5064a309a095c1a506de0f74215847b078223342db812b17e1) (ReplayFast.packedGroup 6 0x2cce1a98b3283c7105c0f14c55807600fc22a876e98a722fc442884e98a31f2419b87e4935b26b440283250fcd313e0cb84f4965f0b2c5974ae795ce22da045c08b00d531362e78894965f2cbc10d85a714752cbe2428b2e974f173c4324a25833e0a9c5124b2f89162cbc5d34bd98ba223125c9c48b14152cbe24585a709222cbc40985cf171320745c3ca9b0b792cbe2458b2f130d16f629e85bc965f122c59789b096f3173c3f24b2f89160b4c0628b2f1536268a597cb2f167b22143a088e115a2174c45a4b2f8ba622ba572c0d901ca1c92570c34d15ab262455d499b8532266a2aecae10ab9150e2ee85db0a8618321b2c0f506c9260e26388a0915b25bc2f485eb0af21fa4456833f0f55228600780191305127610d849d114127361d589cc94f7086c1584a7183fe146252fc1bb035a026a4cfc1f3133d260e00b871286930a9c29b86230cb608bc1a4898294a714f42954a318b22260a516c4cb16f1087610e852a838f02340e34a25964a24d41be49c5938a11a423a888c938b22bc237888a93070a9c3ac449d80b6086c18183d516d612740a0492b8a8e15641de48ff822a23fa429c60710a523fe5cb892b051923f642e87ad86462f72196c2df0f5a0cb419b88388f5b23f4432432b86560cd419187ac91fb0c8c42748cf90b60c8c42248ad897a133443c432b90720cac3d743d5843614ac1ea828c91532c64224426f863e092c13748a5898e2222450c28d1475227610c809a851b0b5c1464899801e005c00c87089113005c00780190e3d21ae1fe801700320e4a42cc0170032003c38040f9818203e2421c0190dc120ae021804708c12046021804506051fd62f5857d097a01c20bdc17b02611e5e1cb87968fd703fc102834706051f661508b928f2f12842264767834a2b941bb471b97121172005c00b189d1bee0058a528d8b002c4e242b180160ac2281c00b0a051a360058a3086d3002c1b442b380160aca007c00b001d005e00580168b93002c5124019801600621b3c00b06cd127600586c486c7002c1b1409b8016026a1dbc583138505be2e483b682b3059c0b7849d02b119762f584110bd2313425b87b90afa1e9a31dc4cb0236096c3d345cb89b217e2095c027089902c609580b08b6b29f43b64421816602e4123441f8a8a264220ec1df0ff9020e2a4808288272b2440085831195100656484cb0bd20fd62fd87c287e722cc53d88ae86e325ac3fb42c589ea100427c4213890629720dac8b70f8a132425d8ad48237132c25c84c70f71041e1a6832306ed002e00588a1020e0fcc59e88ac820f154420e400b8016172a04cc54705c9025e26f868c8017002c20e82c5183222242ac80971322226204bc71b10b20b140058c191112025c3cb81a5083a017c2cc84df036a21ac3b3841308d202641b889cb02361d0439f873d0ace238435f86f50c7e0dec4bf845309f213d405485b5020e128c30c810d0cba18ec109852086e30b1438d88590016306444480970f2e0264597411b858a1c6c42c800b1832222404b879708d2069426f83f3115a272c39f86f506e213d204cc4df069e29ac48289ca812f10742ac849118ad002e20e889d0846002a047c5fd1459002e44e86fb0b9614740058421083e2c1444c82cb07e901a6454837a80171c6c5ec882b083a0fcc4568b650f2e21642fe88a1034a107c04c8097011e1084232845d01fe046c2ea800b002a01a41118247051e1faa38dc3f3115a17fc37dca4708391ad62ff85e88d4317f42ed461b8666233a00fc01f11f9172630d86b48a9b07d410545058c16291a211c48516e910760da87d887e7314c0da87d90aa20b3c1688c5502561a820e0c3b108a106d60e08811083e108462e81b511390b8e0d282a7062a14dc02b82e3164906d61f98225058a107c047841d0b92229421181b5114230646328983111106d60e08811036a17f45c34423836a108c45085fd090e3182211c1c110220b1460c88fe87e70fcc245889903820fd62e9881087e706d41f988ad0bfa177463288a087e70704629433b81de122c59a41c185960b140e0885910560c2c19d88a515de30c21f5c73b0e350cee112841f0132108c167821f0a59070663182ed036a17fc4568225058a107c04c8423059a0b3c1688843043e1a8429688a503822bbc3fa830f0a9a1e5c105c0eb05d507062cc8533053a15bc0dec5b90df623520dac1bd10b2319c415834f058a0a9c62881b511420cec44e8a350f2e14142ed41b5837a2164633882b069e0b141f583f307ea06d43dc886b0ece104c04b808f13ee1e5c0e0819914be12342438889041622620dac5db036a228419d889d058a06f442c82a718a2319c415834f0a0a1e5c51aca350cc9141619d889d058a124462f433b858a06f442c833b1022107c2108b051132176c241848511121e5c412834f18c506d619d8811145a227428281b50f2e29c46354505883a108452f8505090e1314630c8990b9e22b2538c225083e026421182cb059e20ac10f89d914e106f60de879718d228b444e8c67105631846348c6b93fa2222634c1bd0f2e319c415833b1022228463481bd18ce0cec408841f012e1084168811b08c931a644e8b111861314619d881118a21e5c1878c63859620aa628cc5113ee2282628cc6710560c3c3cb8c6313fe314444e4c6786760b2c4084c6598a2))) (q (q (ReplayFast.packedGroup 6 0x2cf62f088c318562d32573c2eb03a617542f549818a7e26821b5c46701b20dac41087cf090a12442d3885d10aa3224430820f076214d45db8b370a450dae1b5846701b22b9c3e587db0f4a0d3c256819f090a26043ee4ae786d6119c06c848509222f9459e8bc1069e32044578ae7111532060cf84ad0b9e260445f4b3d967a31e62e787c497cb169c248848508ce2f94185882d0f5620bc41384df11fe1bb436b8bb7076232244194be58b4e1244242846718f22f941a78c81105d2f965f28c95115e24646494c95833e12b45c184df170e22ec5768aab1179324e0cf837b19230a6415387f7171a22d2646cc57171a2efa5f2c19f105a2f944174c798b4e124424287ab0f7a1ed41a7870519121f024a2c03b007a0be21b5c48b06d62512630cc8911812516505881701ce0bac16882cf18f10dae06c836b0b862f1406c836b0b4e12442428467128a0c2c416882f190230ea1b5c5a70922121423380d906d61f3c4a2c7cb0fb60d3c2e787e5170e25121b5c0d906d6261c5e2c80701ce1cd616882eb059e31821b5c5a70922121439a834f06d6269c0738bc5191a22dc4db874111c20a2c3fb8c8f85a20bac16781fb0e493236626834f178a173c3828c891191322e2e989a4991314f4635436b8e6a0d3c2d38491090a0dac07382d1059a0b3c0628c87110a1d0447086c91601321e17582010e110dae1a7836b115e222c3828c85970e22ca5c4c5d30fcd0dae2f0834f06d6174c40687051712206239ac82d0e6a142c2e98c83859a200a640c827170e20cc60c8c7f955620d239ac485105e056c63f82d100fe0b3415a80c503f6221439a87e898ff300c4164c7d83f61ba263dc2d105d60b3416788450e4a1b240fd87f6968707fc1d6428b85322d0a0b4c15702d1074e295852703a60a2a63cc2010e3d31c628685e8928b1f543ee89450fc11fd62f4858d0fe931ae587852b001a074c50347358e6a1b225d6c2f305ea042c471499d840207b4374450b869e0d3440f40d98a1603645ba42478aae091a159c21b0a822eb44ce42478566091a610c2c910312fce60c86e0944b2e4c3fe450b81b2142c487cbf30bb9142e165850b10be205c06c8b730fbe0c442f085db185623045128c5d121d2896191890f85a62122228c3b108de114247fc469121d142e165850b100e170406c8b730a1603642ee85db0bf6153c1de8adb14062172285cc2111ea0b9428585490c19142e610850b0a7a0b92285cc2111ea17ec28580d911fe0b942a7840c8a17036461088ff16e623d42fd82e50a1620642a782c88a170b942a7850a91fb22ec62e88bc8a1723d42fd82e511fa137c1888c6b0a160b842378c71118e28943e04c7198321de443f88a7033a1f0a635c3350a1628b63e087c318321ed2285c4cb145a142c2f648fd862223d42fd88bb117a23f462e8bdc984303642ee80d918422fce2a48bf2984303645b98c211022176c2fd85dd0bc2153c17082c90ba6309460c88ae98bb0a9c34f4c218bba280c2a783bc97271fe43f98c190ffd2d2e06382e6965f0c4419981df12da318a572c4df11752ade2c885f8922b245440248d1858a23444a3499f950a1fe24c0c4df17050676237819c8a97152c4e148e789ba2ada3d6c28d140506a61998c5c81b30b2c5c982cb09161eb459781a905aa31c42458811091612442428467133e03644738c6c81b32b9407280d90ba61c2a0d4c491090a1eb459781a90086043c089813b1696217456d85570566260412481f90e192d2e0d480ff090a2cbc2338b4b1176137c6358452969706a409d8113021e010c24584910f5a267c5a5888b183222d42ab82b3130209240fc8724969704ec089810f0086124416a85510b9e2d2c2e9880c9697306461082b304922d2c0fc871c933f12144cf41a9891606a4638c987100d06a616b81a898db205440688130f52137c6364c69983222d2473c5d3111630642e8889d916a309447342c9926e206a0d4c7ad05aa122c164805b03510b2638581c78ba61c920d4c1a90f5a0b54245848508ce050416980c5069a071c1818219113a07e4164499f98d20dae2e988148593291c2a88515049202d42e3860d133e0b220e3c185038e0daa44ec7090e4a1bdc26f8be28353122c59781a910232064372c5d3116506a63d682d3018a0b54248848508ce06a402d87090dca1b820d4c7ad113a05040d488110aa231c263bc7090dc2306400d4c7583ca07d438f4c7381b603ac38f4c6b92061cec4428bdc8dcb137c1d88c6a833b137c1d886e509be0ec4228819f09be1b7c36b88e10dda0ddc59984a7033a0b141a889470b3e2c4a44ec06103620502408c811113a0c0a638c2d305fa0dac141824698df173c60f4c6d8762067c2568621176d2f8e0cf8be298d71b9444247ad85961eb4403848b130d1eb63d68b939726205a60dc73111852e7e25e88888f5b2cbc3d68819090a124424589371026206c60d87308f5b1eb424589a28f5b1eb424589b0967b122c3dd47ad8bc21eb424285d318d20b4c062834d110a1d044708b9f09162cf4612873098d3122c4574c6587621ed22bfc57f0a96145262bcc5718ca1f9c633c3390f51319663183350f4d05a625e816882b305640c4816698c70ccc14c837498c308043864c5f83f61c7a62ec29906f9315e1ba83770532067c3d34bdf84021c720cec19d17bd) (ReplayFast.packedGroup 6 0x273416c8c48867b067c19e8376928b25c44cc493385162a1442748eb8d46207e474892d114631821bfc50b1576207a017c02f01b220841bf83591072216c166898c8d7b14f40e9876d0af2202a1bfc02f10b62e9c2f0802f10b61f3c06c882106d61af41bf8807121e23ac26f885d0bba0b34297883912662dcc430493389b2083c2cc8aeb000e0bec39e80ff0c7e118c1d78524921f218c60f893e91d712b406c882111d621745b988610b32272c299873d0c7e2352475c5f70e7e1bd4475839110a923ae23a82bc8f672a244e546bd805e1ebc1bf8bc48d5b0bcc2afc20514ad151604b82f486ff00bc4c341c58b2214f4294402f86d6036401787cb0fb607142e987c916f21f6c256819f0e961f441b687e306fe137427084df0fba177429782cd018a0c9c2a280a1869e11d421587290dda1be4378868f125a238435d831b000e17d432c83790abe0aac050893316c51a6634c8aba86ff1f6c1a78be306fe11d42a2c3910fa9071601787db16f200bc3d2836b038a136426f87dd14b226c43e480e7133a0baa1f5cb710be9071601787a501b21f2c1a7836b038a1f2407382cd05d60b4406282cf0bb61ba42fb85fb03f600a43a087e30f8e052c4708325054206441bc41c5805e26c20a3c7b3164d00be1b5802f033e0fac1a7830b038a051c45b833d06ee1a8c47489e711d5051e185834f0b9e013c5768146838b071426c84df0a8a22bc35e836d0d5a23ae5b988b28d7b0c2c1a78c930d52196c35188e9164e279c51180ff1166081452e88690a7a222c45a8a310a5115160e285d306da1ab448784df0bba067c1a7830b095a0a9c1bd86ab0dea1ca435e888d0a8a22ea35ecb7307222242356c30b069e083c576881b059a03144758aba838b0c2c1a781c50d5a324a0e2c5d306da071435e890f96e6231a35ec30b069e067c15386ad06f50716185834f041e07140cb8c31103519a606d80eb00350fae017836b01b220b41f584dd09c2137c4178c3b095a067c2e988030bb617ec41a82a7059a0314193850b021b208c3aa83790d461aac49686f5000e17d432c88330b2a01b40868669104d13c62cc82a709be13841bd80690d4610ac21888f107650fae06c836b1876174c40183eb059a142a1f5c3eb09df2dcc41943eb87d610261b6883487d7067c15385990bf21d044708379064e30c20b5c2a70b32278c1bd402f86d605ac01787bb18f20c2c1a785db0bf61f0c57683ea880f03ac55643eb96e61f021edc5fb1365078e29e858b12d615fc28a851308122d0a017c36b005e243a0cbcb530701051e465805d8a921772027c543119100be0b5834f06d61784027802f018a01743a085f7110a136445781971026051c612893f1169065e18580e7190231ea0a3c30b15a21a8c474814680bb0c2c1a788e10cae279c4598869116a2b4440980e718f500be02785e102d6036401784df115e017461288b500d717ac20885e9097a15d4038405d85b60b34409830b069e017403588b2805f013c0178145955622d2017c16b009e0c2c1a7836b01b216ac64a88b3028a326401782d905b61c920a2c34f06160b344098c9511660b6c035c53d0afe31ac44581450fee077c63183490d51013e0b5836b009e136426f85d3032e031403581e3117a0db62fd85da83c70c2c1a78a5918c223a43518a8503c6039c17585db059e17ec00d81fb0ffd078e3f38b8d103501ae26f806b102a039c16882cf190d01ae062830b15de0a9c26c834f0722078c34488e90d462a141bd84ef09e201ac0738b0080d72064406853d00d5078e18580c5139203fc23181b196e60ef20cbc5d3009e05ac1b580d9059a137c40a8c97177e206c26c830b069e065c34488e90d460dec27784f115d6206429e857f00d620320cbc30b069e31820a3ca511391051616c807d072901ae29b836c80bb0a9c185834f13ce1664299868707d5013e0b5830b069e0dac02e80c50bee1d0432b89c913ce03fc02785d3016e039c07282eb05a2051c0d882cf005201ac3808545132d02de40c88691035013e185834f0bee1d0432b89c901fe279c4fa89450e7e1afc35e88e1054e2b441bd8191032e069c0728809101e02dc40a8469176e2eb402781e2816f206405b8a6908ea2032072c0e7028902de1538809101e206451f8a9680bb05ac1b580d90ba60b3464b881b038a20645b782cd192e326401782db05b21c2a017c53d12ae03941d3805d0a260f6c28b85e5080e02dc0174c998776322264bc5fb0b0a17ac2f484bd0aea02aa5b7c80f10121d4415381c516de2064036880c96df11d451f41c5869e16642fc873d0c7e071251fc30b069e14dc3ad842b162e065c0d38a3f0b2a18743668b6f0579325664a89e680fb25ac25e84cd00fa07fc4f7800e992b1664343873b0bf105ae06c882d02d61eaa50fc0e705d60b3415a8c43018a142c0fd8029106a17dc3f4814b054e1d041928a1e988717ec6214b6f96de1bb20b5c0d91806039c0b582ea95e7083c1c046798152021c5798679055923fe26f88fe99031a8c4748c6096a71a1c5a94c6194a20bd25f2c1ed04021c02053c0a709f515fe1dc853f0e9e074c2bf436b89160daa452c4b911492f0648c8abb18611d6e153875b16490dae06c836b10621f7c42f88b10922169c50588170b9e23145e08c6091d723ac1c04bc186162cf457782cd1091)) (q (ReplayFast.packedGroup 6 0x230c61588e90d46318c4bc87fa81bb00bc4588beb005e217c3ef80d910620dac185834f16e623045768b3c809f2b7c018c2d118be0baa017c031005e013c403875f0675013e018804f0b8102de5ca844907460ef45828461031a2dfa027c02f00620dac027880701de021e3af8b34809f021c01880d9104200bc1b580b706b2013c41c40b78b8626e442e87cf1042039443480b7018e0374076870d05b20cac4db87410d020b9c0ec837c81cb217426f85e110c21ecc4f38863183e1a2c35f84511366215205dc4df08de0af205bc5c30bc21f3c410890f0b562bb443089570a7a1af41dd83a3138617942264087805e00c406c882106d602dc1ac8839010e037407682d90e19021e5ca844909720b644e683a3010e1c3205bc0310f9e03641b5802f016e0f4c40389b91042039406380dd01da1c3416c832b103e19ec17381d903be1fb42c580ba81cb00c43e780d906d600bc05b83d310422e5422484b9098e05e402789cd074615e404382dd03aa02ee405851510c215245768862810f04440db8a58809f0b644e682db0e1900c6017804f01b200c42e187c901de1f2c1a7836b016e1f7426f89b70e7e1afc5b987e108920e8c22887d48063036402787cb069e00c43f2836b010e1e9419e86a311d224b417a89b70bee03fc52687dc810f036402787cb069e00c43f2802f06d6021c3ee89b70e82238432b86c3059a031454589c906ee03fc0c880e4810f1f941b5882b067617443e4404f805e0dac06c804f06160f4c06c808a809f00c4017836b01b2021c02780bb069e042c074834f02860cf43d487bd01de26dc1668741018a2a2c32b89c905020dda0a1c8bf103a2f043e2410b81b202ec1a788eb1056042c19e8b590f51042e415833b1039022e07787571669013e0438031005e0dac06c80bb069e022c02780e98d4623a449689b713ce150c45d404f86d600c404380d9005e02ec1a7808b009e03a40ad828b02860314194834b06ea2ccc1528b01069e20543a8880f122a137c3188741032e193c33786570d2e081c4e4831b063a042c12a4143859a20543f389b705b21d0432b89e7103214f44ab8b0f0c1a0edc1dd404f917e207402784df059a083c0cb80c4811703641b5802f0062021c05d834f10560cec40e88eb01d22e5425d84c901561124415834f05161f9c0a1837506ee2efc0c885770115050e074844910560a7c59840bb8eae2d6440140878062036460b834f01b200c40438c1706d602ec35185230ac902ee4ef89a8810f00c406c819d028600bc018836b01b2305c04385650d45021e0ad8c630ba21df445588bf036a137c062832d18a6065c1a5810706ea2ccc3a08207044e069c34086570d2e0b9c31a8087164e0c6c18e80bb0ca619cc12ac15507ce09520dac2d901d21dfc22482db04ed050e01880d9028606761a78c16828700bc0748b9509760dac224882b02b600c421b80d9182e06741ed80c5065a148c3518ad106ee17440c881b511961604045c5490a960eac28a8b3f022229640a1808b09d10f6e074844910560a7e16d82d904ef27341c9419d833a318c2e88800806300bc1b580d900621f2c1a783db0b861f2407780b7059a1f7406284df110a1d0439f88e10d2e1bd44dc87a5033e0c9c1bc831b063a053c13b87c7059e0bac1688c7c84ef09dc0cf874b0fa21f5c1508251053e1f8c46885fb08de177c2aa87d487b7036401887cb069e00bc1b583db0fba18ec3e482cd018a2b544dc87a48c771f2c1a789b90f4a102648c89de87b70d3c4dc80b70f4a1f244ef819d8a461a8a018c36b01b200c40ce830b07a620bc16684df018a142c50f88850f561d040cf832711c20de41538408833b00c4017836b01b206741ed80c50a1618ec4dc86890e6e2b543d480ef059e0bac16881fb0ded1cde40a80ef059e0bac16881fb0e111a263448737110a2b543a087a711c22a1239bcb7311751a2610789e7032e23a426f86a3133d18ee417880309be2b5450f87aa87b70b3440a8803069e26e448c837e833b00c4017836b033a0d3c1ed80c51372159435189df15a21ef43e184df10d2065c10787c087b70d3c16f89b90aca1a8c6318c5713be0f6a2b2c34f11d224b451189e7136e17d410281c511750f6e5c6834f0f7a1f0c26f82a705b20f6c2238c3f01ba1bda1edc2d9023618ec2be856505b6164437b8b17122e1ed21bec9d707761af20cec031005e0dac06c89b90f56067c19a819d106621a441a82a70d7a14f44ab83bb131e270c1d181d90bca113406389bc833b067c19a837d0d4624b441784df1052208c3aa819d104e2a841ed883486fb06a41be85a98fd20a9c277cb8d106900c6017836b01b202dc1e98030816f20ac5ac4031805e0dac4dc80d90062200c3d4834f033e0dfc35186ab11d224b439b86f5103202dc4a2880d085613bc5ca8c3f01ba1c2c16c80c509ef16a44e444ef894213dc26c8c6086ff1ea40cf8c8d06f500c6017836b137203641bf834f09de148c3518c6313be1f040188869018a2b443e14523869e293a277c34f041e279c34486870c7e1cec2fb84d9160a0ebc291852f120d00c64dc87a705b200c406e80ed0ded00c616c8b950892046c16d86f7006200dc4f7437f93721eac19a8971018a142c1bf86a30d1e24b418e85f7029a13645828a3d09de147400383bd1756265e2a789c292e3) (ReplayFast.packedGroup 6 0x2ee215ec08d017a1e1c3ce82bd076f0d3c1dac2cb0f11050e046879d02862eec23a83b486932d143cf4143817a02343ce87870e861e3c1a480c702861e0c1d38781033e2f8c26e84e109be1e6c5b28793141a1bb437c86ef125a238436a837b087a0aac1cc83ea874f0b3c3634143869202343ce80bd0f0e050c11280c70b560b2c3c48b450f3e14f435e83af0a2e0e5c01a843d16761b4c3a786d7176e1e6a0a1c08d0f3a1d0c3ca81fd03da1e143638781033e0ce45f1814309be0b143c9879b00da1e7a1a4c0bd011a1e1c1a4837192be1e0a1a4c0bd011a1e743c382bd857a0b2c3c482cd05a20b3c5a280c50e261e7c405853d0b16145c3c286c90d520e9c1a48792857b08040f68a8e84af0d3c1a68789038b0b4c3c540bd817a261a0dac55117f905b62a881b4829b1e3416f8117175200ac5fa41478bea0af42fb40bd817a268a0a2c04b026502f62e981450ba622c40468799034a0b7c5f781470f76033c19a816d018a0d3455d869915aa1a8c35286ab116622bc29e868f125a235c37a831d0bea17dc173814d0b2213640ec80bd1016222c503883f0b1211ec506800f0942127a0b6c8b10f3205b41a782d3105905b63dd8335019e069416f8bef13be1a8c352892d11ae0b9c0b681c50fb6001c4ee88b2838b225c3b581c51166078e162816a82db0b7c5f787bb13be1a8c4968335019e06943fb8bf713361f6c169882d128608141ed41478ba60f9c1e9815b0ba622c40468799034a0b7c5f78147018a233c08386a3125a29e42fa88b30b2205b43ed82a9175e20b20b6c8b1034a0b7c5f781070d4624b453c88b302da07160ec867082db22c40d282df17de041c351892d14f21a9c33383b6828f174c458808d0f320b7c5f782d3105a051c5dd88af02af04242a24147811a174c45883d305a6078c416819d0f320b7c5f78147051e071203dc15702d205b403d81c8838b097c1b8858b03e612f412b8270828f22c40d2837b0f9a1a8c07f88e9125a07144458147090622cc2cc8a4d0bf107161e081c483c720b43cc81a50fb60a9c5a487cd116604240f188ae858b14cc27840e98d561bd4351892d058a03a427a43d38ba60f4c1f3c34f069a2f7441643d3811a174c3cc82df17de1fdc19988b10fb21a9c33386a3125a2fdc0ad81a507ce031434f89b70bea22bc2c883f3105a0f4c11282a887e722c416f8bef06661f64351892d11661a9c3338baf0fb6077c1dbc633076d0f9e04685d30f320b7c5f787f7066622c43ec86a70cce1a8c49688e917ee0694169882d1452250c457820507a60f6e4ac80070b22249445943d3905a1e643ed81df0c662d24445857f11650ede45889b707e50d2e2f08c2b0695096e2be825b04e10df625084ad07ea17aa156c67705590dae254842909f50cf62a3821b04850c861bd83eb09c22a7a15ec4e116e10a7e26684bd114109ae2fd85850bd617a425e857511410676266858d0bd901f616c807d05b61c4a0c1c15702d205b403d826b03920614190411f833a17d2074c0e9096a1b8c30b85f70bea13842d0863481d313742fb40e781d6036610082ea8173151c074408d81b200bc05c811f011a205c15e848b01cd023605c808d17b1047e05c808d1791039e07782d1059e047c38f408d853e02e406c802f067a259c0738ba1011a060a19ec0b901b200bc24885a703070cf440b855103ee2e1c59c81830c010d2e2f5832d08222e7a19ec0b9141506de2a8858b03e606da0c1c55103050cb62f088c31856309a195c57914950b762a08516857b03bc23f844905d60b4416781f510560e4a113c907044e253a05cc0b9053f09dc0174281945a1ef213bc48b16e909564198249906a20bc60c8826842f0c141a78408817300bc4be8217017200bc13b88130aa207dc523860d0a2a26fc2e3805b0491085e05c8ba7005e25f405c827704aa27142e78217069e09541dd802f103a22fc44a89b70e7e15440fb8a470d7e18345db83b11192286c2df852684ab095401742778172268a12ac4850bb61774113c5570c19085e06c8c3a81cf24ac2ee40b9817200bc10b84911116121445785a701ce306464240e78bc2227205cc21701ce00bc24284910b4e21745c38a1515b50236032855914720f842028435011a02e45ff8420842f2dd401740e7805e039c23484750ba6082c16782d10a9a1c245b286e0841720545b2880c81db1ed45b287bc81cf03b41a7802f04160b3c168854d072a039c37b8be309b2137c384848508b9039e073895e841700bc10585d316ea056c24284910b4e31b45c38818841700bc5ba84850922169c2e987a9192e2e1c61041c58aa2162c0f9807d036f2cec28d41b58af214520d3c4e1189d06761bd84fb04f619e2054c1a706f602a427d41438542283449a8378821b1f9c07287a88217106c20c85f881db00bc06c8821105a03b440182cd185e0314285810b12ce20d408682a10fd207bc10582b4821b0c9c256819f06f21a8c496849906ba04343a2410b88ce12145f184df105d03b606c89b481d3085c29540e5833e0ce41bb40dd85a201fa017c36b005e1dd406e80e516b2205a018c2cf006103960178bd901ba00bc42f87df01b220c4185834f06d603944608869168e03a43fd858b0a7a1af448989c30f7e0eec19a88eb06e903a61a78727179e08140e240e58bc20c2c1a78aed13ce))))) (q (q (q (ReplayFast.packedGroup 6 0x2ad4352867501aa10ec01084fb00f216b413440a9859e28541f9801a807b1aac37a81a508ee102401e40818216057201dc1a508ee0a641bd86ab0dea1a9c333864700760204028825d045a2f8407f8109041e099c439886714d221ea040c1a501aa0a641bd86a311d224b4085815d155621fa024c83518861eaa002c10d1866050c086808d000a1284024809d186202a404082cf02c312842f5837d0bf6028e06f80a280ef069403b82a501db191c46640818632178421980010392061c0c085eb010217ec3ff40a9895a069423b82ab06f61a8c353892d0c8e26dc53c85f709b210ec099812d00ee014c07f80ed0faa1f8410987dc810317b424f8ace809302340a1810d000a128425684a9094602046188049159217b2024c1a508ee02a40d381a508ee17841bd897f051e0a9c1658161059e30bc01d81b7028e1d04312865702660e040248205048200cc1f241b78f62037c078838c82c30c64000874b0f961e943e387d10fae05840af81050202037c07881470c6a1ba43a0865303d21a5c0aa826e8153069423b82cb086602a40d3c6a30d4e1a3c496864702160d742fa8659156a0fac2ca8003084102a60d2837b12fe0a9c3a587cb0fa21f5c0af810502020b3c0a389470c6a18643a086530d2e055418f82530c2a007416886e8814703c400d40818286043421d8005834a11dc0028081014e028c20280a8814f1a9c35586470dea029c099408188ee06940108081018e0b2c21981b700a20a941bd86a70d56199c37a8be1034e092c1334021855610c450b837a800b069423b800500760b2c3aa4005859a03140d2844d06f611dc5c184e109ba1064002820b0dda1be437788e9125a189436a85f5026610f413d8021071e186431582cb00b20ab443a85a880b30e3c01082a716e20e6402c420b859a001406281a5089a2a0c1bd84771706137c270841909b213ec1058225059630bc0af80ff01da10ac13c40ed88660b3c0768bf905a20e5444087090906118a105c477034a0b3400280c5089a0dec5c184e108320b2c14b820b0f9609e6156827b04f217d448483808417069422684771706138420c81a506f60a5431a86531506137423b83b702be04040aa820b009604cc32188e90d1e24b413e4297834a0dec23b8b8308320a9c3e5811f02be1d0439c81010c4a1b5414b8133004210f21f9c0df0f85001606281a5089a2a0c1bd84771706138426e8419018e035406582cb08660fcc37688e90d1e24b42fa827b000a18d415386530f961d840aa838103a20c7a1f9c477034a0b2c06580d5018a11345c18297041706dc12581a506f60a3c54184e109ba106414a86350ca60554105424b8fde2e3443f420b8832082c3428691063e092c5648aab07e609c43ff429789f60dec5c184e109ba106414b82a706d616c42d9861d0ec21f4408f86cb0e7211461298636889b11dc5c184e109ba106435186a70d5623a4347892d0c8e1bd42fa8ab5007a031c06880d5019610a40028433859e0bac0fa83e583de2bea002c2cb034e0e0413f820b000a0f9430944298bea2e0c27084dd083216741b58595028e10860028612880b2afc09943f3955607f43ff403d88ee13ec47386a30d4a1a9c49686d50c8e027a01dc03b007200f434143c5834a10221dbc5a90f95099e11a822d041e081c30887070a71027e23b8ab5021604cc21e8ab3071e027a105c1a702ba06de3e38b8d0fc5069e27787e8813f0f140a381b680df09a4133806f013e094412788dd0265047e0d3811e836f10cc36886cf0d5e2b8c30f410d817a0b1405e881702860edc3e48aab1036045c23b81b70f520344256820b0df21bbc47086d5021a10f41cb83db8aa2162c531420b895a069423b88ff141a082a0dbc0bd102e050c1db87c91556206c08b81a510121d440db84a909460f6c37686f9125a23841bd82ab028d0f6e05e881702860edc3e48aab036e12841ed880d0f92156440b881b022e069423b896b06561f9c150837b0d461b5c49685f90b320f9c40c43db817a205c0a183b70f922aac0db84a11036069423b8b250657205c26c815b1036045c3e481a5065603144b587e7135a0a84154869f100607c440c432b8aa20b641f9832a836f056c40d8117034a11dc40787510bc2101437686f9125a23841bd828f05420aac3f381b707820f6c18c8343081313845c141b7836e162c0f98572880b069423b84f5141a0fd626f820a86870694569837b12fe0a841a1432b926217b426680ab06560b6c385432186f60aac19043f3897a197a1edc80d1036031448a834d000e17d43e98af10b22299a1dbc143062e089405e8817034a02341ed87a9095a2aac1db82c500db0c5c05e8817034a11dc03643db828602f440b8c9707b60b14250881b044a2efc18b81a508ee203c3a88665104a1a8c40686d703c6206457883e78b6a0ebc1dc8bb710290f6e05e8c9702860c5c1128817034a11dc04683b700da0b161a7834d17ba200a036c81b102e203c3a88b8309be0b1440a806d10310ede40d8bbf101a2be454a8728828702f404687870f3a050c1b880c7076e1e0c01583d300be1e843c08793033e12b423a87290dde1b5421e839703ee289a1dbc08d017a1e1c1da814286e30dc41dac30b0769050e0468143057b2aac3d04143811a1e7405e8787076e050c256878107a60af43c143d3874e) (q (ReplayFast.packedGroup 6 0x18c4327861102aa073c18f86950d221bd439c811e80db00ec1b78437017a014404687870096173c40e82c5007a2aac40d80590f52067403684a10bda15f40c180aa80db173c1b78437017a00ec40e8051011a1e1c02582c5007a1f24555881b00b21ea40ce8477034a0764010806d0d561bd4037c4f50e520fd2036c3190f52012c3c381a5101e1d4440e836f06f60d0c147817104b602ac25e807a80b311dc0d2880f10121d4406884ad003f102400f403d80760dbc21b80bd0b9e2074046878700960b1401e87a9044a11dc0d2880f0ea2325c40d8bbf104a078c332880d10322bc4351806d0dae12841f3403d844a11dc0ad80d1095a0dfc03b803c80930694569826106f5007e23b81a5004200f44bf861f0c520dec5c184dd003e1bb437c86ef125a189436a85f50266016421e401f834a11dc010803d12fe1ca41b583210e82189400f81328017059425e800b0d8a0964139403b9866173c02881d906de023416680c500de012403f81a508ee00ec04082cb05d60b4416780dd018e0b040af80ff014203c437483950e1202a42328b6509b21b842fb80a591be2c92050c04906de02342e78c33059a0314037807f007601440ec80810596037417582d1034a10dc3d280fb142a00d43e182a9036a01d2040c03b05a20bac167800280ff1e8c3c183d30f022aec56a819f095a1aac3cd86f516ca28543c987290f410126037836f00fe0c34024407f80de0b340628c3306de02343a1878f06e21e0c1d3805f00561e043c987a1064e067c2568475141a2e0c20486ed0df2137c26e82cb125a23843c485f506f216bc050406f859a040405f82cb018a00ec23b81a51866173c02881d905d60b4416780c700fe06dc0af886f010203fc001806f01e20e54384846508c2136424184f50dc220940b0406f834a11dc0408aa9018e01dc2e7805106de023421b80a501f627b400e84a110ea01bc086caa30d15000e00187c4817f040416680c5186601440ec836f011a0b2c3c4878f0e860bac16882cf0d8e1c4c3c0801d064e2aec56a86a311d21a3c49682f313920c741ae8207017e072a080c36f011a0c5c1da40d58dea2aa2025c04b0f0d01be23b8077045600f4332405186de10dc00085cf011a1e8c05e89a501aa01443f282d1059a0b3c062871d00762fe43e2405186de023421b8001017a26942e780d50f460434062803b0f8a014425184a9024603140808477034a22ac441877d00de2cb2028c36f086e00042e7808d0f4602f44d280d5021a031401d87c5020211dc0d28b8309be22fc04f8895104a0144091c80105a20b3c557871c80a3220c3be86c905321aac37a82cb00a220da086c36f086e000405e82cd134904061a682cd109d03563d1836f062e1f94015860d148d027e2418a408103069423b86ed0df223a449688e10c4a199404f808080df0a6449983250d461a9435388e90d1e19d432389c90aba027c037860e81030a94040409f81aa0512028c477078a069427d88e706f61a8c35388e9125a199c04f80d5010201445f08266813f1a9c32386a50daa1a8c49681a508ee01dc04f404b822e0c5c40d802b0f91000e078871c800302340a1810d00060004072804b019b0b2c4a5404b8096009c06682a1142a230a066c2cb10622854461833903320ddc351892d0d1e23a411282cd10920e041ab831b146e29e432c831d0bee093c0a9821509ce1b743304027859620c40ad87fb059a07bc219884905a2285407d88c3004e2a0c35188e9125a0bcc00382051182151c122404b8fbe0664165883102021fec19c829906e6066406886a70c8e27ec35188e910ee227c0258abd019a0572080c7df01a20664080810b971a2d1a080c5e106f61a9c32389fb111e012c09181010212230c61587691171012e0258bba8003000c08681430f7e039460087df062e0002072c34f186d0006001810d0286023407282cb10621f7c3df8001177611e4447834b168a15fc460404b911e1a8c353866711b203fc093822d041e29a4460400190621f7c14c87bf0ee621dc44f85e1009606440d0819302160b344248001064a1b2425084bd099a1a8c352888911d21a3c49686d50ab627d443a831d0bee10f430e8497073a1b2a025c877113e0dec35186a711d2191c333812900a2012c0ae4129826208b407f8109041e22e44608a69111e0fa459e412393d20dea072c0e50ff5042e06a80cb0252048c47182f912a208b2080cb4511820dec353866707d2260444740e5859e013a053c1f503ca006a01dc4ad01a20d340d2847700762822001c143021a000c03cc30d062e012616580058dd61f2a001c143021a001461981a508ee000c06884ad01ca00ee053803c80070b3406282cb034a11dc19283770d561bd447386a70c8e2ad4351892d0bea26dc1ae810b0d1e23a4001804913920e0418d831d04fe094401d810102aa04cc32986550c6a029c03b805300f21b3201dc1a5064a0ddc351868f0006012418d88e90702074449685f504fe0c7423b86ab0dea239c3538647156a26dc1ae810b01aa032c0aa843b0ca2194c27d803b0c2a18d421680798fa221cc5b288668007069423b832506ee1aac37a88e70d4e191c55a86a3125a17d41ae810b0d1e19641b58079000601dc1548c2f0f95000e5b8863500062b5a03cc477034a0c941bb86ab0dea0dac15086a70c8e) (ReplayFast.packedGroup 6 0x89402e836f005e017403f80ef0bc2122c1b781470116073c3bb8b348117017403f8b8b09160b2c045877b16b1022e0e6808a80ff000402e82cb06de0234052807f0fb502961b7808d014a028445940a5905a0dbc0468b45028e22d202ec2cb00021e64052805d16ea1e0a052c05d0f06119c243847d09121e743cd879309be0f4c3c0819f059a1e2c5708885014a033202ec14b0f3e2dcc02e87a302961e7c54d87a10f120c2c112834f08ce121c23e84890f3a1e6c1dd879309be1d6c0cf878101ea132c573414b80ba1e8c3c4851d02be17ec0a5893e80bb1e24185834f06de17845c582110f3a01743cf854308fa1e6c4db874111c2274c14582a70f0a14ec3d0405d8f1214740af805d02970d3c23e848902950846243821104272dcc3cf4211890e14745ae815e841730643cd420781ee038c38941f588fa12243cd8c190f2507a6303884683cb22fc08a87a283c70c5c18987c883a3301c4df41cf92720284306417791d205dc17a4169818e05a20e5c47b05c507261828942834f0c440d341c18ad615820dbc603169906d62388b8483530c3451a419786b2065a0d3c333133506862a0849c833b07e460341938a662d82035c93d00d5055618881a8800b2bdc0024153897e229206dc2cb056902ae07580db0e39013e1948c5c80030004055810101560004085804f000210dc0a185b6809f174c00080ab009e04063038a46809f02ac000810b000202ac0278bbd1899013e0558001009e12045ba404f809e04841e080ab02a630e40aa8193016208140c18100832714744018b7d120a1f4a058c55103ee02c20c1c5310762249a0aac34f1875054e16589a4809f02ac2a88001010a02ac2a8804f0002054c0aa83b100fe1e8c3c387a10f122e2c0fb8531069e249c5bb82050d46090c14789d282ab01fc3cd41538156000403f84ec8247173c40040ab8156000409185fd0bd617a420884b70af212c2055c001024617f44fe80aa81fb206c0e688188157174c0a98001024617f40278129101a2aac40d80ab0bfa03f40aa41298bfa10dc0c381650252060c4488893054e1a7c61841878bfa05864b7816082fb16240be4161989605820c1c5fd189617a42f584110af212dc5d580fd0f71060600b800f108505c62c688788157312c63380aa82a7054c000812302cb17f439841538ba6054a094c12912ad05762fe8335066619720a9c001024617f421b815302ba02040af41618bd217ac2088579096e1ee419c817c82bf1e841a4878882bb0d5464c40ab8fce17a42f584110afa02aa0aacc4b0f5102ae25b80aa82a7000409185fd13ee13b2091c12300a200020a5c7930e0a1e6a0a3c48f16b9048e00081470245000e3e280df0005051e21b8142828b202c359852882872dcc5848129974616f2093c0570465048e09185cf0fca232c4648b45106d048e1658c8a823f0a9c34e40e58b9e1c72027c04f062e0c4c000836f01ca1f242e7883d021717f452340e5809e01e61b7807881bb0c5c5bc40cd81ba00ac3d0405985f62012027c001009e016405080dd176a20ea027c0e5019a013a080c5cf1195013e0728059009e00043c4879f02021a844d7410180be1e4c01587a10a62119c240879b0762001c493873f05de29fa072c05901ba000424786a10b9e1f94185883681bb08443c440bf80c2052a02cc0bf00b2033603f8000817f0b2c0008059091e1a842e780a9903a0c443f240a1891e2dca040c5fd13ed01fe2478b7480f7123c350807796e62322037c1ed0402006a036c46b0381016616589ba80a3181c398404f869e30cc47d8c02804f2d7440d402188d60ec422a8b370a49007e0fb899c8017002c0f781e503ea1b9a005c7c703f607a43744001803e002c3ef836f086e02f440b808d004e00842e788c5000207641b7879d019a097c60082cb05d60b3443e8075106203141688a1501f6230c150869f06ee2304351854711d22dac024c2050701009e1b78437017a007c40b800b0fbe1fec046879d059e0b34165804f0dd6142c2e780271189002e00f800b06de10dc05e8817059620c4010808d0f3a0c5c2e788c5167a2d14460853d059a031401ec6c90d4600ee474892d0abe0e02005c01f06de10dc05e881700760764175801f06de10dc05e8817059a031c00f85cf118a1fec1b78437017a205c01d81d9059620c4010808d0f3a0c5c11280c50092056c5c68adf11862d1c5a288c1001627b40c8837b0d461a9c4748647139228a44fd80ff007a22e2024c317044a1efc43e810b064e282451b8b490d461a9c45c88c111d2191c4e48b0d01fe00f6534888e80770dbc21b801f00022faa010c36f086e02f400f80e5102d007e1b7808d086e02f401d8787034a11dc02585cf00a22074162803d0f922aac40d801f00921aac37a806f094201643d4802108620cac27c402186de023421b80bd00761e1c0d284770096173c028881d058a2aac40d801f00921a8c35586f506d6239c49688090ea2051a00fc03b06de10dc05e808d0b9e20743c3803d00a20b14555881b0096203c40487510fce00840368477034a007a036c4a112d5008601d836f086e02f43f38051011a1e1c02585cf103a0b1401e8aab1036016440788090ea2031c03680c50876032c23b81a5004201dc35186ab0d1e24b437a842880ef11dc0d28b8309ba138401080cb12fe))) (q (q (ReplayFast.packedGroup 6 0x22da027c03f000222dc24380270fca013c41b80510106232c5a2807680a320dc3f28895077622fc4ec88c90a7a06d40c9404f807e000445b8487112a009c5ae88cb17ba0a9c18b834d165231741ba88c900931a9c35486670cb603f201fc02706de0144027803f020203145458197044e0dbc375834d024202940e28ad3180a174435184df028623a44178049016107162a885d1102e27543174197869a0404545812106de291c306822700560b2c5b38ad30d461744496891482030dbc113836f05a61bac05281010ba20b340a1c803102a047e1a78156820317441668816807f013c028802702420dbc0a1803f018a04040c1811e807b0d3441887df007a1fea08fc00506520dbc1dd8211023e065a080c36f020207140e6c82b0b4900fe090836f05a600fc0c1c1c5170100fe169836f077600fc08fc53d12ae149c0e9860d0b7e202a01fc5d1014a048401f89c1028a00140e68182807f029401f834f06a60d443e5882710461d5441788311066015c0d2811e814b029444780a508e222320a1c04f00a2009c23e83bb028603141948101000a08440cb853d0a56075c58741e98ba21f9a0cbc329069a05145698c050d46137c474882f13ce22ea080c34d032e04045534197862e0ca41a685d1032e301426f82cb1029065e2e887908287174423e83bb05a6073c23381210286065c4e041cf8a7a0b64587419785a6050c23e8005028a065c0e6c9b70e82195c5148c82832f11f40c1c2cd1029051644788b9106227644604143869e320a08fc4df076214d410b82150b2e109c2168b9082031f7c12287dc809f174402740b98172312206ec5310a661f52027c051090e2dd4027407b890e2dd2027c051090e009c06e80c5020201ec3e48b5d16e6013c40c407b800a0d34243807b0f9607a43f181430fc214f401d86a3023d050e1a680070e82238408fca8312821e9203dc00506520d34243807b0a7a06d408f883500761a8c54181ce823f001415383750d4e1aa4333865b01fa051c41340fd854e14f402b853701fa18ca03dc00506520d3424383bd03d2013c41988c7054e274c35188e9139228a407f846100f5013e0028329009e0ef400288351126083c4ec8197010a23f2080c0dd018a0ca41a68051090e009c0908b5d059620340f187c910362efc02b8c5d0a6e0dd440c86a70d5214f4333865b15f203f611981d9040a051206ec051090e0b4c06e82cd18a2200c5ae8b7310362d1440c40dd890e0b343e4880316ba2dcc07e400586de0c34002408589b22c12028c36f00a202f4028802702420dbc0428001102622c452380b1034a18341028b8b00560b34062834d06ee1a8c474838117d902160288027049603141a683290002204c45887db034a0c5c1bb86a311d224b4165882d039a0e042fa89e7116a08142c888b30a9214a2028c027020203141a683291346021406e80510002047c3ed41019346093a042c1010aa20484000888b102622d40588205028602144598183115d094600087da8497000412541cd854e07340a388b2849f173c125c2cd1025047e45a811f028622ca06ec31701ba1f6a109c335048503561098446807f280444f873f034a035201cc03f00720f2a122c3370626067a121c3130332033c4b68376845b24b447484f681db03b40984097812e28a2115cc3f181908a61538645141e199203ec07d012e06a411482f8842f136c2528620842b13e448683ca8427111461f80e1072508463ef87dd0f96137c1868acc84170d3c084885083eb03dc071801a839f25043e141c58a860ef20dac48710a5067e26f8c04814b11ec23988b881430bac1678ac280fb0d3c08481b480bb00dc1c9402786de01f403f8b75014a017403e80a1004d064e3b6852703a6158c405407b854e22ec0a3882e804f009c1b7808d0ba201ea050c07d014a0dbc04680a102bf17f447a40a981521f2c3f1834f16ee1a8c30d87c70b16236a054c0a9106a224c45e834f041e316429a83b1163d052e2fe89fc815316641538b450a6625bc5cc88db0ace16242bc85b910f21c8c48d86811695028602e807d06de023403f80a101521f940a58837168a2d74465414b86de02345ae88cb054e23945ee40a180ba01f405285d1004f0dbc0468027014220620a3c34f0a7a274c35188e9125a1ab2013c36f011a009c040881c804f0dbc04687c900fe009c28e836f011a20243a88599054e2d14299880316120ef44068b97102a0ec40c9851f0b3223c437f87170e7616e42dd8aa10ad215b42178a64819b17f44a740a580fa02941b7808d0102268a052c05d01170004409407f891e023203ec05d00fa1e0c03f8bdb0f4600043cc897b0bba2e8435087930aae1e7c3ce896904161e8203fc07d0f061e1c0008799090e11f43ce879b17b61e8c03f8789042e1e04265808b129a1e82045c0010f3201fc3c484870f3a122423e83bb03ea1e7c4ee8a3b16061e1203fc48908fa0eec243879d142a1e840fa8ba50f3d01f63c3807f17b61e8c03e8b7306da057a03ec07d06da1e84045821280fb0c8c19983350f161e1403e878081170c4462e81c480ff00043cc8bdb0f46095c15e84870f3a11f43cd84df09121e4c1dd82a703ea2c5c3cf85910a7a149a02ec05d00fe022c2458b750e9a2d62045c05d05960dbc112808b005e051c040883711962d1405088c88117) (ReplayFast.packedGroup 6 0x12402580a5077604a4074832300a201ec0348211106228a447486870d461cec30d8a790ff627744604069864622e44178069034a07241028a3a80a30c8c052855107762e942ee8069020e04040284069917222ec5528ad280932aac07e804b014a01dc03480cd0aa20eec02489d501a602e2024c069014a0324083815702121fec02481f312d605b408d406987760dbc45e882f02161fe40348c2314760814393410b87b607cc4b583a902da12e444c4077809601ec05288151036205c40181a50c4e1bb403b40fd809602942a883bb174a177450a80fd020201441998069020e067c46141078c361a8c355892d0dea21b40d284df13962c94448406986de223445c88bd1176308c0d2842b0a621664034410187b610fc4b540fd9842205a076c0230aa200f401585fd090e175a074c0a5101a205c0d2891511be01da066c8c302ae20d203dc827014a22340ab888e809704841b78313009608f203cc03d004625a40158023007a042c01f802702420dbc1dd8551148e02c40fb85fb040a05b416681c5018a0b2c375876d01920e0447486a314120a043df403d807a008c015836f0002047c40940498332033c4a4403d804600fc01580270216291c0fb85fb059a031400088b1116a00f445982dd140e00d4175403d807a1eec03c8698807b2fe43b140238056009c0908023007a00043ed847d019a03a403a403d804600fc0158027024201ec23e803d019a01d416981cd018a0ebc1de895705c20db418b80570092230c40d81a508f60c8c0838b6d0d4603fc49688a308bd012618b8229102e0124568407588fa040201ec023005601ec23e836d004e0c5c01f812106ca023c16680c501da2e041de853d134200f403a8ad30d461a9c354803b0cce196c41380fd106903b623e80e983620732054c001042901ee0158aab004e00ac011808f062e00fc0cb8001116a22c41538537085608a40d28069075e16642de88b280d70b3c0514023807e00ac013807b018a2aac01180e90fba1f5423987df034a03b2011c06b01522aac05283170252008c406888d111e26245684129903622f44618323042d008e18b815d06462b440118c5d0d461a9c354892d0cce196c4db80fd118102a6035807b02ca0c5c49d800107760dbc40981930b7a233c0aa406b955604a418b80a902c201ac0e5888c82c322f44618af517cd01ae094831707760b2c35e806b019102a605280a9032d04a60b28317025224ec1dd81930b7a061c0aacc5d116501ee03d87d50fba11cc16681e301d21f7c0ab82d30f9503b63ee87df09be1f541dd87e3081a2c9429e852701da1bb2074c00112761f6a03dc3bb059a01ec0b080e9111a223c26f81551556224a0aac1a5062e0a9c0b5866511221a8c29e852701db24b455b40e99556058405280ed103622f446181a509be03a40ef87ff182a25aa074c8a70ef221fc21b85e101d21ffc4b58213080103a60d28317066605543b38243085a03a2076c161014a0c5c0ae80ed0322069443e84cb188e25ac53e87fb111205a459740ed80460a9c02b80a5062e03b41bd81090d4e1aa4333865b01fa0b4c064c2551061008e153853700ae0c5c439876f1172069421582290e2a17c45098069004603240ee859902dd05862fe8c4b090e12fc46d816112de255c1328245101a1ed412787f2848b159c2f0824510362b1c209824f83be090a122c3170a6e0a9c1ba86a70d52199c32d86330b72166420e8818844f15e40384217971e221210ac0bd1025084621584df0ecd072e153893b111e210444241c5886e02820dac7bd0f5627643e041a7800222c2054c19300021f6c45788b1062e02a20cbc0011115064e00088b48307033c33e415d902a205c054c4df034a1d6a03bc81517aa205a035c0a5081a05145a281a515ca1d6a01fc02b004e04841a6834f018a00fc0548551186601ac03b8b5505a62e0416c89d502870b6c1ca406b86de0004027811f05a6209c4178473028620c40d284df02ba17ec0358265115a1eac25082c3019e13d40b686f903b21a04173415d8776154412a89d50171050e2fe84bf02ba312c46d8bcd12de09943d5856710661fa441a81990a621664150850f0b71047e08580bc8153009c015834d018a04840548c3300f611f4169808f02032dcc1de8b808153009c015834d018a0d3c619804f05a61f2c413882f015220c426f81cb18fd02a6013802b069a031461982d3069e01ec027803f0bfa121c0ae8b5d12ae02a4419407b80020dbc3ed8813017a17f4625896f0f761fdc0cc80cf034d01de1b7808b011e02f2028ca250ff5013e1698802807f0b4c002402b804e0dbc01f8895009e23140288077018a01ec0154083800222da015c34d08f6069409088bf18a6137c3a0873f11c21bd459288cb00562bd45698b29106d01de1b7807700f7000411388b680ef2254462847b06de22fc1698837084a047a028c03f009e009c090836f0fca014403d80c500ee0d3444a8057062e231423d81a506de2ca41bb8b6d0d4603fc49682cb103a02f42fb847d149901ee090836f05a601de00088b708fa060a028c027062e00fc02788c5117e01440628c53069a2bd43a0883711c22ca45694051918a22fc1dd889500ae0c5c23d81a500a2232429e852b040a0b4c41b834f02121a0a028c8bf112a27641698836809f00fc027800100f6)) (q (ReplayFast.packedGroup 6 0x25440c802b0f3e13ac0c188f50dc900ae01581550bfe0662015c16b005623240c888b3098e12e442c81a50f82066c04a8819019e067c250815d118e15e44cb889113f21be4340862505ce2e740ec816d0fc1069601588c902d602542658810833f055404a8819033e1f0419f87fd005625bc464419f805623240b584bd099a21642bc86b4833300ac4644187832222cc27580951032061c47a419792c6023209cca5f0272262a0c9c38b070e0ae41b14191812a174c40c41878af6060e2ff808c82f712243f8416f8a9e258a0b5c02b119201340aa41698f3e05744638095022d00ae04a802a82cb11fc223415d804a278443041598916177a0abc47b00ae060a04ac09502a904be2b78a74812b02540b488b30b9e2aac4644095918e05640ab81691166034404a8347059620cc09788c1033605940ec81fd03ee1ff43f0829d061e05ac448839102b905ae4fd8a0507d1059616782eb05a21c0401a85170aa20bac16782d10e0200d428b88c702d204bc46088b302ae056416582210a9e05ba097c4eb02ae05640908095068e0b2c41988b301a214143f0830f0c1627f457e816b1122042402b812f0c8623a45cd416183a20baa0aec90b1175025604a81598f3e0b440ac409582ae05a445980d1059620cc0b5809511822bf40ae89fd0212224452387e1061e015c1668a77109502560b488b302c2055c0b488b3095a13ac090815b059e05940c882cb10660e1405a81c3012a088c0bd8073163622ea0bdc8b30e62231c0b7c121059620cc44880b10fc20c3c50c416b88da11dc57e416582ca05a616782d10e0203dc5f282ea82af055c1688be482cb22cc0b0838682b32f94167815882c317fc2db415d8c160004430415985d603ac380415785d60b3c5744155804a2182088c11108c10546259810a829f0c7418d814f02a2093208ec9e1023904d65d88bb28253122c49f411d916a047408fc5ff11e90476465877b06760f8a060c0c10239006609a80c11641005e1fe8019001e005c1c98444823713ac05e848910aa021c094885d183221841dd878d0b561d7c2ea860d0eda15e428983ab087e110c58e872b023e20e2045c5990c8216e203ac0750bfa022a03ac5dd0a7a15442a781550236021c2d586bd00ea0eea08dc855011a217c0438861077a306408d415590be21540438861077a30640e6885c82970d641164075811a052c1768074829711f404385ab1042255c29e81cd0c1a0a3461f83ab0bca144a01fc5ab09d6183449c8861017a253c42e803f0263306442a405380a6068c0984147819e27c2064c1090192190c095c8e905ed049e29a81268253120423e80bc810f218c2a480870bb1049657a8838817306140ac409f8dd62bdc3e74087810e0b340548806810f021c60f85d10596201a043c839183e021c0928bfa810f2fc44318c1d0bf6307c2e7885b17f602343c68af71072047c42e882106b211f404f808710aa207c06380f50c8602e2092cbf101021e3408f885d183e1f3c4b48bca823f208457a8b110dd61f3a01ec03d004d046e5c0885c81030204432875f0b9e0cec42d410b8ade0d042f1410793b222ba080c4df08ad03f613185ba81e712e44c140ed8b26147a074c289048103863f68ac5142103362fe80bc819303444f840a98ba2307a017c0a9100e00bc4318aab0b8102e632687ae811717ac2f48411097215e40bc403398322172017c033005e079c04540b388fa0eea045c0c30e1900be054880700661d7c059802f0172132c25c84c70f5e05e419f87ed01862cfa017c0b3015224ec42f802f0f1a045c0ec80c7015224ec403803305ce1a0404580b992d60754101408b8996022c3d740b390ca02a45fd408181020232054c03301c607b438640a5952617a204bc47109be1b7c22984df0df211c442a8b2503361ebc60c886101761284215844f077613ac3608109024a20845d282cb05aa1f3c4038537017a0f341cb844b01e60384386408b811a1e3422084a10df2217c0cd89f910aa25742d5860d0bca265a041c0250bfe1fb203ec17302f501ee207858e80f322c423e88b880ef0814058406981e22bea033c6b70791014623283d10779009e238891e804b00940138b650045009e011802713260092024c3e3119500ae2e88818804f019c0008023004e0484012805f105a22bc1a78109005601440d38bbb012d00ae0338001105a22bc01180270242009402f80830056069c0248b8b0415019e011802513262ef41658048804b008c1c88023004a107c0138121004600941df80298912153c014402580460e44013802504a2019c0d3804905960004457882d069e32440d44067804a01460a58022809730fc222839f10d500960118391004e0484011804b004a0124244854f188a00a61d183df07b202cc0338029131d009601380230242014401283bf091a153c1d189fd07be0f6405980670a0204aa028c04b1346022a025c02306de012c24480690a860142034c023004a014601381210046012c24483bf0a9e0e8c1ef83d901662d3c07b80668097009c09080830596001400088af0fb620b41a7810900962eec03e81a68097000441687db004e001416f80231466064c1538b451166051c1258a8a80930dbc054403f8912257201ec9210dd900ae5848023804600f44b48079007a008c01f802b004e03b402480c5142a) (ReplayFast.packedGroup 6 0x2ce10d80b30bad025e0e282210ac6144a01fc025007d023621384af09f500fe0188087011a00fa019c03310a90236018808d017a025c03a811b1279025e0a680870f1a1ebc067819b00ea122423e821910aa21744108c19012e07c43128b9d0f9d0866043848908fa217404b862513e100ee1ac803a83db11cc5af4153849a169c10a413784ba086409b898a80f30adc1c24031806201e440b40bf837602fa06cc1cb0bb900c62e8803080f301e43ce80d900610516299856f053a2a4206cc261178d01e60188079178d02de1878af280f302dc03c81d5059618bc4ea81d508fa12241dd80b1859e084a03cc437016e01e4244888f0762048406c8a47059602c44188205004a2fc41668531018a0d6449340d9816e122423e80d8816f048410a80b7035205144bd8028828b02dc10a85dd0aa203663ef82cb028902de10a8391034e02da018c031004a217a018c0d9118a17fc2ed88c518b623142ff81ed102e1e7401884930bb209e413782cb05a21044268849b034a08a45918050806309e40f68817118a10dc220848902a601e4165827300620b34175888f10621f7c3fd80c503b20cb4084829d061e0fa44a889c884f30134462426f83da205c46285ff02b609bc13c85ef0a1a287213cc8c50bfe133425e86f3111103660f6881705a20b3c38f80d903da31cc40b427383da205c17582d118e9024e477809283db282c4628025181607b40a985ea83db09cc0f685790bcd09ce2bc899683db223c52d87fb127a1efc47a879d04e615e40f681d5087e144a139c0cf148e1f7c18a81df008e015c29a867f0c4608d414e8c1a84df0bac1678ade84d3201c517881684cf27e44868644839b10dc133848b0f42154407f8269117a042441a836f0bb2307c07f8269117a07340f84267916a03fc1348243117a0dbc4c982670bb509a623e8907125611820e6c993089e0732133cc1f089e173c45a81cd8ba2206c16581cd004a218a0e6c36f17e2098441a88bd0f42025405882cd040a2f5c42640b788fa073405b8261163104e60128c6e8093213409c83fb1756012209cc86302720126166804884cb04743d04139809a131c25c8aca8013002409c41938012064a130c00906750176004805c81ab002406a422b801208aa123c009048d092e004824a84bb002452f41a18012068212dc0090df5096600482b084af0024281423380121a320cfc009163906660048368830f00242e4418380121caa0bac009072505ae00483f682bb00241fc414f80120fb2094c00906cd026e004809a81270cbc0a740918f5a04545d8408983aa145a023c33f157100b641087ab005a20d2022c4e102ea13d2021c4890891010630485d5044100ae0678b5080271c6c230401186b20e54474892d070227244f38a29040a03fc0e4870908ca16442e54009808215440098011001205ac02081830e3e011401580930122022450e871d008e1b8460c8709120e010a023c01300220024020816b143a1c7404980910112264c021c5cf12c101060098011001200943868183030e010c37084890112011c02081290c12153c4b941298012004c008818700861b84094854f02b104a600480130022061c02186e1008e00a2021c013002200240cc801b033e061c02181290e25010e00980110012066400d819f030e010c38486e902ba276412a419f8332004c0048011004a303a0ccc1870012004c00880430e12060c0cf871e8087011c021847d08c1061e00480130022024c048808912c2061c012870d032317fc072418782d6004c00480110112024c0488961030e1c4c51086e1005627fc3848013001200440c1871f1832006c0db80e4830f002400980110dd2061c38480730dc2015c0d2853502ba083c398801b0112024c012870d061e064437382c7053a08cc33188e9070a0d1c1794191802600240088089012602444b0896f01c9061e00980090022061c61a86e0830f004c00880090321060e00980090022060c2408487091a123c38486e10e26061c0c8c1990dd1060e0098009002206440aa404583061dea015c045005509563a4802a80a3147402841458a3a05120dac51d0369073e0e7802a807700ec0154253867a00aa128c51d050102de28e80b6849f0acc01541d383a600aa126c5bd0055092e53d802a848b0f54015421d843a00aa0d0c1a10055026604c802a84872e84015423d8a3a1f4a116ca07005507c60f8802a8453147456040d381a600aa111ca67005508863b6802a84371c0c0154217907600aa10acb730055084e587802a8423202c015420b93a200aa101c9d7005507b64ab802a83c70ee401541dd843600aa0eac53d005507462a3802a839714fc01541c98a5a00aa0e3c52b00550716293802a835314741df41a78a3a0ef20d2c9390055067e0228c1900550116023804514a506661e0815d05da011c11289d919121dda0c8c60b0bb5061e01285050ebd060e0098009002205542ab804500820afa0b6c0570e1d05a60d184fa82bb05a40ae816b0026002400885ff0d62253c2ed871f0ee212243b281b70ef6306449c877682bb05743a98013002200240e3416b80260044004815482d31dfc0ae85d10ea5057600480da82ab009438640ed81da299204ac7a10fc622f454e88348057025440c857b005623040c8893b116500ae015818702d100ae04a88190af6)))) (q (q (ReplayFast.packedGroup 6 0x1e9c09b81130f8e06b43f4830f0bd606942f4820f082604ec25c87f701921fe40398a190fe506b63e385e1010605f43d38137022617642ed89e1034a153c23387ff0fe610ac02b82cb0fce0c5415986490c7a2d7c3fc894f14321fda0bec5e90bd612f409d4137811e09fc0d2813702fa1fa413d87f705962e220bec137049a1fcc13e87f9011e09fc08989d9148e1f1a09dc57902f904de11b808e822b09ec2eb4113822a020c08981338b9e1fda08ac1150f0a00943f689ff034a27845108b92822b0ae43c241138f0a23d43c280830ba209843f3408381062002087c1e9100103e63048b9280cf182404740618a620ec40d0806680b730fc07c8446801300244bb813704ee222a004c009022a262c030825d090a0522004c1ad16ea04ec0048113021e0f0402d8133050208e40fc81e718ed08e612d8609048e0c041c4401782ba05ac0a782b1002d08de13f85da835b262c12e80610292122c0d6828080c3016c11b806102520c0a0d6ca2b026604dc63488ae826f016c1b785d303ee02462e782c480b7016c0488241026e0bf41c14141806a067a048c25b035a016c089814104b208ec60382590476067c28b405b80b608e412c405b94560184094813707120b5c16a805b00360b5c03282d500b61b84099823f0e121214048423f8b3214c42cb827e8267092c129824b026608fc1224275859e0b4437b81fb125109c60d58802849f175401f401385a2004a0e1ca61038506be25282e0834316644788ad916ee1fac29241338342043c127412d859e04b2038c2cf00e21e64096c2d101ce1c92038c071059a2112038c2cb105a291c3ed830f025a22d40d2820f00e21fdc14e81331116049c33188e915e504ce52387db059620b4039854f115e177c588824c81170ec4045412d93c20bba05ac24d0bbd02b61c28387035e096a03cc0b5038501c60388567059e323c1798ac303fa0b4428c803501f501c609682ef00e204cc3ed81ef00f20adc056838a82670b3c1798799061e2fb2096c2cd108a009442d812d056e1f6c4f088b5059620b457781a4825b009442d8071070a0e2c0fe80ad84ea09c40568185050d01c609988b705ca1e642c6857d00e217ac1508587059e14243fa87bb033617ac25088b5059a21140fd82cb05d620b406385db08ce0d645c184df115e120c44589f90dda1be44968625000e04b410b87da8267160c45a82cb105a04cc52387da826704cc3cc82e5859e0bca099c1fd059a21140d280a10f76176c2ec833105ca153c36c888a825b0c3c09681330212015c457807311150bce2038508837f06bc0df809a85df009442d42c7841e015c0b6812703b60784148829b058d0b96126827d020e222a143c2870135051e23881470212248a0bcc2a1051a05e20b2c0cf02c905c62be817081270c3c57740018002024a081c00102050b8e00083b285c300044a342dd80021862163c001130903362ff80cc858b256c52342938882176a0bcc02502f1059618a829d03be0d14023414d93fe22d444585db115e3064140411b81be03c401280ef859e1c3205ecaef1041023e01287ec8047166c14985ba8003008c455811b058a221c05e80ef11361e5420c8417029a11bc0478457021220a400082cb101d03be0a682c5110e02f444d846f0002203c20c8417082a122c07782e50a5e29143cb8b40817b0b144438001101e053405e847b058d02f623e82c5110e0004407814d082e105405e80ef05ca0594224852f09420e5c34d8adc817b1e5405e89690fad02f623e82c5110e015c49782c5110e105c20a80bd07950b16000880f058a0b1e1308794858b12240908391042a264c160c1a9005109be13d85da843309ec4a9402384de008c10c82bf84e60af613e85da8047008c012899510ad008e3eb8219082e2aac453802510ae17fc4ff80730f2a221c32286b7125a008c20c8aa084330afc15e88a70432226c011854f1832221a15fc025143a215a15ec1b704dd086644d802510ae09cc10c879505730a042ed421990ae09cc01182b908ce09344438219148e1f5a15cc85704e6176a011c02310ae0ad62ff81a48047008c13781cb1439024e197809282af0c540ab40e1862a03820b6c53502d90ace18a88ec828f0c240a3405388f6014a0e1c4eb03850ac627584d4855b13ac26742ab89d6124a154c4eb08690a9e27584e8854b13ac26940318a0e00c20dfc1bf006106be0d78030854312dc018429789fe00c214ac4fd00610a362618030851713040184289898a00c2140c48f006109fe305803084fb1204018427b890e00c20dcc1b9006109e62fe803084e7181401841e383c6071a05ec419083602f2126c48d0061057e0ea803e8237173c44b403f943a17642fe803e811f240c04740bd8c5a1ada000c5d10001023e39d8a00800322ac08d824d110e00043ca847b08e600c4047889a800302f41268887023622ac0af889708d6226c5178000817b0934443811b115600c405e847508de225c4a7889a849b22ac126854f12c609be0128856849b046c23388ab0f2a29b408d88ab006202f423880731135065e2ac8965032d046e08d85d3112d000600088568433106420b841500ae14d452183ca8237046c0a6c031004a1ac442b411b82360534376411b823622aa0a6c92d1401046e55484eb017a24f43db819b11ea1e5205ec5ff007d) (q (ReplayFast.packedGroup 6 0x159c21588f30569044e2f4810904d617141c2838b030a0b340e1407981e601e415a811281e717fc0894079804a1e344f081150f061e8429985db045217642a787930bb604543c1810901e617ac379896f082217a43cc82ab053e228401e85670f02126c14e843908ca1e3408c82ff070a01e41c34115804a26543c64113804a1e32084c2790bd61bcc150828d1141040e10081cb13e503ce2f586f301e504062a8803e81f31664478892d0be614cc2cc842b0862137c27082e281db0b44167806f0cd20baa06cc27f0229035603087a2817f09fc2ec40bb804a021a05cc273054217aa051c1eb007902761188235040a0a3c0e48a8d0709026e44a848902420b0406c40658ba60082004c44f0352002441b836f0c1209fc60f8c19112a01943d18091132622da048c4df0b320f7453540658ab2124451c806507420f8415481bb139e276c05f400983e2026c2ab85591196225411f809b0ab222542ab88cb00121e8c04887c5123a22dc0f88c1904dd026e1b7809b183e176204dc09d03e2176404d827e81230dbc048825704fe307c60c88950ab226444d1809d8596008204dcc19112a2644036409183ba074416581c700423114036c5d3116d019e2a788d300c31744010405b83e600f202ac56f122204ba018c0810f19006e1688154802f0b3c00d827f006207f4168843705d6028400b4031859e0a941688aaf0061006e00d805500b60a9414b85da80b70b3c0dc82d102c60bac0fd803080ab006c167825f086e0984168894f00aa06e411982cd03660284062800b03f6016c389405585260b4416782eb03f6053c0b582b104dd006e1c58193070e061c0628189003609844a7805504de0b44167825f002e0bac00581fb0e26036c02dcb110e11005e07b8441002d015607a805a8063053c0b582ac803706640188071059e0e2c15b82af043e0e1c0c381890326031415d825f1876015455882d1061e006c02d80f102ba0e5457782850391016e175826d02cd006e0518aad0035015663c85cf123a1762018c3870716064c02a82a5006101560c382cf05a21b1c05c826d05d500c60c9809b13ca0e2c15b8387030e063c01887a3009f173c03840318502052409a803107ae177a010c025100e00844f0881a80430094403804f04fe06940128807009e09fc010826f102500860128807009e09fc099806700da205427280f900b61e1c23c84e3076214c42cc8025100e20243a8805713b2008402a880300c20b4c048839707320e6c40289270a4a1bf437f809c80db0094027826880cf03e4012804f15421cfc35f806d00cd027602d87870ea21664404835b05c2027416b82d50382159c3858a710079027617084510205024607f8809040a0824106830305ae0b54094870b013a0074081402180ae0ec423c85310b322b6422a80210d6e1b6c10681ed079218fc1ff842f01d9019e134881480b70094403804f00b309fc15c404f8b5603e41e0804f0f0e019c164848516ea013c3c380f9078216ac03382c9090a069c08887c900b6204c5828b9708c213644e6880301fe2a84385820f0e82195c16c805880b7173c02d406780b6013c3c3821509162f4202dc025009e1e1c07c83c112b627fc49b81a4809f013c40985cf00b61ea4012881d12b62f4a02dc04f1026045c07c8025143202443e4404f81f20f04027893700ce200c02d81a480cf013c40a811702122bd403380c480b7013c07c83c1126e0eec10a85d502ee014e1d5819e809f03e423d812108560f0423e8053009e201405d8803042a069c2cc8b0508c213644aa84a100b60b5406a40bb822e16ac4e483590d0e1cec11e821480a711f407c83c101fe06c4230404f822e253c029804e80cf014c07c85ab05da0f041dd8937042e048a029c0f9004a20243a8895b02021adc36086bb125a019c31286f100a6044c40a890b162602ec1af8595095e06ba089c02512b6040435b847d042a2dd431c87c8820303e423d812105da20243a8813b0c8a1f2409b824308fa205448584df02020d8408986d71206068c376873b01762c4c25784a516e104de2d580f907820b240d383c7072e04da09dc5ab01f20f041d7813b0f9205f44b482c882fb0ebc12181d102ee110c21f89d5030505de2d58096827b158c0e2413b81f210ac23d85ab02420bb41e0822500ae14dc1e68397026e24dc091413788fa22a2091c1d5024504ce52387c881f320342a780f90912204c01285d90b9e256a089c13d164904162cc85b9000e0a3c1a3838481f325d4406409b870e0e2c530818b0506026a064c27f04dd023e26e85f280971224025407380e6178460985eb188e17a425e8226810b09ec03a407380e6132c026407380e6201c26585eb049e01d2039c4cb01ea112c05085111225019e0ca836100cd01a61d280f70891019e082817709c205fa01ec03d0f4e03e458082cf00d100f606487e9011e01cc09b806716ae200408984b30336173c3fb80850ff211c408484df0079021604780670ffe04dc089839108fa1fcc10a89f911be0212091c1c50442074c2b18210821f063415340f980e6043a064c07310020b2c0f44085811e019c3ff813701f2069c0428aa0811f023c06489e10ffd032606487f30a9e177c24487f700e6048a064c073100204cc0d283c1026e16ac4a78b92810707542894073811e26542f0808302fa) (ReplayFast.packedGroup 6 0x26039848b00b201ac3f88077078201cc245800900b201ac02f800f1196085460c81a7117e044450189cd0e3a20dc16c830701c501de039848b00b201ac08f8977112901ae012806a80e7016401288b710b605bc02c80251826003c0a9800f0299002602c8025001e002c00488b718261f6c4ff8217032e22bc4458c190502254a004c059004a122c004806b80ea2192004c48b0fe201643f2809900122cac0ac40098012108c45f405f84fe23d202cc0590ba204b4010405984c20182029c333067e013e0398010807f0a742b784d6803315bc1a086d8802f09fc15e4011802e1f1401f85db08ce176402987bb001e1f0c008804f0b3200643d285330f621d1c2a781190f6a094414e8759090a1c5c391878111d2189433680590f560b2c01081171421016602b830f00be01da029c00f002200943d7804f007e005c3e2894f02f60942008c03f002209bc3dd4011807e0ae400b87c5004a1ebc15f804f007e00643d285db049a00441658064809f069401fc0170f8a17fc01f4017802e006402781d5001e31140298122802f01ac04b800f0f8600643d285330ba20084001856f053a00942cc87af0b720af438b87bd00b21e0405f80170a9e09c43da8c6508e6068204bc06b04fe00fa035c00f0f86174401080030ade00643d2829d1202136426f87bd0722069c2e78b050f75016622780250f5e003c4bb825100b101a611485dc80cf29bc117405380a6025a00cc03f00a200644ca87c480a309fc52340198032013e2e787ba803300fc2a88019001e241c622804d13260942026c215034a010409e8210807f00943d7401983ee00842a88019007e1f1200cc1f700c1005e2cc85330379004e0ef819b067e055a007c5ab13c202ea006c0030041002e02487e28007000c007800b001a01c40098113135d004e006800f0bb62c0417482d1059e002c03580eb13fe288409f8709045a04cc5f980ec8007000c0068c34800701ac090800b001a003c2ed82ab0bb201c423b82cf1602278408c81a505960b44001806f0b320064255805109b225542158066801f0094007886500160034027400f8232003600680130596003a009c00b001a2fb42ff800d17d1003e0128820801b003400780250061003e007800d001617fc167801302720b440724013801626bc3cc400f801a2c0400580eb0f3203cc4d7400d85a2005c0078b01006a02a400681210a2e146406585cf0005003e58082d1002e02a401a812105da002c0448a270a2e003c3ed85d51116069c0098106803721542ff8894802f0484580800b01f60b3c56181910235003e2a789f28017002c167801b01ee02a4175400b802e09842ff8137059e0b444a7804d0972131c00783950bb6122422082cb00161c42026c04d002f2bfc166843700d603141678069002e0284168826105d604ec07b8207033608ac38e80db08ce11f425983591706137c3844069818a0b3c012806b010e020401885ab16ae01a43d780f508660b2c3e780c11042024c57a821b10ba215423e801308f6015c0a5807d875e1adc4f54069806203140438865010212cc0cd82d105961c34060882115ea217423e801312d201a41d787cf04ce2152008c7b5036a1e02001c7a3123a000a005c5d90a5e0b3c17582cd03b202a416880c50016057438986e10e120c3c4ec805700220954331809c80d701ac012807d034a0b340628087148e0b2c3e780c1017901f6580806b00fa09344ae407d80d601f415e8119034a2bfc16682cb018a04d413785db00de0a0405680a50f26209c04987d4815b1e6c3ee8093105d02960358071004a02940688ba6814b01ac03880a500fa031c5bc407d80fa02b408e838b037e02bc07440c780d604dc2f582a1051a12c2052c06b00e2029408489ae814b0b2c233806b00e2031c01282df00ae0b342ec80c501de09c42e7891d0bd60294150814881df0c3c54c40e395de0312068c5eb02f204a4052406b9862009413c827f10ca01ac2e782ef01c603dc077406b95fe09fc01280bb01a209e4432806b17950346165827f004a030604f803080d70b2c13d8447052a128413f806b01820344582845f01fe04342f185671812069c108410d84fe1cb4474802513922082068c27f05960094018885d10420d6451486850d0e23dc39d85e3000e159c10840c186521cba035c28b01ea09ec223403d9196009460f803d00d61f0a00cc0c10032116c22c8b0a807b02ec02487e301da06943d080d108ee066c166884d143a153c1658893106a015c187810d016d005e00b803c829305c401e413b84ea00f209cc2f3007904de52d803c80f7097c03d40e184be038209ac8f9007904ce58a803c825f097c56241298afa00f208ec2b70079032e2c5803c815307ec01e40a783fe00f203ec1ef007901be61688ca80d701ac168806f05d501de107805702da0b1c09381db03c2173414d82910c2a01f416e405f81962922024c0bb009204e4523404980be031454382cd10360dbc02486b51881017e1b7805f106a291c054887080bf2a1c4b488bd039a0d64132811d014e174440d812914520bec02f807682530d644b488bd0d0e1cec4db827f0431029e46580a70202206a053c2cf05a207d405382ea823325bc01e41158ace162c2dc829d0079044e61a879300f2176408982cd00f21e243c5835902121e842ec852f0bd2))) (q (q (ReplayFast.packedGroup 6 0x16c00585ff006d00e60178015034e00ac025802100ba00e402dc07b0041012e23e8081010900ae0178021001e00540d38023049201242cc806900d6016c19f8c19085614c43cd887308f6045c067800711ae00ac02582e680d700bc00a800f034e008c02480210ba201642ff806a80d300bc00a800f034e008c02480210ba2016402ec5ff0231016e3c98147111900e62e88058806700cc399402388fa020458c8446800f00bc29886b90dde1c6439c802f0b32023c2158b69007216ec01185710ad60a8c00382e1080605cc5924057885a05a2015c02f0e2e1c8c478892d0c4a14842fa82f10055012e07e8b68802b153c50e8014808f174c05140378bd617a404b8baa8053024c61840278d02011a00ac0150a9e00da00ac009005e005401480730f46066c02588b7095a0e4445f85991626237c0134029805e153c00780150ba200341c88069005201bc2cc81510e5a24b45898bc28097153c6228029932600a200ac0090a9e005401bc27f01690056017854f001e012c1c88069002a01bc16581ab006e1e8c0388091117d00de001803703560004017804d828a0d64618404b805e00842a78069134600562a7800f07461224014801507de0fc4056804a808730440174041805e0c3c107812b0e5900de2a981f70062145a017c005056a00ba00cc8b7111600643cc402f805e0b2c021402f808601040ea802f059e058416881f7040200da020c043000a040c0ea8075059e1774168815d072a0102021c02f134d004613980110bd500ee1398118806b0b4416780ab006900de1ca81d2806b2f7c175403192be0b3c168819d02e900be0048005006207544ca802f0bfe02cc10981d7038d00c602b8005005e00c406a402f83aa176462285dd009a01040178037033d00c602b8005004200ec02180311852016c02b80050062159c0ea80d90042003c03987e503be0a7402e8895006a026a02ec53714e5016e02b80608063075410b8c4500621772021c1d50422021c108808303aa015c00280d9004202841058907022e017416d85d1018a20dc57a88be8077001402d80430112031402b8021000a016c61481d501b2018441b8073112a1f941ac803a8113022402d81d505b2050c10940898756029c044405b83aa016c622804c810f31140e94013817617b2005c8930016004c40d407d83be125202bc2cb000a0754622804d03ee02c201dc0d3007611ec02b807c810b111c0a0844481032954040845c80e3027c0384035844600d43ae81e280f71744039407583961762039c00f119501ae05d85ea80c7003c41a402582121e8a002c025000900d62b182228067196c5b44031838a158c020402f83aa04f40414005806221940028bfa802b0f7c1ec80630551001600a87cf000a2dd200ac02f00e60052017c03518120bba00ac215000b01d43e78005005e0054386402f806600d417783ab00d600bc0444005806a0bbc23e8489077600cc0ea827b09161e3442e821d104200140e7812480d700cc01a82ef09161e34244885504f600c4043800f0756022403d80a7100e01ac53780a4802b00cc0ea803505de11f424483bb002a0b5c109407b800611f424483bb001e075404181c50896158c03d4075806a0bbc018827b0066003c5ab8216806700d4177827b08fa21740438489026100c601a82ef010e00c40428075091211f40194075806a01d41774085806a021417740318062057c4034031806a0bbc043803100ea122423e827b10aa21741dd8c1903aa071c16682cb040a20e45eb88208103043c2304035931a0b2c39a82e90e6a03040408437006a074416780af05a2067405f40358e6a030421b81d50a2a02242058035075a02c41e78214815f02f4057870c81830b2c061808700620304410809107222172061c0c1049a25d2060c0c1086e15440fb816081831f3c039c2cb10aa00c4001800f00e6021c4108005041e2dec09340b183aa02c205fc15b01f500461448010817b03c400840bb89960042057c0df002102b62648010815314d416340a5804a0382026c1d500990256187816c8093012404a4047862a011a04fc02518250016002809e81472a1c17740a1801e012204ec00f0f410266007887e809f033c06b804e808f033c0234043874600a410180a3014e0e540618042812f12f4008407f851a17aa035c85500d62192039c299025e218a035c03f10c50196007800a803b03d4008400180ca0b3c03987e50bfe000463885d8800301cc3f282cb05d60b443e58a1d0dd200740788011059a0314001852f06b217fc035800f00161d2c3e8807f00021a4c348865b0e7204140ea407f8a5e003c005800305462a440ea4073938e0b44167801f12521ba2035c00f0016159c2b787e50bd217fc032c0250f9d00260048437001e01ac248848505020194076807302a6173c02c407380d601fc03282d10bfe0a040078009086e03b4242849108ce054c52382cf0bd6166406e85e900ee128408a87170e421b5c37a8c5501f213cc26f80e70e110196032800880d725dc00485cf00d61fc403940778faa30643ee407380d6002421b80250102201c06685da80d700944328237001e232c004843702a6069c44a8121183222fc21184610fca03fc0f2883700d600841838b5a80d7083c2cc853100bf000c14e8c3c801301cc00482610041016644a8c19117d) (ReplayFast.packedGroup 4 0x25409380a904c601042f1401d805e11ec18784b30a6a198c33588f1125a192c37a804511aa00bc2cf85a30966066c55a8057011a129c1704019805e002c0088535000e00642cc8013007e1c5c47888d503550066017800b0022178400a81a706de00b4107809d061e2a04007806f004622f2008c02f0016004425980650026042c2b780328027000c0034011800e005416882cf003e0bac00e80bd02c21544374400b800e005446940078012008400380270032004c005800704fe0084030802b002205940648a47136100ae01080c900d900660038021007600644d140278ba20092005c00b0033001c0644013800e008400a80c91355001e01780210026166401385310056174400387a3132a01e43c18789053a077c107830700ce1d62003c02b0026009c0038021002a00dc2e98165003226543ed40378042268c0178117004217fc2f485eb0de610442b3809716d21c8c336899500fa12c2015c007004201744d14027800e008400a89aa8027001c005c0470041001e0178021002a069c1b784370056012c01c800b002630643cd887308f6045c00388d70ba20164027805302020b9c0ef8076802700bc0058599007200540d3802b009600843c9888d09be174402c810100ee0a744808b130ace1d040138012801700e400780150f42)) (q (ReplayFast.packedGroup 3 0xbc299820f0b32001c02f802f000e005401487928003001c0008051005e002c003800100220b34062800f00861cf432d8b690ace1ad4017800f0016001c000801116d2159c0fb8b2b0062146a008c015160d003e005800f000e00d40db80ec801f00bc0058007002a069c03981b70092005c01e80230145002e0178011001e14cc0058007002a004c4138003002e15bc14e808b105d004e008800f000e000c017804d000d003e004800b005e0054007801700910046005800700a20002005c009005e002c0088535003212cc00e842b00260d0402a401d805e006425980110016004c1a0809900c60274107830f003a) (ReplayFast.packedGroup 2 0x5000e0b2c004802f001e16640058007002a00040d588270f1220dc00185ff0a62291c2f586f308221f2c1618879053a01c41e180b8800300bc007800b000e0b7c000820f00220094006830f053a004c093866311d202dc6184013802a0dbc44a801b00fe02e437981808023))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478513 : (runProg 6 (evenMask 217) (s2478513,get4 s2478513 0) p2478513).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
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
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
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
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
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
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h58 h60 h63 h64 h89 h92 h94 h114 h122 h123 h124
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u25 := (R u89 Z1235 89)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u125 := (R u121 (R u89 Z2941 89) 121)
  have u113 := (R u121 (R u89 Z2943 89) 121)
  have u105 := (R u121 (R u89 Z2944 89) 121)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478513 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4015,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u114 Z910 114),(R u37 Z1907 37),Z3304⟩,⟨⟨(R u7 Z303 7),Z4096,(R u7 Z303 7),(R u7 Z303 7)⟩,(R u71 Z1161 71),(R u124 Z2255 124),Z3570⟩,⟨Z496,Z1384,Z2475,Z3789⟩,⟨(R u71 Z733 71),Z1642,(R u114 Z2791 114),Z3939⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4035,(R u1 Z39 1),(R u1 Z39 1)⟩,Z967,(R u101 (R u71 Z1999 71) 101),Z3333⟩,⟨⟨(R u7 Z338 7),Z4119,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1197,Z2329,Z3613⟩,⟨Z546,(R (R Z1497 u94 94) u125 125),(R (R Z2616 u49 49) u59 59),Z3831⟩,⟨Z775,(R u114 Z1750 114),(R u63 Z2821 63),Z3956⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4054,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1017 u92 92),Z2156,Z3424⟩,⟨⟨(R u65 Z415 65),Z4148,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1227,Z2368,Z3660⟩,⟨(R Z593 u92 92),Z1520,(R u114 Z2677 114),Z3886⟩,⟨Z805,Z1818,Z2892,Z3975⟩⟩,⟨⟨⟨Z184,Z4074,Z184,Z184⟩,Z1087,(R (R Z2220 u105 105) u123 123),Z3505⟩,⟨Z473,(R u58 Z1304 58),(R u63 Z2392 63),Z3733⟩,⟨Z689,(R u63 Z1572 63),(R (R Z2722 u49 49) u61 61),Z3913⟩,⟨Z876,Z1869,Z3158,Z3994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4020,(R u65 Z19 65),(R u65 Z19 65)⟩,Z921,(R u101 Z1936 101),(R u124 Z3308 124)⟩,⟨⟨(R u71 Z319 71),Z4104,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u71 Z1172 71),(R u124 Z2263 124),Z3577⟩,⟨Z503,Z1397,Z2487,Z3803⟩,⟨(R u71 Z745 71),(R Z1657 u92 92),(R u114 Z2796 114),Z3943⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4039,(R u65 Z64 65),(R u65 Z64 65)⟩,Z976,Z2025,Z3351⟩,⟨⟨(R u7 Z344 7),Z4125,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1201,Z2340,Z3617⟩,⟨Z557,Z1504,(R (R Z2642 u113 113) u123 123),Z3866⟩,⟨Z785,(R u114 Z1755 114),(R Z2856 u127 127),Z3962⟩⟩,⟨⟨⟨Z141,Z4058,Z141,Z141⟩,(R Z1022 u92 92),(R (R Z2167 u105 105) u122 122),Z3436⟩,⟨⟨Z443,Z4160,Z443,Z443⟩,Z1232,Z2373,Z3666⟩,⟨(R Z597 u92 92),Z1554,(R u124 (R u114 Z2684 114) 124),Z3898⟩,⟨Z809,Z1842,Z2906,Z3981⟩⟩,⟨⟨⟨Z189,Z4080,Z189,Z189⟩,Z1102,Z2224,Z3512⟩,⟨Z479,(R u89 Z1322 89),(R Z2432 u127 127),Z3756⟩,⟨(R Z701 u94 94),Z1585,Z2755,Z3920⟩,⟨Z895,(R u37 (R Z1888 u5 5) 37),(R (R (R Z3206 u94 94) u122 122) u125 125),Z4000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4024,(R u65 Z25 65),(R u65 Z25 65)⟩,Z928,(R u101 Z1941 101),Z3319⟩,⟨⟨(R u71 Z327 71),Z4109,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1183,(R u124 Z2269 124),Z3591⟩,⟨Z523,Z1405,(R u114 Z2586 114),Z3822⟩,⟨Z758,(R u37 (R u1 Z1672 1) 37),Z2806,Z3947⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4043,(R u65 Z68 65),(R u65 Z68 65)⟩,Z994,Z2031,Z3384⟩,⟨⟨(R u71 Z366 71),Z4133,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1213,Z2344,Z3644⟩,⟨Z571,Z1510,Z2653,Z3875⟩,⟨Z795,Z1773,Z2869,Z3966⟩⟩,⟨⟨⟨Z158,Z4065,Z158,Z158⟩,Z1032,(R (R Z2191 u41 41) u59 59),Z3445⟩,⟨Z453,(R u121 (R u89 Z1271 89) 121),Z2377,Z3690⟩,⟨Z605,(R u63 Z1562 63),(R u124 (R u114 Z2688 114) 124),Z3903⟩,⟨(R u1 Z823 1),Z1852,(R u58 (R u57 Z2953 57) 58),Z3985⟩⟩,⟨⟨⟨Z261,Z4086,Z261,Z261⟩,(R Z1124 u94 94),Z2230,Z3522⟩,⟨Z483,Z1358,Z2444,Z3760⟩,⟨Z705,Z1611,Z2769,Z3924⟩,⟨Z902,(R u101 Z1892 101),(R u63 Z3231 63),Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4029,(R u65 Z33 65),(R u65 Z33 65)⟩,Z948,(R u37 (R u7 Z1973 7) 37),Z3325⟩,⟨⟨(R u71 Z332 71),Z4115,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1193,(R (R Z2299 u41 41) u61 61),Z3598⟩,⟨Z538,Z1447,(R (R u114 (R Z2592 u113 113) 114) u122 122),Z3827⟩,⟨Z770,Z1723,(R u63 Z2811 63),Z3951⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4050,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1002,Z2135,Z3390⟩,⟨⟨(R u71 Z370 71),Z4140,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1222,Z2361,Z3653⟩,⟨Z579,Z1514,(R (R Z2668 u50 50) u60 60),Z3882⟩,⟨Z800,Z1799,(R Z2881 u64 64),Z3970⟩⟩,⟨⟨⟨Z164,Z4069,Z164,Z164⟩,Z1056,Z2203,Z3452⟩,⟨Z467,(R u121 (R u89 Z1279 89) 121),Z2382,Z3719⟩,⟨(R Z651 u69 69),(R u63 Z1566 63),(R u124 Z2693 124),Z3907⟩,⟨Z864,Z1865,(R u124 (R (R (R Z3100 u92 92) u122 122) u123 123) 124),Z3989⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4090,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u7 Z1135 7),Z2238,Z3550⟩,⟨Z487,(R Z1366 u59 59),(R Z2460 u64 64),Z3764⟩,⟨(R u7 Z720 7),(R Z1630 u64 64),(R u114 Z2784 114),Z3931⟩,⟨(R u114 Z906 114),(R u101 Z1899 101),(R (R u63 (R Z3236 u59 59) 63) u64 64),Z4009⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4017,(R u1 Z16 1),(R u1 Z16 1)⟩,Z911,Z1931,Z3305⟩,⟨⟨(R u7 Z304 7),Z4099,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u71 Z1163 71),(R u124 Z2257 124),Z3572⟩,⟨Z497,(R (R Z1392 u92 92) u123 123),Z2484,Z3791⟩,⟨(R u71 Z736 71),(R (R Z1653 u92 92) u94 94),(R u114 Z2792 114),Z3940⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4036,(R u1 Z45 1),(R u1 Z45 1)⟩,Z969,(R u101 (R u71 Z2000 71) 101),Z3335⟩,⟨⟨(R u7 Z339 7),Z4122,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1198,Z2330,Z3614⟩,⟨Z547,Z1501,(R (R Z2618 u49 49) u59 59),Z3832⟩,⟨Z776,(R u114 Z1752 114),(R u63 Z2824 63),Z3958⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4055,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1018 u92 92),Z2158,Z3432⟩,⟨⟨(R u89 (R u65 Z421 65) 89),Z4149,(R u89 (R u65 Z421 65) 89),(R u89 (R u65 Z421 65) 89)⟩,Z1228,Z2369,Z3661⟩,⟨Z594,Z1525,(R u124 Z2678 124),Z3895⟩,⟨Z806,Z1830,Z2894,Z3976⟩⟩,⟨⟨⟨Z186,Z4075,Z186,Z186⟩,Z1089,(R Z2221 u123 123),Z3508⟩,⟨Z476,Z1305,(R u63 Z2394 63),Z3746⟩,⟨Z691,Z1581,(R u101 Z2729 101),Z3914⟩,⟨Z878,Z1870,(R (R Z3182 u61 61) u64 64),Z3995⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4021,(R u65 Z21 65),(R u65 Z21 65)⟩,Z922,(R u101 Z1937 101),(R u124 Z3309 124)⟩,⟨⟨(R u71 Z320 71),Z4105,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u71 Z1174 71),(R u124 Z2265 124),Z3578⟩,⟨Z509,Z1399,(R u114 Z2579 114),Z3805⟩,⟨(R u71 Z748 71),(R (R Z1658 u92 92) u94 94),(R u114 Z2797 114),Z3944⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4040,(R u65 Z65 65),(R u65 Z65 65)⟩,Z982,Z2028,Z3353⟩,⟨⟨Z360,Z4128,Z360,Z360⟩,Z1202,Z2341,Z3618⟩,⟨Z558,Z1506,(R (R Z2644 u113 113) u123 123),Z3868⟩,⟨Z787,(R u114 Z1758 114),Z2859,Z3963⟩⟩,⟨⟨⟨Z155,Z4060,Z155,Z155⟩,Z1023,(R (R Z2168 u105 105) u122 122),Z3437⟩,⟨⟨Z444,Z4163,Z444,Z444⟩,(R u121 (R u89 Z1265 89) 121),Z2374,Z3670⟩,⟨(R Z598 u92 92),Z1555,(R u114 Z2685 114),Z3899⟩,⟨Z810,Z1843,Z2908,Z3982⟩⟩,⟨⟨⟨Z190,Z4082,Z190,Z190⟩,Z1112,Z2225,Z3514⟩,⟨Z480,(R (R (R Z1340 u92 92) u94 94) u122 122),Z2435,Z3757⟩,⟨(R Z702 u94 94),(R Z1603 u127 127),Z2757,Z3921⟩,⟨(R u114 Z897 114),(R u101 Z1889 101),(R (R (R Z3207 u94 94) u122 122) u125 125),Z4001⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4025,(R u65 Z26 65),(R u65 Z26 65)⟩,Z938,Z1958,Z3321⟩,⟨⟨(R u71 Z328 71),Z4110,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1186,Z2271,Z3594⟩,⟨Z525,Z1406,(R (R u114 (R Z2588 u113 113) 114) u122 122),Z3823⟩,⟨Z764,(R u101 (R u65 Z1692 65) 101),Z2807,Z3948⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4045,(R u65 Z69 65),(R u65 Z69 65)⟩,Z995,Z2034,Z3385⟩,⟨⟨(R u71 Z367 71),Z4135,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1215,Z2345,Z3645⟩,⟨Z572,Z1511,Z2654,Z3877⟩,⟨Z796,Z1787,Z2875,Z3967⟩⟩,⟨⟨⟨Z159,Z4066,Z159,Z159⟩,Z1041,(R (R Z2193 u41 41) u59 59),Z3446⟩,⟨Z454,(R u121 (R u89 Z1274 89) 121),Z2378,Z3707⟩,⟨Z609,(R u63 Z1563 63),(R u114 Z2689 114),Z3904⟩,⟨(R u65 Z840 65),Z1853,(R u58 (R u57 Z2956 57) 58),Z3986⟩⟩,⟨⟨⟨Z263,Z4087,Z263,Z263⟩,(R Z1127 u94 94),Z2232,Z3524⟩,⟨Z484,(R (R Z1363 u25 25) u59 59),(R Z2456 u64 64),Z3761⟩,⟨(R u7 Z713 7),Z1627,(R u114 Z2780 114),Z3925⟩,⟨(R u114 Z903 114),(R u101 Z1895 101),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),Z4005⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4030,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z952,(R u37 (R u7 Z1974 7) 37),Z3327⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4116,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1194,(R u101 Z2304 101),Z3599⟩,⟨Z540,(R (R Z1469 u25 25) u61 61),(R (R u114 Z2593 114) u122 122),Z3828⟩,⟨Z771,Z1727,Z2813,Z3952⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4051,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1003,(R u58 Z2136 58),Z3393⟩,⟨⟨(R u1 Z389 1),Z4142,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1223,Z2362,Z3654⟩,⟨Z581,Z1515,(R u114 Z2674 114),Z3883⟩,⟨Z801,Z1813,(R Z2884 u64 64),Z3971⟩⟩,⟨⟨⟨Z181,Z4070,Z181,Z181⟩,Z1058,Z2205,Z3467⟩,⟨Z469,(R u121 (R u89 Z1280 89) 121),Z2383,Z3721⟩,⟨Z652,(R u63 Z1568 63),Z2700,Z3908⟩,⟨Z865,Z1866,(R u124 (R (R (R Z3101 u92 92) u122 122) u123 123) 124),Z3990⟩⟩,⟨⟨⟨Z287,Z4093,Z287,Z287⟩,(R u7 Z1139 7),Z2241,Z3563⟩,⟨Z488,(R (R Z1367 u25 25) u59 59),(R Z2461 u64 64),Z3784⟩,⟨(R u7 Z722 7),(R Z1631 u64 64),(R u114 Z2786 114),Z3932⟩,⟨Z907,(R u101 Z1901 101),(R u124 Z3301 124),Z4010⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4018,(R u1 Z17 1),(R u1 Z17 1)⟩,Z917,(R u101 Z1932 101),Z3306⟩,⟨⟨(R u7 Z305 7),Z4100,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u71 Z1165 71),(R u124 Z2259 124),Z3574⟩,⟨Z499,Z1395,Z2485,Z3792⟩,⟨(R u71 Z739 71),(R (R Z1654 u92 92) u94 94),Z2793,Z3941⟩⟩,⟨⟨⟨Z61,Z4037,Z61,Z61⟩,Z970,Z2011,Z3339⟩,⟨⟨(R u7 Z340 7),Z4123,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1199,Z2332,Z3615⟩,⟨Z551,Z1502,(R Z2619 u59 59),Z3854⟩,⟨Z777,Z1753,Z2829,Z3960⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4056,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1020 u92 92),(R (R Z2164 u105 105) u122 122),Z3433⟩,⟨⟨(R u89 (R u65 Z430 65) 89),Z4151,(R u89 (R u65 Z430 65) 89),(R u89 (R u65 Z430 65) 89)⟩,Z1229,Z2371,Z3663⟩,⟨(R Z595 u92 92),Z1526,(R u124 Z2681 124),Z3896⟩,⟨Z807,Z1831,Z2898,Z3978⟩⟩,⟨⟨⟨Z187,Z4077,Z187,Z187⟩,Z1095,(R (R Z2222 u105 105) u123 123),Z3509⟩,⟨Z477,(R u58 Z1306 58),(R u63 Z2401 63),Z3752⟩,⟨Z696,Z1582,(R (R Z2748 u113 113) u125 125),Z3916⟩,⟨Z892,(R u37 Z1883 37),Z3198,Z3997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4022,(R u65 Z22 65),(R u65 Z22 65)⟩,Z924,(R u101 Z1938 101),(R Z3314 u127 127)⟩,⟨⟨(R u71 Z321 71),Z4106,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u71 Z1175 71),(R u124 Z2266 124),Z3579⟩,⟨Z515,Z1400,(R u114 Z2580 114),Z3806⟩,⟨(R u71 Z749 71),Z1659,Z2799,Z3945⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4041,(R u65 Z66 65),(R u65 Z66 65)⟩,Z991,Z2029,Z3372⟩,⟨⟨(R u71 Z362 71),Z4129,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1205,Z2342,Z3619⟩,⟨Z569,Z1507,(R (R Z2646 u113 113) u123 123),Z3873⟩,⟨Z790,Z1760,Z2862,Z3964⟩⟩,⟨⟨⟨Z156,Z4061,Z156,Z156⟩,Z1025,(R Z2169 u122 122),Z3439⟩,⟨Z451,(R u121 (R u89 Z1268 89) 121),Z2375,Z3674⟩,⟨Z599,(R u63 Z1557 63),(R u114 Z2686 114),Z3900⟩,⟨Z811,Z1844,Z2910,Z3983⟩⟩,⟨⟨⟨Z247,Z4084,Z247,Z247⟩,Z1114,Z2227,Z3515⟩,⟨Z481,Z1341,Z2439,Z3758⟩,⟨(R Z703 u94 94),(R Z1605 u127 127),Z2767,Z3922⟩,⟨(R u114 Z899 114),(R u101 Z1890 101),(R (R (R Z3209 u94 94) u122 122) u125 125),Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4026,(R u65 Z31 65),(R u65 Z31 65)⟩,Z940,(R u37 (R u7 Z1962 7) 37),Z3322⟩,⟨⟨(R u71 Z330 71),Z4112,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1187,Z2276,Z3595⟩,⟨Z529,Z1408,(R (R u114 (R Z2589 u113 113) 114) u122 122),Z3824⟩,⟨Z765,(R u101 (R u65 Z1698 65) 101),(R u63 Z2808 63),Z3949⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4046,(R u65 Z70 65),(R u65 Z70 65)⟩,Z996,Z2061,Z3386⟩,⟨⟨(R u71 Z368 71),Z4136,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1217,Z2354,Z3651⟩,⟨Z573,Z1512,Z2657,Z3880⟩,⟨Z797,Z1788,Z2878,Z3968⟩⟩,⟨⟨⟨Z160,Z4067,Z160,Z160⟩,(R Z1046 u5 5),(R (R Z2194 u41 41) u59 59),Z3449⟩,⟨Z455,(R u121 (R u89 Z1276 89) 121),Z2379,Z3708⟩,⟨(R Z621 u5 5),Z1564,(R u124 Z2690 124),Z3905⟩,⟨(R u89 (R u65 Z845 65) 89),Z1859,(R u124 Z3095 124),Z3987⟩⟩,⟨⟨⟨Z264,Z4088,Z264,Z264⟩,(R Z1128 u94 94),Z2234,Z3528⟩,⟨Z485,(R (R Z1364 u25 25) u59 59),(R Z2458 u64 64),Z3762⟩,⟨(R u7 Z714 7),(R Z1628 u64 64),Z2781,Z3926⟩,⟨Z904,(R u101 Z1896 101),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),Z4007⟩⟩⟩,⟨⟨⟨⟨Z35,Z4032,Z35,Z35⟩,Z958,(R u101 (R u71 Z1988 71) 101),Z3328⟩,⟨⟨Z334,Z4117,Z334,Z334⟩,Z1195,(R u101 Z2311 101),Z3601⟩,⟨Z543,(R (R Z1470 u25 25) u61 61),Z2594,Z3829⟩,⟨Z773,Z1730,(R u63 Z2815 63),Z3953⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4052,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1008,(R Z2139 u41 41),Z3395⟩,⟨⟨(R u1 Z392 1),Z4143,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1225,Z2365,Z3656⟩,⟨Z583,Z1516,(R u124 (R u114 Z2675 114) 124),Z3884⟩,⟨Z803,Z1814,(R Z2885 u64 64),Z3972⟩⟩,⟨⟨⟨Z182,Z4071,Z182,Z182⟩,(R Z1070 u69 69),(R (R Z2217 u105 105) u123 123),Z3501⟩,⟨Z470,(R u89 Z1282 89),(R u63 Z2385 63),Z3722⟩,⟨Z675,(R u63 Z1569 63),(R u37 Z2710 37),Z3909⟩,⟨Z866,Z1867,(R u124 (R (R (R Z3102 u92 92) u122 122) u123 123) 124),Z3991⟩⟩,⟨⟨⟨Z290,Z4094,Z290,Z290⟩,(R u7 Z1145 7),(R u124 Z2252 124),Z3564⟩,⟨Z490,(R u89 Z1378 89),Z2464,Z3786⟩,⟨(R u7 Z723 7),(R Z1632 u64 64),Z2788,Z3935⟩,⟨(R u114 Z908 114),(R u101 (R Z1904 u69 69) 101),(R u124 Z3302 124),Z4012⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4019,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z919,(R u101 Z1934 101),(R u124 Z3307 124)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4103,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u71 Z1169 71),(R u124 Z2261 124),Z3575⟩,⟨Z500,Z1396,Z2486,Z3794⟩,⟨(R u71 Z740 71),(R (R Z1655 u92 92) u94 94),Z2794,Z3942⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4038,(R u65 Z63 65),(R u65 Z63 65)⟩,Z971,Z2022,Z3341⟩,⟨⟨(R u7 Z341 7),Z4124,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1200,Z2333,Z3616⟩,⟨Z555,Z1503,(R (R Z2641 u113 113) u123 123),Z3861⟩,⟨Z778,(R u114 Z1754 114),Z2836,Z3961⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4057,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1021 u92 92),(R (R Z2166 u105 105) u122 122),Z3434⟩,⟨⟨Z440,Z4158,Z440,Z440⟩,Z1231,Z2372,Z3665⟩,⟨(R Z596 u92 92),Z1553,(R u124 Z2682 124),Z3897⟩,⟨Z808,Z1839,Z2900,Z3980⟩⟩,⟨⟨⟨Z188,Z4079,Z188,Z188⟩,Z1098,Z2223,Z3510⟩,⟨Z478,(R Z1309 u25 25),Z2404,Z3755⟩,⟨(R Z699 u94 94),Z1584,Z2753,Z3918⟩,⟨(R u114 Z894 114),(R u37 Z1885 37),(R (R Z3205 u122 122) u125 125),Z3999⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4023,(R u65 Z23 65),(R u65 Z23 65)⟩,Z926,(R u101 Z1939 101),Z3318⟩,⟨⟨(R u71 Z322 71),Z4107,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1182,(R u124 Z2268 124),Z3589⟩,⟨Z522,Z1402,(R u114 Z2583 114),Z3820⟩,⟨(R u71 Z751 71),(R u37 (R u1 Z1666 1) 37),Z2803,Z3946⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4042,(R u65 Z67 65),(R u65 Z67 65)⟩,Z992,Z2030,Z3382⟩,⟨⟨(R u71 Z365 71),Z4132,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1210,Z2343,Z3620⟩,⟨Z570,Z1508,Z2647,Z3874⟩,⟨Z794,Z1765,Z2866,Z3965⟩⟩,⟨⟨⟨Z157,Z4063,Z157,Z157⟩,Z1028,Z2170,Z3443⟩,⟨Z452,(R u121 (R u89 Z1270 89) 121),Z2376,Z3689⟩,⟨Z602,(R u63 Z1560 63),(R u124 (R u114 Z2687 114) 124),Z3902⟩,⟨(R u1 Z817 1),Z1846,(R u58 (R u57 Z2952 57) 58),Z3984⟩⟩,⟨⟨⟨Z259,Z4085,Z259,Z259⟩,(R Z1123 u94 94),Z2228,Z3519⟩,⟨Z482,Z1349,Z2442,Z3759⟩,⟨(R Z704 u94 94),Z1606,Z2768,Z3923⟩,⟨Z901,(R u101 Z1891 101),(R (R Z3210 u94 94) u122 122),Z4003⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4027,(R u65 Z32 65),(R u65 Z32 65)⟩,Z947,(R u37 (R u7 Z1971 7) 37),Z3324⟩,⟨⟨(R u71 Z331 71),Z4114,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1191,(R u37 Z2291 37),Z3596⟩,⟨Z535,Z1411,(R (R u114 (R Z2591 u113 113) 114) u122 122),Z3826⟩,⟨Z768,Z1712,Z2810,Z3950⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4048,(R u65 Z71 65),(R u65 Z71 65)⟩,Z999,Z2117,Z3388⟩,⟨⟨(R u71 Z369 71),Z4138,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1219,Z2358,Z3652⟩,⟨Z577,Z1513,Z2666,Z3881⟩,⟨Z798,Z1791,(R Z2880 u64 64),Z3969⟩⟩,⟨⟨⟨Z161,Z4068,Z161,Z161⟩,Z1054,(R Z2195 u59 59),Z3451⟩,⟨Z456,(R u121 (R u89 Z1277 89) 121),Z2381,Z3716⟩,⟨Z635,Z1565,(R u124 Z2691 124),Z3906⟩,⟨(R u89 (R u65 Z851 65) 89),Z1863,(R u124 (R (R Z3099 u122 122) u123 123) 124),Z3988⟩⟩,⟨⟨⟨Z266,Z4089,Z266,Z266⟩,(R u7 Z1132 7),Z2236,Z3545⟩,⟨Z486,(R (R Z1365 u25 25) u59 59),(R Z2459 u64 64),Z3763⟩,⟨(R u7 Z716 7),(R Z1629 u64 64),Z2783,Z3930⟩,⟨(R u114 Z905 114),(R u101 Z1898 101),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),Z4008⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4034,(R u1 Z38 1),(R u1 Z38 1)⟩,Z964,(R u101 (R u71 Z1997 71) 101),Z3332⟩,⟨⟨(R u7 Z335 7),Z4118,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1196,(R (R Z2325 u105 105) u125 125),Z3602⟩,⟨Z545,(R (R Z1473 u25 25) u61 61),(R (R Z2615 u49 49) u59 59),Z3830⟩,⟨Z774,Z1749,(R u63 Z2817 63),Z3955⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4053,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1012,Z2154,Z3397⟩,⟨⟨(R u1 Z398 1),Z4145,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1226,Z2367,Z3658⟩,⟨Z585,Z1517,(R u114 Z2676 114),Z3885⟩,⟨Z804,Z1817,Z2887,Z3973⟩⟩,⟨⟨⟨Z183,Z4072,Z183,Z183⟩,Z1076,(R (R Z2219 u105 105) u123 123),Z3503⟩,⟨Z472,Z1288,(R u63 Z2388 63),Z3724⟩,⟨Z678,(R u63 Z1571 63),(R u37 Z2716 37),Z3910⟩,⟨Z875,Z1868,(R u124 (R (R Z3104 u92 92) u122 122) 124),Z3992⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4095,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u7 Z1148 7),Z2253,Z3568⟩,⟨Z493,(R u89 Z1379 89),Z2474,Z3787⟩,⟨Z728,Z1641,(R u114 Z2790 114),Z3936⟩,⟨(R u114 Z909 114),(R u37 Z1906 37),(R u124 Z3303 124),Z4013⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478513 ok2478513)
