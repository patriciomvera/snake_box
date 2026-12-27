import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2480165 : Store4 := (node (node (node (node (node (lf 1204357) (lf 8781505959783715651750) (lf 8389402717) (lf 2072827)) (node (lf 99516339658901) (lf 106115288719541) (lf 1876069) (lf 3260747)) (node (lf 990879889489084556) (lf 1153027620231119024) (lf 128108474212521) (lf 117659824472116)) (node (lf 125906229436549) (lf 132506252353741) (lf 508967238281003088) (lf 125906229436549))) (node (node (lf 110510650499205) (lf 16174686353) (lf 1135028616763637916) (lf 139105000063196)) (node (lf 963870386419851410) (lf 16845889691) (lf 531485236149411938) (lf 1490998)) (node (lf 53328528777241) (lf 125357748953220) (lf 1941613) (lf 109964048269376)) (node (lf 1384489) (lf 119861130453138) (lf 1007735) (lf 1384489))) (node (node (lf 112710479093893) (lf 1466515) (lf 1144036915530088606) (lf 9445881518900173848766)) (node (lf 119307280490633) (lf 69823350956087) (lf 9076843046387410583718) (lf 117657945423896)) (node (lf 106113677861009) (lf 128107668906181) (lf 16175177957) (lf 125358687682646)) (node (lf 2441259) (lf 122609976631495) (lf 2056371) (lf 2441259))) (node (node (lf 10134659219) (lf 7919296562) (lf 8302034753247350751392) (lf 3187075)) (node (lf 120407194820755) (lf 140200551833759) (lf 62129454227497) (lf 138548935098396)) (node (lf 160535408869413) (lf 14027432133) (lf 132507192090799) (lf 139653412798566)) (node (lf 15906152589) (lf 6376104027) (lf 17114783975) (lf 15906152589)))) (node (node (node (lf 10000343173) (lf 167133284139057) (lf 8389369885) (lf 2056427)) (node (lf 810731505810817156) (lf 106115288719513) (lf 486445941139456036) (lf 3277149)) (node (lf 10805829783) (lf 1153027619828400288) (lf 1049465172316979368) (lf 131953475846196)) (node (lf 127004935774371) (lf 132505178546321) (lf 132507192107241) (lf 127004935774371))) (node (node (lf 92919001391241) (lf 132504104607889) (lf 69825364451415) (lf 572024230805094494)) (node (lf 262169) (lf 137451705614506) (lf 131407277777123) (lf 1835104)) (node (lf 88521357631641) (lf 15436677319) (lf 68727060930661) (lf 126456722931776)) (node (lf 57177826205732) (lf 6174687252) (lf 1007715) (lf 57177826205732))) (node (node (lf 1433759) (lf 32988906012692) (lf 53332622934096) (lf 141304359002305)) (node (lf 119309428007049) (lf 17114341567) (lf 62129454243941) (lf 131951596797976)) (node (lf 8265006124671624773776) (lf 8560262138234951729288) (lf 139104127590605) (lf 139652339056726)) (node (lf 15771984035) (lf 8191327264458147414166) (lf 1126035161941164210) (lf 15771984035))) (node (node (lf 14161207443) (lf 105015777091735) (lf 9445746396616225063072) (lf 3260715)) (node (lf 33537319477269) (lf 35738289143856) (lf 7584161865) (lf 105564391079976)) (node (lf 12148056227) (lf 14832738501) (lf 140203773485287) (lf 12148056227)) (node (lf 129754184630412) (lf 14832853147) (lf 16577781943) (lf 129754184630412)))) (node (node (node (lf 11074117765) (lf 106114751783081) (lf 123709890977949) (lf 68727664902236)) (node (lf 118207768879251) (lf 101716973658265) (lf 128108474425541) (lf 3211631)) (node (lf 12819095707) (lf 6778626117) (lf 7449976939) (lf 109963377180726)) (node (lf 100617059360931) (lf 1080978823225868432) (lf 141303419363561) (lf 100617059360931))) (node (node (lf 900803498022609028) (lf 12282405043) (lf 140202833862871) (lf 572022031244836926)) (node (lf 119307280507029) (lf 1126004372394033306) (lf 131407143526599) (lf 2064508)) (node (lf 123705863954585) (lf 6979919940) (lf 132507057873125) (lf 117661166649416)) (node (lf 128104984289447) (lf 64877494984786) (lf 811059) (lf 128104984289447))) (node (node (lf 14026940557) (lf 101167217918116) (lf 123710025212113) (lf 141304224686305)) (node (lf 7969822186296669536392) (lf 140200686117039) (lf 7584161895) (lf 98966515908636)) (node (lf 15235063971) (lf 1794253) (lf 9298240007368016167116) (lf 138553498501216)) (node (lf 15771984035) (lf 9076798001593970114710) (lf 974935) (lf 15771984035))) (node (node (lf 29139004497941) (lf 105015642742935) (lf 7181492323) (lf 3244349)) (node (lf 121506840682651) (lf 106115691389089) (lf 132506789404901) (lf 125355600674856)) (node (lf 11342749829) (lf 14832738445) (lf 1144046262788374758) (lf 11342749829)) (node (lf 12819243183) (lf 14698569883) (lf 8523849851) (lf 12819243183)))) (node (node (node (lf 13221798021) (lf 11879653521) (lf 139103322218653) (lf 141304224653533)) (node (lf 118209782145171) (lf 864792845495894168) (lf 1044961022799544484) (lf 1245208)) (node (lf 14966841503) (lf 125907571875973) (lf 15906726059) (lf 126456051843126)) (node (lf 1035923583082487970) (lf 745555) (lf 8892402629997261095088) (lf 1035923583082487970))) (node (node (lf 9731940485) (lf 1499315) (lf 122610245099679) (lf 9445881521099734106334)) (node (lf 119309428007063) (lf 68723570810909) (lf 131407143297191) (lf 98966247473176)) (node (lf 123705863938201) (lf 128107132035271) (lf 15906726117) (lf 131954818023496)) (node (lf 8560081976655523119240) (lf 122610110882003) (lf 2023635) (lf 8560081976655523119240))) (node (node (lf 11879587985) (lf 101167217803412) (lf 141302345474265) (lf 1157564759124345056)) (node (lf 10671595675) (lf 17114325175) (lf 7047274537) (lf 117658213859356)) (node (lf 8338730055520019054755) (lf 7315529805) (lf 69826438324327) (lf 138553766936676)) (node (lf 11476967565) (lf 123709622395033) (lf 8523800631) (lf 11476967565))) (node (node (lf 86321931657363) (lf 9076653869361651925142) (lf 15772475619) (lf 3178821)) (node (lf 121506840682637) (lf 106115288670369) (lf 132506789404841) (lf 139649252048936)) (node (lf 125905424130181) (lf 62128917192777) (lf 1144045712696983726) (lf 125905424130181)) (node (lf 16040452267) (lf 6510321755) (lf 8523833435) (lf 16040452267))))) (node (node (node (node (lf 1335429) (lf 1450033) (lf 6510321693) (lf 17114816747)) (node (lf 99516071190661) (lf 101717107974313) (lf 55531981545509) (lf 3293515)) (node (lf 990878240020267148) (lf 1153027620231119008) (lf 132506789159081) (lf 123157382692916)) (node (lf 8412526037914533249156) (lf 132505178579089) (lf 508967238281003056) (lf 8412526037914533249156))) (node (node (lf 92919001325701) (lf 106114751733905) (lf 1135030266232406172) (lf 140754468831452)) (node (lf 1253401) (lf 12013887643) (lf 531485236149411938) (lf 1572928)) (node (lf 53330676293661) (lf 125358017388676) (lf 62129722712165) (lf 117660629778496)) (node (lf 57177826205732) (lf 5570600981) (lf 974947) (lf 57177826205732))) (node (node (lf 13758603405) (lf 1482805) (lf 1843297) (lf 9408965512754617893054)) (node (lf 119309428007061) (lf 12953575607) (lf 9076870068535266164902) (lf 123155503644696)) (node (lf 123705863905425) (lf 8560262142083443769540) (lf 139104396091597) (lf 126458199326806)) (node (lf 11745452195) (lf 122609976631447) (lf 1859795) (lf 11745452195))) (node (node (lf 10403094675) (lf 7919353911) (lf 9445746397716005191840) (lf 3285391)) (node (lf 14698111123) (lf 9371810785588483047582) (lf 7047258185) (lf 139648446742556)) (node (lf 11342749859) (lf 14832771277) (lf 140203907735783) (lf 138554572243056)) (node (lf 96768433094796) (lf 14967087323) (lf 17114783959) (lf 96768433094796)))) (node (node (node (lf 11074084997) (lf 11879702697) (lf 68725718491165) (lf 2056411)) (node (lf 810733704834072708) (lf 101717107875993) (lf 468429893160960036) (lf 3211615)) (node (lf 12819112095) (lf 1613893) (lf 1080992019110232232) (lf 138550545711156)) (node (lf 100617059377319) (lf 132506252353681) (lf 141303419363565) (lf 100617059377319))) (node (node (lf 110511187435657) (lf 8855301943827497287824) (lf 1576312652513886294) (lf 572024230805094462)) (node (lf 2147688468) (lf 137451705614490) (lf 128108608643239) (lf 1867876)) (node (lf 106113677910173) (lf 15436792007) (lf 68727060930637) (lf 131954281152576)) (node (lf 97318121824421) (lf 5503483924) (lf 1007699) (lf 97318121824421))) (node (node (lf 11678236816) (lf 29140413874196) (lf 53332622934048) (lf 141304358904033)) (node (lf 6789122479188201341064) (lf 106115691372719) (lf 7047274597) (lf 138548666662936)) (node (lf 11208532131) (lf 8560262142083443769480) (lf 16980484325) (lf 125359358771296)) (node (lf 1925291) (lf 9076798002144061571222) (lf 2023543) (lf 1925291))) (node (node (lf 14161240211) (lf 101717107859607) (lf 1859683) (lf 3211569)) (node (lf 51131384602653) (lf 35738289143840) (lf 7584161833) (lf 109962437656616)) (node (lf 15369281699) (lf 15906480325) (lf 131407411994799) (lf 15369281699)) (node (lf 129753781928076) (lf 14967070931) (lf 16577650871) (lf 129753781928076)))) (node (node (node (lf 13221601413) (lf 132503030849705) (lf 139103053766813) (lf 68727664902204)) (node (lf 100615985504407) (lf 106115288604825) (lf 125909316706469) (lf 3285391)) (node (lf 14966579355) (lf 1459221259950293061) (lf 7315742819) (lf 117659958689846)) (node (lf 127005875298467) (lf 1080987069898653840) (lf 132507057660081) (lf 127005875298467))) (node (node (lf 900812294115631236) (lf 1482931) (lf 123710025162911) (lf 140204578824415)) (node (lf 88520954929289) (lf 35738221977629) (lf 131407143526567) (lf 2080894)) (node (lf 123708011454623) (lf 6979977289) (lf 139104396091627) (lf 123158724870216)) (node (lf 97318121808009) (lf 64877494984786) (lf 679987) (lf 97318121808009))) (node (node (lf 10805715081) (lf 101167217918100) (lf 141302345490653) (lf 141304224686273)) (node (lf 7969822190145161576584) (lf 140200686117023) (lf 62129454243913) (lf 100066027552796)) (node (lf 11476983971) (lf 1925325) (lf 1957999) (lf 139653010145376)) (node (lf 11879669925) (lf 123709622509769) (lf 974903) (lf 11879669925))) (node (node (lf 1946361877) (lf 135802505322663) (lf 15504023779) (lf 3277117)) (node (lf 121506572230805) (lf 141300197744825) (lf 128108608659657) (lf 126455112319016)) (node (lf 15369314469) (lf 15906480269) (lf 1080995317913796782) (lf 15369314469)) (node (lf 16040468655) (lf 16846119067) (lf 8389615723) (lf 16040468655)))) (node (node (node (lf 7231862348606289805445) (lf 16174686377) (lf 139103053652125) (lf 1153060609606910172)) (node (lf 118209782210711) (lf 864792845361676440) (lf 1062975421309026468) (lf 1277980)) (node (lf 8191210140627843104918) (lf 125907840311429) (lf 16040943787) (lf 131953610063926)) (node (lf 1035927981128999074) (lf 14698602707) (lf 9445818464107209818288) (lf 1035927981128999074))) (node (node (lf 112709673787525) (lf 12282388643) (lf 140202699579551) (lf 9445881521099734106302)) (node (lf 101715631349909) (lf 1423172670715232284) (lf 9076870068535266394310) (lf 100065759117336)) (node (lf 106113677893777) (lf 128107668906183) (lf 16980484331) (lf 138551887888456)) (node (lf 8560118005452542083208) (lf 119311441748167) (lf 2023603) (lf 8560118005452542083208))) (node (node (lf 14027071633) (lf 1499191) (lf 123709890961569) (lf 1157564759124345024)) (node (lf 10537361555) (lf 17114325167) (lf 57731273269289) (lf 125354795368476)) (node (lf 1351717) (lf 6241755205) (lf 1648379043718709350) (lf 139653278580836)) (node (lf 15906201765) (lf 123159866687688) (lf 7986798679) (lf 15906201765))) (node (node (lf 99516071190675) (lf 9076626847213796245654) (lf 15504007331) (lf 3162443)) (node (lf 121506572181645) (lf 141300197695665) (lf 128108608430249) (lf 100067638165556)) (node (lf 12148056197) (lf 1513271052884082760) (lf 1974385) (lf 12148056197)) (node (lf 12819226791) (lf 68725987057755) (lf 17114833147) (lf 12819226791))))) (node (node (node (node (lf 1335443) (lf 62126769446953) (lf 68725987057693) (lf 17114816731)) (node (lf 99516339626117) (lf 101717107974297) (lf 59930162274341) (lf 3342667)) (node (lf 990879889489035404) (lf 1153027620231053472) (lf 1080992019110461640) (lf 125356405981236)) (node (lf 96218610196643) (lf 132506252353737) (lf 508967238012370992) (lf 96218610196643))) (node (node (lf 110511187370117) (lf 132504104607913) (lf 1826911) (lf 2089087)) (node (lf 2147688468) (lf 16845725851) (lf 64878166204514) (lf 1638472)) (node (lf 53330676293657) (lf 127008023060679) (lf 68727060930667) (lf 123158187999296)) (node (lf 6979657764) (lf 6241689621) (lf 974931) (lf 6979657764))) (node (node (lf 1302673) (lf 33538661720085) (lf 53332689952801) (lf 141304359002353)) (node (lf 101715631349897) (lf 12953575599) (lf 9076870067985174806694) (lf 125354526933016)) (node (lf 123708011454617) (lf 7969930299079227113608) (lf 16980517101) (lf 131955757547606)) (node (lf 1433771) (lf 122609976533143) (lf 1859763) (lf 1433771))) (node (node (lf 14161191059) (lf 105015777091763) (lf 9445746397716005126304) (lf 3277089)) (node (lf 981871590655615122) (lf 1581121) (lf 7047258153) (lf 98967321215016)) (node (lf 99517145063587) (lf 15906513101) (lf 132507192058031) (lf 139654083887216)) (node (lf 129754184630436) (lf 14832853203) (lf 17114783927) (lf 129754184630436)))) (node (node (node (lf 13221568645) (lf 12953460911) (lf 105181121531399715726917660) (lf 2072701)) (node (lf 87421443301523) (lf 106115288703145) (lf 486445941139210276) (lf 3318163)) (node (lf 14966595743) (lf 5167980613) (lf 1080992018976014504) (lf 139650057355316)) (node (lf 127005338443943) (lf 1080987069898653896) (lf 132507192107217) (lf 127005338443943))) (node (node (lf 110512261177481) (lf 1466419) (lf 123710025195735) (lf 572024230804963390)) (node (lf 84122774184073) (lf 137451705548954) (lf 131407277777063) (lf 1884262)) (node (lf 123705863954589) (lf 1646665) (lf 68726792429645) (lf 138551351017536)) (node (lf 92919941079177) (lf 6174572564) (lf 1007667) (lf 92919941079177))) (node (node (lf 9731940489) (lf 32988905898004) (lf 53332622835744) (lf 141304358904001)) (node (lf 7969714099905612644488) (lf 106115691372703) (lf 57731273498697) (lf 139648178307096)) (node (lf 11476967587) (lf 8560262142083443753096) (lf 15906676941) (lf 126458870415456)) (node (lf 11745452195) (lf 9076770979996205891734) (lf 1040503) (lf 11745452195))) (node (node (lf 7748434236364146507923) (lf 105015642841255) (lf 6913040483) (lf 3260721)) (node (lf 88521223397525) (lf 35738289045536) (lf 62129453998121) (lf 117659019165736)) (node (lf 125906229436579) (lf 13758931085) (lf 140203773485231) (lf 125906229436579)) (node (lf 129754184581260) (lf 16846151899) (lf 1144050110474928310) (lf 129754184581260)))) (node (node (node (lf 11074183301) (lf 132504104607919) (lf 139103322218701) (lf 68727664771132)) (node (lf 118208171548823) (lf 864792845495992488) (lf 1062977070778040516) (lf 3252619)) (node (lf 12819095703) (lf 125907840344261) (lf 4501501009324950700074) (lf 123157516910646)) (node (lf 127005875364007) (lf 1728595) (lf 9445818464107210014928) (lf 127005875364007))) (node (node (lf 900812294652502148) (lf 12148170915) (lf 140202833862815) (lf 140204578693311)) (node (lf 101715631349911) (lf 68723839311925) (lf 127008828350631) (lf 85772107743256)) (node (lf 88521223381137) (lf 57179973951556) (lf 16175177963) (lf 125357748158536)) (node (lf 6789194545579406164104) (lf 7919558738) (lf 2056439) (lf 6789194545579406164104))) (node (node (lf 11879456905) (lf 828761849185206420) (lf 123710025212065) (lf 141304224555201)) (node (lf 7969822190145161560200) (lf 12819292335) (lf 62129454243881) (lf 105563585773596)) (node (lf 12013854883) (lf 1925339) (lf 69826572574827) (lf 126459138850916)) (node (lf 11879669901) (lf 123709622509721) (lf 8523800679) (lf 11879669901))) (node (node (lf 3556974613) (lf 7010591510958326464662) (lf 15772459235) (lf 3326269)) (node (lf 121506572230797) (lf 141300197744817) (lf 128108608659625) (lf 131952670539816)) (node (lf 99517145063557) (lf 8707854109071898083468) (lf 1144046262788374702) (lf 99517145063557)) (node (lf 11745452199) (lf 9224371956933029675162) (lf 8389615707) (lf 11745452199)))) (node (node (node (lf 84122371432581) (lf 12953460881) (lf 1135030266232520908) (lf 140754468946156)) (node (lf 819742003801809042) (lf 12819259547) (lf 1062977070777794724) (lf 1376296)) (node (lf 1318945) (lf 125358017413317) (lf 15772442795) (lf 138550679928886)) (node (lf 1035927981531660455) (lf 14430134419) (lf 9445818464106941382832) (lf 1035927981531660455))) (node (node (lf 10537279629) (lf 12282388627) (lf 1008928926708973726) (lf 9445881521099733975230)) (node (lf 119307817394325) (lf 1423205656265465884) (lf 9076870068535266394278) (lf 105563317338136)) (node (lf 123705863938193) (lf 119310502125705) (lf 139104396091621) (lf 139651399532616)) (node (lf 8560118009301034123400) (lf 119311441748119) (lf 2056419) (lf 8560118009301034123400))) (node (node (lf 14027202705) (lf 64875347238962) (lf 141302345474257) (lf 1157564758318907584)) (node (lf 14698127515) (lf 17114325151) (lf 7584161893) (lf 126454307012636)) (node (lf 55528894308389) (lf 7315497029) (lf 132507192090855) (lf 131956831289446)) (node (lf 15906201741) (lf 123159866572952) (lf 7986798647) (lf 15906201741))) (node (node (lf 99516339626131) (lf 9076653869361651826838) (lf 15772442787) (lf 3195211)) (node (lf 720662262378037388) (lf 141300197695649) (lf 132506789388489) (lf 105565196386356)) (node (lf 15369412773) (lf 123709085556937) (lf 62129856946225) (lf 15369412773)) (node (lf 16040452263) (lf 8389369947) (lf 16980599019) (lf 16040452263))))) (node (node (node (node (lf 10872832132) (lf 167133284016168) (lf 8389369933) (lf 2089211)) (node (lf 702645114753925252) (lf 106115288719529) (lf 486445941139456068) (lf 3178833)) (node (lf 10805829787) (lf 9445602264933327044768) (lf 1080992019110461608) (lf 126455917625396)) (node (lf 100616656707747) (lf 123709085524113) (lf 508966138500743216) (lf 100616656707747))) (node (node (lf 110512261111941) (lf 132503030800529) (lf 69825498701911) (lf 69826438225983)) (node (lf 204820) (lf 104465551409306) (lf 64878568865895) (lf 1753174)) (node (lf 1297089471455658008) (lf 14362935495) (lf 68726792478821) (lf 125357211287616)) (node (lf 6979715113) (lf 6174687300) (lf 974899) (lf 6979715113))) (node (node (lf 1433745) (lf 32988906012708) (lf 53332555735073) (lf 141304359002337)) (node (lf 119309428072601) (lf 12953575583) (lf 1908841) (lf 126454038577176)) (node (lf 123708011454609) (lf 8560226109437932765320) (lf 16175177933) (lf 138552827412566)) (node (lf 1400995) (lf 9076798002144061571270) (lf 1728691) (lf 1400995))) (node (node (lf 10403111059) (lf 105015777091751) (lf 9445746397715736690848) (lf 3227941)) (node (lf 1286173) (lf 35738356162593) (lf 57731139051561) (lf 100066832859176)) (node (lf 125905424130211) (lf 14027432077) (lf 140203907735727) (lf 139654889193596)) (node (lf 1062946280492531852) (lf 16846135515) (lf 16577781975) (lf 1062946280492531852)))) (node (node (node (lf 10000375941) (lf 16174686383) (lf 139103322218715) (lf 68726792364093)) (node (lf 100615582834835) (lf 106115288703129) (lf 130307766132963) (lf 3309933)) (node (lf 10671579287) (lf 6778593349) (lf 1925227) (lf 105565330604086)) (node (lf 127005875314855) (lf 1008921229187940496) (lf 132507192107185) (lf 127005875314855))) (node (node (lf 110512261243017) (lf 3691421747) (lf 140202833862875) (lf 572024230268092478)) (node (lf 101715094462613) (lf 137450900242586) (lf 128108608413863) (lf 1966192)) (node (lf 106113677910169) (lf 57179973951556) (lf 13429734148749317144652) (lf 139650862661696)) (node (lf 97318121824393) (lf 1761367) (lf 811091) (lf 97318121824393))) (node (node (lf 10805715085) (lf 101716973625493) (lf 53332488618016) (lf 141304358772929)) (node (lf 7969822190145161576596) (lf 140200686117047) (lf 57731273498665) (lf 92369446043676)) (node (lf 12013838499) (lf 181426532859980) (lf 16980484301) (lf 131956428636256)) (node (lf 15772016811) (lf 9076798002144061472918) (lf 974951) (lf 15772016811))) (node (node (lf 1220629) (lf 100617327796375) (lf 7181475939) (lf 3195197)) (node (lf 88521223397517) (lf 35738154827808) (lf 7047028777) (lf 123156577386536)) (node (lf 12148088997) (lf 15906611405) (lf 140203773452463) (lf 12148088997)) (node (lf 11879702695) (lf 14967070875) (lf 2056315) (lf 11879702695)))) (node (node (node (lf 13221666949) (lf 12953460905) (lf 123709890863261) (lf 68726725247036)) (node (lf 118209782161559) (lf 833265998702641304) (lf 1062977070778040484) (lf 3219847)) (node (lf 14966579351) (lf 112713432342661) (lf 16040960235) (lf 125356540198966)) (node (lf 819750800968704162) (lf 712787) (lf 9445818464107210014896) (lf 819750800968704162))) (node (node (lf 86321394720901) (lf 12148170899) (lf 140202699612375) (lf 140203773386943)) (node (lf 119307817394327) (lf 68723839311901) (lf 135805726941351) (lf 92369177608216)) (node (lf 106113677893785) (lf 128106595147973) (lf 139104127639781) (lf 126457259802696)) (node (lf 8560118009301034123428) (lf 7919616087) (lf 2023651) (lf 8560118009301034123428))) (node (node (lf 14026940553) (lf 99517749035156) (lf 123710025113761) (lf 141303419248833)) (node (lf 87421711769747) (lf 12819292319) (lf 7047274569) (lf 109961632350236)) (node (lf 15235113123) (lf 15705260236) (lf 69826572574823) (lf 131956697071716)) (node (lf 15906250923) (lf 119311441666201) (lf 8523800663) (lf 15906250923))) (node (node (lf 3557007381) (lf 9076653869361651925158) (lf 15369789603) (lf 3350935)) (node (lf 121506840682645) (lf 141300197744801) (lf 132506789404873) (lf 138549740404776)) (node (lf 125906229469349) (lf 1712209) (lf 1144046262788341934) (lf 125906229469349)) (node (lf 12819226795) (lf 1810525) (lf 8523833451) (lf 12819226795)))) (node (node (node (lf 92918464454789) (lf 16174817457) (lf 1135030266232520860) (lf 140754468946140)) (node (lf 963857191877664914) (lf 12819194011) (lf 1892455) (lf 1474612)) (node (lf 35736342732825) (lf 112163609419908) (lf 9224444023324234498218) (lf 139650191573046)) (node (lf 1035927981531652258) (lf 14698569875) (lf 9445818463007429755056) (lf 1035927981531652258))) (node (node (lf 10537246853) (lf 1466531) (lf 1144037465621479582) (lf 9445881521099197104318)) (node (lf 101715094446217) (lf 1564735) (lf 8781695141208057757862) (lf 109961363914776)) (node (lf 123708011454621) (lf 128106595147913) (lf 132507057823949) (lf 123159664394326)) (node (lf 8560118009301034107016) (lf 122610110881943) (lf 2056403) (lf 8560118009301034107016))) (node (node (lf 7674638256168252833928) (lf 64875347238962) (lf 9445746397716005191888) (lf 1157563658807279808)) (node (lf 10671579283) (lf 140200551833775) (lf 62129454227529) (lf 131951865233436)) (node (lf 160532187643941) (lf 7315628109) (lf 140203907735787) (lf 138553901154406)) (node (lf 15906250917) (lf 1794139) (lf 7986667575) (lf 15906250917))) (node (node (lf 86321931657349) (lf 9076653868811560468630) (lf 1053968771944571042) (lf 3244363)) (node (lf 990879889489084564) (lf 869299194036617376) (lf 132506789388457) (lf 109963242962996)) (node (lf 15369281669) (lf 114912724066449) (lf 62129722499121) (lf 15369281669)) (node (lf 16040583343) (lf 68725718605853) (lf 16980599003) (lf 16040583343))))))
set_option maxRecDepth 524288 in
private def p2480165 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd0a4b5c2cd0596012a3d6c7ad09de135c37947ad8f5a1baa4b4c07711f91f9e11187e685c30b7c170804a92cf0e1c2334641812e034a31fc6410b6a18fa3c0c3530f01256e363895b0d7d259630a89638b560e9a4b0c3970769257e1aa841c92bb06342b784bc884721f4123441f88460d4420f48a3804e228a4adc18f117525662f8861492af11cc4a1495583960d5a4a9c163038e078a4a8c1c702b1253e06d80fe929b089c01681bc929721f412449498be218b24a3c03d026a04124a2c6170c22091446149438bc2158c25d494181fe03f41f2837108391fd614387f4927f0f341e7839b087d1c7e3b085dd0e3d24f610b8300922b01dc48a8248927715140f64939880a185249bc28d04b124d615a872e8d0b1a141a7493382ba13840d44931845e09823f6c27b04f207ec3f6492f8466095a19ec3cb067a0f42496c075015524ae2da8276925301fc493c079000d249618783aa924700bc1a4492188020ea248cc919123f16ac1d4491d82ba1e0a474c30f11d1246e1bc833492330eb4308830b0a42126a48bc24b122b16cc1d449138c12182c1ab4911858e0364153490f82761fda486c21d1217083402549098aa6166a483c46d09412416037824884bb174c12e4903831e09da480c12305dd23fe20183a891fb0e5c1d448fb82fa095a47cc36d093523de278849691eb01cc46b48f386f2113a478c09904f523be2e9871e8cff19fc1a748ed87ee236a475c397074d23a6236848691cf16fc2da88e5812e0f3226fc30f09be1232471c1250149238603b88df8806236a46ec48b0b5e0eaa46dc30f0759236604b827891af048405548d586160eb2469c5cf0ec123462de8501092d233e04b828b04f1233602181049197080c17f48c9816606d2422c3d910891a060c382768cc70d3c3318680918f010c0f648c586321262461c5a9091123060e581ea917f05e4006c1bb092e12641b5800d063d1ebe09887ae917b13b4199c379066522ee23985e7064a13cc26048b98bba097245bc4890b52184a45ac4cf034522ce26d81a49163210430e8369108522be03a824c915b08e416182aa91570dbc28c83569153018c1f480e4914f0a3c3d948a58a52184a451c1790375228602c804a913f05fc0b58006913b02541e5489b859218ea44cc39b078d225e049804a912b0b041744893856a1852109c21300951f8e18587e2902717ec4094229819a0f141a2421584520854025467b80b207cc02546618cc219ec1a74891812e0c941e6488f8aae109c317488d88da1222445c32b09f60c9a444c5f10c25221e28b857503fe07e415448418c46187c29985431081221608983ef087d0ece1cb83b2910704d4318c129009518be31885a10c5d22062d385ad0c59215e1ec88568f1319443c4487f872a0f2a43ec5ad0c2921ee4338879809621de06c82d70555219e0e2886690bb071442e4805851a201243ac5570b0121ce2de862090e317ac13c486f864a0f42436c477092d21ae0e382a690d319f41a7486785aa0aa2432c1dd0201218e0b787b28efb0b6c3be48618c02181c32c485f8862178c31e47b984761ee242ec0d90095216e20083ac90b3071c15748578272033242ac0dd06ad214e30086070ecd202e11c80d905ae202a3fbc2c50fed2146213862c909f041c426c2ab055e20b6085882c9097082c025484985b209e2423c18b05aa09d2422c37d08d1210e2fe88418bfe0d5a41fc2d105a6012a41ec1bd029606fa41dc2c304f120e60c5804a906f0ad43654835856a0bba419c1c703c920c610d8173037d20be120823f000d20b60fb804a9057059c0dd482988e61252413c7830dcd2096159824c904705a412b482182fa207e2a58496903b05a4128481b8a7a125a40cc16f043606fa40bc18f037520562fd861a9027158c31d4811864a179c1e6480f8b561852406c4b90c85202e13c88098b6a0aaa403c16f04a1201610b816f037d06160c281b89007061c11d827a9003180415547ff859e179431d47fd88da132c24547fb8f061c523fcc23104a11fde163804a8feb062c3f5c7eb05961fce2dd827c8fe3061c11d82748fdf07c43f6c10b00951fae16582748fd308440c581bc8fcf084402547e582ca09423f1c39707551f8615b86168fbf178c1e547dd864a13023edc2370fb301ec12947d7842e086c39547d58a9618723e9c1730a0206e23e8c40307591f3e14882930df91f361c2834a8cd31a4c33447cb87b2051406947c9851e0a4437447c78a020a440bb81ba8f8b08942ce47c38d2e19f23e0c4030246112a3dfc6010b911ef623984f509791eee2ab85828f7308f400347b7882e10441ab47b5881218523d9c23304a11ec61b5831e8f5f050c02547ad89b21cda3d5c14106111ea6202844a8f4f00f402f47a5845e1e8e2ee82bf04b91e860a9819e8f3f087c182479d8b52128a3cdc133028e012a3ccc4010c291e5e0ad82468f2b15040be84968f270b6431e479182ba091a3c7c12505d51e3604082528f1700f40f647898a8a18723c3c39b07a11e1611782488f0708bc125478186aa10823bfc38b044e16723bec2dd00951dee03b82488ef30a7c0f44777827a04b40254775827e0c123b9c16502ea001a3b8c4f9031e06f23b7c30f074d1db61d985b304bd1dae3b5875509a21d5a3b5c4dd09961d723b4c25104a601ec0418165000d) (q (ReplayFast.packedGroup 6 0x7c607a80f70f6e26ac07b88ab03e21edc07a83f71372088401e872b047218240e582d9055e1cbc06d81d70a4214a40f5889f0e4d26e607a89b785ae012a4d8c02f01a922ae07b87b701ea22ac4d5c239122318240e582a8915703dc07a83f7137214840eb82d90e5d075e2f8861081ef03d435181d701ee083410e860d009625ac1fb823910f6244441f85bd0bde22ac0e9841d06d2126c35585290c21268e35b815d0d8903de35180f701e9075e35181d701e9261e03a894a879f01d448b41d78c1a0b0c11c883f083a0dc41b7836907ee03dc10f8217041a087437a804b10f604ac06c89110b7a03f40e9806f0936245c0c1c15d0ead03de30682c3047220fc20e836f07ee090c463815b01ee0bfc143818300de245a0c1c0f7083a0dc41b781e9118e05341b189ab079e075c0c149738b7a126a33cc1c7000d075e0eb81ec8843150424e41d78016108207ac1d701ea0fdc4b9898712621c4435d807512960ae436986791381268614b8308930f25cc0eb83f70d7a01d44d086d50f6e245c0e586090752056c4c385ab136e07aa4b9c1d701ea26c449887110c1a25cc1fb89bd1345271603b894a937b26f44e0c7b70c12072c4c389b903c6148429a853902b61c6c26f8716937b083410e804b0fee2722498c5d3126126e63db81cb0c12261c0f449b3807a1fda4d8c1d701ea0fdc39089a10daa1edc09c81cb0c12261c4d881eb0a4214d429c86110e561c9c2d484e9061e121a4d8c15b122e01bc07e80db113e1c9c271830f07470e8c1d3491988e613c424a4861872e160621383b081ef04ec07b89aa88b719342b18596883f190c2a9858083af1a8c306841f07ee090c22d82171362270414b821d041a087c025812b01b20c0c15681d710c2074c0ea82ab01fa17140378919075a0c3c05386c4936318344b9821d041a107c4e089ca88b71a8c22d860d083e26e412189c1135604ec01e82ff134e03f414b841d01b6254c1b788c710d705c4003445b8d46183420f89b912e6270443589a7007a107407e836301b6108400e836f000e071c0f443cf81fa07b406d889e862715040b9849c81eb1a8c18983cf07ee116c07a8679843a083402587f701b20ab40e587b681eb04fc12180f5052e0c2417f864f027e1fdc01e8678921726dc0f4467987ee26e407e829f0ef2078c290815b0c22245c2f880750d9903d63068411027e19e43fb87b70396182415682a901ea20bc3bac17103c519e61c3802d08410f3e2dc83cf041a08743fb860d12e6272a1e7c3cf0b730fdc22dc9a10d350f3e30689730cf21dd422e82ff0526116c48543c9879216e41e7490b93720f643db81cb0c120ab415480f501b2036c41781e30016227c00c8857068a0d3405083250a0d1f2e2f38325079d19e6121860d0fee0f644b983870056017c210803d00720f8c23382f30f960354030808a86271a8c22d89b30c1a107c4e089b1062604ac48589bc862727044d883f70c1a107c1968243137a085c10682970606075e430804b01b20ab415581d303ae07542e2882f01fa005c037849b122e0ea41d685ab07321844242835d0eae0c4c29286610cf126f64e089bd1363183420f82430276087401e89c7136127063fb860d083e04ec10e89c0937f13cc24a49b38c1a1a8c4b989bf13662714106860d083e272e02589c981b20ab40e381d5125203f24e2c6a30c1a25cc4df89b310d526fe3fb89b38c1a107c4b9821d005600f44d8c05f06c610741f480fd0c1a26e420f445b8c1a090c22d841f1362087c4d989c5137e271e09d802d052e0bfa4e2c7f708b6183420f821f0276270601e89b901fa0fa44d787789367116c306841f13661fdc4e049c382b614840f649c18c1a107c4d989bf843e26f6306841f137226ae20f89ab01e204ac4ddc04b038a0ab615685c1054d26e61fb806f01f6245c1d4815b0b5607b44dbc5210c2126d60ad87829367087c09d879a91df173447749b188b626c401587f70c1a25cc10f886a9363116c3068973043e107c3cd87f710d7107c4d5807901e601fc003882f10d526ae20f89a7135626be1b7841c935b08bc45c49ab883e269c20e837101fa26a642e81e8934f0fa441f80fd007e20ba41fc3e707d20aaa3d3c5d10ba61c4a3cdc3890f4d12de025803d01f9116e3068657107e087c22d879b12e612dc01589a68f37087c32b8243052e1e6c3fb830092ef151c2cd479b828e0c2225bc21f070a195c306897307b2119c1f189a70843017c1b8803d0841116e3068657043e0e14281859f0b3a14d425b83850cae167422d897707ce0fa41f184670f3607fc0fc82ac88b7116c4d3c7f7060912de1b78047028e00b42bc805f007a078401c842103720f941f384b7096620bc2e449a5857e0c1241fc657043e20fc164830493471b4c4d0c2b91229267e03b83a8933b0574446499b823a0c124ccc0e70841265e15c899580ee1e1241fc455028e1e6c41f85670c7d264e1178790932301d41d4498f80ea23f24c6c473092d262e0ae824a931318241ab4987807e03d441782ae930b01d41d649838b5618421d1c5af0746122a4c0c091079525fe12283a88ef70ae43bd497d8efa190a3d0c1c50f4125ee13c8277012620e24bcc18b04ed25de2ce859f12eb0dbc28b835692e704dc0a2841e92e30054045496f87ca0f8c1e348d38b9a234a4b6c36906c6) (ReplayFast.packedGroup 6 0x2aa603e82568b030e5c2eb8580954f0e7c11b85c8954b1ccc192873e9487290c36e4aa388e61e524f3c40913cd1e2e10e878a954316bc252468f8abe180c31c4515843e0302237c40112b10706237855503821452297c5e908f6064c25e434f8a5e0d3c34742098412069a51bc237146d2a7e203852b0c212a76140823114952a6e13086a09533148430788d509352a5e23984f3092d2a561cd85c890df179c4374a938502296e1848a5b06052a4601f801a951f010c1ba4a8d807e001a545c5e5151308c414082cf04ed2a1e2c185530a3d2a1629e861a950715241ab4a818a860d5a536c54514d929fe2e883b294fb080c1824a7b8ba61bea4f1c15d13c529e6118828104a11a260ad81a2881b1a242064a7780fa29d6042800694e708dc12b4a7184620a041294a6f84ae0964118829894db152c3ab4a6b86ba0eb2344c3a906b60eaa206c6630d121032075c0eb075129a652f842a94cf299c39786450e55299e32486530ec9299638686490df9298e2a5862094c31a2c2154a5f87320f841d4487390e6126a52ec17b04b1296e166821494b3155c2ea862894af0ddc22645238a4611bc2444a5584f60bcc13f49bf862a26fa529c5fd0a6e1882343c30906060b34486466188da133c244437b86f619843434a5184ee09ec08a8061013d293e0bd8250949b07ec0cc4a4b82fa0942524c1f30ae5291e187848a90a3175c42847fb8baa1fea522c6b5148701f40034a418bba133c51fc46d0949237618788dc947b0ddc2c34a3b8a9e28e629d8356946f08d40034a35846e01f41294a3387960e6c1ab4a318c3e188c517c5fd0bfe28b62a783569457170c1e34a29840a0bb243fc42510fd289e212844a8f6312643d88496944b17842b484ba94471d2c27286ee8143043c03380a0944306e405f81b6943f15a423c851e909708644254a1d8472071c0b1818702b216dc13d827701260b540258029043206d250cc2c30512286c17f820d121a024c50c4a1b842e0a4c17f4a19847209d413c85b50bd20aa450bc1c70331274e0e389d306ad28561208a1392220d5a508c38700bd0fd630583f4941f0a7c17a81e8941b0f241e585e70651282e015838900bd282606e860b1159281e4698a058326001a501c0d905ae0ab2500c23905b227fe30382a893fb007c02f49fb841a087443448098b7620224fcc6f10a521bd2434c7f7009603641564697847e0aba261c6cf02ba1b6a25fc4bf0b6e130a34ac53506ad1a362ef83b28cef005c18f46758cee19d21a7c68d069d199e34a86668d071a5c434466f8d2e19ba1a7c683069d25ee145897a90f708e443d494d8a0625324aec5e112b9230629d88c09153132c44648678472219a423c239108d208e11a8822906313fc41847e9850e1fa23e3c02f0f8d0a9e16c82a6903b08d440e40f381e622a24fac557120d279e48f861493cb193c218846293b30ae44dac40912b1248e2f38325097514661928922818303044e2869a854f179430386428183146406086a301ea090c16182a690cb16dc24d47c3869e1f0c345451981821a8c07a824310ca0bfc14b851913ca05c40b181d9000e036c15649a9803e06d2455c5f1104d21964f387f681831a8c45580c08ff7155c31546938bd21722060c6a301ea030418282ff05261fec32b86931351217627284eb0ead1a4e4da86930a421c6c373885d13b221942758101020a056c1f9806f0d22092c4f587168d2721744ec8693020926d601e89b502020d9406e898910c9276e0e481e4936b00f44a380bf00bd1fee06080f50ff626a4303886593b621740824827880218423fdc6a301820c1407a860d10ca1962336c30f0919030607a86a30fee00f44a3866d020201bc03c807f02b61de429089f513ee1fec41386570181209e01e866d104e00f4336815b136a092c38d85b1113e13ac2448716904f056c41347fb82b61fea4fbc401122d27d64a980068fdf01643f749f384ee02d413f49f1853609da4f7c47702b127b62de84bc93d716c424449e9813209e2153c239135614644f2804303b20d5c06e82a68a33277c42e851893cf00f433689e5820a040400a80db01112036406827e93c712242d8824a938b0ae420489c493c3151c29a885493af10044c1c9831241217602189d68a332174082810103c6037406d851901120d5c004836500bd277e0f288c703da071c0e5803f000e0d5c41780db0c160aaa4eec221041e012a432c8651351276e03c807f13ab001c41789d1838e0aa24d4c9d113b626a4021803f03b227524d4c9a90201276e01e894703d201e403f867893b3217402189d110ba275e01f81dd13ab20bc15682a901ba262242ec10110ba078a432c5470a6a0d5c06e8865055927460f6803d13a1274e30482a893a307b40f288c7007e07140e381cb105e012c003835701b201e4046c08d073e01b23cdc02b0f35273e0e481588d23153429c8356818300f44a3838b08d2030402f467d884a18b22adc34f0ab619f434b8690939b0f641c28460936b00f44a3866d0d2701bc4da466d82020a7c0f146658cda1a4c33245b9857e0976117825c81eb03d42dc49cb8bd6026c13c49c98b8218f24e3c36f06e207a24e0c2b90c29252e03a82b9129526f62e0827691570a240f8c2c305fd03de0ad81e281eb03d407b88ab03e126e604b83c891570b0c3dbc9ab0f6d))) (q (ReplayFast.packedGroup 6 0xb8c54a81ff03c2147a5e2c54d06ad1356382871704be1c9a264c4c9178a1d5426a8756978b133c270875c89931bc437a84c90de52f0e34b835697830ad4126448d8a5212325dfc61d06de187a4afc35312bd2ef6119825297770374305882f10b12a0e33982ba94a718045298a830c412ee62008ae395c62c5c2448bb180de056c12c4a3581ce28d45d78bb11743094c0428ba093ff0b244ff4bb7858a0ab25dac41914612ece1ca83a89763039c51a8baf02f628da5d7c25904a208d45554bad8b3a0d942cb4bab95a607a25d4c4e3061e121a5d3c0dd02012e96342867505752e8e20b83568d2f182434b45318a62125a5d0c07d173f05a40034b9d838a078a5cdc60b173303741554b978a660d5a4c0c39d1301253e03d8139129d2e563ad82c10e2d2e4e2d6824697230a2413c4b8f88620f542314b8d82d22e2e0bd800692a308fc23d816312a12d5e11785dd04c12b4e2a386948abb072c29a855d0a3d0fd606e83f4955f170c24a490189ba161222fc04708bd22462f588908edb0acc48045df8bbe1db250ec5db15a51f7614387dc933b13544ce49d38516287245fc23f13a5228e45188be91230f5c44847e9850e1fa2463c547118d276e2fa8aae935314e44ed48e9843226a2137c5bb04dd133626688e8969714045a54b018bca2d5a554c5e3160123962f588e491ef11cc47b4a07846e2aa24dfc473137d23be50388ee909f011442748f18bd623c25b1c5eb16c52c1e27b8b06923314f448c4a1f8c06287a512c4791449276e0b589da9713041407f803f01b6001a508c03d14212b061ec8ac0970f08140d14b8587ee0e9a523c46d099a291a5c1c5b70f6105d6041817504a92e060e582ae96ff14ec30e4b7d8a42185a4c3c401056a261a22fc57306520e1c233845f027a1e025bdc53b0c45076e01c80010032002c0e981db0556017c1ba80f101c92de608c83eb087d134e2698ad395a60ed25bbc5b7092d2b1e0c785e9158d2dd6111897296e7152c0f64b7185862dbe11c8276935305c44d44b4d8bd6043a3eec4fb0bd2063c19287dd0982088c1088b6e8fbb063c27d8b4d0fb9228e28088a2969b17142db818f09f62d32563c4f5158d09be2e3826f07a12dbe2e289ca8fd31fa40c5821116de002c0db4b6f808e00c43f449cb92d6272c0254b6d80aa00c40dd4b6b8472062c16a827696d3171c1e345d789a6155c2eb4b67800600245728017037e12640f78473033d2d9603988de96c70e7404c83d096c3036c0814b5f8b560ec208ac27b022a09da5aec6cb0d720ad435e4b5b8c8609c41e84b59824210142274b5783160b7c13b4b55836e002c0de401f8432007c5a9c171037d1a0611d868096a32a841da4b4f831e09ea087c067021d2d3613b81bd005a25aa5a5c027169305e40df4b478be21fea5a2c0070fcb08d43f24b438a5222225a0c601163d2cfe1fb861e967b0bfc1008b02967714a459cc46d0992122259bc52903ad2cd62948826966700bc0df4973805a06fa458c53d116225cc30e410f821e027a19dc4bd06761312598c42f0c0a18f24e0c5f1080a2702597c23b032609ea596c03301a52cae067800901a512be25783289653000c0cc4b27881223f202ac1b700aa06ea592c2b905661cb2591c5f1127123c611e88f0964305e40b38006963f08cc15547f3856a081417442758fe609d22ebc5d7084e12842d48628963b041c4504b1b8802248458b85ab15321e6254ac1f703f6056247cc6050bc62a521b9c37311f12c6611b828f0fb12c5e48f86108b5f17cc2938612890f0eac2d7848684fb0a4c111821112d6012c049827c962b14a430b494b880a252a588c5e116212bce1ff8af2957f17a455f4b13880a108e15c8422962315bc168863a961f01dc1264b0d856624562018914902f0a2c40b477185161dc2585c18f0bd20a2c13b4b0984f6171c3ef48138c8a178440947918b621e42551c4f11545150e20d85430c412c0e09d8b02960f157423c8922960b089414681b6918f086c4634b038256012a4e4c2cf0bca0c0c18089c90cf5255e278895695e32bc43094b018862192c31c4aff8ac6178431c81190c752bf603988fc901f08bc12341178802203c490409d822e027257dc3e3087d2be62ee896095bb08b456e4af78a52121a57ac47308ee067a1fdc3fb15e717d430a4af18b52121a577c07104992676294899c9393042408689c895db2b8c2434aeb82ba1232499c20512652ba6037824c95cf14942f9861295cb002400a81ba90eb0de426988748f5304843d449f5899217544fa4ae38b521842570c5c30b6e23924e4c9c904f12b7e11d85e9032609fa56ec15b04ad2b6e15982ea95b31e743fd4ad7884a113256ac3c9079a24fc2e3811913952b36566849495a716bc2504ad188f21722567c07111ad19860ae8660959b006418f44ed86f213b42c24acb84460c22564c53d0c3a22c42de8494958f11cc260481b89fe206a562c0d301a204d404549d5958627524e8c23f13a12b0e12080db0555097e2ec825e8427089c109425f845e0b0412f483b847220ea560c38506992afe144896b04ee09e40ca8896957b08841c18976957715b431d4ab98bae0ec255bc21f06112ad60fe81969567121c2d783a6956301cc08f80aa955f0ff430a4aad80de2482521c6dd010a290a555ca750da5204604c839d1021) (q (ReplayFast.packedGroup 6 0xad429488c30c25123648586a2877711140f081c700062eec5e58bab0c1227741ab80d90a8e0ab40f587ef02b603f4080806f178203d219cc90b17f202d40018bbb038e07845eb84450dd21b9c15a833917962eac3038203112a1be219cc22f056a2fe40e3823f13f22fa437c860705520afc3cb82a183c6080c17440b597f211140018bbb038e07845eb823f140602d41dd8bf7038e280c05a89dd0406000c5dd81e117ae08fc23d819302b2056c150875709d606a2150c3bb038e280c05a89dd047e11ec0c9815900062eec0f08bd702b62804485844505421cac3b282b50be221743c8824d09160e9430a42a1888a000c5dd81c703c208fc23d819302b217a405a81df0542280c4ee820314020014543852906ae123429784c5066e0c9419c837507420fdc2e485ef0c2119ee15a846e87770a840e38a03016a27740018bbb03c22f5c11f847b032605640b4815b0bd228044858bf9088a183407387050e121b94386852909c217c432d835b03ae209c45f827707ee1c0c14d813910890a860e38a03016a277411f847b032605640ef820300062eec0f08bd702d2056c2f48a0112162fe4222860d0cb6143429784c103e6123433d8327045615541a989ab00ba172415f83c10776119c20e810500de137c4968beb0a522a1c150492d93ee1d2a26fc705180a1c2205ac23f038e11ec0c9815902d217a4500890b17f2000c5dd81e117ae07a45d580b509be0c9c286852f110e15540ff8adf04ee025c14d44df816a071c0f08003177611ec0c98bf917562f5c2f4850d09810a8637886f509be1baa05ac0031776071c11f847b032605640b48bf903c22eac0f485e91402242c05a8325098a221c2aa85bf03fe22444f840b5925a284411f81c708f6064c0ac81690bd2280c0f08003177600141d085c9016a0b54150804b020604d404440b58bd2064c0028adf04ee02d404f4a11838e000c5dd89c701e22f0a496c1c703c207a42f4819308f611143068003177624b44e38c0906ae182428b887b0a5e13145ed833f14212f6e0018bbb038e07845eb8bf9175624b44e3835703d2145c286852e925b000c5dd81c7047e11ec0c9815902d22fe40f08bab03d217a45018a0117ae00140808105011224b416a82a10096221c29784c517da09ec04b80ad17b60c9a5f6c0bf0a1a2f6e19c805e925b17a40c98adf015e09da485c1e1038e000c5dd800513f6078c0b4892d12160b0c50c88bf0112271c082490b838e07842228bf913f6078c0b4892d05ca242c06086e49217242c11f81c703c2000c5dd8bd7088a27ec0f18169125a056c0f4852113fe0b9407380c10e0a1c342708bdb11120ff420382bb0ce6148c331490b9216000c5dd81c713f607840f181691756056c5f6490b847e071c0f0800317762f5c2228bf913f62eac605892d00de04141fb890a981727fc2d485f10eca1d6c37c84e117e130264e3841c925b071c4fd81e103c605a4222811d027e04dc58182c513a217bc6048703125a1b0a604c1e90a42209a603c2b50fe60afc4e885ef0c252a1e27085290c122a1a461c4e10a52230a602c52917fb137c37f457586de04022aac6090c0e15d2246c1f30ae911160018bbb088a123451d8ad30ec5123622280031776071c0f08bd703d607a40b48163091a1bdc3b189dd01b2280c1568bfd0fde01bc07e448d8c022f2c357444580062eec0e381e1091a155427582030d1211122aac44502c61a72222c0031776071c0f0844503d512360f4844594761ac21f0c709057e1d94500825d0e350d6e15f86250b9a0d6c32d86fd03ae081417683f70b0e04744a48377088a1094232870286b717342f882bf05ca075c44482bb129218ac33983e10aaa12341ad866298032474308806f07ee04125ffcbff180630043f9870498072f1c3844c018a52075c5e3870c97ff1cbc3938b370e552ff63858759123a1c725fdc2b50e1d07860018bbb0086078445f4bf9831225425fbc20313f6277437489f9056a222437c860705520afc1744bf582b62f7a5a1c9fb13ba1ba437a82b516852fce425895297e307a40f1852102b612225f7c2bf17c21b9437b8bc70dd12f8615f869f02ba2f843ac41838dea060c3844beb8e122f1c3954be18fe61c9a5e6c2bf17c20b645e68bd38de21bd459c86f2979b2f345e98be797ba1caa5e9cbd307ee04140378beb17ce2fb638487830e352fae38387830e312f9e3f98b390e092f365e686f697c32f7c5f08be597ca1d5c454875c97cb2f8c38387f30e512f8e5a38be697c31d8c3ac8b390ebd2f6e30885a90be212243ad490f921e047415f8be305b22f6c37286f70dd22f843734bdb97ca2f6c384872b0e362f8615a880e97b72f845f28a2917b52f8e08e82bf17c52fa615a888897c72f7c5f28be30eca2f9e39787f30e192f963968a290ec52f8e5ef86af168e2f86514872897bf1bc437b86f516761bca5eecbdb0e51097e3b2870904be1caa5edc6fd133a1c9a5e6c72d0ec608145e6425f84be1c6a5ecc6f50df22d1c3794bd782d61a440f54bd397a62f545eb86f7040a1d8a5ebc2b50c2d2f5638482050dc92f4e5e68bd1978e1c143728bcf916a1c1a5e6c6f70eb222d43af4bcb847e071c15482af022207840018bbb179327745d54bc7856a0ba20f0c1c700062eec11f8043007a0d5c3fb877d08fa1a5c304811110f6) (ReplayFast.packedGroup 6 0x14841b783650cb612341f087570eba1d942ea85f1104e1d3c3b0811d05d90f861f0875b11a60bb408e81050ec201bc4eb875287c317c43fd875511a60bb4413811d0ec21d3212fc60d04be2f7c1f0852103d2080c223848d8e521cbc5a3872a888f111c601425f82b6060c0f1825f108a21721f0c60d17be0f8422387570eba19843844151858605421f0c72917c61caa07bc0f306a611140018bbb038e07845eb823f01ee27ec4ff895303d2078c4e385210a8e056c0b4857102a21fdc09d810500de123438d83e10e2d12365e9848d0f061c12246c91d0e122ce43834151838e07844fd81e302d2052c07981e906ca271c0018005167a08044348b0300be041405f808881ef03cc22280031776071c0f08bd701ee123429787ef02a2058c5f981eb01b215d20a8c48d03c2000c5dd81c717ae111407980f70a5e1fbc10182bf0dd205442a381eb02d22f1c37241518dd214bc10182bf038e08fc37a889502a207ac1b78105178e0eec372452f838e254c0f481e30a8e054444a86f4891b03dc07984450c1a000c5dd81c703c22f5c4e882ad0c0e03645f986e90dce1be4160825f03d2078c2a38bf484bf27745ec40f7838e08fc0d080f70a5e099c24689d1055a16f430380d902b227740b4825e8a5f03dc079844500062eec0e381e117ae07a40f1854702b605a4395852f0e11123607b81a101e6000c5dd81c703c22f5c10187ef091a15540f5836f0a8e04143ab875d0102060c45a455584060afc22280031776071c0f08bd702b605a42aa8727116a1ca22aac1a117a112363f7820301ee03cc0018bbb038e07845eb8005091a07ac0ad81690112230c26ac0fd01b22772246c2bf0a8e243a07bc1a1047e123407b426783de067207bc44500062eec0e381e117ae08fc07b885d0f2e099c0ae86fb09aa1c341608b4689ab000c5dd81c703c22f5c07b823f088a21740d082050c1a181c5f782a884cf1354382875b0c0e0aa415f87f281ef000c5dd81c703c22f5c22280f703d214845ee8205180e099a07bc0031776071c0f08bd7088a080c13380f70e4e267439440f7888a07840018bbb038e2f5c10182670af614ba079c44500062eec0e381e117ae0d5c45f8697057e036407981eb03d2056c0b4820313f6277407b8555118622345ee48c38eba22d43ab488d8fe6099e5e7870481ef071c0018bbb06ae1a5c06c81e101e607a44ee81eb02d22fcc23e88bf088a2f5c37a889505421b92079c1e1038e000c5dd83570d2e03645f9844517ae03cc07b82670de21ba44fd890b03c6230c379426783c2071c133816903c627ec07986a284cf07840e3800317760d5c34b80d917e614d407980f7111a2f5c42e8266911b000c5dd81c703c22f5c26484e112161c9a42ec15b03c627ec393815d0df9099e07b80f300062eec22281c703c22f5c13386fd05422f72133c0f700062eec29081e1038e22fc15f844517ae27ec48582c304ce1fda1f0cb3b0e31099e13387050e2e26b43aa426782762ce45f887190e0e16a460040f781e6000c5dd83570a6a14840f081c70d2e03645f98bd70eae1cac4fd890b03c613243ae815b111903ce0018bbb06ae14d429081e1038e1a5c06c8bf3117e2f5c17280f70dea03cc42e826702d2078c19dc2030345099e0018bbb038e07845eb82bf088a1c241f082a10c4a2f92079c003177622fc0e381e102b6078c3f7823f06ae11f434b80d917e60b9429a822b00ba05645eb80f70306111429082bf0c1a24b450082670eca196c12c85f10b9a03cc19d874f0cfa1192496c00317760d5c29a88bf01ee0afc487c2630e3503de0018bbb06ae07840e3869701b22fcc07b869c91df020412c48958de21bcc44a88c382b62cea44ac2bf038e08fc0ac8a95033a28045ec48458f2e1fcc5a3870c8f2f1d540ae8706888f0b945f187f30e0d03de2aa82e500062eec1ab85350a4207840e3869701b22fcc45f84450c1a2f5c2238797121e1fbc07b44478a6a13241728521038e1a5c06c82bf08fa18340018bbb047e05a40f1815904562a5402c805d033a2804133865b04b203cc1028003000a23bc1768587088e11943b0842512921d6a223c84503ae111c354484586761d4a3b0c46508d21094220894907a61d84266873c8f2f2f845e6455580062eec45f835b857e0d6c131c5d304c50d6e05a86a086771834221840112be04140378b1685c711143cb852909c20a8405a890b17f211ec30681e1038e000c5dd823f01ce0b8c115815b02d21c341ad88bf06ca1bec19cc2a102d21e5c222815b0a52242c5fe820500062eec0e381e117ae2ffc1fb83388457078c0ac81ef04550ce622287970a52081427082a1121611ec30680e702b6052c0b4870d0cb617c42ec835b05da209c31589d1023a1c0c2a985b5067611a2171c0031776071c0f084450f2e14a410282a1016a242c5fc847b047e011c02282e313a222fc2da855506de0d9419c81e302b6052c0b484bd098a2ff419f82ed023a017a19cc00501ce077c02c8105108a1bec19c8bae908b098c2ec83bb0e191e5e15080b512162fe40018bbb038e07845eb823f0e0a12360b4892f0777094419cc08105310a8605a890b088a000c5dd81c703c22f5c19c83bb02b6057439382b505420afc5ca860713a10eee0e38003177607845eb8445016a0ce41dd848d0a5f0ad4407871b0e2e)))) (q (q (ReplayFast.packedGroup 6 0x1af461a85a7048e20dc16c881312661b225f6cbcd0342090c14d8bed0d7931065e68698987f181c41b86470fa92fb65e685d30d7617443608c350b9630f4364856312ae2fb44244c3d840a13ac0d347eb851230b40ca87ea987708f45f34c39881e0d5a60ecc1d10f5301e145818f180e1ee413d4c378516063c13a4c358b9a1aca619c605086e190a618c607158530be0bf849a985b0504097804a985705742734c298e2e2bbc3884c278c0a10dc31c481f82e6207a612c5a50b460eac122848a9847072c50f49a7934e0fd2543ca870d9d30862d08798983f154c27646358b8216fc13c863507952db60c78c13009617142b784bc920b126c19b849690af169c015890510ad117e04b83d508620f2419483cb0b7e117c5b683850286119a4b3c7af12cd3076110879b826a1e6a60dc5fb0ac613c429e8b6d00bb165402e85969833152c24d4c018c0e300260bc07f000d30560c984c098270b844bd482b830e20aa608c5a30915303e3ab84e70e71303603f801d01a9302e015804a981304d406a44ed840a13b23b7c71715d21c745a1871a8e3f16943b745d98e3e17542ec8718980f008c145818f04ea09ec5aa8ae50fde032a451c4f5114530160118b2b01a21fbc00a81b489cf168c2734c038b461d6439d815d09cf0c3c273848a906f20dc35e4c01928e21ea5ffc287031e23c43ee89f0937b063c1678287137a18f24f6c5fb0c8e18e2445c56309f227b225ec4c5111612f2554c4f90ac612fa4f6c9ed15512ff627a8473093205e459087b917cd28ae1e984fb064a28ac2604bfb8ad211e42624bf78c9217ec4e44bf588360d5a5f9c53709352fbe2e785d10e852cf62d085a7048e2cf43094b55831e2d543dc4bed878a0a9a5f5c2d9047209fa5f3c39d0b912f96303885e97c724341824815882a20525f0c6010fa92f7e3ff863d0ad210dc5df835697bb130c1234bdb89de139439a4bd98c9a158c3ff48158a9220525e9c56315512f3e2fd8647179d212611c884897a317ec29e861c979f0b6442f4bcd80ea029a5e3c5fb05661b3c5318bc385b2106c20989f2978313dc4a14bbb85b2204a5d7c4ef09d61ce2564c4f115912db6170863d0c7610ec2b3804a939327243ff4b3d82b62cf25a6c4370f0d2d0e2d088a488bf10c442f863908be0b8204ec09d078d2cf62908496967708141774b398b4224e258ec75f056a1ca2577c5a508021dba574cbfb0e392a1e2098a38947b22141e54a298086078c4e38015020928462a689f89407008418b837f069927e60bf831b093927de59286e1056a1b5249ac9350ecd27ce4d5835691c701d447149f189ea11cc59088a316d9275e02b805d03790fb61f685c8933b11e4304855c85fb0bf417b82789317169c4c5498788220e6c1fa437380260dcc18f44e189c21222496ca6d0a821d8a487c5a1056a229246cc39d0775233e11c827a918717ac11c88ce917f085c06048958466292a018c031036922360bb825090d3021442ec03f02052116295840b0c2d20d620481d68fe70ae457747bb80ee24723cbc14506051d8613b8b4d04e91c0e144813705fd03ae090844a81d303a40754697824628a2330c0c304a1196e01f807f020917be0a981968aeb023c13d435b84620d6a2aac5eb11b114be32884df8c021872264c4190c4512360ad892e888f05f449743bb81b62b0c134806c86b70a141294343861e259219cc06f125d0b8e0b789368543025c41d425f8506218a115c28d0f65078627f81771609054620d841306ad03de08a8b6b009503ce11f81c7017203cc303835b055103ce05c82a1016a242c5fc847b01e6000c5dd81c703c22f5c11f80f702a205a40f181eb06de151c12f822a82a31c1427286e481ef02e405a890b17f211ec07981e1038e08fc07b857b02a205a40f181eb04560dbc12fc059077604120a8c57b01720a8405a890b17f2000c5dd81c703c22f5c22286fb0e0a1b9437e870d0a520b045ea82e303d628f419c40f781720a8405a890b038e0784079869f02d207ac2a3871b0eca1cac16082628173000c5dd81c703c22f5c07980f71402280c5f983e10992111c10180b902d207ac29081a70df21bcc3dd86f4817311140e380f7140207840798a0307c20d4c2b88151088e097c15f89d10bde16d4156800317762f5c5f9823f0aaa14bc24683f706de0da41b181eb029609dc13f8be70a0e0a6c04b80b906560d0c44984de8a5f071c0018bbb03c22f5c22280f71402280c5f980f307c2132422385550406097c15f89d10bde14bc0c145558df21bc45a186e48a5f056c0f5852110ba1e5c3098583056a155c386448d840618345ef857504062f9c24682b5057e14bc32d8554891b1234382465b963a07bc4f9457597ce1c2415a8835023a155657481048a5f000c00280890a5e0474082452f97ce20d43828709091b2cec3834447838e078407980f714060f8412f82bf13a217bc2da8353140215c40a88bf3088a18340018bbb17ae08fc0f189c702b6052c0b48bdf04ee09fc100804b088e04144a38777038e07a4290848d104e1c92246c1c703c605a40f48521091a184420081c703c605a40f48521180e1c0a246c7090d92261c3a7444780060014057808887c327742a381e884bf07840e380f714062fcc50080f306a61114306800317762f5c2b8815104be05a40f181eb0406) (q (ReplayFast.packedGroup 6 0x99447c4681883e060c61a85d1179a172c35b86ed012e10c41ea8724883f174c34085cb186a1e9c5e686bb03061b9c39f86c30e2a107c614871c8d87174c61a8681179a1aec0c186e70d8613d4239895d185a0b2450d46c38ba61a0437786c30e2d1bd606d806c8ddf174c340841f0e2a172c61a87a7179a1aec0c186e70e7e1c44577871c8d87174c340841f15d2060c373871d08e613d459e4681848a107c61a8bcd0b42172c377818f0d020b3c143827504ee025c5ff85c10d961b145ec8733114a1b22340c6ef048a1b0c04b8681186d1b0e20f8bcd106e107c5e686c30d951bbe122841f03062f342e586b70dee1bbc37a86e905430a2415046f5856a308220fc41f0ba6172c61a87a703061b9c3a5871b179a1aec39f87110e2a0cbc37a87168e9717ec2b184f90c8a2bfc1098bad184e2e5c2cb432f89c60cba39fc3d7064a00bc27d8519144a0d2c1b08357086e226237ac47309ea207a20fcc3518821d2c20f468185b230d220fcc3505b231041228097030630d461b88130dd21bd4377841f0de2137434086eb065f0de4187832e8d03025c56f8c37030630d42e583d7112220443e585c7000e109421d827f004a06540258aad0f821b3a20fc183186a204c04b8c370dea17ec2d385cb08e62f1c34086eb09d20de41248247065e056c18583a5093611242908425083d1a061eb8a02848b310461a82d90ba2060c376818f051630d42e58c370d02023c049800711d22db20c1c74f048a060c61a873f05ca174c5e687a70d761c741ea814501ea27923a7c183186a0b3c5e685d10e7e193c3a782890f2d1d3e32782cf17ca1b0239fc2450ba61d3c39f87150e3a30840c182e5186a174c15c86d30592242c09b8c31000e01fc01f80f502091cfe3a78183186a172c16782890e7e025c5c887eb0b82171c5ec8891175e232c0d3473f8ba209143a3873f18421d3c2e88183048a0a243ef85cb05411f7e3a382b90db204dc50c474f979a30d40c185d30d76091436587330d873084361473385ca0ae435a8607115a219c06c8b03121a0302273c017093109161228c35030619242fd8b110342174c2d185cb0e661d2c3ea871709ca05744c580770da6139c24487110a420c943118151143e17bc5fd474b85122fda399c245186a060c32485fb0ba62f342e586bb059e2f7a122cc35030619242fd85d1179a1e9c36082891391060e5e6818317da09141ea8698848b1a8c35482450e663084358473397da060c2e987330e961f7c1eb874e8fbf1ccc61a85fb048a06842d3874b049201bc03b892d17b91d2e0d08bcd12651cce5c28245986a174c3038733048a27dc57482d9047228044d582ab13aa21ec06c80dd003a00fc03f8357128e0d8c1b481db003509165f681830e660f5c3a585d3048a1d3e38b8c2b0e2109165f681830e661d2c61a85a50b96025c628874f048a0ea442483f7018630023a7cbed03061ccc1eb874b186a1d3c5dd8c0e8e9f1ccc5f6818307ae2f6c5c3474b97da060c39983d70566172c2e98c350c0e16942408c4318361d2c5318b8707ee25fa3a5ca6d18891cce15985cb0ba630d43038bed030606845e6824305361aec41b86b510920b6411c89ab13a20aac04c83bf04ee001c06e82a706ae12b42a789f91265060e2e989a303061a842e58c3517da10c404b87258fbe0f242e385bf05b220322bfcc350c8e17ec2e985cb056615fc21886390ad215bc5e786d302a21ebc231457f8c8e17442e587a70db210645bd82d909922cc45164183917a060c393815d0b4e091c45e81830e4e05742bf84e70e4115fe0c18725117a1c9c0ae84e51346174439185d30e1e025c61a85a3064a1f2c570842517821cac4c58c2509120e94224857f0351060e2e98ac903061c545748c4e83072b2453388bd1346068461a85d10b42025c625818314461d443a588a502ba1d3c608830f0e662a9427b8ae11285060e61e81831842300a625c60718992b2653388bd134630d42e985a30bf62b2438b84e502ba262c03b86d30912148461181510c412b265648097034230d42d38249048e01dc62584c28307068461a82430b4e0c9457082471782060a564c097186a17ec3068ac918a30acc0d086db09860b642728813170e1b7a625c5fb0c1a2b2616c84451862312c0034aad80fe311a533c8bd134630d42e885a70f4e1d040ae898b00de01dc36c82470c0e0ad43a3892d85b208e44d582ab180203745fa48bd8b422fb4496872514ce22f43cc872c917b2fb44968725186a268c2e9870f140622f43904a67986a268c2e9870f14061c842d288bd0e5a27dc07a8aad180122f62e688bd0e56299c564492d986a174c496871518862e14627cc210e392e162398c350b4a169c2fd824702b6152c5c24c438c0e0acc57486d30a96298c6118150925b310c3548c4f187a12042d382471842056c49688f70ec5280e04b83251122204427988bb0f9628941cd8195032610ec003804b14060d5a627cc350bf6183423984810b4a169c61e824702b624b45c2c49b06162e145314c1b975e191460d4c4393462fb404b8c350c0e310c626c9f705b22754625c87b189301fc00e8c47826a0332621c2b3056a120461a8c43125a311630e86210c8a2f0c36f4c438b4a08142758a6307ee0ea412281a297db174435349a383422f345f689338d8a268c5e685d30d76) (ReplayFast.packedGroup 6 0x9e241bc239055209dc3d6c1f5142d0746300823903a11e1e0e5851e806f1a8c354869f0d6600dc33d86b08ddf20543914037806e1a8a2a1c12901f912de310861f0a7a1972198c86103f500de01b80970f2d00de01b86a883a30744198431d81920cc201bc0370f2d07ee3808b0d0db1074630082ab055203740e8815106ae187c2a1865c82a7036c25b4037847200dc02683d7065217ac13d827903f606640a98601000a0c720a9c5eb006e09ec026827903f602e40cc40378472030c02683d7065215fc01b81530c020c762f580c905ae071c37782ae82a700dc02680b8819309fc0a982a8806f030c02683d7065215fc06487ad006e001c2f5831c8ddf22143c380e4863b180419882bf05ae0b5402580390dde006c41b831d0a9e0da431048378a961f5442f81ec8ddf056c0bf869b02462b6c37f88370e0900de061804d07ae032406383290afe17ac300887706620b5443c80070c020ca402586ef006e03f400d888501ba0a7c18d83d106ae170c29b84970c3a147c2c8850a90f321e4003433184fe0cc415448798c02004407e810501ba0a7c20d83570a7607a430e885f93ba197240fc23104a90cee0b68181000d0136026881f0675215e15b893886770cec026481f81620d6a19dc2850676207a428c2b713691cfe17581230e7d20de201855c903f0d6c40bc07b0106001a40ac40312d1204e3ef8722901b100c03b88db0e4d1fae09182eb057e2dba08ac28b031e17a411c88cf12a2045407b47df884e12f65af8427031e17a44288629057e154c13b85c5097908660658023000d045604788e9000d013602687df0516063c2f483db005e13ec40b81bd02e2082c10c87b9022a012a3efc28b031e17a404b88ce809b0134351472590c21c8a026c6a90d3e01341eb87df0e4a2c3443086d88fbf01341eb87df101a1acc23787ea901b24d415a87eb90c21d1a3efc04d07ae107a3ccc3d70f2f2584353477f8e161b443bdc405056e25623a5cb0d0e7f11bc370404d809a1a2434f473386d21cca392cb0d0dc51a26586869a809b01343594245887e0f42026c3db012e0134061807900fe091219dc5e9165d09162f48a05119d013602680c701920914079833b08de1ac219dc5e90e7e0f6c04b876f0e4a182430586890dfe001c1ab84ef0082041407e8369054a006c514815b06751a263b7873f056a1cec003891309de1d2c01f810506d21a2400d476f8dca0ad437b472584721dbc37f80070e1613bc2008725006e251c07e895f07d20d5c1b4801b02b605fc2ae87048edf08e415a873b000e13bc392803f128e03f41fb83e9083a0da400d815b02fe15743ac476d8a8a07a23aec41b00820412122c60d009a031c1ed80970c021d742228245000d157618783a311b5091630082390e4a00dc082841308360d5c23c855d0396197429d82450a3d1d7611c88d88e9f0074003404d87b6025c11c804c8e67246429e831f003223da026c5e90b4e09ec13c80cb032a064c16b804b003a013439980068e9b13a4199455b8ab618a23a5c0f31252080c102874b0ec5169e05b85a6883f180411c85e901e621ec494803d026a251c07e84130836036c1d0841f06ad1d2e07982390e7e001c01f810501fa036406e841d135e2eac1b181ed0ef20a940ed887a8e7f08e404780db00da1a044a0473381b603f2377c1350ddd1c9636388788ddf007401b81050036106c18e46c78bd20654361c2d504fd1a0606385a7826a1fb22bfc39d013201b44428b6288bf08f41ce8099147a01b220fc5fd15a10a8623d8c1484cb002c00c8346848b1804443861c8307172c5e685cf0ba6060c5f788d30d8e1c6404b82450e9a10c41ea83c90652099422f864f0306173c122874d11a6172c5e686c717de0f542e98719012e10c41e4832904ca117c325875d0ebe0f2c2df85c70b86169c3948b1d0ef61b7442b82e112f6190c13f81fd121e15cc0cc87550a2e052c48242658862025c1ea83cb0b7e191c4f6885f03fe259c170424583062fbc2e785d30e322f3436385cb0542060c5f785cf0ba61c645e686c7012e234c2e5824505162122122c5cf03061ca45f785d30e322f34363809711a6172c37982450eba09943aa898b00ee1b743038a0117962fac198c1c5033109960c185cf0e5209143ae85a104ca1d7c58e879884cb060c469864517a109160c185cf0de608145f785d30e322f34363809711a6172c3b686dd0c0e2fac05c887b008e06620c1c5d3179a172c61a8183083e09143d386bb0dce10c41ea873f06621c6c13282930c9e05144f2846706c62b2c1c8433187aa10c42b184f90c962f4c445877f0c7e16fc0fd889d009509962e982450e1e172c61a87a7179a1aec20f83d50862169c2bd82650ede191c4f6857f049215bc03b87af0da610645c742658ba6091438785cb186a1e9c5e686bb03061b9c20f847309ea310c4ae87af04ca2cf438e42658862191c4f68815171e15a461c4245883e30d42e58681031e09142188265012e0a2c1ea8b0884cb172c61a841f0d0209142188331031e222c5e682650d910cc632789bc84cb2f3413286c506621b2c41b8b428663107c1228bcf186909965e685cb0d02063c20f8245186a10c451586bf09d216842d38c3f04ca1b2c1248615074a0cc2132c18f0f7a15a42398431145617ec3238bfd0c7a205418f83571146))) (q (q (ReplayFast.packedGroup 6 0x1a6c01b801f009a00ca05ac87b017e3022019c77b003e17ac04b845f016a00ca18ec791091502d611c86c7016a001c01f8c49009602ee06c85428067025c019404d809a107c3a1404d8472180443b860d0bd6025c22f804d0d8e012c09a80bb0199092e2228006806f00dc3544219850a222a0fdc15d069d03262f5809715aa014c06880c9065100de00f849f006e1e5c11c85eb012e2b5442f88cf04f20ca400280030322052c16b804b1816094456241d190c21dea064c0250f7102fe43d80bb888a1d3a029c5eb012e034406780530fd902c64fb8b22806702e411c85eb006602c413f80c9037501362f580330162074201bc285006e02bc02686fd0dd201bc24f801f066e1b5420189c1102a245c1d4872d0e4605741ca86010bd61c9c1e581bb096e046457d404d850a00dc24f804d0dca2c3418e86ce809b0a1401b80af00de007c026833710c21b440fd84030f8217ac43f83a8809b0a1401b80bb017e02bc24f801f161a218419f86d90e7e17ac10c8b0d0e7e18042f584d900de127c15f82d705aa0eac026804b0dbe27741c4805f001e022c03283cb084a10fc44083e30496298c261433f806e0cde24f831d817224a201bc0370d45086630081bb84720c72064c1990b7e182c024843f079502c616b82d50096302c623403790c21a9c142869f012e17ac24f80370cf62c3405886e104720b5c024860104fe03240cc40b18376025c2f5801f08be19ec58682190dc2013436f80b1019a052402c804f127502c624f80970bd6007c49f80b1065106ee24f80970bd6007c49f832908be02c4066814900b2013c0dd8219961a136436741bb8376001c0a6867b161a1b84026876d0dbd06ee5868a3f02fe1b6a01bc0370376127c2f580970cf6086213dc46d0996129210cc04904720b5c13f8445033106ee00f849f0066086401280c5037617ac22f809718161ee4003819104fe2a542e1833d110a10fc1f180fe843306ec00f849f006617ac22f8097019a047409481350096086400387b9032209fc54a85c308ee0f2c212843f06a20c8c52b834c843317ac02582d5047209fc0f781f5007e078a0ddc01f093e00cc2f5845f012e06ec01280b10f72001c0a582d704fd02c601280970bd602c460541bb893e00cc2f5845f012e033408e8129026a012c2f580b10bd600641a68377089a10941e585bf10f500de00f849f006617ac04b8037067e2394473893f0792171c024888516f209fc50b82b0806f007c24f80330bd6117c04b80cd025204d4025803701631ee400381910d8500de02584c7147e17ac49f8337006e2a42026c557094d00de24f801102fe141c33d89dd0af61d6453681c503d100ce04b85eb0652239449f83c90b8e0124022812916f2033413f8b290065007e13d804d006e1cbc10c87490ea6007c3868397016201bc04088ff0dc502c601b827b003e1a04386401f84f61cbc3a9804d006e08643a4828b072e2c341ed86e3003e01bc058807f00f20ea4490800707ee1d9c0c387f1108e214c16b804b0c3e253432e401f805e18c404787fd012600bc1458341003e05c4025818b03750d061a08171152118c6145867c84331d4c14585eb012e0f5c40183290ee608c410c86e30c621f023b9c753012e0a2c3868b0d0dc6232c04b87728f331c0415986d88ee70a2c2258847136e20e2377c77304a11a06145816f103d09ee354827b006e0a2c1ad87e5102d18c62128b630ee6001c0418254843308c4040821884f700dc145804d04f61bf43188425084e1c8c2f5809707ae200c19483d116c6171c1ca80070d022362318c27b0c62025c53f87228c6309ec37e86310daa1e6437743b195420ec2318c27b0dfa0134394803705161e6439183db005e1e6c15f87f104ea062c474800700f218c23cdc28b111e1cac423880b04261e6c0254799806e1e6445e48e9804601fc318c44b0c62032a45ec04d07ae0ca42f580370afe22f446cc6d50806267a45ec28b0bd608e442388c305ae012c401844b0d02249a41cc28b0896202c2d343b7876e1a9a3ccc2bf1185112e0148135019509ee13d844b07ae16043bdc7010cf61d1a3aecb0d0eb91cfe368867b0dc119f633e80ca889709ec01b828b009a0ca41ed85eb012e200c225842507a22d8c2e38279000e0afc340873f0efd1d763bd870a8e7f27dc39f468180fe0862225c03707b609ec04b85eb0472230c3ae82bf023a1a044a488bd08951d7604b85eb0516211c46188cf05ae012c15f818700522524065870b12521d2e4fb874a84f71e6413d41cd85560aa406e81cd039e0d5c3ae80068ffb274c003467d826a04a4423804a8b4f20e413a427b8472013401b85a7051609ec03783db012e17ac13c82bf07570ca446c857f07520eac1fb8403061e1b6c30084b68aff0e542d5867d07a109ee11c803705160f6c04b85eb04f209ec0c3804d065215fc2d380070046032c08e87ed0fde013c30088d30ffa236637f8b0d0dad234e3838b0d0db91ff646983f7080612dc36d830f0ffa270c26648d3889610941e88395074e0c2c187801b02f21aaa2d3c3db012e0a2c2d388cb80f201fc11c85eb04f6061c00345a787b60ca411c8219812e17ac145827b0b4e15fc0c38218917b100c3704037806e228e142889d84622266129888b80f6020c40e8006910f150443cc9dd03d9217e11c88cf149a) (ReplayFast.packedGroup 6 0x97c35c477f9586274432dc65b000d1cfe20789f28e33298c36d457d8e7e0d5a05fc0bf057e17e4481409b8136012a19cc4d10d85086635886af04320ad42be8219179a0b0410c82b5120a18943bf8be9067214842948719172a05cc3dfc4f513191dfe15f85f8867325641fe8ae70be22a7c3a7844314b21a0c34589610855086634f890502de086419c80a68b5725843804219920a16ac10c877e8afb17c42be862a84331d3c42885f10ff618ac2a987bf0da21c1c09c80f3125222141fb8411082e18441ab85210c1208623dfc5f10c5615f40d082910f7d15f62be86128eff241442886b50d7217de0b780f30fb116ae48282bf058221443a785f70b5517e634c88c30f2d17de11c85f70516227436881391736274c4d589290fb517de3bf86b88b571aec37d8291102510362fb85f90b561032482c9030d5d1f8e3f1849891ef1b8411980f313561fac47b486d90da1d3a481cc3d0d39223e5cd888e873f10941cf48f797361f6e5d188848ee7101c3b9479b84621e6c1ad87db04a2020c5cf48ef8d22125a471c54509bd2366021835691a710542a786228a67180430e861f177e14cc61c43f5803a017a1cfc6cf1116223c5c68411073e0fd2447c6cf11161da44478b8c849f08cc079885d117a093c465c60b01ba104407f813d109922f636980f310ba05ec1278007111f217c5b080430899223615b86d109ab03cc09c8929110a104420b885f06ae001c0e5803f09aa2eaa3f5c6e100fa1faa436c23301e621b22bec57d05d1222e3b4892e910f0ab40e28777020122160798b889103036c42f80fe90ff244c5cc835690db29dc497817b000e036c42f8b6101fe010c01e884d10c7182c226485f8822105c226c989089921763698a07155624ba423c09712c21d1a41cc3a5049920ce281821312e6012a415c7db1719207e19587cc902717c40b788ef0f6a1b4a405c02901a91ff62f8862a86771ecc3ed833a8f9b140c3e647b5856e1ed2313c015000d0cfe19f84d70c4e2872253c0150552018c25347f18bd2240a0b6c16d10d91d3e3a786a882a303ec2098151147607240f547eb94ea1b823efc013063d1f6653b892e8e9f1894172874e8fab2e8412847bf856e2ef443187688f370adc35a875d17791e660e28baa8f2305fc443478d8a82167a3c3c39d01320f2a3bfc16f05061ad43ae8258835313bc0d4477b8a4e18423b9c52d0c211db603980a4881b103448f47698d9e1d760798a768e9f1d3c09280a88eab0a0c5de474f803e1a62363c6c70d451cce542873312311d2e2098ba68e8711d424b473f88361ca62a786208e4b0ad435846c78d52007c36346f5951a0412363c8e30d31007e00f86b28d87155c56c4689846e01ec12a468188ea2fca026c0b9009919f606e8413076119ee26589068abb138c2ae44c38f9e130c37e466184660a443c64631852222322a1c17316ed082e1058b9c8a0f0a44261c2330ed112de15484b7055d12f618c849c896f044407244a7829a001a22fc08314b9113612080db17020d5a20fc4d9094d0ede0b48832876301fc42e43ab8b762da205cc07901710d06279847310410cc6119844702fa198200fc01f0d4502e612080b8803f0cc400f80be8173024405c4337848202e2198c01f05ab098c350414b898212ec0a58ab483a308cc3df40c982f6095a05fc2c10d4102e61ce86f4815b023c003401f803e1aca019c15d0349007e019801f015a08c414587d900460a2c5a240b18aae128c2d48a58803f007c019828b015a02c411886ee816b08c4145888c816301ec04780d0815b1aa4019828b003e02b405c80c90e5a1bf405a80b10da902d6019801f0e4a17ac05a40b9815a00cc00f80bf01720a2c3ef877a817f02b40e88033003e17ac05a874b0efd02b6019828b003e02b405f80c98172204a05fc0330e4a1ca4145801f0bd6032405f80b5065217ac00f844d039b09ec39340ad839a02b400f803301720b540c785e905161e643f586d885ab109c00f8033051602e425e41cd803e00cc056841f0173063c2f4828b012e23c461b8803180a001a05ac28b019201e41d540ad815a0cdc2f58330815b0cdc019828b0b6a183400f80ad068202e449480b4815b00a42da85bb051621dc025884705aa023c05680b303990cde1d8833704f6234a1d8c033076e00bc145801f07610cde019801f066e0edc22f832b0d5600bc145850110560d2c1a48319000e1ee404780d300b61fb222fc28b003e032422686db161a1c12226c501051600bc04b80d30472180446187ed0fde016c5a581bf069a022c24980650b910ede019828b003e0ca405f86a7084e0eda19bc0330516007c19b802f07630d043cb83ab8516025c0648803182d0d06047807901a10cde019828b003e0ca405f83370e821d5439a8427067f135c1d8433780660a2c2a5833f0cba0cda19fc17309fe20c4463842100460c7a19bc7d50c4617f42ff8bf4849711d428f421988f21e1a05fc09715a900ce35480330d4500de1f883a0806700cc10c8033006e1d7439f807f00f201360798006806f00dc01983310c1a02fa01bc0970bd600dc00f824b11a61a2402686d08497183401980bf80fe01e4125403386b600dc019801f0eba218458687070e0217a404b804d82461f04201842507961f2c1ca86ff074e23cc185830f0e122464382403390c2)) (q (ReplayFast.packedGroup 6 0xb0402681270b9a086434c80bf064225641fb83fd080e222444782b10da61c4c07981390172196a158c2bf0b9a17c401b82390d4e0f5404b85eb04fe0ac427884af0f5a239c15442b18472025c2f5827f07aa148424082b10f0e26e4506832907362abc4ce8193000e0c6c1ab42b1884a207c314404d8642173434c8219009a0ac219fc959080e0ff42f885cd006e02fc240862b103e2222158c5cd12b20fdc4a482eb084a04744e6404d90a21a6419080bf0b9a08641cf84fd12b20ff42038889111e0b041ec85f1006e1a9c158804d0da50ac62e68481012e17ac1a785210a1e14443148425079628cc18a8aae824f1ac41588851034200dc1908443024d0ac619086990b9a0864160833f057e02fc27f86250b5e15040b9821b08420ac442886d3118e07b401f831e8563086c0b9854109fe0f641c2802f11a216643e687d303fa12e43d7819f0af20cac3d08005047e03cc1aa87810562273421980e48b5f08e415f88890a420a2c27f817310622ddc014897a867f0afc2e6871d04720a2c46186f50fe21d1c39d833f0ebd14be29e852e8ab70b943658b5d088e0adc3ae86b485ab0c542f642078ca20b5205fc207017e098a28ec02f0a060a4440c44d585661c2a103c6a1040e11fe1908533049d110603b882485ab0b54368424f806e1aba103c6ab049e1a642e68219017e0c84221844108fe081c37086f702720a2c07989291102001c01188470195081e01b82b5024f0ba417582070cca049a23fc47f09aa1b8223fc4e5056a0c744ac444190ee1a7a127c8510d6102fe16086a1064202fc01b82bf0d5e194442088d30e7d02fe190824f07ee0b0405f871d0be2110444986fa888308cc16082bf10a21b4c2088417142502fe2208321049e0fdc05f86b10b9a08644ac82b5111902fe05f84418642093c16082bf0d76156c3db86b4864317343a7424f8d560c8416082bf05ca093c36d84410b5e2ba44fb89ab047204e4079887f12522332220c6db0642093c16082bf0b9a0864220871d10a21b4c09c80f30efe1824305851c8883173410c86b1057e189411c847f0e6e214441c84cb09ca1bcc367899d02722e6c60e89cd06ae16fc021889102020364220483990a20afc11c847f12b226ac18e86cf027203cc5cd851d86ae010c28e8105062e249a18ec15d10720c7239bc5f10f6a24b237ac23908fd1b6e4878321049e17c416080bf0f6a1bd2127c5cd04321b2c16086bb057e214435a824f01e6010c28e8317000e036c443455b90a21b2a190c2c1057e17342ad86c50eb21c5c10c88510db604e411c89ab17360d5c021851d020a01fc190455b85ca242c2ad8b5d0b5e24644fb45af8e160adc496455b85821a8434c86b10b9a0afc01b85f10b5e25643b983fd12c217342f884430e6e1a0c530855a863b057418e47378e6e28fa496c6d1123304e42fcc0f30bf11cde11c84cb09ca138c39b8b0b0dd5243e16086cb017e1c72485c2c110ee1aec38e88510deb1b4c09c8081129e03cc37a488f875e17343cb48778d3202fe14280be903f14441a747e582de0a62363c407069d18be22680068bdb14fc24e453183061b1a28ec3810a8e2a3a275c4750a6113263008a62894f0064003447f87b20a2c01788c30fe2207a1cfc4fd004a0c6456042d58a8a1322127c239135621fa0e8c4d709961cd205fc8a30d9617c43da86b504621f5201bc0bf179a1a7c01b890303a201bc5de828305a9074605380be806f21dc01b84eb046617343a78c3d057e0b0444781d105061fc20abc2830bd22d3a01bc4eb046617343a78443187a21dc01b8157073e0a0c131824e873f094c3f2806f148610343fd41578de6155c1cf862e806f08cc31282bf0582223c01b815703a3093c2534157850621c412882530fca026431340378c0208cc1548b41006e097c36985ed08322e6c0e88a530a3a055c23f488f8466223c3674877956202fa438c28310e11c1e0b7892e894f0afc5a082330c021ecc2538bbc8dbb005c12b403780d600da361cac3000d177627387b089d715ec19bc5cd0431045604c8336817f173405f8263022a1a82222c7c3085504563a7857b043202fc34c84eb1206180431284450d86274c4338115083221dc2ee4115822a1b72222c57b09ba11122eec707009513ae2bd84ea808b0d44022441f8bba107a127c24f0da519b6271866c920f17a448340f7847203da267c5dd099d14662f28c1283b713ec28c4045808a076a206c5f1081915fe2d2857e877708f41dd45338ca214ca058c5d501611b0e2ea86c2920f13d460344d38bb6134a0bcc17916cd1fe614287f8899f133c48348b586de2a1a31ac5e50c6914661eb8518913b057445a43b38bb60eca43bc23910ed05d6148817490930adc59c47878bd61e1a409c5e318651f662f18c268e3317945f546938bca21222f7c5e117f50a862f482a083eb07d42f744458c0218343498419088a21ec383c929128d1a4e300886704721c6436d8415081e152c1ab81cb08ea0abc25b851f00d61a4c2bb45f992522212275c8130bf20acc27587d91146134408a870689d720ac27588a30dc920ae27586b6902702fc34c89030bf20acc45181150d861c1a2fcc219017e1a64481828b0c020ba4101881300ee0934124815b0b5a1fec43385f90d5a0b5c0c7804b005206d2409c8a30d3d1f6e41587b28fb3) (ReplayFast.packedGroup 6 0xf32473c56705a218fa3dfc51b0551127e24f8a488a37127c28d46ad8f7e1ab23b0c7610d59040e08186ac8ee31dc4356415782ae1ab246ccac70d591cce39986ac906f127c41b41bb893e06ea0a5c14b0d590d061a086ac8f7b1ef435648d398461ab22ecc49f0bb1234661b86ac8bdf17bc35648cd97b21ab2150c2a10d59076e0ed86ac9197241c3564267893e099a3e5c7cb0d59231e4f886ac8fbb1f7435648bd933a1ab2437c86f0d5922ee5fc86ac91272a8c356489192461ab2414c8290d59223e58386ac911b255c3564887957e1ab2408c8110d5922064df86ac90ff2a5c356445b88b61ab243cc8bb0d5906560ca86ac831b0634356418983121ab20c9c1930d590c9619286ac8acb159435644ad895a1ab22b7c56f0d5915a62b486ac896312c4356456b8ad61ab223dc47b0d59063e0c786ac8bc3178435645e78bce1ab227cc4f90d5913d627a86ac89f713ec3564509893e14222f4c5e90d5913ce27986ac89ef13dc35647a1893e1e820cec49f0339066624f81988ae7127c2b9419f893e067a262c4c50d5912fe25f86ac8983130435644bb89761ab22b8c49f0ae11dae24f876a8ac7158c3564577893e15da25ac4b50d5912a625486ac896712cc35644ab89561ab223cc4790d5911ce23986ac8657127c1954579893e15e20cdc49f0335141624f85048653127c19444f189e21ab2285c49f0a1521de1828303042e0a5a32dc3fd0cb521b607882ac809b018c026486985261d7c18182230fed0c7627282470b5a0c7430a486381821f4e3e9890d01b21dda42fc02f012e19043fa8c2c90bb17942fd82cf0c9218f242ac6011432219c616484d80be012a14dc29b052e0b0c11c82a88fa703cc3e94847880214a44a28838908305c4105483988021eda412c173183102de61680b70fe920660178293037d19061eb864081db03b433247ff86120c0c10e87f68fe319243ff47e581b220023efc2930ebd1c0e16187028fab008c5a440a9830e02a23e9c03d007e010c3fb800712262b0a3e6cb030cca071407781e88107020c12b47b78a522c5a3d7c00b00bd1eb61fb852103ad177612c82510b8a17723ccc2c704291e3e08e80aa8f1b102459b47898bc618ea3c3c1d30f651e061848303059a1f9a3bfc0710ef70ae43c247778cca04022d8c5b1049112f628084bc8ec313e45aa87f081230e7404883cc8ebf0c2418081410fed1d4e5958b2c8ea3180c55d44db8306174438041a789b6069a3a7c5f30ef50e261c4859c8e8718242e4473f8ec220222f6c5e50bd91cde1a383770b091c5632988b08d87072c4fd81e88ccb2c0c0e28bb68c272e4c30945f789fe1e32249c4930b91007e0a18c2d003d16a6118828104ed049629c8742823f08f44f44103831e2aa2054c167036d018e08186b300c602a408f869a80c702a409286a90cca181c2d486b100c60adc34d45a9979a1a7c11980c901e60b9405185f70eba094c361829889c316a427040638206018c35946c780e62c9a175c4cd0e75018e175811f00c50bae1758bcd0d3d0ece21283b288e3276c2d4846d08e2185436386128bdb0b6413b42eb8bda0baa361c2d90d8517b62f6869a8deb026438c45ed85b217b2379c6070c7917b6118860714022b0c0e385ec85d70ed4379406380c60baa379c0630de61bd43c787148deb1c4c36982330862261c45e87d48de7018c13146db84ae029603780a48a37146c0fc85728d9f180451d861c8cdb109453f46658c8e2ed232dc399075117b606480068b5f1b8420b875080c72f34031869e876b0e5c2e883b48193021406445338a8e12e223fcbbd0fca095a031c0a9057e040c08e811f024a1a6c119806317360aa40e586a906ae105c021831b02090c86042818104ad018e30386090c161d4c371835701e6105c02188850202018c53a42e790ba086607986d2840f2e34445410388fe1ac410c820702060bac08f811d12b20fdc190421988fe1ac4103810305d6047c08e82e90406256444483f70a42029c34d806f020a03fc06d83b71519040e2d7885105ce16bc103895907ee14cc17385af040e25641fb82c1057e173423f82190e9e02ac03780750df61b4411c8b9b0206010c4f945af88fe1ac2299c11d0643029c0378075110a1b42173cab10b9a11fc17382c1057e0864103874f0152047419088890a4205bc10d83b704be2172173c5cd0e9e11fc1198ab1057e0b04054811d0642081c4ac83f705ce029c0378533034e111c27286aa8a671b3c3738b9b13562364082432191ee1c72103cab10b9a1d3c01b83210c02081c3c486de840f081c2e6886c8a5f059412b450f8cda1cea190c3210d3513563048b808643173410c82070e9e135429a8547064203cc11987eb11960d5a190c8550a42075c1fb80f30642081a26ac5cd040e1d3c26a8411082e217c0798357171a001c0e5803f03d5135607985cd0432081c26a80f3064317343a78869000e08cc03e832089ab036406d8007097300fc0bd8878840f17343a78037040e0acc1b685330e11081e2e6874f006e12e45e682070e1112e619f86b082072214081812d0eee03741cfc9dd0f310db615b84d4867f0ad434f4321910a2d8409e884d0086218a18dc06f014d0ac63b784ff0a8205cc10d81ed0842093e1b687de824f2b3424b404d849e02fc026852f064101363588851067e))))) (q (q (q (ReplayFast.packedGroup 6 0x18c05f848114da18724f0c143070e119a0a9c60700f22b0c3be82db05ba04d40a9499f88f606244cf49df8a2a1bfa4e5cbbf0c3a187c2078a388fb70a3c3ed49b187b226c2434c65510d126ce2128ab8934f0e142ca49838fa61b7a491c293109b089417f478b842230b23bbc0ff001e04023b3c7c90d7a0a3435b453d8a7a18823b2c657028a0c1a3adc53111c51be614382250df2195c18046f98cae2782369c6fb146a1b4a334c287031e248a332c381063d03b615c80ed0dc50f9611b8be681bf09044a180df00950a7e0a28a18820f087401c81ec81db03cc076835306aa072c2268007007e1b0c0f185390a7614d40ad81710eb61d9c3b286f9020e0fdc270410781e603b41a98355089a001c0e5803f03c605ec38686c30a6a1d9429d87670a721d6c00a8885026e04fc4c186cc81db0a7c3e9810701da0f941ab860b01ba1ddc01e803f105e250a1f2c0f30086040406d80d9000e0054514800903da07141b2884c820f0a7c3e980f3110a04dc332813f020e1f3458180ef0d9a036c06e81c50cd2001c1ab83e102f605fc2a787650e1a1d6c4c18766853f281c332829f06de0d5c1f283e30f16269c4d980fc8f17281c33282e501f6272a14fca070cca0b9414f878b0fee277c15681d513950a7e172829f140e0ab40ec8a0c940f03745038356941b074c3e682e51395281e07980db01e2001a4c1c40100ea14a44c1409d8b8e08dc04e4a058a62197214fc0f30e5e1fdc01e82c516060b1c48689cb053e036c06e800714520d5a4e5c0f30e5e03f43bb8a770e1a28141ab841b139528163a589cb81ea1d9a289c5130a2212824bcc5eb12d625e44e54a03881e0d5a0f7c1ef033d27ee28386cd00c608ac397448789ba14a424349f98cae2ada4f9c641012e007c3f649b7852226da250c4d70941125609e804a86c312541b0859493e310bc4a749ed826610cc23349e988c60d8c233496f8bd6103c1f1839b12de0f4404b83dc8c37105430d4787851a0c0418187e7020e1e1c15649e58f1210f24f0c96b028e1aa2416c37715ad0dce239887f06e6126a027c1ed03ca013c416455186a20d542a849078c0e18f415489070c7d1f1e4ee859a82ef04cc0a3804a801b11cc0bb84f50f8e00324eac38b08cd274e1c5859a939b178c218863c90f7181c43d402d805a06e24dfc2130b39207e3ff8301028e1fda299c5e9137d12e6299869509710d7e1af881e936b103c20a835687930f6404b8879064a0f240ca89b4887f0fbc21f49418cae051c0998940939308c42f485c8929f17844a749c38806245a4e0c8d9031e23c419349bf831e1ef24d7c96b172124fe32a89ae90eb051c4b543f38caa188a1f6c52110e90ba6174893e81d30e5c07443eb87d60fb21f8c3f107e617224dec06f14e126de0bb8688936b0f5c219804b18160e1c1a5468f8bc610c434749af882a188a4d1c5cd0c51250602582150aca1672473c3d9028a11a2464c529128114561728514917f0b9445f485f85262322174c28905d1202e149880a81230f5c04847818512217a354c2870f01196632688e6803f011c00f431389fe0c4a298c6530a61110e221865887b7110c1ed43dd88860f720a4c44302911076221841c8cbb110c32e465f8886197a1c7c443071d0e4e2218392871b110c1c6443f888610fa21ec4430879119e23386a888c31184354446588ca1aa2231c4630d5111a623486a88287050c3544147828e1aa2096c12d0d5104c609886a8826704cc354442d885a1aa2208c4110d51103e20786a8828b051435443d587aa1aa21e9c3d30d510f661ec86a888bb1174354438b87161aa222bc4570d510e1e1c386a8870b0e14354445588aa1aa2228c4510d5110ce21986a8886b10d4354442f885e1aa2218c4310d51114e22986a887030e043544417882e1aa220ac4150d510df61be86a88c97192c354413982721aa209ec13d0d51106620c86a88caf195c354445988b21aa2328c6510d51191e32386a88c9f193c354413f827e1aa232ac6550d5114c632286510a61240610289009103152444047df8ca608943ef499f8bce0c94260499d82e61ab24c6c401089105860b082468fe705743f944e18a52138430846138a520574309445f851e117a0f1c9fb03c519a60958b03121a2e720e9c1d313f5070633481c10cc5262e3ff812b160624341628300931302e40038987807e02ec3c8490f88be243a464cc2d031623243fa422b82de08aa4bfc7cd13c219924b9c503166515d611e857492cf072c29c81ea92bf05940c484f9160925762f081931511095611a8165051a0952405c1411015221e0a08886929b17045c845ed847217b23b0c18f050e08944a6896b0ec1255e23b800692a311cc2e449418812185a174c94102a304bc10a408782a2021a041c17b010503a617680e905d102461928090929f158c31c4945985a034a02ec5630c7601743be49438fee0aaa4a0c93f06020b2c616493f8512296a49dc1c5185924e614982f50fce24ce0498274925b097415f8a1a924717a45b848a1860607bc08488a092331ffc3af812f1219243e58c8006896f00140e380f3096d242e2f4827e920f146c2f048f78802185a3bcc4050c2d0a963dc809705122caa078c36306de00fc06c80f1121a28a40f68779038a0a941518045009509162f588e5012e0f54122409d813a) (q (ReplayFast.packedGroup 6 0x17fc30f427d8aae107a0fac5e7078e0eac2e185bf098a07d41544275824223ca137c1cf0a3d09161f781130879089e2bd87d70a06165a109c52909ba2bc2108c64b0d1d07c603180be839b044c21f41bf8e9e1844296868483670a643d941b18bc212ea0d7c215134906b62038a6a835713bc0d241758c0225420b2c6010caa187a098c657060604c4180414d91420c02098c13304290446298861c81ef0a2c2f484f5031e15d407b8b2100a9042e27d899e817b17a423c8742816f195c0bb8306816b11e428f40a9846227241f583b9074101b619384c480b70ed400f4059817e1aca00fc0b50516025c00f80b7009a1a4c3594053918602d200fc0b5016e0a2c2f58097100602b408886fd003e01bc029800700fe005400b86d500b21c8402d83d5017a02a4194806d022e155413a872d0b8a09bc47087270d02126440d849b03620e342a485a708720d5a054c0ad029901b615f80ad016a007c14585eb012e200c029800700fe1b5402d83d5080602f402c872102221bf4007802300de060c194806d07a2109448f862d08921cbc1bb837905c21cac113805e80db02b41ea801f00de01b436a405b815a02d414585eb012e200c029800700b2007c03f86d5004601bc069805b180a042c0c5818f00960ca40a188e500db100c5d9405b812e0a2c2aa88d10b8e0ca44724059803e005c00a8023012e02b4145864107ae016c3938b4b0a0212f43f78059069a169c2c98365072604c202dc01f002e076c05681110dfa060c13d4053816a02b408886fd030617ac04b828b047a23c41ce811f031e014c017864107ae27cc3f687ef0c6a016c0e68501037e124c1a64053815a02d408886fd003e0a2c478818f0bd60e7411e806f030602dc19488e507aa02a408b872d0c02172423584a4803f0a2c2f580971006007c003823d11e2047c029818f07ae0ca4036414d9196203200fc239015a025c145802302221bf406581830bd61fb4349801e82230a2c2f58097100608c40ab8871102e014c1eb832900da05d4003406d8516014c1ea8097073a01b45b181110d2610fa05bc28b0bd6025c40180b7029a17ac04b80ad05161bf40c1823911861a4c5b588cf05ae0afc397818f009600a400f89f30196034c194872100de0f54139872b0afe249449083a90e4e1cb41fb86010a79053604b828b014605341188631017e1a4c4fd414d851617ac04b88030146230c3498b6b05ae012c01481ab029a0ad40b241ab85661c3405f803710621c220b2c5eb0516025c46182d716d6012c0148693100602b40a68183003e032c06983d502ca1b843718601030f281401b8a0682cb0a2c2f58097100624a20a6c6d11252112a067c36f06ad02de40b8754816b02dc05687230e9202d436c80cf0e0205343a0804d02c71c8c15a8747029f2f842648a050831053605687230e92028c24080be819f02d433086d8816b02b439187490146033c38080b5017d033e05687230e920acc02640b785161a9c04b869281670a2c10d80b1000e061c0b181b68163008c5a940a98516131c26884d709961ce439a883102e600a401180a9000e08f428c873d136e1bfc0568721034201341588531116102a614581870152084c04982d704e902b605880ad03660a2c0d680b3035d02b6058828b035602b404b85eb11e208444018626815b02dc0568245011e21ac05840ad815a02dc334832b03560a2c13687e7037a02c4001814d029e059c13e850302ca033c40582cb160208042b8835306460e4c1a2416583560a2c13687e70162059405b8245011e07c213ec0b102ce053405b81ab051609b43f381bd098e19a42e7815b0a0a09f42c882e901aa01bc4b0874111ba1cc2174cc2d05ee080213ec1ab051609b43f381bd0162059c33482e90a0902b605b80ad03560a2c13687e70162051406a8245011e05940f8c70312e102b605880b70516051406a8015015a091205bc0b703560a2c13687e703e106ae16181aa84e7173c19c41ab8162062c61681ab142d09b61668932848b0a2c3fa894484230a2c3fa8c2d019506b6058828b035a00a44b58274816302c4354878b10bd06d62e78b50835f00a412240b1816206d40c58c2d051608440698029035e09164b582fe842306d40c58c2d0516024c13887e705fd033e616828b1016225c06741b5851624e40da802912d62872058c0b7051607c405883d90cae193c1ea80b704da0a2c3f3822312720bd4049897b036206bc06585b70422139c5c142118cd209f436f40b184da0a2c0588211044625e41ed4211842219a40588329016e09b414582ff12d60b341678029088606d40df818704e209cc28280cb0c020e3400380650b92123c248887307b625bc122438d802e003c4fe838d06ca0d8c4394211816e0b0c49140b1851602c41128972816319a43c0832b005e02dc136828b1446080c3f38211044624e417a80930a3225ec0c381b1019616dc03780b10e8a1d2449484d10aae1b6439b840311a902c653c806f012619a4172828b01621f8c3b540b18886287c05888e9124d288e05b828b03e1287e5328929143d1b7e3a286df0e91287e40a86e28dbf27d43a040b1884e02c436f88150e1109f633485cf12c109b6145827d042e06d442f826d05fd09f62dd8a1f035e09f250fc02912d60a2c50ec85f05fd285e14582fe941b050c098804a940f) (ReplayFast.packedGroup 6 0x84364803b0d96017404386be80bb158c32287d90bf613dc4478a8100b9021e2e686cd0bf619142e78b3f065a0f6c38f86c48077173436680210d92060c35c82310b9600ec35e82cf050216a43268055829a09e201dc5cf0ba21b0401086c90b9a1b342b1805500761afc04d82110c96021c3ec82e101532af41ab409b8c1a1004610871f0ab61b12043c64b086218fa02ac1830d72173c23d85cd0d9a174436080210d9216f402a88cd0d7a168404388570d6a29dc21b843b0802170c30a879b09720eec25e40878b9e173436680210d92158c15340558c9610c44a7403b89ee2242010c5d10d82173436680210d7e021c212843100761b2c1bc898c8077173436685d10d82021c2188425007600840c186b90462173c2e585fb054227241e183c102ae01540c9800701361af41408bf681371adc35f857b09da154c0d887c10a1a0c8435a40878b9a1b3416c85cd0d9a0a9c0c186b904be1adc01086bf0aa6021c27686bd0ba21b042e581830d720a0408f85cf0b9a1b344ae800702f629e2043c5cd0d9a154c0c186b90462097c35b81030b42172c37986470c9e1b2c35e82050f6a160c35a85290eba23ec362403b80421afc2e886c10b9a1b3408185cf0b46172c2de84730d8a00ec04d80870152273432386cb061e2bda054c5cd05b21b3204dc5c30b7a12d42598b5a810f00ec2e784730b7a173436685cb00aa026c13480870962190a04dc5cd0bda1b3201dc5cf08e600842bd81830d7208c42e886c10b9a1b342e584310076099402a83c5010e09dc31b84bf0dde1432043c1830d7217343668a8b0d7a008435f857b0b9e0a0c35b850d183e12fa02ac5cd0e321b3201dc5cf0b9a1b342e886c10862170c01085cb096a00ec25e809907ba0f3201dc5d10d82173436684310b9e12d401085c303061ae411885d10d82172c1ee83cd04d6293a010c5d10d82173436685cf0b960c9404380030076065402a85bd0b8611e425984ab013610ec21b804b06ae008418b8168813721bc138864280ab173c2e886c10152172c2e686cd010e000c01d827f0136060c35c80550d6e08c408185a50b4206043628b350d96217435e82050346056c12b80c900de23fc35a409b832a0c941e987cb04e2026c3218021070e12b41a540a984fe173c04380030076065400085cb03061ae42e686cd0ba21b042d084310876012c05483470d962cd43628181830213cc46243478b96173c0c186b90b9a1b342e886c100aa021c0018001068e005c2538a7114dd0d1e0438021000600ec2e585cf03061ae42e686cd0ba21b0402a86b7064a0d2425687f1187a1af213fc5cf010e000c01d85cd0d9a174436085a10b7e17ec365827f112213cc3628347166a10c21a3c5cb0b9e174436083250b420f1c59a83d284ff180c3028357062e16fc0ca8325095a18cc437809b004205a61bf8346810f173c2e886c1064a173436681830d72172c04386c510f211cc27981931122001c5b1863307c9021e2e886c102d20f4c2e585cf0b9a1b3419285a1010e16f423c847b097a00ec04c8b6309662d342128b350d961fc413f86bc810f1744360816907a6172c0c186b90b9a1b342d08087000e0a8459a86ca854317ec1f240878ba21b042e585cf03061ae42e686cd00aa1adc1928103000a25740c986bd098a08142a9808682d3172c2e781830d72173436685d10d82015435b83250206204400384bd12ba0a840c984c50d7a13cc2a982050d8a021e2c1800702d2148429486cb0bf6208c0438620807709940c186b9000e05ec01d42658b9a1b342e886f50d8100ee0c186b90b9a1b3454586bd0ba21b042e785cb064a17bc2bd8265098a16f401d88130f12190c21284310cbe09fe3e0857d0d6900ee2e585cf0ba21b0419281830d7217343668a8b0d7a17bc02a86b704620afc170803b06ae0e4c5a6426584ca173c2e686cd0ba21b0419285ef095215bc16c827e807700842e785d10d820c940c186b900760dfc18b801b068a29dc1e986970d6909fe0c186b915161af411885cb04fe026c01088f906ae00ec1bf831700360d1453b83d3077a1ad42e488490bf61b2a132c5cb0b9e060c35c85cd0d9a174436080550d6e2a2c35e8205064a08c408184c1097e170c2a9856f04ca001c5c584ef04fe026c01085cf064a16141bb86dd068d13be118863710de0e4e134825084cb02645b186371215015619282310506063c08584fb0726275c478805504ca001a081c5d10d82173c08186c909ba20ac274895b0d89040e2e886c10b9a1b342e7856302060c9435f84e309de1b1429986b68207173436685cf111a040c36284e50d6d15d618889630ee5112e1c2844a8a8713fc2a145718a0205cc40c455581ea209c3e985210f9a03022a4c0f510c514f620884928a3304e42fc80f30822105c3174505870a239a273c0630d8912f623d8006894b018c36040578b3a2eb41c789d7008e015c24ac83d033d124e1ab84150b5d12462e7879c891f0f641d0444b941a119a21fc70509c61bfa21ccb9914250fe632d87c314d10fae303897c87b7180439943b99382063c46343ab8c0e226a1d0c0630d710e4e1708276871b0b6c154436585b618ec2a984cf0add0d3632a8339842e0c22191c3f9074d0bde4f2863e80bb178402e42f58c02106453142d7825a1252165c3850cc90ac647686228517))) (q (q (ReplayFast.packedGroup 6 0x5bc34440b5839602d217bc15b0db50bb632586b2858310c435942b58b8224aa02cc0590d35084617285f104210a8e082869a81ff03fc34d429d87a610b423341318502195c54988750261004630683bb002108464ec85550d350806504869a83eb104c34d404380861a6a023c0470d3507ce081873a83c7037434d41df850e25e20e7c1c502ee21da09cc319185d04a61a4872c81f31c4c36386ba81e310b410840cd8df625a438940cb894a1c8a050c7f70f3d002e120823f0016001a02cc2e50a91011e073853c80831ddc07e83e300821072005c233007e01fc05d805901fa0a8c0948239019a03e429d86c309be17042e2851f0aa6041420c8047009604e4005817f02b60fa45e483f70cba0a544698c0d019602841eb869d083e1c5c2ae8710819b00fc03f80bb00b203f41518239008e012c09c800b02fe0414119829d019a002c01f80f1039e074e37e80f50e59073e0e98be308ba017a078c3e9083a03c435140cd809600fc03f810501fa0fa40948bc90b8216ec05182e5017e1acc14a8c0d019602841df83d50cbe18f2023c13902fe00fc03f8059020a03f41f482a301762f2414e85c10b76011c07c8357082e28a407881f3019a197c31d40cd81461acc05f86a2808f016403f803f01fa0a8c066853b008d03362e085c506ca147a023c23900fe00fc05d8059020a03f411f8139008e1acc1a9800b02fe056c1f482a302520a741fb852103be145c100819b083a073c5f1845308b2033405081f5064a078c0eb875883c7075c28741cf8b760ad2023c353008e0a8c1f485c10b7617142b682c1039e147c30c841c827300fc03f8059020a03f41f482a30b7607ac0f1852106de0d5c46085390272107415ac3f70146073c35980bf03ae1cb20e7c0470926114c1604139807e01fc02c810501fa0fa415181eb06de0d5c46081e3017604a411982390096007414a80cb01aa028420e83d48253212c3ba405991060bb40e7805901f3170433e857c80b304dc351812900b203e401f879081f303e419b86b281f304d4441877d01f2071443640f980b2073c441803f038a05fc1a58bc503d5016609a888300b21df40e2886d069604dc09c8883025204d402c80f90efa04740e78357008207142e0865f056a0bdc1b2c1f303d103e602c8129026a220c2dd856707d60d9407c83e3073d0d9602c834b110604a40e7835700820e7a02cc0a300b10bbe0c18a7a85db00fc42042c18efa1d4215ac521007e08e411984a90cbe1a8c15a8bd50e0a0b0417742b58d46120c15a82c1846617042dd86af0ede08141b282ed05821aca15ac727056a1d62241c4830e4e1d5c59d86f08907264c35786f70dd2137410988b705de120c1018bf089531bec38d871d15d21c5c30986e6839f220c0e785c10b8a12a428f853b1106073c09a84ab0d661df409c85bb09521d442e085c50a3e04dc29a865e8957220c0e785c10b8a12a428f8139026e028c29d8521095614e405f44ab91561cb2254c883026e08e42b0856b0ada17643598239045a098424ac70f006e1c6a249c56d07d511f603186e888f701bc04088df0d3511e64f886b2838704e434d41858e76175c3a3416782ce0612085c5e7021506460c881c313dd116e03980a685eb0bd434d413f827e1a6a20ac4150e5110ee17282930f921b921f2c65702ee1e7a1f0c2bf168d0f4632b8147828e04c21e2c52103c90f0e10b8570878314a4571410b8216024400343bd85f61d4a1c3c3810f8d004600889f685d301d445789e30c1e245a162c54f127d07363068a310c3a103c29d849281db19d434240e38cae1412063c1ff1419004628a82b9043e0514616812f038a0b14156801101ca09040338a1500d627fc15483e10a8e03b40e685b506ce160436c898107a2031c1eb83870652159417484af0b31004661681c5058a0ab40a2821f07de182c071865913a2001c07685f1104e14840f4801103c90eee10f897f0a290eae50c8239110d014602886b30c9a0eec2b185e107550eee52086aa876313640d2405184b6068435980a30a82014414b81b30c9a087c1d8841f09b2154c2cd859706ee13f45ac83bb03560cd40ad830b10ca0eaa1ddc98b0dad0ec6278845a8367018c351405184b60684051889302fa107c2a981b302fa1504326821f0b36165c0f6836700a213f41c743a385861e7a05bc22509fe0a1c3f480b6872707140f24391845e1a82027c309009e0c020a3c7f7028e2ada1c3c1510f321d7a1c1c54706ad054618181510ebd0dfe00f871286c30e0c20e434b81ba054c07983b1000d0d2603186ca868f018c35f41bd892a06f2196c69906431a8435180ad0d39014e34c86a100a61a720e4c47d0392147a18bc4ff09d50b860be8c18854f1c3c03186ba85431c7457c874684ff139c39342798bfa2dfa138c2711762216a138c4010746216a135c655010d09a6364828f04d208d448742698d920a3c44c4265851a201a12fc521076d08461ea8462836311f44e741af88ce118c1b1839083470714100419580f60b8a0b4c70f003e1ba2076c60d01da24d20abc657084a10cc0d7862c829b08bc4d288b881a7034c03080d4823f0e1427e859e8207194447140c98ca6238a04dc90d12d60c02043c0870c46021c517861e810f10544da884316fd01762a984a2807714fc1b040218b9a173c2e886cd0d82) (ReplayFast.packedGroup 6 0x31e28b836f04fe07dc098828506de040c4cc83e307ce0fa42c6858b0a922c7c063846683ef145c1b7852107ee040c1ab8411025206f435e8073162d06f629083f70fc104c60de813103fa15040de81f70206145c2c5836f0a4207c4218842d054e1d6456983e305660baa153c3f70c2e0adc13fc41106ad07f62a0852107ee040c396872703ae10b42658ae283ef040c28b858b06de14841fb835707c60f9c20881f70e5a075c1cc82d908b107de3f08348837b15042c785170b120dbc29083f702061554267816f0ab607f40de835707d21044153827f0ba615741a481f1056e10b41a1819f068e08d40fb455d8aa61cb40eb867b0859133e2aa85410aa614841fb81030aba06f4153827f099e1ba4396841f03ae10b2267c55300c607c435b84cf085915762a981030aca157421845558b1e16242a9852107ee040c2aa81fd0aca10c42ad855d83ae150a2aaca0d0aa9156e0b781b68aab163428b858b06de152423383e306ad15261ea87a70f2d150e37b841f0e3906f60bb89f8805307fc24981bd005214f229fc13f061114f616982d1009513e628183850cae1f12228c4f9079211742298451023226fa299c2ed0a6514de218844c8a670e6422e451f87320b3c22c4519851e0fdc081851f0a42075c28c80730d95147e1b784110d2914660eb88fd0e8d144e1df83b906ad03861648452811b0d5c070808c8a1f0c041828c2d052d143620d8622871313dc1c444b7838e12dc26d45058e56040c39644ef807a0402276c4b3007a0a8a275c4f7134d13a608081d50559139e16c89aa89bf0b64229448385b21efc24144db838e092c0f182ae89070e3416c848289ab036c003401b807e006a262c41b096113062a9844c897f036c26a40d5804a01fc06a44bd871a116225cc03d00bd12de2de8158896b010c0f641f7871a0abc15581f70f420b74025884b005912ce042807d000d12c60fa8356895f01fc255c079000d0ece16083b30e4512a629a87c6829310c422940e781ce0522045c0e70115039607380e481fb03f434d410182021a6a096c12d0d3504f609e869a8833106434d4417882e1a6a208c4110d3504ae095869a807b00f434d40fb81f61a6a01fc03f0d3501fe03f869a810b021434d413b82761a6a09ac1350d3504de09b869a80f301e434d407d80fa1a6a040c0810d35106e20d869a81b3036434d40d781ae1a6a077c0ef0d35036e06d869a894b189432e44438c4a110a250c6250aed124e31285788907190c359445d8c721aca22cc63d0d65114e31d86b2889b18fc3594435886a1aca225c64f0d6511262b486b285b70b6c35942dd85ba1aca169c2d30d650b4616886b285bf0b7c3594437886e1aca21cc56f0d650b2616486b2859f0b3c35944318ace1aca217c55f0d6510b62b186b2882718dc35942d985b21aca1fac64d0d650fae32286b287a7192435943c98bc21aca1dfc6050d650ee630186b2874f178c35943998bca1aca117c5fb0d650586117816086cb14644fb40b7815a02da1b0c4070ae9007e00f83b886bb174428943238bb6128216bc5f913ed0b56274891a85670f64225428b87320c8a136c4f3079102762dd809c84bb087c4c1400d8522003205ac609016906460b58190849708fc25b418188e6060205ec239017908a61ec89e083f7002c3094183843617da08ac5fd02290116207804482c713f416a41538a82150a0a7c28904d902462f38090822b14dc125410582061aba079c00b101d007e00f88d9075e0c9a06ec2d70d3502fe21786b28017002c020c0630d31002e39282b30d36090c051800b007a04d407986010e9604141a988c1089a227c00380bf00fe1acc06e8040820b0acc34d800b026a00f4392874b0c0215f206ec021083102ee32386b28017028c39282b30d360b9400580dd0176244206ec2b30d361c94300810501ba15f2082c2b30d36002c39280a305ca200405dc77d0d66053c05f40b9856e002c34d4055850208c402a85a8808b1954145402180420cfa020c00b0089008600e869f161a1a6c03181150d32008434f801d161a1a6c5e18114804303cc0a98c171801007600e80210d3e018c3658b0d0d360b9407981fb125218940f8804d130e001c05c858102c5007601080630d96060c34f8b0d0d360b9435783370cbe1acc303800b01e6054c12e83651252001c441803f008202ec08280dd048a012c1fb841d003a11241b1836906f21cec1eb822883071a7c586869b0042018c172842503061b2c1ae83370cbe1acc12ec00b120e0afc16c825d0e390d7603186cb161a1a6c17280f3125207ec31281f1009a109c4c4816283f703cc494800b0d66214c0a9836503f6001a0c1c69f084a180408a833f0bca014c35785310f25014e031869f067e1a640c1805312050cfe34f818783061a841178a9a808b0d944a38044822b180417281870d65014e4b0801e808b012c3be87e48043018c20080530b4a173417784db00421acc49083a7109201bc185869b022a280411c887b05b2181c0798c01000e00f400e843900360d8c02241fb910607ec4424053867e014a0fdc883007e02ec07e804b13ba03741b083f480a70134359840100c618541fd88f712ca16b42f9835d04c21a7c34c8a9b12c2091c16c801f00a6240c0fd43bb8f42079a1cfc3f110b10e3630386b286cb07141c6434b8522)) (q (ReplayFast.packedGroup 6 0x3a411982bf0cda146a024c6ab0d4601b415b840909ca065c35781ff070a012416d85cf08da185c290805d0f8d0b6e2168b7d09d507fe15b840906861a920cbc2b7119103ce35586a300da03cc05d82df01760db417688c90d5d03ce35586a300da0b6c1d382c107aa03cc16e870b045e0414178845903fe02a650680a881e70b0435582b7081203cc1a186ff0c2e232429081970d5d0b6e35186ab00da0b6c16e870b05d308bc4e542df8e160b760ae844085b7102415b80f306861c0430b86ff11921484357866d032d096620483c0842710c412c4197870a012415984310f8d04f61dc842f05e102e62df82f0809301242bb406d817201b423e86b6817301b402080b8825b0d1402540f382ba03ca05cc0b90d561cb409e81970dfa084c096425985be1132109c2ed07ee104420b80c706ae0ee421782f10e4623ac1878721070a1f1c21a82dd0899065e396806d032e1af209ec06d0d7a1aac39581970dfa14a427281cd07ee04b6109812d027a1232109c233071a08fc2768486839b0b6c30b41978d5613940ae82e880db01b435880b9845e02ec0e640a98582119c17883770aa62402036c69d0d46070c05c82ed00da0f641c2846908ce031c21a89dd0f8e10c460584b9009501b60368081032e056c12c828504261aac18e8711099a02a218ec54905da08cc05484870a120e2c110859c832f01b435581970427148417682330152121c284838b0442167a0cbc8a9015310b41768233071a22f42438479015101b6355806d04260bb407986ff0df6291c27040f380160c72036c21309ca152412d82ed01e61bfc18788b309160f241c6823f029211ac178819700d9138621682eb871a0baa109c15d0d3d02e635586a303861abc10983d901720204270815b010224ba270c529040a139427083f70546161c01e837708c210d4246c537009502e60e186a30d5e084c05c807f00f2001c188c38d047d02e60e180b903f70a8c07f803f01ab0e3411f84d481730f6435585290d4607ec0e183f70822105c1ab83b90172139c37d40b984b60a5430b80d5017208fc25f800684271aac1098081091a0c4427044f78466121e29b84bb0095084e355852903f6139437f830f090e2acc109806f07ee02e423fc4bb068a11fc151431187ee0a8c1198537097611fa16dcaed0c221d3c18885f5174905261c682db02910ed61fa891887130fd427b838906b32eb41da42b5824610143bc83fb0c2a113c2f9835906f509de14380ad058615a41538176813f0b3c2258287015a0e64099817703161fd413b82b5047a147c160809e8aff112c143857d842e207a2bcc2890ec9083e10789dd0aef10d41594575858226e22b8c13f089615b22b7c0fd055600fc4174039807a0a8c07e81e301b610744e380390cf1075609b82ff121a036415681c703aa12bc07e456d861215ae18182d3121915a610b828705fd159e07f82a301b614622b2c3050ac710d44864561845e02ec4e5423f847e136a25ac54f096914ee29d854f06ae103e0f184ef02021fdc0ee82ac81e3103c0a280f08abf14f422c455d859211622adc0bf0a3d0b160228279058a0d5a2aac2150f55031623280c50b3515262a9841f0859146e1c6844d0552116428d83c88a6f08cc1a2452f84660d1425d890d009604ec1824245871a113422983a70489146601f80068a2f250c06c804a81371a1c095813b013513e609d804a89bf0c04181820d02ed12ee1c682dd09750d161c682db0689133e5398006816b112405a44b18c3a187c5df853b09610fae1f588e289770364155447f807a012a22ec38112ed114609f879e87d3051432b846687cf0b3c1cc8452876b0f2429e851307690dbe21a87e686c70b0422c432789760bc4193403980720dbc1b187af03d9041e0bf854d020d0ed621683f508a50d26167844b060d0d1e01f807f054501561cc82cf00a90d160e282a886772b3c36541ef80062b940f787d485a30ed43a342a78472062c39f8b6a853b16e438e4253807a00fc3fb89d1000e090406d8942845b00f43fb41df82760bfa0e8c2350a5d06f606d80fe826307c4026800b06761c2a062c7ad0189033e11681de818f031429083f703ae040c35840c582060bb40e880c50862033c1f184110566031c0de8348818f0bb4062843103a2033c1f182b30822040c063838503a60a9c14e83f702621d1c385898f0d9504c61fb80f50e022bf435c40cf92ea0316176836f018a144c17840c583a20bb41fb80cf07c60f9c2088479089a1174299832b0b760b44098834711d623f4185806f08fe0e141ec8467068a0314129434783a2033c20882ed07c6113416881310a420fdc08181d306da25a430b870a8263074406783e705da0f8c226853309f20a9c09882d30a7a085411489a085a314841fb81030e8e0b4439180f502621c02168c1030fc21d1a067c535019d0a9e0bb82d1054d07462a086ab05da0dbc1a381d109c62f6c216851308a21baa1a3c6a5061e14841fb8ab285e30b041d3845c85d70e6426f42a78cae115429b817682630f4417882c9070a195c28c829d15a5031e09880c70b1e162c29083f703ae10c40bb81d704ff0b2418241fd8ece107c35d41318262031c147828d0502163428b858b0b12154c1b7852102061b2c1ab8543082210b44a0851900e60a7439d8ba90a821d620fbc54103e1) (ReplayFast.packedGroup 6 0xa240c340e980aa039c02486ab040a10141b780e90d721adc15c8217162a1abc1fa812f85920c02074c0550c1a039c02486ab06f61b9410b83b50592286c616812f068a07144178241055a05c407480e486f7101415c8b15076a1aba1b7c0e70d320ce6149869c863b10c42cb42d385920fd416988770b760bbe09d812c85a304dc13fc3f5043e09fa102c6ab00aa039c172804908020b44177820507ea1abc42381cd8a520732177c2ef0d721adc4238217117e1abc09d82d30b7604b2177c2e5087604dc06080f5108e0972168c05501ce1aac26384cb09c603cc18e836f13bd08161028309042e1ada117c3110fd500e610e813b0071081618481370ad503ae164878680ab03ac35880e70092015447a83d3040901561f580f301ce1aac1e9822f0c3a015429082d102b6229c34c42d193d612242d18a9a84f713ec40c40eb8d620b4419c804901ce08bc1e9840304f61a6428f842501d509ee024840301ce08bc1e986ab04f60f24164887708b20474513427b85de09ea19cc2d10d3e1aac19c826300910ce6073869d05260f4c19c893d028214f2168c2d10d610a7614e8a1a86df10b410f838886c728ec286835685a3039c1e982d086b71aac26585cf147d0d6602a86a082a3054435b4349825613e2070c38d01c10c7621683f5025604ec10a835884470a3418482230fce0c0e29e812b06050c261808309027614f20efc2c9071a0e641438b6b115a08e406c85170fce077a169c3f5071a0b240a4830508b2043427c415182a20b4c2aa853c81cf1a8c02480e70082141c01042db848212fa168c22f09610ade188851903d900c60f681e5007a00fc3d0803083a3074426742b58b8a04b2154c61d116a187a073c6a301ce0fac482429b81020d6a131c15d036701dc4e1413584720c4427384af098a048e091847e81cf06cc0734123826a04b2073c6b10d46048c35580490042240c34c811d0802113c1b08263071a08cc27b884f01cd098e3a78135056e2bcc14d412382461a8c02482630d6e228c010426382461a8c02486ab0042098c09484e50ff2056c0d242638d32008448184e5050a09c418780210d5e0b4415b82b4839f00f450541238246073c351804904c6197a14dc34306f5098e02486b10d4210042e982d1056e21f454d41238d5601240e786a305521a7435781230e3a152413182bf071a0a6a131c2630e39048e357840106c21d3c1688123056e113c1a183fb06f50b461c684f7047e088425980388553240c351429b848a2c7a0e7c049003b0074351419985722452099c44b0a3e0dbc1a4405b889610d422a8be28093016c11780490896272a079c6ab09ba1aba036c3a706c5016e02d80490afe0c7402d8049089615f42258787029e0a4c1c6844b039e21dc15481330b7603cc036414f8896085c1b3406d88960e340e782a9055a0904072405b8092112c02d84490092112c02d82cf086a24340cc405b80b601b4024844b029e0b2422685530a8611020a7c71d0146109421a82c1121a1d1c2ef82bf053501b602d8049089601b40a786af043e0b6c18e844d08620b4216dc049029e1abc10f844b05b60c1405f8435089605dc22b838285b702fc21a844b0a7a104c1c582da829f012422586ab07820c74224852909ba028c0a7829a8783112c21284350582243437683c10d8e0d9a1e0c2bf059e177c373406d80b60124225806d07820f2c224c38d0a3d0f2e024844b00b601b41e0805507320f2c0bb844902921c22224c6ab0092016c03683c108960b3c21a890d0fe60d9a1e5c44b059e15921e0c04908960c741e0844d0aa60f2c0bb8305043e1c6c20f8441879212f21e5c553086210e420f871a870710c43e384a907050f062258435121a0e1e182811d0eda0d9a16ec6c70e010a6e225830502ee0e3429b881f039e0a6a16dcabd09520d5a0ccc38d10ce0b420a7c44b05b901b6355852900b60c7403686ab09ca012422582dd06cd01b6204806c8127024c0a7819904762e42061c399059e0a240a282da80b7016c061869886cf04fc18240c38092112c16484df05121a8202dc0490d56016c37b8699070e1c2c3dd86f70092051422582c9060a137c4868435089a154c20f83c90892116402383bf08c611941ab80c306ce0a8a02dc0490566016a1c3c44b028a0a3c2b6405b870e016c4e286e480b70124355831d04b6112c26f8297028a016c34f438780920ba434e8049027e112c20f8553063a0c142b1844c863b0b2402442e9827e112c1e482df85920c14486843509790b76101890d0b0610d426042db8692243421a8093129a147a168c17706090ace22582c9046614dc0bb83e5060a158c28d4259871a1572102c2c90a5d07fe10f89a0832f0ee42b9414388960b2443b413d8512026a02dc44b071a0b241828a7d121a227421a83c908b10126024805b0d45018e0a189d480b7018c34c805b0a0e0cfa096c4bb025903ce05f845881d315440f240bb89ba0962036c0730f6d017611f84b30e0d012634e86a300c61a64351806d009202ec17686af0d56065c358404981e61a8c036804900ba041435782d101d20f541608553086210b42a189b905660ca2074c13d07aa0b041d382f10b7e0efc1e58ad306ae02541c340a985820e9c1c682f108b2154c21682d90a850176355805d07aa0e3429b80a880bb0814174857b0e8e)))) (q (q (ReplayFast.packedGroup 6 0xb8c5de80e5040e0bcc06d8b4081e308fc003882f01e100ce01c81f10d46043401980f3014e26f434f410d806603cc01c85cd0d561374053869f153606940378adc81e3036c4a1803d01e103ce0798699021a1f6c34f410d807204340f8815f030e096c196415f8d56098c048410d82d2043401c81f102be1a6445186fc82bf05a4086815f0d7229e45388281103a05ec5224169821a096c01c81f100660cb20afc10d026e2862019c6ab09ba00ca086c10d0af600e4048815f094a059630084b082bf061c34c869f02a30a3c0408bbc825f1bec14786d2821b0024358410b91ea1a62004c09108021aac01c800909ca075c29685270be22cd40f881a504121214335828b0d0503c609d80fc801300e42f880910d562cd400440c5875216cc1304091807207c404886a2814705ec04282568123028c07886af0072024409f85cd0189028e07880390be21aac0518773012207c429488a503ae0ff4086810b150504362728aeb074a278a085c03903821aaa078c09101f61ac2024c0430091028e01c81f10d4600e40858091027e173408680390216024409f80a303e21aac29481d707ee03c437281198182036610e890d01b21fdc27440f18d56042c29484dd0072075c20383fd0be22294048813f03e222fc078410b812204fc08c86f70832042a08cc277014602443588419030e04fc385810b8a760fca051c039014602440f886e9021614142f887d702de04bc308852103ca07b4021811908222552097c0a3012200e40f886e902161f5c357816f07ee04642a3853500bb0d5c305805c82330edc0f284b3038a03742b3410b8072028c04881f10dd2090c35584dd021617c429488a506c2075c1fe80f0821700e404881f10e5a180402e40a3812200e42e6813f0146042c086c6af018b087c32b8305057e1ff44a48553084a03141c580a0821700e40f88243014617c435588a50122137429481d707fa101c078c2bb0d5619c433986670cc6057c29140a3812203ec37b80a301e21aba07dc41902c903c601c8091027e1bdc10b82e3051a0bfc03787eb057e10343fd88ba8123024422d8698812303cc3ed80908163154c3e3409b820a1c2a048c0910d3e1aac079814500ee247450c86a08123026c079833901221abc32b8918813703ec079803903e202c407980e7013605144b4892d0dee1bb432a80f10d9d03ee079803903e2102405880e71262026a073c145015a0a2437b86550d0d02c60a286e50e161f3c1a6409b828a1b9c434871c812300e43c686aa80c307cc39c40558432001a024c91304a5006614b881e8023070c16b40098d3a03cc04d8401007217c435581f100220064004830f0686236c145806f037e0b8c33a86b916ca0aea004c09b01e6004400c86af0012015437f80490e210156281835b0ec21bec0b7828d100a009c085404982de29e2004c0190d5e087c200803904b6002437f86bf05c605bc14681d711ea1484018808500fa0122004c0190d5e002434f831b05c5002628180390b02096c10f86b90d820b8c0b7828d100a0024582809100aa179c0c6839d00c2039a048c0390be21e841e288268033084401c401181e6026c35786ab0526004400c809109c60c3c138869e8123004410f80390be21bfc22f8195000e097c41340198526087c01c85cd0d561474281802f016220f42c080070e02024400c8a3e802300e4008846e81e700e4074c1f10d45026e357803903e2026c07486af01e6043407d80c90d61043635584c30fbe1c2c23d82e281e71abc07980fb01921cec385850305c605bc14688050012042e51b825081f71f5c357872d0dfa1a642a2816f03da23d425a803f1086074407d862081e7130c3ef873b0a3a1c2a04dc6af007207c404d80e98dee0324374409b8d5e00e435581f1126203a4470832101e61a84143809b0a621ac2079c6ab0e5a1a642a2853100ea0ac2074c931007207c43eb86af01e62f3407440f381e602b4064871c81e700e4355872d0e421c3c0b485450a6200bc21382270ee2154c2658491134503a63ad86ca81cf20cc19e810d02320bfa072c279055217fc1b140bb83f2124a051c657051a089429f40558d6e01264af800680331aac265843f021609ec00c81da8073012407288f500921aac02a80e7014602ec074860d007103a603788388177039c05180bb06b20fd435740bb81ca012405d805501ce01443574039807213da05dc0e70146015435580e9021203cc05d86ae81e704241fa821f025d03a602480e700aa028c08486ab01e603a2084c28d0d3903ce1fa82230d39039607380a30d56015402480f30d32139414783b501ca09a2079c0550092028c35580e705ca1d9c07482e50ece0fd4075815081d303cc35780e58a522ee2033c2cf0732085c1c6883b047219a445682ff0212120c1f7806701c9028e34f80e9014601544a580488147012402a80e90d56039c05184dd108d03be07782ac81471abc1fa827f025604ec025843105d6087c05182d282bb0c2410e8303121903a602a80e700921aac07481710d3e057458984e5039a075442386c883ab0fd410f8308839b0b240ea41718d3203a4355804900aa05c420281cd0d3d0816164838d03420fd410f85490a1e114c2dd8344839b057421141718d56015407484e50092039c1728171040a1c2420081cc840b0b44073417181ce) (q (ReplayFast.packedGroup 6 0x32065c0cb0d322f3419740d384be0d5a065c0cb01a603544e2800d059e1ae42048073064a112c47e80eb8e020e3403640d5801a034c11c838d0402139c09688ad06ae041c06a40dd85ca08e4177811881a7034c06cc6b113b21a7a069c04101a6310437e40d381a60034044c201058604fc14589ab06ae105c02180d9054604040f6801501b60222069c01d068a032e3858bcd0d9502d6003808b840e05fc0f4408588960efc05f82290abd01763ff80d905fe1fdc01e8a0f09dd00360a5800d00ba18041a6817d067a1054196831b140501760a5800d00ba1582041c6010a9e186a02ec14b00ba003203dc0d3011501760818309069a0bd413584950d5e00dc37e80770f06056c19e82f303e226d412788c0801b003405a805d07920c24041807b0251020e0a580b500ba0aca006c0b500ba00341e4830900f705f41c68233125e020c03d8007073e092a006c00d016a052c02e82b3053203ca03ec23700fa0d6a006c0b5062a05bc006814b016a0174075830f062a0c240b7821906d60c2c042840911d6032c16f830907920efc1cd82330b9102160b280dd061e0c54184816f04320dac1e4812506ae0efc2088aa702b2001c042828082b30c3c0b78309046a06240ac40eb889603aa02ec6b1016a0174204817d0be20c240eb861507960942053c17d05cd017605a805d014e05f40c0829914de207425940a782a205f4497806f014e1a6202ec0b5061e01740ec872d03ee0cda02ec0b500ba0c3c290883480bb02d4187816f06120c5410c836b024a017205ac69f016a271435841af8382089a01dc2b1070600ea05ac187035e052c174832f038607ec2088417051602d41ab41fb862207ec1a384aa870710b417681c109d50ba60a582e8835f06bc1b1869e835f052c34f83410d6102561ea8433012a0ef40d7422d861208b20ffc65703fd0d8e02686a28697104420b8356868701241a38383054601e400381c706850d0609f8058823303d408c43278cae0e1410f81c10b3d00ee1938309085a0bb401d8512864f0f24184842d05da0c9a197c3a10df90136005804c85c7010435142698c021884184830306d2049a116c16b04d1046e30581e30ade08b407e40d781ae046a0a5c2e302960c0618482e106820cf41b48677029d0606040814e801b0a44006834b0312001c0c0830086271f440ad830b03e1052e0a582fb80421a8a0a5c14b074a0b8e19f83db0d61097610c81f3061614842008963104d076618a8179851a0994171881d046e05e400341cd834a07a20c6c2e501ea0974060803307860a2a0b2c3c9087206320a5c1d902ca052c18481cd06c5052e0ec816500421bf42c08723069a052c18941d982ca0cfc1a683410c02188430e830902fa0b8419683690cee0cbc17d8bbc822b076408a416587d600740b283370d450fae1f586b0861f05bc18743eb878a0f6e184817d04a60f2e037814e839b0ac40e643c58d620d16108869e82970d140a543c383c6103c09d812b0fee26ea113c2270783093c0f643b591ea1b2a192c8f50d71052e2f3830905ae0c940a582f286270c4c1b1c4a506410c4e2988362831b063418942df84460d5a0eec1450363112c16f4193832605ac0d8835682b305641f881dd02010e961e98320873b0a5c16484de87131bfc16a8708837f06fc357438383c604021bdc77f0dcd0dce38d877f0d910a0601f82a2803f0a0c00f41ef85020ce2004c1ef00110dbe57a800886c70f6c004436192ae0022083c10700110bd617a800882c7058c00441398272002208ac11500110c5e18b8008816f02dc00442e185c200220b3c167001106460c8800882ff05fc004417382e600221afc3c300110d6e47d8008869f20840044341868200221a6c54b001105f60be800882a7054c0044345933a002208fc11f00110cc6198800886872f5c004416b82d6002219ec4c900110ce65258008803f007c00441818302002207bc0f700110cbe5b9800882eb05d4004403b80760022136c26d001103a6074835e865b0dcc004432197c20022006c00d00110c6e4b3800882c303a40b043199102002218ac4f500110c4e3de8008861f1ab4004430988e60022181c82900110c062ee800885e721fc00442d789e60022169c87900110ac62788008855b27bc00442a9904a0022147c71500110a2e34880088307060c0044125824a002213fc3130011049e093800884f723bc00442718f2200220b6c16d001109a63d8800884c71a04004425f942200220f0c1e10011096e4d4800884a72c6c004417982f20022128ca990011090e074834e84832a74004422788420022111c5390011086624c8008841313f40044207863200220fcc54d001107ce24b800883e3126c00441e9893a00220edc4770011074623a8008839b1e5400441c18a8200220dfc4ff0011069618a8008832b1404004417188960efc2ad4169832612da0b2c8930011057e212868c829f111c004410d821203ce44a800881df1b94164814e81d3120400440e5835608cc17b403984561b9a019c12b027624343fb804b038a03bc0f44009807207c4351800900661ac4048c0c90d5d00ce01c80e901ca00cc01c85cd0d56024434e879713ea1f7419786a481cb03cc01c80910af600240f880e50e5a129447a816481cb00cc07980090d62061c053869f00e60394115876881cb) (ReplayFast.packedGroup 6 0x1d3442a800d00121c4413e86eb042e05cc496893b03c901ee1e2869f021601ec34c409181220f12042c00d00120a4c35781bf044a05cc13f81c1036e093c1dd405b8012016a03ec25b06ad016e357822502e61abc0df81ae801301f43ed807d00b62154004405b80fa00241d2805b06be061c016407d801209ac042869911ea00241a6807d067a028c1fb82e102720c2c00383ad00de208a042c009074a042c042800d0baa0024430870100f61b02042c33f0d32016c47a857b001a0024300834d067a07d420d801f0272021400383570476064425081c8810b17ac3008c3a80f701d41a6833d07ee07d420d83cf075a056c185801f03e1016e35780c9001100b602d800c804b0a7c2a1400980121ac200dc09f050e04ca00ac6cb04ee1e3c0a14009805a1f6c0168025002a051450c800d00f6005422581450036002420489c5019a1b9420f81dd0592154c4048305089a044c4864009801a00540a283d900360654149800880f70054225814507b2006c16083a708c627a40428998804b00b400a81450036031c0124009805e26c4004807a818f0d7c50c800d138a016e372827d0df50096006802506561abc00a83d90036038c1c2820912da0fa41f18998804b00541ec86af01c60e1432b8024805b00b402d80150565016e02d802c814b05dc17c839280b7005400d805b00ee1aba04bc00d081217c452c81d70a4a14ac0394077801a155c2f882e514b205f453c8409153e075c292807303fa03ca039c0730d8e0fe2012c9ed018e0092016c015005a006c035c44b138a1ae436382c901d500b603585f1003601dc016806b002a006c1d7800d0be2075c292852b14b2256415c86b900e60fe203bc61505720b7435c402d802a00b4357406b8812006a02dc0150059009610a811e802b01ac3ed8025002a01dc3a3402b801a0b3c1cc838d106d009603587db00b50056358806b0fb60f5c00d80a5051200ac2f5809702821fb42e287b9004a034403780150195029605282b90d3d029600685cf080a21f413089150df5024e0068399071a06ea03bc70b102a006a035c6b100b6006c34c805d824202940a7405b8036009e0cc869e8037009c0a880770e16003400d802706be0174225813d0a86154c006844b027a1c7409f89ad057e016c1a1405d801a009c1af86f7003600b43b1813f04fa286438e405b80b61132023c00d04fa063438440278036009c1208047005a1abc159800d02fa09f4173404782fa01ac4454027801a01dc00d802d0ec61c2c013805d008e012622582cf06ce083448684350a3e065c2264047801a1b2c2e780750aae103431582bf040201244d5828b008e0d5c1be81a506e9017600686f701261c72013c05d0092009a05ec00d03421bec049c29704fa15c203bc01b06821a7a016c209064d006e0168151003500ae14485eb012e19041eb802b054a26ba00dc02d00ee006c3584077801a00b41af8137051204f403b844307320b3c17f820d0126243203bc289026e087c17f81cf12d5006e006813706be02f403b82e5023204bc384827d06220e3425780f1040e009400d40bd8a2a1a7a03bc2e502321b92016c077005902d610a831d009501de034800d048201f4035871d00ee1bdc3b1827d045e053a051c07d0b8a076c051800680ef0704104816d016901ae120819502f101a603e817d0466053c051806f06c2094a02ec195042e05cc14381b716ea062c4b583490ad100ce16181df050e0a9c1a486a9109a110a016c02d0d621a7c10880dc805b00cc3584027801a065410b817300ca254c1058913033e06e4016802701be001a019c069052e017417280f5023201ac145803280bb003403482970df61b9420f855300ee01740ad83b080ef003409d803300ee1fdc14583c30336055441f405d8ffe02f4145805d083a0dc41b4816303da07c4221821d056902f620082e507be046c0378117162e0aec0d6851101d901de09d812b06921fdc48681a280d70f0c019805c80d3085c0b98065001a065412e85bd0b8a007c0f182af12861e84016406582e606540fc81cc8083208c11982c904ae0aac0bd84d480770034456810f0375007e0e88356801b007c1808041001a007c1a6803b00ca01a403b86010c420fdc4da83a9072a02f2034c07706120c4c0d940658dfa008408280370ac100ee00f834d0082003401d860105ea008430e86fd0a62129409a4041801a0eac01dc01f001a17a4020869900761bf411c8175072a26441fb833c80771a6401d8073003e1a6446b826a8077007c006803b01f6032434c833d07ee07d420d806501aa08ec0c94065867a106c0fa834d04d20c842f48001047a0d5c18f817504c601a4035806514aa0bf407e84ad02290356003817f06ae098c1858985071100ee00f800d06320b5c184834d067a0c0c179813903ea05ac25387b9097e0d5a00fc00d0076228c006803b0462007c0f78128803f00ec00f830902fa0f2c065c409162e09444f3401f801a00ec14d803b001a0904006801f046205f453781690965007e11885e9031e007c3aa828305a6294201dc101001a032c06a82fb00761abc35180f71205040606a810106c6041e38588510df9040600680cb01aa0d8c37e801d066e070c15888bd06960d1c080822d000e01e40de4101891e09b41c2870108c20e5c4d9401b82fe006a06ac0cb0756))) (q (q (ReplayFast.packedGroup 6 0x1a00fc0150fb6002435f801f00ba005200fc069002900661e081f0802b009c00c8015003e112c061402b801a107c2a9801b00520b041d383d501720f1a014c74702061d1200fc0270032061c00f4025801a107c2a9844d017e0b0421a828b004a1ce400d8744804b1f1c1c583810096144c1ab81d104dd007e22580090dfe0b241c6806d0e02006e00684d70369005600c8027004a1a6400a801b003e15ec1cc803b0065007e00a80250032009c01a86af020600ac37b401b801a009c0b8844b00121c2c3008103010628ec00d801f0a16049a00ac02d004e009434c801908960e943858071002a0e72012c027003201ac01480250af60064013803380920032014c029138a00b6013813f0032050a014c027003201ac0128027003202f40774025804e006401683990066009401486c9007701c4055811d036100a61cc82cf089600a2012c00d003200b40048027004a068401d87390a160034167844b06ce080c48681a9086a056c2268125093d00ee167844b08a100ce00c8027005a0b3c35c87090896087c1c3402d8012009c00c80250342112c14b802d089605740a38372805b003437f87090df62be42a481a70e020bc4101845d0a2500ae00482cf016d009635780270032112c01282cf073200a60a483e4804b009c00c86af004a1adc015837b012100960e0844b037e060c0a98173071614f405a843508b216f40f94019804e00a400c802d001a00cc2ab81a104d60092019c09b04d61d8c10f865704d60514019829f0e3900ce0a6800c805b00640148027001a00cc26c802d007a0ae401d8094807b051402c402d8066068414f802c806700cc01e82b90d5e22242908145008f003410f86570b9e1e7c05082bf071624243fe403d801a17c40a285cf0e12087c01e80630af100f600681c10cae1bec3cf803d014100ce00685f10b9e011c357800d0cae087c019836707221e8c3504047801a1c2432b81c1043e04f41b386fb0fee00f6163805b083d0066013801904d61ac201ac0270012068413587630cae087c023813f06ce07fc166896b071600f402f82710069011e135870b0d32195c0d08071015604741d181fe8033003401484d9003200ee0da800c8067195c10f806306cd0066013801900660d0415c8094806700a40d08019004e00b40198088803300ec00c8027008e1aba031c1c10cae0afc166896b0c56016e1c580b0808f087c0e086570586207c3cf8367014a0ae40ad8b0e8077006401481a1004e0a5c1e88373008e1c6a00cc0270e12195c35c80090dfe00a40d0821f003200ec15f881f0382195c3cf80a502b606aa01dc00d043e070432b80090dfe13642f885cf0c5618b42a985590b360ddc1c5833512d60c3403983668033009c00c4029804e00a401d814504d6016c0318099001a155c004807b09a61baa031c00d0dca01d4385405b84d600ac02d86f70d5e051428a403b8d3a003400480290076009c135855700c6134c39d4063801a00a401d8009004e019c2ab85f114b210a403182b915ce211433f866702c209dc00686bb0e2201c42d8832280cf00342ab800909a61bfa01dc00d004e002401483af0d5e00ac01d80970572019c375895911120d741ff840b0485019e01386f9132e03e2014c0270d3e00a40338145010a1bb4496837e8133039c14e86f6812b00342f88a5915e62b9c4228444810b00341358145010a1bdc50d82bf04e502162bd814500120b9403d80c1043a0254486407b801a01d61f08a1a80cf019c013826b01b1019e013826b00521a7c172813f00ce046437b4067801a04fc135855705ca018c3658075081a268c3fd8a5f057e10ac2b4868b0e3a19bc15e878480c7085c09f82e5018100a600680270d5e195c0e0821f00ce051403186ed037e05cc05682930b2e00a41834063801a051435786570206173c1ea807b0dee17c4050815700c501ee056808480cf003434f86af004e0024033873100f61bb204bc00d0d5e040c004873b0dee01ee26b807a80cf003401d80270d5e040c03384d700f6271437b407b8cae09fc0c1830b06ee0cd2033c6570206002439d86bf0dd60ae403881830ef609241c580cf0e2100ee357821f004e195c09f805b06ce0b0c0ff4033804e09ac38580970d7100ae02d86e480530c5c014402780f60e9419f807b006600ac01380090076019c567869880cf1c2c37f86b906f22d6201dc00d0012009c019857b0a160cfc03d800d07320b3c1c68201037626ac4e8803b01a602640034033867e009c2bd807b050e019c19f80ad0065009e013807b0749009e03d8027013e02b4015c2890055027e357807b004e032c06383f5013e070410f80cd0e3a081437b40cd80f60ae4202887d048e056c16483930a1d032e0658708813f00341fa8009052606fc112809f00ae10c461640cb87ea1bec102843b1231031e16886ae813f00341fa8009052606fc112830700ae10bc0144027801201ec1ee80270732027c06389c50675027e167809f019603743b140cb801a0e64167800906520fd40e0821f060a04ec095834908620f9c2cd844d0b8216fc1df838f087a06441e68043013209c400340278196009c1da40cb80f6024435740c78e161c2435c83f50f52109412c409f8e120fd40e0821f060a04741a484310b3620b4226409183aa016c14b407b878a024434f807b069a) (ReplayFast.packedGroup 6 0x26148800e800f02bc0074005850a003a001c0090e59000600480010c02001c35740018026001401080030016003c357800105da004404782d90125004e00180050042002c357804100020bb4008818700421bec00d86e4802309fc165818280170024007804d020e036c16d81c300f20d2c07f40058012000c0e986fd0e5a00740088013001a0024007823d011e0014357801905da27141d981c3095e005c109800b08c90066006800f0d5e173c2f8888912b227144ed81c301d203043fe862913ba0afc21280d6802700740018005005a007a005c38b07020234025400380121abc0018601000f040c2a2801280070064017800300de001c358800b009a1abc4e2824d02b600c2003c6af003200ac0178021007e001c014802300650066006800f005e008400186af004e009402682ed00820ca401a871d00321bda01ac00f001601bc3c289c500fe0152012c6af0006009c0e0802f00421bec3728025004600f4003402f8012000c0e986fd0e5a007401c803b0dd2004400684d9005d0046004800f164a0042017c06f0d5e09340ad802f006900ee01c802b0d5d00e600e8003005b0024007870f0e5a1bf403789970f0a01fc1b24027837e003c00681c102e6086c51087a103c9000e00486af0382009c357800300560704016803b02d600f401c803e8083003c17681c1041e047a01fc00d003a1abc0e0803d05da173c04d86e509b2003418882eb06da154c23884a2807b00240b5804d020e071c11f860b0c1207ac0218356807700b43578003003a001c0bf8029004600cc01cc6b10d5e00d64e280308067003419480330b9e16aa019c00f07aa15d2018c1c104720adc110812c80470024007817f009a041c011402d801e002400686af000600ac00e81d30dfa141437484d9005a0d943dc802f138a048a017c00d0b9e256444483fd08e203a4251402d801e27140e183468057003c0df80b28007002435781c10006009e30081030027008408886fc8007004c00e8027000600b401580250df61c744e28054804b1abc17681c10a9200bc012402b803a00ac37286e70ede2654188402b80121abc17681c10dd21c3c0158549005f0e141048594805b0024007800d02d6000c14a86af038200b40988851105e071c25b826703c900b6004800d0dfa2d5c3874027804e05fc0034027802600743578027000e00a434e86a1004b003435782ed004a0afc4d6801b8d5e152417686ff00361c041c682f08057002400686af05da1bf4374870f0f4a0092014c1c10412022a013c009001e007400f804d020e001c011c1c3007e0d1c18d834a803f003c004801d03a61bf4282870f132e070c2b3401d80120072009c6af038206fc0b9821b04fe007c00980070596060c2cc82ed0046009c032807c804f0034127831f03ce0d4c05d4023801a003c1a88355063e124c01781668027003c00681730046004c1dd81b8803f002417d40198056018200bc42f077214ca00ac0090d45003e1718009802a0904019800f002e002435d871d0c020f4c30f8279177e0d5c02288f503e9002600780190896021c0068009003e068400780170032009c2bd850b083e154c225801505420bc42de83bf02fa09ea013c00d0342112c3578af9019202a4014401f801e006422582c5002e007a00cc017001e00641d28009002a1cec0238233071a010426d87ea8033003400c84d1066600d200cc00d002e003c00a80090d5e03241fa86f7021205bc0df81e1044a015c218836f033e07cc10c82550a8e19da00bc00900321c4435d8027005a005c0068009034215ec285803b002900b600c802c802f003c00b402d801e005438d83f506b1009e00c803900290066006800f003215ec016841f0aa600f42258027003600c2013c44b002a002411982c9071a146c1788026807b003400c802d001215ec0d0850b002a00d434c803b82fa0de416a8b590616028c10c403580121a9200cc00f0032005a018c031001a112c45981a70406005411982c913360bda013c15f0e6100660068027083e154c00780190d5e0fd400d805100631b041d380e080330054004873907ea08cc164838d048a0aaa00bc2b30029003e019800d003215ec0078015001200c438886bb0e3a180400b81a10a160d34310861d07ee00f432a4017802a003c38e86e702de099449b85c5146e005c15440318032003c018826b001a09f400fc01f002900c6006801904fa160401d857b002a002401a833d07ee00c435b850b007b09d4051834e8063003419e83f7069a00540be8009051a085c01882750d3100d600680150032003c00483290dee00d40c2403b801a005400483290dd61cc401ac26507ba027200cc033001e006413587630cae00d200cc03b002a05f400c803d008e0a3c35740478d960484072403d80121cec06487388077005435780c9003f08ac37b400f802a1f6c006802d001e007c00a827d00ee029c00a4035801a00540e0817d043e079402780a5038a072c050849313a5003e357801f001e070400a817d014a011a00fc033002a007c01a805d0d7500d600685d5080a00540a7806f0189007e00f802d03420064006857b002a00240be80a30a160fb40f94019802a028c0be80090d5e070410f801880671f6c00a402d821a0052013c01502121abc007c01502fa070410f881d06722ef40f68237001e)) (q (ReplayFast.packedGroup 2 0xc204814f0f66004c002806f000e148414581f9044623f435381d7086e0e9c519400b8d5e07040048001000b05f4119814f0f66004400283b7038e002c15640098002002407940158002005c0a74001802a014c000400f8ff2003a00bc081001d004e198800e8023205c007400d833a0032005c2670019) (ReplayFast.packedGroup 1 0x2000c1a680090009000e0058003006e0024000817d0466053c29b800f001a00440e382ac8007002400a800102fa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2480165 : (runProg 6 (evenMask 217) (s2480165,get4 s2480165 0) p2480165).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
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
  intro h3 h22 h28 h44 h58 h60 h64 h93 h94 h106 h122 h188
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u67 := (R u3 Z88 3)
  have u7 := Z300
  have u71 := Z301
  have u8 := (R u7 (R u3 Z303 3) 7)
  have u15 := (R u7 (R u3 Z311 3) 7)
  have u23 := (R u7 (R u3 Z312 3) 7)
  have u29 := (R u93 Z1447 93)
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
  have u86 := (R (R u3 Z3901 3) u22 22)
  have u33 := (R u3 Z3911 3)
  have u97 := (R u3 Z3912 3)
  have u39 := (R u3 Z3917 3)
  have u103 := (R u3 Z3918 3)
  have u42 := (R (R u3 Z3921 3) u106 106)
  have u4 := (R u7 (R u3 (R u1 Z89 1) 3) 7)
  have u11 := (R u7 (R u3 (R u1 Z99 1) 3) 7)
  have u19 := (R u7 (R u3 (R u1 Z100 1) 3) 7)
  have u35 := (R u7 (R u3 (R u1 Z101 1) 3) 7)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have good : Claims4 f s2480165 := ⟨⟨⟨⟨⟨(R u65 Z21 65),Z1177,(R u42 Z2341 42),(R u121 (R u93 Z3138 93) 121)⟩,⟨Z478,Z1421,Z2541,Z3666⟩,⟨(R Z702 u94 94),(R Z1654 u94 94),Z2689,Z4026⟩,⟨Z910,Z2051,(R (R Z2880 u64 64) u184 184),Z910⟩⟩,⟨⟨Z180,(R u86 Z1224 86),(R Z2380 u106 106),(R (R Z3209 u94 94) u122 122)⟩,⟨(R Z545 u67 67),(R u93 Z1489 93),(R (R Z2615 u35 35) u179 179),(R u3 Z3905 3)⟩,⟨Z771,(R (R Z1762 u97 97) u106 106),Z2753,Z4067⟩,⟨Z970,(R (R Z2112 u97 97) u106 106),(R u57 Z2919 57),Z970⟩⟩,⟨⟨Z291,(R u121 (R u93 Z1280 93) 121),(R Z2434 u103 103),Z3262⟩,⟨Z587,Z1560,Z2644,Z3952⟩,⟨Z801,Z1858,(R u86 Z2792 86),Z4141⟩,⟨(R (R (R (R (R Z1044 u5 5) u17 17) u22 22) u23 23) u29 29),Z2207,(R u121 Z2941 121),(R (R (R (R (R Z1044 u5 5) u17 17) u22 22) u23 23) u29 29)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R (R Z1365 u11 11) u19 19) u28 28) u155 155),Z2483,Z3318⟩,⟨Z638,Z1598,Z2660,Z3978⟩,⟨(R (R (R Z887 u2 2) u17 17) u22 22),(R u101 Z1932 101),Z2836,Z4161⟩,⟨(R u86 Z1121 86),(R u37 Z2278 37),(R u121 Z3036 121),(R u86 Z1121 86)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z1206 u8 8) u22 22) u23 23),(R u42 Z2348 42),(R u121 (R u93 Z3149 93) 121)⟩,⟨(R Z490 u106 106),Z1426,(R (R Z2563 u58 58) u178 178),Z3746⟩,⟨(R u71 Z736 71),(R Z1658 u94 94),(R Z2697 u124 124),Z4030⟩,⟨Z947,Z2056,Z2886,Z947⟩⟩,⟨⟨Z184,Z1228,Z2394,(R (R Z3232 u64 64) u191 191)⟩,⟨(R (R (R (R (R Z571 u4 4) u11 11) u28 28) u44 44) u140 140),(R (R u93 Z1495 93) u94 94),Z2621,(R u3 Z3925 3)⟩,⟨Z785,(R (R (R Z1814 u67 67) u97 97) u103 103),Z2764,Z4074⟩,⟨(R (R (R Z996 u4 4) u28 28) u148 148),(R (R (R (R u42 Z2140 42) u44 44) u58 58) u170 170),(R u57 Z2923 57),(R (R (R Z996 u4 4) u28 28) u148 148)⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3294⟩,⟨Z592,(R u93 Z1583 93),Z2648,Z3956⟩,⟨Z808,Z1868,Z2796,Z4146⟩,⟨(R u86 Z1056 86),Z2218,(R (R u121 Z2945 121) u122 122),(R u86 Z1056 86)⟩⟩,⟨⟨(R u65 Z428 65),Z1373,Z2487,Z3522⟩,⟨Z664,(R (R (R Z1628 u28 28) u64 64) u160 160),(R u60 Z2664 60),Z3984⟩,⟨(R u86 Z895 86),(R u101 Z1936 101),Z2843,(R u86 Z895 86)⟩,⟨(R (R u86 Z1126 86) u94 94),(R u101 Z2311 101),(R u121 Z3040 121),(R (R u86 Z1126 86) u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1213,Z2359,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z523,Z1434,Z2570,Z3820⟩,⟨(R u71 Z745 71),(R u42 Z1729 42),(R u37 Z2703 37),Z4038⟩,⟨Z954,(R Z2060 u103 103),Z2890,Z954⟩⟩,⟨⟨(R Z189 u67 67),(R u121 Z1265 121),Z2414,(R (R Z3236 u64 64) u191 191)⟩,⟨Z576,(R u93 Z1499 93),Z2632,(R u3 Z3935 3)⟩,⟨Z791,(R (R (R (R Z1842 u4 4) u35 35) u44 44) u164 164),Z2780,Z4106⟩,⟨Z1003,(R (R (R Z2191 u35 35) u44 44) u171 171),(R u57 Z2927 57),Z1003⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z1336 u94 94) u122 122),Z2463,Z3304⟩,⟨Z596,Z1588,(R u60 Z2652 60),Z3962⟩,⟨(R u65 Z847 65),(R u101 Z1891 101),Z2800,Z4151⟩,⟨(R u93 Z1067 93),Z2222,(R u60 (R u57 Z3002 57) 60),(R u93 Z1067 93)⟩⟩,⟨⟨Z452,Z1384,(R u57 Z2499 57),Z3601⟩,⟨Z682,Z1638,Z2674,Z3993⟩,⟨(R u86 Z902 86),(R u101 Z1940 101),(R Z2853 u103 103),(R u86 Z902 86)⟩,⟨(R u71 Z1163 71),(R u101 Z2320 101),(R u57 Z3106 57),(R u71 Z1163 71)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u86 Z1220 86),Z2371,Z3198⟩,⟨Z535,(R Z1445 u124 124),(R Z2591 u122 122),(R u3 Z3895 3)⟩,⟨(R u71 Z751 71),Z1754,(R u101 Z2736 101),Z4045⟩,⟨(R Z966 u67 67),(R u57 (R u42 Z2070 42) 57),Z2908,(R Z966 u67 67)⟩⟩,⟨⟨(R u86 Z285 86),(R u121 (R u93 Z1274 93) 121),Z2421,Z3258⟩,⟨Z582,Z1519,Z2639,Z3942⟩,⟨Z797,Z1850,(R u86 Z2786 86),Z4110⟩,⟨Z1019,Z2197,(R u121 Z2937 121),Z1019⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z1340 u94 94) u122 122),Z2473,(R Z3311 u124 124)⟩,⟨(R u93 Z628 93),(R u93 Z1592 93),(R u60 Z2656 60),Z3972⟩,⟨Z859,(R u37 Z1908 37),Z2817,Z4156⟩,⟨(R u86 Z1108 86),Z2267,(R u57 Z3012 57),(R u86 Z1108 86)⟩⟩,⟨⟨Z467,Z1390,(R u121 Z2525 121),Z3632⟩,⟨Z693,Z1649,Z2680,Z3998⟩,⟨Z906,Z2028,(R Z2858 u103 103),Z906⟩,⟨(R u71 Z1171 71),(R u42 Z2330 42),(R u57 Z3117 57),(R u71 Z1171 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1182,(R u42 Z2342 42),(R u121 Z3142 121)⟩,⟨Z480,Z1422,Z2551,Z3668⟩,⟨(R Z703 u94 94),(R Z1655 u94 94),Z2692,Z4027⟩,⟨Z914,Z2053,(R (R Z2881 u64 64) u184 184),Z914⟩⟩,⟨⟨Z181,Z1225,(R Z2381 u106 106),(R (R Z3210 u94 94) u122 122)⟩,⟨Z546,(R u93 Z1490 93),(R (R Z2616 u19 19) u179 179),(R u3 Z3909 3)⟩,⟨Z774,(R (R Z1763 u97 97) u106 106),Z2754,Z4071⟩,⟨(R (R (R Z992 u19 19) u28 28) u148 148),(R u42 Z2126 42),(R u57 Z2920 57),(R (R (R Z992 u19 19) u28 28) u148 148)⟩⟩,⟨⟨(R u86 Z293 86),Z1288,Z2435,Z3263⟩,⟨Z588,(R u93 Z1580 93),Z2645,Z3953⟩,⟨Z802,Z1865,Z2793,Z4142⟩,⟨(R u86 Z1050 86),Z2209,(R u121 Z2942 121),(R u86 Z1050 86)⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R (R Z1366 u11 11) u19 19) u28 28) u155 155),Z2484,Z3324⟩,⟨(R u93 Z644 93),Z1604,(R u60 Z2661 60),Z3979⟩,⟨(R u86 Z891 86),(R u101 Z1933 101),Z2837,Z4163⟩,⟨(R (R u86 Z1123 86) u94 94),(R u101 Z2304 101),(R u121 Z3037 121),(R (R u86 Z1123 86) u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u86 Z1209 86),Z2349,(R u121 (R u93 Z3150 93) 121)⟩,⟨(R Z491 u106 106),Z1428,(R (R Z2565 u58 58) u178 178),Z3752⟩,⟨(R u71 Z739 71),Z1712,(R Z2698 u124 124),Z4032⟩,⟨Z948,Z2057,Z2887,Z948⟩⟩,⟨⟨Z185,Z1233,(R (R Z2404 u15 15) u39 39),(R (R Z3233 u64 64) u191 191)⟩,⟨(R (R (R (R Z572 u4 4) u28 28) u44 44) u140 140),(R (R u93 Z1496 93) u94 94),Z2624,(R u3 Z3927 3)⟩,⟨Z787,(R (R (R Z1817 u67 67) u97 97) u103 103),Z2767,Z4075⟩,⟨Z997,(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),(R u57 Z2924 57),Z997⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3298⟩,⟨Z593,Z1584,(R u60 Z2649 60),Z3958⟩,⟨(R u65 Z840 65),Z1869,(R u86 Z2797 86),Z4147⟩,⟨(R u93 (R u86 Z1058 86) 93),Z2219,Z2999,(R u93 (R u86 Z1058 86) 93)⟩⟩,⟨⟨(R u65 Z431 65),Z1375,Z2488,Z3546⟩,⟨Z668,(R (R (R Z1629 u28 28) u64 64) u160 160),(R u60 Z2665 60),Z3987⟩,⟨(R u86 Z897 86),(R u101 Z1937 101),Z2845,(R u86 Z897 86)⟩,⟨(R (R u86 Z1127 86) u94 94),(R u101 Z2313 101),(R u121 Z3041 121),(R (R u86 Z1127 86) u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1215,Z2365,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z525,Z1437,Z2577,Z3823⟩,⟨(R u71 Z746 71),(R (R Z1735 u2 2) u33 33),(R u37 Z2706 37),Z4042⟩,⟨Z958,(R Z2061 u103 103),Z2901,Z958⟩⟩,⟨⟨(R Z190 u67 67),(R u121 (R u93 Z1268 93) 121),Z2415,Z3251⟩,⟨Z577,Z1512,Z2633,(R u3 Z3937 3)⟩,⟨Z794,(R (R (R (R Z1843 u4 4) u35 35) u44 44) u164 164),Z2781,Z4107⟩,⟨Z1008,(R (R (R Z2193 u11 11) u44 44) u171 171),(R u57 Z2928 57),Z1008⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z1337 u94 94) u122 122),Z2464,Z3305⟩,⟨Z597,Z1589,Z2653,Z3963⟩,⟨(R u65 Z849 65),(R u101 Z1892 101),Z2806,Z4152⟩,⟨(R u86 Z1103 86),Z2254,(R u60 (R u57 Z3003 57) 60),(R u86 Z1103 86)⟩⟩,⟨⟨(R u42 Z453 42),Z1385,(R u121 Z2516 121),Z3602⟩,⟨Z685,Z1639,Z2676,Z3994⟩,⟨(R u86 Z903 86),(R u101 Z1941 101),(R Z2855 u103 103),(R u86 Z903 86)⟩,⟨(R u71 Z1165 71),(R u101 Z2322 101),(R u57 Z3110 57),(R u71 Z1165 71)⟩⟩⟩,⟨⟨⟨Z87,(R u86 Z1221 86),Z2375,(R Z3205 u122 122)⟩,⟨Z538,(R Z1446 u124 124),(R Z2592 u122 122),(R u3 Z3897 3)⟩,⟨Z754,Z1757,(R u101 Z2742 101),Z4046⟩,⟨(R Z967 u67 67),(R u121 Z2102 121),Z2909,(R Z967 u67 67)⟩⟩,⟨⟨Z286,(R u121 Z1276 121),Z2427,Z3259⟩,⟨Z584,(R (R Z1521 u22 22) u29 29),Z2641,Z3943⟩,⟨Z798,Z1852,(R u86 Z2788 86),Z4112⟩,⟨Z1020,Z2198,(R u121 Z2938 121),Z1020⟩⟩,⟨⟨(R u71 Z369 71),Z1341,Z2474,(R Z3312 u124 124)⟩,⟨(R u93 Z631 93),(R u93 Z1594 93),Z2657,Z3974⟩,⟨Z864,(R u37 Z1910 37),(R (R Z2829 u23 23) u39 39),Z4157⟩,⟨(R u86 Z1109 86),(R (R Z2270 u106 106) u124 124),(R u57 Z3013 57),(R u86 Z1109 86)⟩⟩,⟨⟨Z469,Z1391,(R u121 Z2529 121),Z3661⟩,⟨Z696,Z1650,Z2683,Z4017⟩,⟨(R u86 Z907 86),(R (R Z2034 u8 8) u39 39),Z2859,(R u86 Z907 86)⟩,⟨(R u71 Z1172 71),Z2332,(R u121 Z3132 121),(R u71 Z1172 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1200,Z2345,(R u121 Z3143 121)⟩,⟨Z483,Z1423,Z2560,Z3670⟩,⟨(R Z704 u94 94),(R Z1656 u94 94),(R Z2694 u124 124),Z4028⟩,⟨Z944,Z2054,(R (R Z2884 u64 64) u184 184),Z944⟩⟩,⟨⟨Z182,Z1226,Z2382,Z3211⟩,⟨(R (R (R (R Z569 u11 11) u28 28) u44 44) u140 140),(R u93 Z1493 93),(R (R (R Z2618 u19 19) u35 35) u179 179),(R u3 Z3915 3)⟩,⟨Z777,Z1799,Z2755,Z4072⟩,⟨(R (R (R (R Z994 u4 4) u19 19) u28 28) u148 148),(R u42 Z2135 42),(R u57 Z2921 57),(R (R (R (R Z994 u4 4) u19 19) u28 28) u148 148)⟩⟩,⟨⟨(R u71 Z320 71),Z1305,Z2444,Z3292⟩,⟨Z589,(R u93 Z1581 93),Z2646,Z3954⟩,⟨Z803,Z1866,(R u86 Z2794 86),Z4143⟩,⟨(R u93 (R u86 Z1051 86) 93),Z2214,(R u121 Z2943 121),(R u93 (R u86 Z1051 86) 93)⟩⟩,⟨⟨(R u65 Z422 65),Z1368,Z2485,Z3472⟩,⟨(R Z647 u69 69),Z1606,(R u60 Z2662 60),Z3981⟩,⟨Z892,(R u101 Z1934 101),Z2839,Z4164⟩,⟨(R (R u86 Z1124 86) u94 94),(R u101 Z2307 101),(R u121 Z3038 121),(R (R u86 Z1124 86) u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u86 Z1210 86),Z2353,Z3158⟩,⟨Z520,Z1431,(R (R Z2567 u58 58) u178 178),Z3756⟩,⟨(R u71 Z740 71),(R u42 Z1723 42),(R Z2699 u124 124),Z4033⟩,⟨Z950,(R Z2058 u103 103),Z2888,Z950⟩⟩,⟨⟨Z186,Z1235,Z2409,(R (R Z3234 u64 64) u191 191)⟩,⟨Z574,(R (R u93 Z1497 93) u94 94),Z2627,(R u3 Z3929 3)⟩,⟨Z788,Z1818,Z2770,Z4077⟩,⟨Z999,(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170),(R u57 Z2925 57),Z999⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3299⟩,⟨Z594,Z1585,Z2650,Z3959⟩,⟨(R u65 Z843 65),Z1870,(R u86 Z2798 86),Z4148⟩,⟨(R u93 Z1060 93),Z2220,(R u60 (R u57 Z3000 57) 60),(R u93 Z1060 93)⟩⟩,⟨⟨Z436,Z1378,(R u57 Z2490 57),Z3548⟩,⟨Z679,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2666,Z3991⟩,⟨Z899,(R u101 Z1938 101),Z2847,Z899⟩,⟨(R (R u86 Z1128 86) u94 94),(R u101 Z2316 101),(R Z3050 u124 124),(R (R u86 Z1128 86) u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1217,Z2369,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z526,(R Z1442 u124 124),(R Z2588 u122 122),Z3854⟩,⟨(R u71 Z748 71),Z1750,(R Z2722 u181 181),Z4043⟩,⟨Z961,Z2064,Z2906,Z961⟩⟩,⟨⟨(R Z191 u67 67),(R u121 Z1270 121),Z2418,Z3253⟩,⟨Z578,Z1513,Z2636,Z3939⟩,⟨Z795,(R (R (R Z1844 u4 4) u44 44) u164 164),(R u86 Z2783 86),Z4108⟩,⟨Z1017,(R (R (R (R Z2194 u11 11) u35 35) u44 44) u171 171),(R u121 Z2935 121),Z1017⟩⟩,⟨⟨(R u71 Z366 71),(R Z1338 u122 122),Z2465,Z3306⟩,⟨Z598,(R u93 Z1590 93),Z2654,Z3965⟩,⟨(R u65 Z851 65),(R u101 Z1901 101),Z2808,Z4153⟩,⟨(R u86 Z1105 86),Z2256,(R u57 Z3010 57),(R u86 Z1105 86)⟩⟩,⟨⟨(R u42 Z456 42),Z1388,(R u121 Z2519 121),Z3604⟩,⟨Z687,Z1641,Z2677,Z3995⟩,⟨Z904,Z1957,(R Z2856 u103 103),Z904⟩,⟨(R u71 Z1167 71),Z2325,(R u57 Z3111 57),(R u71 Z1167 71)⟩⟩⟩,⟨⟨⟨Z178,(R u86 Z1222 86),(R Z2376 u106 106),(R (R Z3206 u94 94) u122 122)⟩,⟨(R Z540 u67 67),(R u93 Z1485 93),(R Z2593 u122 122),(R u3 Z3899 3)⟩,⟨Z758,(R (R Z1759 u97 97) u106 106),(R u101 Z2745 101),Z4048⟩,⟨(R Z968 u67 67),(R u121 Z2106 121),Z2910,(R Z968 u67 67)⟩⟩,⟨⟨(R u86 Z287 86),(R u121 Z1277 121),(R Z2430 u103 103),Z3260⟩,⟨Z585,(R (R Z1524 u22 22) u29 29),Z2642,Z3945⟩,⟨Z799,Z1853,Z2790,Z4113⟩,⟨Z1021,Z2200,(R u121 Z2939 121),Z1021⟩⟩,⟨⟨(R u71 Z370 71),(R (R (R Z1363 u19 19) u28 28) u155 155),Z2475,(R Z3315 u124 124)⟩,⟨(R u93 Z635 93),(R u93 Z1595 93),(R u60 Z2658 60),Z3975⟩,⟨Z879,(R u37 Z1911 37),Z2833,Z4158⟩,⟨(R u86 Z1112 86),(R (R Z2275 u106 106) u124 124),(R u57 Z3014 57),(R u86 Z1112 86)⟩⟩,⟨⟨Z472,Z1392,(R u121 Z2532 121),Z3663⟩,⟨(R Z699 u94 94),Z1651,Z2685,Z4019⟩,⟨(R u86 Z908 86),Z2048,Z2863,(R u86 Z908 86)⟩,⟨(R u71 Z1174 71),(R u42 Z2335 42),(R u121 Z3136 121),(R u71 Z1174 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R Z1205 u8 8) u22 22) u23 23),(R u42 Z2346 42),(R u121 (R u93 Z3144 93) 121)⟩,⟨(R Z488 u106 106),Z1425,(R (R Z2562 u58 58) u178 178),Z3689⟩,⟨(R u71 Z733 71),Z1657,(R Z2695 u124 124),Z4029⟩,⟨Z945,Z2055,(R (R Z2885 u64 64) u184 184),Z945⟩⟩,⟨⟨Z183,Z1227,Z2388,Z3231⟩,⟨(R (R (R (R (R Z570 u4 4) u11 11) u28 28) u44 44) u140 140),(R (R u93 Z1494 93) u94 94),(R (R (R Z2619 u19 19) u35 35) u179 179),(R u3 Z3923 3)⟩,⟨(R (R Z780 u8 8) u15 15),(R (R (R Z1813 u67 67) u97 97) u103 103),Z2758,Z4073⟩,⟨(R (R (R (R Z995 u4 4) u19 19) u28 28) u148 148),(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170),(R u57 Z2922 57),(R (R (R (R Z995 u4 4) u19 19) u28 28) u148 148)⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2450,Z3293⟩,⟨Z591,(R u93 Z1582 93),Z2647,Z3955⟩,⟨Z804,Z1867,(R u86 Z2795 86),Z4145⟩,⟨(R u93 (R u86 Z1054 86) 93),Z2217,(R u121 Z2944 121),(R u93 (R u86 Z1054 86) 93)⟩⟩,⟨⟨(R u65 Z424 65),Z1372,Z2486,Z3491⟩,⟨Z652,Z1614,Z2663,Z3982⟩,⟨Z894,(R u101 Z1935 101),Z2841,Z4167⟩,⟨(R u86 Z1125 86),(R u101 Z2310 101),(R u121 Z3039 121),(R u86 Z1125 86)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u86 Z1212 86),Z2358,Z3178⟩,⟨Z522,Z1432,Z2568,Z3816⟩,⟨(R u71 Z742 71),(R u42 Z1726 42),Z2700,Z4035⟩,⟨Z952,(R Z2059 u103 103),Z2889,Z952⟩⟩,⟨⟨Z187,(R u57 Z1239 57),Z2411,(R (R Z3235 u64 64) u191 191)⟩,⟨Z575,(R (R u93 Z1498 93) u94 94),Z2630,(R u3 Z3931 3)⟩,⟨Z790,(R (R (R Z1839 u35 35) u44 44) u164 164),(R Z2776 u22 22),Z4078⟩,⟨Z1002,Z2170,(R u57 Z2926 57),Z1002⟩⟩,⟨⟨(R u71 Z362 71),Z1328,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3300⟩,⟨Z595,Z1586,Z2651,Z3960⟩,⟨(R u65 Z845 65),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u86 Z2799 86),Z4149⟩,⟨(R u93 Z1064 93),Z2221,(R u60 (R u57 Z3001 57) 60),(R u93 Z1064 93)⟩⟩,⟨⟨Z440,Z1381,(R u57 Z2493 57),Z3599⟩,⟨Z680,(R (R (R Z1632 u28 28) u64 64) u160 160),(R u60 Z2667 60),Z3992⟩,⟨(R u86 Z901 86),(R u101 Z1939 101),Z2850,(R u86 Z901 86)⟩,⟨(R u71 Z1161 71),(R u101 Z2317 101),Z3105,(R u71 Z1161 71)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u86 Z1219 86),Z2370,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z529,(R Z1444 u124 124),(R Z2589 u122 122),Z3868⟩,⟨(R u71 Z749 71),Z1751,(R u101 Z2729 101),Z4044⟩,⟨(R Z964 u67 67),(R u57 (R u42 Z2067 42) 57),Z2907,(R Z964 u67 67)⟩⟩,⟨⟨Z284,(R u121 Z1271 121),Z2420,Z3257⟩,⟨Z579,Z1516,Z2638,Z3940⟩,⟨Z796,Z1847,Z2784,Z4109⟩,⟨Z1018,(R (R (R (R Z2195 u11 11) u35 35) u44 44) u171 171),(R u121 Z2936 121),Z1018⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z1339 u94 94) u122 122),Z2470,Z3310⟩,⟨Z626,(R u93 Z1591 93),(R u60 Z2655 60),Z3968⟩,⟨(R u65 Z856 65),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2811,Z4154⟩,⟨(R u86 Z1106 86),Z2258,(R u57 Z3011 57),(R u86 Z1106 86)⟩⟩,⟨⟨(R u42 Z459 42),Z1389,(R u121 Z2523 121),Z3613⟩,⟨Z691,Z1642,Z2679,Z3997⟩,⟨Z905,Z2011,(R Z2857 u103 103),Z905⟩,⟨(R u71 Z1169 71),Z2329,(R u57 Z3116 57),(R u71 Z1169 71)⟩⟩⟩,⟨⟨⟨Z179,(R u86 Z1223 86),(R Z2378 u106 106),(R (R Z3207 u94 94) u122 122)⟩,⟨(R Z541 u67 67),(R u93 Z1487 93),Z2594,(R u3 Z3903 3)⟩,⟨Z770,(R (R Z1760 u97 97) u106 106),Z2748,Z4049⟩,⟨(R Z969 u67 67),(R u121 Z2109 121),Z2911,(R Z969 u67 67)⟩⟩,⟨⟨(R u86 Z290 86),(R u121 (R u93 Z1279 93) 121),(R Z2432 u103 103),Z3261⟩,⟨Z586,Z1553,Z2643,Z3948⟩,⟨Z800,Z1854,Z2791,Z4140⟩,⟨Z1022,Z2203,(R u121 Z2940 121),Z1022⟩⟩,⟨⟨Z386,(R (R (R Z1364 u11 11) u28 28) u155 155),Z2482,(R Z3316 u124 124)⟩,⟨(R u93 Z637 93),Z1597,Z2659,Z3976⟩,⟨(R (R (R Z885 u2 2) u17 17) u22 22),(R u37 Z1913 37),Z2834,Z4160⟩,⟨(R u86 Z1115 86),Z2276,(R u57 Z3015 57),(R u86 Z1115 86)⟩⟩,⟨⟨Z477,Z1393,(R Z2537 u97 97),Z3665⟩,⟨(R Z701 u94 94),(R Z1653 u94 94),Z2686,Z4022⟩,⟨(R u86 Z909 86),Z2050,Z2875,(R u86 Z909 86)⟩,⟨(R u71 Z1175 71),Z2339,(R u121 Z3137 121),(R u71 Z1175 71)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2480165 ok2480165)
