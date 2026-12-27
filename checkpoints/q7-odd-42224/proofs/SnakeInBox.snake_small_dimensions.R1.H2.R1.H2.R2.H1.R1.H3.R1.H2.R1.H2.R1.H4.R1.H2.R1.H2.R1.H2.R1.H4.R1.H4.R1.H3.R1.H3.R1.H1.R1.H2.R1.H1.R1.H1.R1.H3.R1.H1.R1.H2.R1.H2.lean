import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2189392 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 3288719403) (lf 123710025212065) (lf 16107536496)) (node (lf 3288604689) (lf 34638710399019) (lf 132507192058031) (lf 131954818023496)) (node (lf 32437673631771) (lf 745549) (lf 3260687) (lf 32437673631771)) (node (lf 8265006124671624773784) (lf 119311441764553) (lf 1884295) (lf 8265006124671624773784))) (node (node (lf 10000375941) (lf 8781505959783715651750) (lf 130857454854310) (lf 2080948)) (node (lf 14295127719955) (lf 106115691372719) (lf 9445818464107210014896) (lf 123159530176596)) (node (lf 1302559) (lf 6241787981) (lf 3326269) (lf 1302559)) (node (lf 95119098552483) (lf 122060556427418) (lf 14362542104) (lf 95119098552483))) (node (node (lf 110511187370117) (lf 132504104607919) (lf 7449976939) (lf 13422362682)) (node (lf 117108525703317) (lf 35738289143840) (lf 140754602934462) (lf 2080998)) (node (lf 1318945) (lf 1695943) (lf 3178833) (lf 1318945)) (node (lf 127005875298467) (lf 139103053766813) (lf 116558702215196) (lf 127005875298467))) (node (node (lf 647185) (lf 104465954168982) (lf 13429788193594314408012) (lf 123158187999296)) (node (lf 7895918115861830975622) (lf 5704851525) (lf 3162371) (lf 7895918115861830975622)) (node (lf 88521357631641) (lf 8855378520966094717072) (lf 3342703) (lf 88521357631641)) (node (lf 1342130966160039970) (lf 140202833862871) (lf 123156577386536) (lf 1342130966160039970)))) (node (node (node (lf 1597573) (lf 7449468971) (lf 141302345474265) (lf 1474618)) (node (lf 9731940489) (lf 34088820228122) (lf 140203773452463) (lf 14228774996)) (node (lf 120407060603027) (lf 1486246157188972620) (lf 3227927) (lf 120407060603027)) (node (lf 2617548835) (lf 123709622493385) (lf 85772107743256) (lf 2617548835))) (node (node (lf 1122439) (lf 62126769446959) (lf 7584161865) (lf 13423263816)) (node (lf 84672462880915) (lf 140200686117023) (lf 2072757) (lf 17047388244)) (node (lf 2080595991) (lf 14832771277) (lf 3350935) (lf 2080595991)) (node (lf 95119098552453) (lf 68725718605909) (lf 138548666662936) (lf 95119098552453))) (node (node (lf 110512261243017) (lf 106114751766673) (lf 16040960235) (lf 1753146)) (node (lf 7822122132367603810436) (lf 141300197744817) (lf 141304359002337) (lf 7822122132367603810436)) (node (lf 53330676293663) (lf 62128917192781) (lf 3342673) (lf 53330676293663)) (node (lf 1384489) (lf 139103322218653) (lf 131951865233436) (lf 1384489))) (node (node (lf 1216014783430770704) (lf 101717107974313) (lf 139104396091597) (lf 17047224384)) (node (lf 18143619751945) (lf 918844288368394372) (lf 3252619) (lf 18143619751945)) (node (lf 123705863954585) (lf 6174711828) (lf 10201653272) (lf 123705863954585)) (node (lf 128654538793122) (lf 140202699579551) (lf 1474732) (lf 128654538793122)))) (node (node (node (lf 1597587) (lf 11879702695) (lf 9445746397715736690848) (lf 1474639)) (node (lf 10805715081) (lf 68723839311901) (lf 62129722499121) (lf 1884239)) (node (lf 86322065875085) (lf 1794255) (lf 3309861) (lf 86322065875085)) (node (lf 11208532131) (lf 977398781112287384) (lf 12215058456) (lf 11208532131))) (node (node (lf 1122313) (lf 62126769446929) (lf 7584161833) (lf 1753270)) (node (lf 46731190542357) (lf 1144019871287591070) (lf 8389492828) (lf 16913186940)) (node (lf 6375858207) (lf 14832738445) (lf 3211591) (lf 6375858207)) (node (lf 1368103) (lf 53332555767837) (lf 12080873500) (lf 1368103))) (node (node (lf 86321394720901) (lf 132504104607913) (lf 1941613) (lf 16912449594)) (node (lf 152834129715218) (lf 1153027620231119024) (lf 141304358772929) (lf 152834129715218)) (node (lf 35736342732817) (lf 101553901283135817486237712) (lf 3318163) (lf 35736342732817)) (node (lf 468396903785332744) (lf 8265136760400524181660) (lf 12080971816) (lf 468396903785332744))) (node (node (lf 1302663) (lf 101717107875993) (lf 1135039063399416012) (lf 1884355)) (node (lf 17593863929864) (lf 8486430125394151096454) (lf 3350935) (lf 17593863929864)) (node (lf 123705863938201) (lf 122610110881991) (lf 1474695) (lf 123705863938201)) (node (lf 130303739076749) (lf 53332690051105) (lf 1597612) (lf 130303739076749)))) (node (node (node (lf 4630585349) (lf 12819226795) (lf 7248609316) (lf 15033860192)) (node (lf 7674638256168252833928) (lf 35738356244527) (lf 508967238012370992) (lf 16913129596)) (node (lf 990879889489084564) (lf 1925339) (lf 3178801) (lf 990879889489084564)) (node (lf 1351717) (lf 51683221266458) (lf 109961363914776) (lf 1351717))) (node (node (lf 9740205143287027277828) (lf 106114751783085) (lf 132506789404841) (lf 16912924796)) (node (lf 99516071190675) (lf 35738356260897) (lf 140754468831452) (lf 138553498501216)) (node (lf 10671579287) (lf 647239) (lf 3244363) (lf 10671579287)) (node (lf 127004935774371) (lf 68725718556701) (lf 13087506460) (lf 127004935774371))) (node (node (lf 95118293049477) (lf 12416622741) (lf 8389533805) (lf 12885549120)) (node (lf 118209782161559) (lf 1153027619828400288) (lf 1157564759124345056) (lf 118209782161559)) (node (lf 53330676293657) (lf 132506252353737) (lf 3309933) (lf 53330676293657)) (node (lf 8560118009301034107016) (lf 53332690034719) (lf 13087604776) (lf 8560118009301034107016))) (node (node (lf 1187857) (lf 106115288604825) (lf 132507192090855) (lf 13422420040)) (node (lf 7969822190145161576596) (lf 468418346611163144) (lf 3244301) (lf 7969822190145161576596)) (node (lf 106113677861009) (lf 118761685827734) (lf 1105999) (lf 106113677861009)) (node (lf 1062946280693907596) (lf 53332622934048) (lf 14228488276) (lf 1062946280693907596))))) (node (node (node (node (lf 1106053) (lf 3288719399) (lf 123710025179345) (lf 16912842876)) (node (lf 5436088337) (lf 34088887476266) (lf 140203907735727) (lf 138551887888456)) (node (lf 50031738707987) (lf 745551) (lf 3293455) (lf 50031738707987)) (node (lf 8265006124671624741008) (lf 123709622509769) (lf 16107233392) (lf 8265006124671624741008))) (node (node (lf 13221601413) (lf 1450033) (lf 130857387475110) (lf 1491002)) (node (lf 10134659219) (lf 106115691372703) (lf 9445818464107209818288) (lf 15436775508)) (node (lf 2214846491) (lf 7315529805) (lf 3244351) (lf 2214846491)) (node (lf 99517145063587) (lf 1810525) (lf 123155503644696) (lf 99517145063587))) (node (node (lf 92919001391241) (lf 106114751766697) (lf 7315742763) (lf 647226)) (node (lf 99516071190661) (lf 35738289045536) (lf 1153061708313116862) (lf 138554572243056)) (node (lf 35736342749213) (lf 1827023) (lf 3211601) (lf 35736342749213)) (node (lf 127005875364007) (lf 123709890928797) (lf 14362574876) (lf 127005875364007))) (node (node (lf 385055) (lf 101167352037526) (lf 139104396091627) (lf 15436611648)) (node (lf 7896026205551422750854) (lf 5704884293) (lf 3187075) (lf 7896026205551422750854)) (node (lf 106113677910173) (lf 1744981) (lf 3252619) (lf 106113677910173)) (node (lf 96218878664867) (lf 140202833862815) (lf 131952670539816) (lf 96218878664867)))) (node (node (node (lf 1204359) (lf 4228243495) (lf 8302034753247350751392) (lf 12886376512)) (node (lf 10805715085) (lf 35738222026781) (lf 8855513644349823500462) (lf 1753167)) (node (lf 119857371898002) (lf 1695949) (lf 3277079) (lf 119857371898002)) (node (lf 2885984291) (lf 123709622493337) (lf 92369177608216) (lf 2885984291))) (node (node (lf 1237127) (lf 35737416572945) (lf 860233) (lf 1491023)) (node (lf 1220629) (lf 140200551833775) (lf 1745077) (lf 15034138720)) (node (lf 6375596059) (lf 14832738501) (lf 3178821) (lf 6375596059)) (node (lf 99517145063557) (lf 68725718605853) (lf 17046896664) (lf 99517145063557))) (node (node (lf 7379454313395251101828) (lf 132504104607917) (lf 15906726059) (lf 15033172026)) (node (lf 7822230218758660702340) (lf 141300197744801) (lf 141304359002305) (lf 7822230218758660702340)) (node (lf 18143888220177) (lf 62128917192777) (lf 3277149) (lf 18143888220177)) (node (lf 26940786663433) (lf 121510330736797) (lf 138548935098396) (lf 26940786663433))) (node (node (lf 1187975) (lf 101717107974297) (lf 139104396091565) (lf 14228676692)) (node (lf 17593863946260) (lf 1630279) (lf 3285391) (lf 17593863946260)) (node (lf 123708011454623) (lf 5704810516) (lf 10470088732) (lf 123708011454623)) (node (lf 95119232770189) (lf 8265145767599913156766) (lf 1491116) (lf 95119232770189)))) (node (node (node (lf 1597603) (lf 12819243183) (lf 9445746396616225063072) (lf 1695924)) (node (lf 14026940553) (lf 1423205656064114716) (lf 508967238281003088) (lf 16107044943)) (node (lf 121506572181645) (lf 1925327) (lf 3211559) (lf 121506572181645)) (node (lf 11476967587) (lf 1008925627771322520) (lf 10201022488) (lf 11476967587))) (node (node (lf 22541666164741) (lf 11216124826914795094032) (lf 62129453998121) (lf 15033876576)) (node (lf 46730922074117) (lf 1144019320927797406) (lf 8389492796) (lf 2080982)) (node (lf 10805829787) (lf 15906480269) (lf 3227975) (lf 10805829787)) (node (lf 25841275035683) (lf 68725987057741) (lf 12215091228) (lf 25841275035683))) (node (node (lf 95117487743109) (lf 132503030800529) (lf 7584194667) (lf 2080826)) (node (lf 100615582834835) (lf 1153027620231119008) (lf 141304224686305) (lf 100615582834835)) (node (lf 53330676293661) (lf 101553901350691461298487312) (lf 3342687) (lf 53330676293661)) (node (lf 468400752277372936) (lf 9298167940976811344028) (lf 12215189544) (lf 468400752277372936))) (node (node (lf 1433735) (lf 106115288703145) (lf 1957999) (lf 16107724912)) (node (lf 84122774184073) (lf 1646665) (lf 3178761) (lf 84122774184073)) (node (lf 106113677893777) (lf 122609976533143) (lf 1491079) (lf 106113677893777)) (node (lf 792728653582860428) (lf 53332689952801) (lf 13423181896) (lf 792728653582860428)))) (node (node (node (lf 4630683653) (lf 16040452267) (lf 6979878948) (lf 1884340)) (node (lf 1204243) (lf 35738356244511) (lf 508966138500743216) (lf 2080847)) (node (lf 990879889489084556) (lf 1053962173398220994) (lf 3309873) (lf 990879889489084556)) (node (lf 2751766563) (lf 14967087323) (lf 10201194520) (lf 2751766563))) (node (node (lf 9740205152083120300036) (lf 132503030849709) (lf 132506789159081) (lf 2080950)) (node (lf 99516339626131) (lf 35738356162593) (lf 140203773386943) (lf 17047486560)) (node (lf 12819095707) (lf 778319) (lf 3260747) (lf 12819095707)) (node (lf 100617059377319) (lf 68725718491165) (lf 109961632350236) (lf 100617059377319))) (node (node (lf 112711552966797) (lf 101167217803412) (lf 7584194637) (lf 13893107776)) (node (lf 100615985488019) (lf 1614019) (lf 1157564759124345024) (lf 100615985488019)) (node (lf 53330676293649) (lf 132505178546321) (lf 3211631) (lf 53330676293649)) (node (lf 1400875) (lf 1576312102422429726) (lf 109962437656616) (lf 1400875))) (node (node (lf 2214731785) (lf 833265998702641304) (lf 140203907735787) (lf 116561655005256)) (node (lf 7969822186296669536392) (lf 468418346611146760) (lf 3162383) (lf 7969822186296669536392)) (node (lf 123705863905425) (lf 999917878962077846) (lf 14228185172) (lf 123705863905425)) (node (lf 1062944631225090188) (lf 53332622835744) (lf 1753260) (lf 1062944631225090188))))) (node (node (node (node (lf 1204357) (lf 4228259887) (lf 123710025113761) (lf 2080940)) (node (lf 5436219409) (lf 34088887476250) (lf 140203773485287) (lf 17047289928)) (node (lf 87421711769747) (lf 876623) (lf 3326223) (lf 87421711769747)) (node (lf 8265006124671490523280) (lf 123709622509721) (lf 16912539772) (lf 8265006124671490523280))) (node (node (lf 11074183301) (lf 35737416622121) (lf 1908841) (lf 12886392896)) (node (lf 10403094675) (lf 140200686117047) (lf 9445818464106941382832) (lf 131955623329876)) (node (lf 2214846487) (lf 6241755205) (lf 3277119) (lf 2214846487)) (node (lf 99517413499043) (lf 53332555817045) (lf 15436283928) (lf 99517413499043))) (node (node (lf 110511187435657) (lf 97318390276241) (lf 7449960491) (lf 1695802)) (node (lf 99516339626117) (lf 35738154827808) (lf 140203706269886) (lf 17047617648)) (node (lf 35736342749209) (lf 1958095) (lf 3244369) (lf 35736342749209)) (node (lf 6715398561535624495238) (lf 139103322218701) (lf 123155772080156) (lf 6715398561535624495238))) (node (node (lf 647199) (lf 104465886920854) (lf 132507057873069) (lf 131954281152576)) (node (lf 1253401) (lf 5704818693) (lf 3195139) (lf 1253401)) (node (lf 123705863954589) (lf 51132995510293) (lf 3187075) (lf 123705863954589)) (node (lf 129204361732267) (lf 140202699612375) (lf 138549740404776) (lf 129204361732267)))) (node (node (node (lf 1335431) (lf 7449468967) (lf 9445746397716005191840) (lf 1597620)) (node (lf 11879456909) (lf 68723839311931) (lf 1974385) (lf 15033172047)) (node (lf 1286173) (lf 1794253) (lf 3178785) (lf 1286173)) (node (lf 2886000675) (lf 119311307448473) (lf 11543969816) (lf 2886000675))) (node (node (lf 1368199) (lf 62126769446953) (lf 860201) (lf 1695926)) (node (lf 46730922074131) (lf 140200551833759) (lf 2072701) (lf 1884374)) (node (lf 4228112407) (lf 13758931085) (lf 3195205) (lf 4228112407)) (node (lf 99517413499013) (lf 53332555767885) (lf 92369446043676) (lf 99517413499013))) (node (node (lf 1155085) (lf 132503030833297) (lf 16040943787) (lf 1884218)) (node (lf 1237015) (lf 141300197695649) (lf 141304358904033) (lf 1237015)) (node (lf 35736342732825) (lf 62128917192721) (lf 3211615) (lf 35736342732825)) (node (lf 26940786647049) (lf 139103053652125) (lf 17046929436) (lf 26940786647049))) (node (node (lf 1302673) (lf 106115288719529) (lf 132507057627309) (lf 1753283)) (node (lf 13745371906056) (lf 21878128711) (lf 3293443) (lf 13745371906056)) (node (lf 88521223381137) (lf 50583239688212) (lf 11275395112) (lf 88521223381137)) (node (lf 97318390243469) (lf 1843297) (lf 1409082) (lf 97318390243469)))) (node (node (node (lf 873787397950718084) (lf 16040468655) (lf 7315431461) (lf 14228553812)) (node (lf 11879587985) (lf 1423205656265465884) (lf 508967238281003056) (lf 16107823216)) (node (lf 720662262378037388) (lf 1794243) (lf 3227943) (lf 720662262378037388)) (node (lf 11476983971) (lf 1794139) (lf 105563317338136) (lf 11476983971))) (node (node (lf 22541666230281) (lf 11216124835161333678096) (lf 7047028777) (lf 1884342)) (node (lf 10182728842672787832836) (lf 1581121) (lf 8389361724) (lf 15436873824)) (node (lf 10805829783) (lf 1695823) (lf 3162443) (lf 10805829783)) (node (lf 161631296610338) (lf 68725987057693) (lf 10469457948) (lf 161631296610338))) (node (node (lf 95118293082253) (lf 132504104607889) (lf 68727060930667) (lf 13087801408)) (node (lf 118207768879251) (lf 1153027620231053472) (lf 141304224686273) (lf 118207768879251)) (node (lf 35736342700049) (lf 132506252353741) (lf 3178861) (lf 35736342700049)) (node (lf 468400752277356552) (lf 9298167940976408625308) (lf 11274764328) (lf 468400752277356552))) (node (node (lf 1433759) (lf 106115288703129) (lf 62129856929839) (lf 16913031292)) (node (lf 6789122479188201341064) (lf 468418346611163204) (lf 3211529) (lf 6789122479188201341064)) (node (lf 123705863938193) (lf 122060287959238) (lf 1105978) (lf 123705863938193)) (node (lf 1062946280693907620) (lf 53332555735073) (lf 1409103) (lf 1062946280693907620)))) (node (node (node (lf 10000343173) (lf 12819226791) (lf 59380607778852) (lf 16107602032)) (node (lf 1812111379) (lf 1432179870104141854) (lf 141303419363565) (lf 2080975)) (node (lf 990878240020267148) (lf 1679437) (lf 3326257) (lf 990878240020267148)) (node (lf 2751766533) (lf 14832853147) (lf 13892780056) (lf 2751766533))) (node (node (lf 92918464454789) (lf 106114751783081) (lf 131957033337000) (lf 12885426234)) (node (lf 86321931657349) (lf 35738221944865) (lf 140754603065566) (lf 16108011632)) (node (lf 12819095703) (lf 909391) (lf 3293515) (lf 12819095703)) (node (lf 127005875314855) (lf 105181121531399715726917660) (lf 10469629980) (lf 127005875314855))) (node (node (lf 918828891648401540) (lf 855785096552431766) (lf 68727060930637) (lf 116561118134336)) (node (lf 118209782145171) (lf 1630403) (lf 1157564759124213952) (lf 118209782145171)) (node (lf 87046200935750735069642768) (lf 132506252353681) (lf 3285391) (lf 87046200935750735069642768)) (node (lf 32438747488291) (lf 123710025195735) (lf 13892911144) (lf 32438747488291))) (node (node (lf 3288473609) (lf 864792845495894168) (lf 132507192090799) (lf 14362935368)) (node (lf 7969822190145161560200) (lf 114912455598217) (lf 3211535) (lf 7969822190145161560200)) (node (lf 123708011454617) (lf 122060220711062) (lf 1753223) (lf 123708011454617)) (node (lf 1062946280693858444) (lf 53332488618016) (lf 15033794656) (lf 1062946280693858444))))) (node (node (node (node (lf 1335429) (lf 7449485359) (lf 141302345490593) (lf 1491124)) (node (lf 2951695242168969035784) (lf 32989308600346) (lf 140203773485231) (lf 14227767375)) (node (lf 120407194837147) (lf 876635) (lf 3277077) (lf 120407194837147)) (node (lf 1335331) (lf 119311441666201) (lf 2080903) (lf 1335331))) (node (node (lf 7231862348606289805445) (lf 62125695688745) (lf 925801) (lf 1597622)) (node (lf 10403111059) (lf 140200686117039) (lf 2072789) (lf 138552693194836)) (node (lf 4228128799) (lf 7315628109) (lf 3309887) (lf 4228128799)) (node (lf 99517413531813) (lf 68725987057755) (lf 131951596797976) (lf 99517413531813))) (node (node (lf 110512261177481) (lf 132503030833321) (lf 60480388161578) (lf 14227767354)) (node (lf 117110136348821) (lf 106115691389089) (lf 141304359002353) (lf 17047715964)) (node (lf 53328528793625) (lf 1712209) (lf 3293521) (lf 53328528793625)) (node (lf 8486285992611741450374) (lf 123709890863261) (lf 15436316700) (lf 8486285992611741450374))) (node (node (lf 647215) (lf 106115288719541) (lf 139104127639725) (lf 138551351017536)) (node (lf 18143619768329) (lf 11953868503918762827780) (lf 3227907) (lf 18143619768329)) (node (lf 106113677910169) (lf 6174711876) (lf 3219847) (lf 106113677910169)) (node (lf 129204227498147) (lf 140202699612319) (lf 17047027752) (lf 129204227498147)))) (node (node (node (lf 1335443) (lf 7449600047) (lf 9445746397716005126304) (lf 13423247432)) (node (lf 14026940557) (lf 68723570860061) (lf 62129856716849) (lf 15034081376)) (node (lf 3394345040695296950284) (lf 1925325) (lf 3211553) (lf 3394345040695296950284)) (node (lf 23092294615075) (lf 123709622395033) (lf 12080840728) (lf 23092294615075))) (node (node (lf 1630343) (lf 62125695639569) (lf 7047028777) (lf 14228570196)) (node (lf 46731190509587) (lf 864796144030826654) (lf 68726792364093) (lf 16107880560)) (node (lf 6375596055) (lf 15906611405) (lf 3227973) (lf 6375596055)) (node (lf 810740302977712260) (lf 68725987057749) (lf 11544002588) (lf 810740302977712260))) (node (node (lf 1207006482650996740) (lf 106114751733905) (lf 130857723322538) (lf 16107044922)) (node (lf 17044108140563) (lf 869299194036617376) (lf 141304358904001) (lf 17044108140563)) (node (lf 53328528777241) (lf 101553310987325458780586000) (lf 3277151) (lf 53328528777241)) (node (lf 468400752277372964) (lf 9298167940976811344076) (lf 11544100904) (lf 468400752277372964))) (node (node (lf 1433745) (lf 106115288719513) (lf 139104127393965) (lf 15033983072)) (node (lf 17593863946248) (lf 127008023060679) (lf 3326211) (lf 17593863946248)) (node (lf 106113677893785) (lf 990910679573102740) (lf 1409159) (lf 106113677893785)) (node (lf 130304007577741) (lf 53332690051153) (lf 12886310976) (lf 130304007577741)))) (node (node (node (lf 2483101701) (lf 11745452199) (lf 7248609348) (lf 1753268)) (node (lf 14027071633) (lf 1564735) (lf 4169459615997977296944) (lf 16912449615)) (node (lf 8117288054694580748428) (lf 1925315) (lf 3309867) (lf 8117288054694580748428)) (node (lf 93469629776035) (lf 6376104027) (lf 13087473688) (lf 93469629776035))) (node (node (lf 40134926082057) (lf 97318524526761) (lf 132506789404873) (lf 16107618416)) (node (lf 86321931657363) (lf 35738356260913) (lf 68726725247036) (lf 131956428636256)) (node (lf 12819112095) (lf 663631) (lf 3195211) (lf 12819112095)) (node (lf 100616656707747) (lf 68725718556749) (lf 105563585773596) (lf 100616656707747))) (node (node (lf 112710479126669) (lf 12416622757) (lf 8389501035) (lf 109964048269376)) (node (lf 100615985504407) (lf 9445602264933327044768) (lf 141303419248833) (lf 100615985504407)) (node (lf 53328528744465) (lf 132505178579089) (lf 3195245) (lf 53328528744465)) (node (lf 6789194545579406164104) (lf 1826911) (lf 105564391079976) (lf 6789194545579406164104))) (node (node (lf 927837191354318982) (lf 101716973658265) (lf 1648378493627121710) (lf 2080963)) (node (lf 7969714099905612644488) (lf 468414498119122952) (lf 3326217) (lf 7969714099905612644488)) (node (lf 123708011454621) (lf 122060287959190) (lf 12886007872) (lf 123708011454621)) (node (lf 8707655931444491223180) (lf 53332622934096) (lf 1695916) (lf 8707655931444491223180)))) (node (node (node (lf 11074084997) (lf 16040583343) (lf 130857454854342) (lf 16912908412)) (node (lf 1812127763) (lf 1432179320012783646) (lf 141303419363505) (lf 14363033684)) (node (lf 990879889489035404) (lf 5436448837) (lf 3178813) (lf 990879889489035404)) (node (lf 1315073083908046852) (lf 14967070875) (lf 116558433779736) (lf 1315073083908046852))) (node (node (lf 92919001325701) (lf 132503030849705) (lf 1925227) (lf 1597498)) (node (lf 99516339658901) (lf 35738289143856) (lf 140754603065534) (lf 16913318012)) (node (lf 14966841503) (lf 1712335) (lf 3342667) (lf 14966841503)) (node (lf 100617059360931) (lf 123709890977949) (lf 13892812828) (lf 100617059360931))) (node (node (lf 253969) (lf 104465954168998) (lf 8389501005) (lf 14362869824)) (node (lf 118209782210711) (lf 1613893) (lf 1157563658807279808) (lf 118209782210711)) (node (lf 87046201075363972919820304) (lf 8855446076609906966728) (lf 3309935) (lf 87046201075363972919820304)) (node (lf 58827831861283) (lf 140202833862875) (lf 116559507521576) (lf 58827831861283))) (node (node (lf 5435957257) (lf 864792845361676440) (lf 140203907735783) (lf 123158724870216)) (node (lf 1269787) (lf 647245) (lf 3244303) (lf 1269787)) (node (lf 123708011454609) (lf 123709622509781) (lf 15033491552) (lf 123708011454609)) (node (lf 1433647) (lf 123710025212113) (lf 1884332) (lf 1433647))))))
set_option maxRecDepth 524288 in
private def p2189392 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x14b22eec5dd0fc11f8e0d6825a8fc30024009801106811e5622887948fbf0a8c12047dd86a20fea3edc45308311f661d283688faf114c24a457f801215fa3eac2d905a60a8c3b047d383621f4606682648ce3196c33846278012189a3e7c35109c615023e6c73b023519ce30986728f97097c131813d014603823e4c2e105f51f1e3168013001200442b3475781621d5a0e3c21d038d1f161d283ad0a7d1f0e23984948f830d1c207442f885e1efe170841a8cab002432a47bd868e126a39ac46b09711c4e01a815701e119de01b843303a919d601981d08ce7004c00880090ac519c6009801100121592337c3490de919b608f811b0176042a335c22d0585195600980110df5189e00980110a79183601b87348aff004c2bf45f187ae0fe22ecc42d0bc1038e09c80a701c516e611484550de9165e242844e8b03090c13c82ce8aff00442ab40158b0600522b7c57f0be115b62c285d88ad715a42cb45678ae616e22b2c5770acd158e2b885648aaf15ec33545518afa158a2a3c5810aad14f62b585508a53161c2a343418ada14f218dc56f0a510b7601782dc85e30d0417842ed86720bb2009c01306350026004831a8023004418d40158ce600522f8c66f0029176633a80148b2f165c00a45b98c4e00522b3c6550029159630680148ac719b400a45578ce200522a8c5b90029151e33b80148a7b176400a45298be2005218ac31500290b7616e801489df14a427745218a52148228ec5290a3913de29484f68613154418440698aa201a2000c551000114de2a885468a2b158c28a45098ac61422299c5630a6514b62b3853689cb159c27245038ace155a27fc5670a5913ee2b284fa861314f418440698a0601a227dc4fb00d113b627f8068800313b400044ef89de000231fc2710e25122e322863e86a30cdc1a84477867a11da1edc33b07b50d3e19b834e86a70cdc1a94215868a0852025c02900950d8619f836086bf0cfc1af40e180560382071c02b01c5071e01681c685d30d1424541c5805a071216dc2db05d10fae1a183ea85e30b74178455d8e2a13441f184c30aba103a3ddc2a5099e0b5a3dcc4d107c21032280c50100d11ede24c80cb88e61312052c2a105461e1402a811b023e0294065810b000e009418c87b689cb139400047b783d207ca01ec03d03ad1ed60f381f48f670f5c26247b185c20bd2109c09504251ebe1d784b48f5b037413047ab849a08ec03b47a988fa113a1adc04506b51e9e0f381968f4b037c13047a3805600b4132477f8c8a1dfa3d0c47b097d1e7e22c84b086530ca419784a28f3b09541ae84a28f37015437047998e7603da3cbc4cf08fe12823cac4730925143603484fb0aca1432159c06f00da0aca372c485097d15761a3847309310dee177837a8a031574280435b86b61b92376c46d094518fe31f86ed0b691e4e21b847f09491e4623d846509451e3e38a807704720b523c6c2ef06e91e2e1d184b48e27098412f80d70e251e2606980f48f0f06ec12f478585460a8403b4703849e1c0a3c1c2ab055a01da3c0c04301310f5601881d087a70f5418683d28eff15d403b44e18aca1384000452f8ac614ba3bec4ab0c151dee3b4865c8ef311fc20f477784e6096a3bac2910ee70ed425a453f8a7e0c223b8c4ab0d511dbe25486208e0b098c130821d0e09007e00f825a8edb1aa425586208ed712a43634769875e12c23aac4510ea91d9e170836a8ecb0bbc20f4763836e1bca3b0c249047201da27ec4fd00d107ee02d81fa8ebf0d443aec0690a82159427d46ef85161bba3adc1bd04bd1d660a982c48eaf0ec41b4475583fa18123a3c0b10e8d1d4e1a583fc8db3069c30245398a720c2229ac3090db214d23a8c15901d51d3e08e873b814e1cea3a6c3b10e970b841b6474981b209823a3c14f0e8b00dc078474382de047a3a0c05b023d14ee0db825e89d70c24275853a8e7f016c0fe473d842e06540f4473b8272042a39cc03701d91cde06680ea8e6b10cc1a582f88e670364131452580d20a7c280855d0a491cc622c84b28e5f04fc03b472d82820b0211fc23f00ed090612a824100ed1c2e1ad8076842b025410a807689c7138c29a8308830b03643854181830201b40c2472b8882105a394c28d0ba91c9e177837c8e4b12a42c745378a6e0c22391c4a90ccd1c8614685b483c30784143471f89921c761f084c08e3706840cb47198956177a38bc4ab0b3d1c5615382a900ed1c4e0dd80768e23069c12381d88e1f0ab4130470d890601da385c2ef06f11c260db82628e0f0a9425f421384261c1609b80768e0708f403b47018486069c13981d68dff1bfc12182470cc91bfe2f782510c0119ae33580148dfb15ec34480768df718fc2ba80148df309d413b85d68def12a425586a68deb01a418484fd0ace14da379c25f04c604f407046f18762054c1fc46ef829a0b12376c3c7077e0c6a375c3b909691ba60bc82d88dcf01a401d84fb0aca13ca282c3a3096113c603484f10a091b9602a80988dc7092c16a46e183fa07e40c981e88dbf056416046dd86ba103a36dc05503f91b66271855508c11b5e0a982c089d309cc16844e7800213a427346d580020c2427385630a711b4e14684b2846701a411984fb0aca1462368c17502ca01da367c17705a91b3624184be8d970b841b34317862e0052364c4270d79) (q (ReplayFast.packedGroup 6 0x126424d8683088200dc2af81d2850f1a5c31c861f0c060dac16f86bf100e08b437785cb1006056426d87d90ea219ac078850109fa040406682970062142c0cc826501a2070404d856d018a0164013404f885a013a0c4c1d50312074a027c0870d4e194402786c3050e199c26786c6850f16a41438513015602c42e5811901fe047c09086c30b0a1a6414d83330446180c0edc05503b601da110c2e305c20d9440441db8b0a1a6414486c70c721afc0ed87830906070c110451380be1b0c34b86c7099a133c35c8667028e1f6440b87510fd220ac3a280f102520fe41fd803306421ffa199c29b028a0b0a143c5a906660a1c05580b1015a02cc2e58119023e172c36185850d321a5c3638639099e199c11582250c0613ec276805500b21554273878303360ef420c84f98836077c22dc2e308c10cce36185a9050e0ccc05585a90162172c08c811f016602b422d44db82b21fe222dc6970d8e18e4267866702b20b14161829705320a043018059077a139c27284ed0a2600d40da81d2877b061c0cd818f0ada06c40538264850f1b0c14383338d72133436342878e260a1a14ac683086e1d92143c7d90d861a5c19286c7052a133c333404f810e187c043804f0c050a0e23a849481cf1f4c0e9404f810e16a435380e70cce013c36386990b0a04843b084d1077a1ae40a380eb015602c42e587d1023d013e36386670ca21a5c26886b9009e089c11784fb0a0213b427e851f0a9e0a0c05580b1015a02cc2e584e70232066c07f810108320e94248828701d20ff2141c7d902020ccc0ce87570505013e26886b90b0a1a6402784db072a0e943ec88270eae02ac2e58119023e03fc02a83990e2a0f5c26284850d7d0cce296810f87b61fb2080c7db0fc2116c296404f863a0c3424686510d2e0fb426c8677021e136c228833300c6017c09081470ab620ac0ce819b09ce13e4027866d0202172a33bc7d90eae02ac3a085ca821f12342c2869907da136426d8121028e1d8433b81990fee07f42e5804d020302c41d88101021d20ae05680cf01d5156e3ed84950fc2156c23b47f78d3216140908761033207f43e8c0550e2a0b3c39dc2670c71136e26d8677839e06c431c854b84ce0a9412f44db8d2e06740cd882b09360d3434b849509360d2440880ad06d20fd407583bd8c720334183c26702070a9413040e7810e16a432886a7045a1bbc2e5848d056a137c1f684db10061a5c3fb80e7087e0c1c3ed8827077a016c1f1866c81cf123415a84df07da19442d48803045a1a5c0818677039e075401a80e70a95040e34b85a90ca2200c24682b509be136c11686ef0fee172c1f685850d3206640ce819b105a040c20a836b015602b412d811f0232139c13e80550e761e0c13281b103a600d407487f909d9040e401822d0d2e125424d810303a606c42af87eb02aa0a5c07787d10c71040e1808037006a0d3c2a2854109ce13ec081829904120a22416c48d056a137c1f684db0d2e0ef41f086b08fef0fb4116839507be1fdc1dec19d03360ef4415c45b08a6105429f84ef015a0daa1dec22d092a11cc26282970fd60b0c1de80ad01d2139c0e9820d09d9039e1838301045a19dc0e781d5006600d42af8499069e15142a084fb053206cc161880f09ce039c08180a08abf0834034855f08ed1d763ae834e8fef1f6c33b81cf03aa00d42a5c54b08b614b42a184fd069e1fda2a5c4950fc2083427e43bd892a126c2a583bd06d1209e34c8013001200442b64087810e1f0a2bfc6890afd1f0e37b8614810f1c9404387c30952209c25c482986aa103a0a5c035029603c2412c82509711ee61c187b8904f1874412c46b0bd1208e116881f82b20b123e1c4a9086212e422886210f862094305881f08e6208c24a482588a208b424d8619068e103c1ef88218bd211bc23386728f8718843e1860b1042208e11182d905aa0a9413d482188621f0c3058621092a11cc40fc7070c0d1f0e218822d0f860564310866b103b0a5c25f4087810e205240dc19b0831206605d80c50df5205e0a3812d01d5201e01a8806902b12a43044087810e1c9236bc28b0dad005e0e7801703a5204e14587589023139427384fd08ea14e2043c4a9010d203e0ea80e90585203601b81d090170f641fc480986a20ff2403c15501e1201619b833d0931200e14d81450cd5152e190831f06d90ef61de854b0a0211d427547fb806603c214ac1590e8a1fec27d85010a82153c1a883db07f50a0e27d806909fa147c293829d0fb6114c0cd84e5052a0a0c1428445013e12540e680ec9003089c24c849b041a10540e747ff86a215142a184e70a5a1ff60ef82888ff708943fcc29905850cee19b833b07f507760ee81b3031d1fde10684988fdb0d241d683f6864b0da4192836a831b063411a81ce810f1fdc05580b1015a02cc30886210fda16c426584c9098e09fc30c861d02b208b408f81190bd20b0c0268059052e0a6414d80870c0e13f427281870ac6029c13047f78fda0ad413f86210992131c30c861d02b208b407580cd05860a5c13086068feb05143f9c29b05811fc61128299057d1fbe3f78669098e19923f7c4cb09aa1b123f6c6210996182a3f5c22b02aa0b0a3f4c145025e03aa1cbc39706d11f9e0ab8086850f07440c68295050d1f96286815e810f00d4117834d010d1f863ed841d05c6) (ReplayFast.packedGroup 6 0x1f441db83a90de9088604383af07720be422c829d0442196c2bb86650b6e19842f7823b01560d9423a81990835088625787d10fe21fd41b083b70752115c1104361895e1f443f887f506c20edc1d483b908b2115c1c880ab06ca1bd419b8339066a15e434985bd05ea11d408f867903da0d643c9869088eb047c02a825b04fa1e0c26084bf09060a521c8c6f507221a4a1dec47f050d0e461b582e10cf20d641de868a86c30edc1d483af0d1a115c37a42f9810e0a7425984b1051a0a3c1d785ef0b6e198405084750cca19a411dc5770cb60be411d834706b20d8432b423b881e1e4411d829485f317c4207840d068e0d641c88657006e1ce417c80cd05d60df22f8c3df07c619c402d866c88eb12cc14684b101420ebc1478740853b0a74304829d0c8e021c23a85f108b2193c26786528be312c41d7864b09a2194a23ac475053a191c04385f108b2193c2fa84b48be311d4228829d0c7a164c3238087052212bc2da85ed08b2115c22f864f06d202ac08f811900aa17c413e825b03d606942a4855d020a1ea43bf45f18156047c02d811901fe015432380b3015a18f427781870a921574082877f08fa194c3228575099a1e0c32584c502b217c2277c6430c8a15d4277853f072a19541cc83d70ca611ec3c184c488eb0a74043864708ea193c25885f5875e192c26686528abb206437d8059023d15263228819023e046402c805b0df6042432a4475895a123426f84b10bea0ea42c9863d07da190c11684950a26206c23a80ad06ca13bc395853e88eb206c1168513092a126c40387670aba0d3c07585430a920514296847509e10a76043829d0b3e1f4c3a844db89b60b3a3efc2e5033a106a3e9c7d30b4e133c2d547d388b212c41d785a309a216aa3a8c595051a12d41d785a30a3e169c26685aa8a3f156c2ca429d810e0a7430a851f0ea212d430e83af0c32133431047518a3e0c1c30e84cf0c41147e22c851e8e970344077451f8a3e12c41d7861909a2188228fc51f0c150c1e146860a853b021c183829d0d4a1d2c26786a88e971a1c32e828d0fe21fd43e884b3096a13c4193874b0a7e0e9c35084cd0d511d2e32e828d0a4f115c259429d853a1d2c29384b489bb135c26e474b8e9612bc1b480ab051e160c26785878c76161c34e85cd0c0a19dc08f45838156160c34a85c90c02047c33b86368e9712c4293c3af0a4e135c26886c48a4f1adc26ec4cf0d750a763a88665053a1f7c25a429d8cca12b414785ef0b6e1f84257845708be1f4c22885770cb6196433283ed09ba1534055811f0232015402c805b01fe149c03b81ff053a00d40ab83fd010a0754389c41506cd0a762a680b3015a0a740a383f907fa04bc1ec80ef0a5a00dc2a183508a4f041c08286710aca11ec0f3844e853b13f403484e50a36149c0cd829d031a0a222a6c7d90e261d2c29685430a9a0d441fe83f7028e0f6a3f0c66509621f7e1d787d38cc213343344751851a1fc425984b5075e0c9c1d484570fea1d4437a87d184561f260aa82c48ea31a3434984cd0d350c1e043855b0ea21cc432e828f0b820c1c055811f0d1215ec2fc85c1015618bc33bc05504ce1e1433b47b9806e0bda3c7c3d7089a1312183c65d060e1a8426886a8888b0b3c3d28760860f116432e8687091a12b41f684d90e2612c41d983a7088a0c1c0a383f50dea089c24d444590361c4c32e86870fb6067420b8307028e0fd4249849b1002111440881cd00d203b4293809f053a0a22183c0eb019a0c1c31747518ea21cc22b7c5c5017603142b747518dde1d4422c80a109611d4614784590bea12c40af83a90066020a3a0c5f50cb2116404184b1075200ca377c3af0f3d19de12d81ed059d17d61db855f88ba12c2287c6310c7618cc3dc8628825b04b409482888067206c0198227045e1f94092855f01d9020e22c84b1075e0ea41db808302bf0cdc19e84928107020c050c365082d020e40d85f48067126c24a808302be0494091873901da0d3c01985450142139a0afc15f0fca143c23a852c8beb1d1407580f1006600d42ae855f839a10622aec49b092a0d3c2a285430a82139c29680cf08ea13ea2adc28d0e61147e146822d10060b140aa87f1096612d422e84550752201437a42218bea1bd2043c04d009f179425485d0809b10b40278087009a088226dc6db0f090cce13382d90fbe0b4a110c66704421b1a0edc2a503b50a062ae878e844318e415286390c3e076e13382d2809b021c2d486a7009e16143288699009a0a0405580b10b960884090829b0666088c3018119023e03fc0ed422184421b1a073c0e701dd08862d480b3015a12342c286990d2e1ac431c86bf08fe0a1c35c815909b608ac11284fb09da1504273819b0442106a26dc81d05850ef61f0840e8503021c353804f009a0a042d44361806e1f2214ac3e307be01dc02a866c8503161434c86c70d6218e435f847f05021d140ac86b9050f0f8436e878309850a06363847f052a1ac2026c5a90ca21b0c11686ef0b960a1c05580ad0166046408f86390d621b1c02686c3045a1bbc2e585850d32180c02d805500b21e0c14086b907c2103c206838306c10a0611688030d2e1f9c0ac882309b619ac14084ed077a139a143c5a90ca20a1c3614513806606740ea42878d8e201c11688030d2e1ac414386b907c2103c20683470706))) (q (q (ReplayFast.packedGroup 6 0x64e2f582cd03251b3e05d81a50acd0b362358639050f11442824193850e092c08981f903fa064c2b380bb0c0d0a1e0628606804b009431c8007000a04342f58607049606b402c828703fa07cc376825b08a2086436782cd0a0a047a367c5eb04961b3c31984b1075e0796255862e804b009423585ea804b135400285730c5a12e43fc83c10f8e17ac125805903f207f40f280250b7a0454371813b0215142e280850b01a1205622f83b3096d1436137826082bb14340ae4811834a06b42b6480788da1194413453f884e12621c8c00d0721111e118853e868b0cdc2234307868a0c1a098c33b026113be19b84ee88eb09b423a4391801e0e42026c1c900991c163f08704830b0e1c0c24763801a1d8a3b9c28f0ee517d623685f4807b091401e46cd899e1b32348c4370d21048e06381228cab135439a42f18c8a1952017c02f05e1201634e80090d3a004c0088528888f1244223480388ce12e201ec1a90079200602d86e088eb1fdc23a87848de71f8437947ff8f0a1e9403b47f9879a12e23fbc2d105a608f42de474d81621d323b1c00f0ec51fb6131813d04bd1f9e16c82d1054e16f23f2c3bf07411f86015802d04c51f4e0dd82ab04bd07660d481d881c3029c070470f81b61c3a366c2a70d991ee61a283430979011e02381d8888f13bc247844681c304e407047b587be13023d4c47908451e6e0e08262835f001400781ae8c4f16fc3134793845a0afa3a8c653051e17323a5c219043a065a18ac3150aa20b74015837c8e8311943da472b899e0a94168470d837a098a385c0d304c514ae22c84b687570eac25a44e189c214ac17344ed81fa04d407d4131840a0ff41fc8085026213b228ac51509d91bb60fe81f308ca07a22dec1730b791a4623c87648cdf193432486230ca6109c327847f084a1d942108641037a10d42ea45f5848e1cfa2f8c8150ca116f60b180768b7312ac323433184e6182202ec119022a0cc402e45498f26166c3854215854a0b4c1688549042916761f084cd0979166e23f84bd027e12fa083c1070741161e06b870e8b07091c25044eb89d6153c1ed457b82b215e61d783f88aeb115c0cd86d48ad302b405984e48abb0e9c25a454d8456056c1624549826a098228ec17302c61e1428e445588aa12ca29fc5b90965147e22581e88a3b1d84168451386960fea287c0310446075a277c34d0cdd10ce1a58433093111f60ac82c288eb05cc1dec24f05b10e46134876286c306ac0d186fa84a70a34304423f84a608fa19ac26b04c50c9e12683570dd90c1e10f824b0e2a0be623d879a853b092c16c4295875212d211dc5c7018a08ea143c5b3018a159a019c42d00650a1614b84c2850719fc17786aa8477171c05d8546814b05641d783fd06ce0c7c1a8403380660294304418d84921b6a052c0330bda00cc0438647014a12d41d7864b0772194c11d87310c9d0296019829d014a17b43228575031a188a140c055023d076e1dc879e814b00cc052864f010e18f41488647053a076c32580330bda194c11dc0330b6a0a7431186450aea08ec40c8549023e11ec02a8783097d08ee322857504761b743c184c08477003c322857507c20f8c14a80e1055606fc13241db8c7a17b414885b50b2619142ba8159075e0ff425883470646114422b8369015602b4059811f0232016c02a80ff03b615242ae81050efe1eac23e84a283b7061c0d284ef04fa096a052c08708b200cc323863d045a126c1a3829d010e12c41d7864b081e017e325865307c21922019c0330b1e00cc02f861481430b4c16c82490e29017e04381dd053a00cc02f85e90ae2184c2d880a10c3a092c16a82d9014a09ea050c6070bd215c430981dd0b621bbc30c8621054a0284367405f8c2a0c1c25a84b30c220d843054033810e0a74019805f0b3a15a42c6818d0b210496092812f07f1028611182490501017e2cf8595051a12d41db83a9075e12cc28f85a708ae017c2cd85a30fe21bd403c822b058a0afc03d829703a616ac0d885910b3a15a413285a1050e037c386405f853602841604033853a00cc02f86890af617e4317818d84ce1f5202fc033053a021c32e855b0cba0a3435287f50fa21fc4259805f0969048e06280bb0aad017e343832708ae1bd41d386a10af61a24354869f0c5e0ef43514033810e0a7402f803308b20774019845103b602ac091818d0b0508861068207039d06362c38367031a18d417086290bd611fc21b824b0941048e22f8457075e0ea41b28123066a15e434983330c55048e055852d0a62048a0eec28f0dd5076e1b483af03b9048e2c382ed03b61ee428740a182460a12019c4b1075e00cc05081dd8ece143c0c6c26703b60b64302824b0d8900ce15a80328107089c141403382be12c41db83a9075e12cc1478083014200ca02fc087053a0be422c8221096a0a3414786650b6e17bc22b845f00be0e541b480ab023e046402d80ff0ce20e641eb8669010311ec25e405f8cb214e428481dd031a017c01a823b015a02cc273818901021d2a11dc03506da03c420a808103a9063632c853f0a3a14e42f782350a2608ec05580ad023e0464273805901fe061c0cd818d031e0a242b281b1052e029c13286248477199432c86690a9a08ec33041dd86d202b405984e703360772110c08705f20884334869b095e0d8622b87f50fe2) (ReplayFast.packedGroup 6 0x15423686e08683173c1a0826904b512de14a85270dea0edc22f84b686230edc188457590fe106c2ba84168f3b000c02c81ad0f3921f643e861c8e230a4430f443b84ee10ec388487d89a621f243fc3a906cd21f62d883c9104921ee254861c90f3002c001856a8e230124388474984d61d2243bc015034a180204fc09f01d521d627d854106a50bde40886028357105417b4151845605420d1c1ab0345036635880d90b5104a6094809f0a151d6e134875a8e1b09a4386486b84d2098240bc383005d111625485b086f7185c30d860f01b20dea082c33702090cee19d881684bb09742224865852221aa29ac3370a69068600681a08cef133c33b480784d62192397c27508390cb6235880680470cb40114217842e1cba439c43103a50d3e24a849906460d3a438c02b01be01da0a8c151058921be0a680b101d521b61458650872f1fa41cb86f486170554185486b851a1ffc41a884b0b6921a60c4856890cf0a343274855876e2152431c0bf1046172242cc2e1085310a420b445b828a218a221c41b0886116a3b2c3c508de12e23aec7650d0508fe2e580bb10b1041601a80370eb9036e06d81050151011e21d823f008e01da0d1c1a30ad9173e2e781a7034606ac18d45cf8b9e06b40d2834090cb034c130486382aa13f2430c4a90b51216642c85ca90bf18e413485e490bb213c1b647fb81661fea42dc0dd06ed2166062856c90af115c258485588be12c2429c0bb018a0052172c36505ca1b9c0784349875a0d241fe450f81e2143c161484984ee0a442e688490c09214605c80c30a5113b630c8277017e21342fe4045817e01142768076909f02ac12d484d834e096a425c2771093069c20e48478952185a422c4ab0ba1210e255861e8a6b0c8c29a484181861f8a01cc3650835005e00b8038907f0a34311483d8956186241dc6671073077431e472b8952182a16dc1490e55008e01182da906f12a430c47298bca0e7639487ae865712a4358402780b2047c08a8027073a0caa41ac603051a17b23f9c1490fe520ce25486148687036407dc0fb01f202441a141a18342075c11b824500ed20c614585b0838f071c19a479d88ba07f20aec61504a61eba03dc07b02b900a6014879c905f1dcc31e482d89561a82411c2910dd5207614687ae902f0fe418983a50a59201614884b48fff094c30f46f3801e1bca3dcc00900261ee23fcc3a307f11fde1f284c486570cac1e747e782f2059c03b45838872160a3eac3e509791ee6008856a89af09c426b435b849a05b41ad47ab80ee159c3d244d78fc2159c26b478d8fc2159c12f82610386035c03b4045808a1e323cec04500ed1e360b680fc87bb0f744024785899212f210ac4cb04291a5621c86948923124420b4783884e10ac34047618232047409a808b03051d2e1c18410804b009431b471587061e32383c47f0b391c1626484cd0d851bce0e086f28e0710dc3bc46db8ace130425f83e90da3120c03b4215842a1c1a12ec02b005a097234ec4510db51a5623f84208d1f08b4162419f833e1c0a33bc19f1059136e0cf84da8cb7067c3fb4645833e1ffa23ac19f08e914760cf851c8a93067c2a445bd833e16f2050c19f014108fe0cf823e888b067c222463f833e19da199c19f0665184e0cf87d48013067c0044011833e00422fbc19f0ec1004e0cf80128b7f067c3c24213833e084a2b3c19f0f0514460cf871489af067c31f445d833e1eaa1a1c19f0e0909060cf824080ef067c03b433f833e1b42190c115023e0e74085431387f20c841fd419f833e184a185c23105850bc60ad82310589067e34a84d705e217dc0ee85bf0f3e1a74185865b067e0d0c1d183af0d1e13442b34001800214440cf430b8c8a0a34185431188ba12da185c7310bed0bc6189831106160bc228ac14f07f106d628a81b480670724019472f832a0712367c3a30d9d1a660d381f48bef17dc309869589521a622fbc6130d2a17dc347872f099a1a72367c141081d17de36785f68e57056c27846cf8e961ebc36741a9835220ba344c1a9004207f2316c1a70eed17de316865b0d2a184c13385f704961cac34e44d789ae1a223a5c31106260c2c14682f08e5f1ee434e46cf89561a222b3c177081d135e2558612868b12541a28492883b02fc12d4307852e0afa166c61d045a1742159c5e1045a1ada0f8c459083907ae05683688327079431d84a90c72009431b84590ed218cc2b9862d02ee134405085ea804b009431685730b7a1b3431d40258c0e17ac12581930ae618b40f88025060e1f9c16782b3027607ac03b81110d9e08640f941f18bd6064c12585730c5a046c08c802100b6015405d86cf0ace1d043e381f104e60b320f8c2cf0e961cbc1d041eb8ae618b408f811904b6016c02c813b03d606940f880770ace087c084844f0f8d0c1e13985d304ea064c2558032859b174c0c980c7017e00ca163c4630971064e40b863b0326135c0bb82d5059a15cc316847b0e2a20743ce4193904618bc3fc84ad032615cc31686330c76133c3f3881710620b1c38a88330ed2114418385ea906712b419483cf073a045402a85ea9063133c16a85bd0906130c1cd8329079d1f9e26787e7105a058c120482f80b207f2416c2d905a6095438a48238956181a40ec4650bd5205e12585ea8ff318e4371c4a90c0d0b361df83c70f8d)) (q (ReplayFast.packedGroup 6 0x68c2e5402f805e1cb4129402f89060f84266802f06fa00ac09e807706ba0b0436784b485cb01dc2b38489097d0aee2b386d0855f0abc1be42b7829a04ca157c81706ed0a4e1e483df0f6a1e141558473067e1f0424b41f780a207da12bc1990d39094e266835907c21d2a073c23301ce01fe02882c1028a01fa119c1050c3101fe02882bf0c2201fc30e40e78c2e16c4266871d07c20ad42ce847b090615cc157833f0276039c3f287c68463015c019835d077e1e444134057861a015a0fdc78b0065015e1e380570cd907de16082bf028a01fa0d1c71d07c2161425e821f08f60abc19f813b01ce1f94413413380a20b02082c0510dbd039e1e3882880ff0c4414a844680a301fc028876f0d8d0376263873480a70d341fe405181ba014c028806990621822028c0dd0c0e0a5c02980510c2e1c7c30c86110ae20ae415b82b501ce0a6414d85e9020a1874213834902660d3403483950fee1bd423987d6826712641fd80df88e61eca034c6190692039403480df0156047433984670b2e186a08ec3cd08de016c08f81f9023a04cc04a818281bf184427e87d90dea040421f81990ce611bc0fd40698c2213f406f80690156060421f844d0f660cea0c0c6730e7a016c3a7826480d303ac3ec86f5019a10fc0344105898e1b6c235824d097e01bc17c40e781ba182206fc3a3079a0fe43c7867281bb12a402840db87b60c943ee405180fe014c028809b90da172a028c07f0d62187c2c2805305720adc14b82b501ba026c02884730ca220d414c829b01be137c24e849f090611ec37080550f5621c403b825904ae099406d823281bf0fb438281a3084e17940738499092a0c8c0824051813601fc30f80530d62037408686970b0a0ae415b8297056a13143fb80df07ae0f841f486b909be123418983fb0ca220d414c829b065a117402880e7006e00d43af40518bca217c4358051034e1f4c438808b03f9037e212842b0eba1afa06ec10d00fe1ac434b805305720adc14b871d098212fc35c83d708e60374361842707f20fec24a83a508a61f14290829305320a6c27740dd80fe11fc35f409b80fe18e2029c053108e014c129829b05320a5c38f84a90c2218640ac80dd0d1e0bc427884270aa6026c1d287c507b6144c22982e5082d026e3a983f903d60f6c285809b0fb1037614b871f0c32056430e84c70461026e07780b30dcd01e62e583c70d7101a639e826480a701fc358861f04a60a6c14c8297056a0aec1f6815900d2123426f8053097d01a614c829b057605641f6807f0c721ac414b8363056a03943618079058a026c03481f6813706041e9808680d301fc2f286c30c721ac434b829b05320a5c111822b00d213f4301855901be026c06e850b04ca06c421680eb0ad2206c0cd8443031d037e2f28811085a08cc13280cd01be03ac2b48187103615b4228879c846708cc02c805b0ada1d040ca882703ea12743fb423383fa07cc232873c83ef161436d84c1097e01bc1f2847b104e015c16282230c060cb437040798d2e072443582690fa621c403c82330589068e3ad86be80a718e42c2868f0bca217c435875b0a761f4c3d580dd05d215b40d1844d08920b14301822300a607da15dc29700fe1ac435c83e1098a11cc38e87050c721a5c1b180e5068205040a681550576116c27d854100a217940438431074607ac1a7850b006e21a439c40518b96161443582690a761f4c06f80dd0ada08fc3d5805106410d0631c868f0bca217c43580cd01ba03ac0d1884e853f0bdc12d425380fe17c2118c4c107ae1fe44124205908e1ac203fc07f0c4201fc1028619103a01fc304420580fe094c03f82310c3a184410282c5052a1154188852d08b601fc14c8608840b01fc30e8205053e0a6c304429f80fe18443e4423180fe0a5c266871d0c2d034634586f480ff0a5c03f865305320a6c31d8653051a1a6c07287c90d8a18143598653051a12cc22884b5074607742e6836304620b140a080330bce091c06842318ca607742e6828d0966114434d822301a20d042f340d184d214ec43581a901ba14a203fc2970c5601fc14682990536034411887af0d1a1f2435b4231851a08c425a83af0d5508c6146836301ca077425a84b307460ebc22885fd053e0b140a080330bc2091c118429f8d1a088c11883410bc108c62fe85c5039209a429d886b035215bc11840d1851a03441b0814d0e62050407283630b9212d41d180330c020a7c2f14361851a0b14068828d03ba1cc434985c90c020a7c2f18341845612da14fc2690a76069c429825a846303741a040d1899a1c7425f847f0d5901fe2568297056a01fc325857b07ae130426284df08fe193203fc29701a201fc10782050462193c21388808463133438e864881a318ac14b8127104616d4324871d07c21334262864f08e6220c327868f0baa1d6c134853b10d61f4c06e887105d20d8437d82c508921134028822303ee17b203fc6430c560a5c3d18525053e01e40aa85230a121b44327823110fe19bc32483e1098a11cc24c849500fe12bc07781eb01a121fe32187c88da3133426084bf07c61b42315c62b0c462074319462b852e188c14682990536077431585b30f9218dc2f584cd098212fc3da83e310fd220e15b866f1103116424a47c986220a5422a84470f921bd243fc573090611ec22e80770f8e) (ReplayFast.packedGroup 6 0x1ee15f81cf03aa049c105807a80c703a403186a281d3077432640638956186a028c4590851009e01386670efa1dea013c5ef0cce1df432e802700830ebc36540278cce116433384570082117c0134041885a1df43ef865c804f199432b86690c1611443be83ed00c60d6c01386250aee09ac2b38041083a01442b240418ace201a013c0bf008206b43ce8161004d018e3be865d0cce19642ca83af085a07ac2ba841501ce018c077823503aa04141a887cf0a821f6427d80e9101504161fe8147020903be28c851b09f614dc0a3880880c70ebc07381eb00c603bc100820303a204141a88545031e139a082c3f707fa03a43ec84ea81df039c0f581cf03aa06cc36a84e70fb21514074880881cf055c01a83fd010a075206dc85505c215d206ac0d506f102ce1528748814b187c14785b0813712ac2c74087884e07c203fc3af0e2d01a60db81a080af20d42f740518322097a01dc26704bd00be25585e8800300043108001005e194c146876a807309a44264019818a02ec2944001805e000403f8068800300e4017809b00fe00040ac8619057a17a426483c90eca021c40184b908a2109c2b882930ce5000603f85e9013600e402882b500ae19ac2e880a50c12109c308861905860c2c1148019015600ec00083cd078219ca01dc609084e184430c8019016602b402882c30452088c1a4830b0cd617442f4836301ca10fc23381a901b603bc01d83a50ea60fe41ec86e68077186430884e30daa13cc0c3803b0ac60bcc289839307ae216c30b40db81b60e9408240db86921bd4092812f06ca12441fd40018c32088c2b880e501ce0c3408380db08a2216400040db835204740dd82ab01b61d840708109073e1fdc18a821b0e350476370805500ed041e1f3810681cf039c33982ab0302047200cc051058608a41a4830b0cd61f64090839708a6216400c41218fb2144c00c40e78ce611bc40040db83760aac13240018c2211442338673072a006405680b3082e10641b2800107f20ff40c5848f068a04ac144401981d603c41b5801900761b9c27a80cf09ca04040c5812c814b17a426483c90eca200c25c8451084e15c433983df0f6a1e141558473067e1f04249409b80fe181a02bc03900fe021c2f4861d098e1cd41d183cd0782015a043c10d10f901fe254803880af186433983f907ae020201cc02f0072026c026c2910e4100e605286510d2e00bc3ff807f106a043402882b501ca013435c815900ae1794335842d05861fac3fd8223044a036c0568039010e03ba01cc0ad039a072c01b80e700720fe41fe836707b20c7c1a884190a8a14d427381df031d039e27d84fd0aaa139440d84f9031d021e1b181050a160e8c1b28121010e105c20d82570305036e0ac80eb0e8a014416182250ff61fac335812901b620ac09287e9075a0fec1a885450a86139c3fe833a81b71f643a2850109f6153c2a080da80af069c134825b015608fc39b8708809b029401787ff00fe20d4028836301ca015c2f280e70cd6050402683a3086201443358155028a08b41f6869706d203a4407818903a615a4298854309fa083424a834f05da06aa073c5850d861c1415d806d02ea09341184057814a161401787ff00fe20d408680e5034e09a43e9825b067e08fc0db8391032e1fb43d5825303ce015c02a824508e21b82052c02f0ffe01fc41a8051051a190c33781330baa039c3f5864b02b20ebc23e87fb03d60894052810501dd029611283af03d601440ac866b0af600dc05283670a8a150c2a082e309ce13ec40d83d908ae14b2082c1250a15039e017828d0ffe20d403f81330baa0d8c07280e7028200cc1d184b108b20412099c1a704d2096c0558819036e1c243f680cd034200c407640e7805e0a343ff807f106a01441b180e501ce175433581058c9e1924266810d07c2167438e808109060ab4245877f02ea00ca073c051034e09a412d80ab103206dc287407f8c7220fc017c02f0ede00bc34d86c700fe07dc362407f805e1b1c310802f00fe179c34d86c1091a0adc2e681050d7618140d385f50d660ba434287150d220f7203fc02f0d3601440d1406f8d7e12a430d402f805e1a2c102806f03ee1aba037c02f0d161ab408286ab0afa01fc24684cd05760ba42cd806f0cfa152422e85fa80ff18c4017c051005e01fc073861d0c3e109c1608141029a05642d8861907920f84264840f0f0a12e41a3879481cf039c017823281cf01fc01783e1099a1c1c2ce84c1055e120c09e80cd005601dc30f886f0b620cfc1e486dc80ff00bc03f802f056e039c0998232805f0144254802f02be161414186c30f26179442f87d30f5601b416082bf028205340ac82230b961ae43018055034e07cc0fe844b00ae11c2141c4a902be094c08286b884a71c1c35f415f82be094c08286b70d1a07da129c15f07c2094c38a87310d260ba4340415f891a057c082868d0d6a0ba433f82830e050ba6082805105c210ac14a84b5076e0b0429381550a72138c299854105da0d4c17a415f805e04ce1f08707055e13342ce848307c221c409981410f161b72017c4a9020a00bc0af868d0d7207dc35b415f895218e41f0802f05d21c543c1815f0c6d0ba601782538d921af40afc45902be07da0d1c133028a055425b8225057d00be082863300a212a438382b7056a13342ce871d005e)))) (q (q (q (ReplayFast.packedGroup 6 0x18603080ac836b01840da424d80c21f3a11ac0610da908a603084b683f7018443a41e380c20b6a0dcc0610f89040603081008367018437a419780c20c220c1c06109e105e6030850082c3018427e415580c213ea094c0610a71041e0bc822881a308d416782a303ee01540f981e708e20c34197812880cb02ec06280bf01a2159408385d704b212a401380ab0c4a0dac33481b905c20bb403286568253042c08d41138a0a00ca083c0bf01a2019c05d80c50aca12a4083848d034a05843d3819703c619a432f862504d207043f6824d046e01a40018055012211c4186832f0f99041e33280630cd1034605f8067000221840688451017e000406dc6d30b25034605f80010b26034425485a9051a036c12387310b4d036e00080bf095216a400080bf06c6162c06882230b260a34162814103f5034605f8001018a02ec2b581a50b5607d40fe873f03c6079c0898129020e000a033c58d000217ba030c1b306be1a1c19c833700c2036c33c406582aa0c941ba406182560c1418182ff00ce0194030869b01a205540c141b38d260d7434b833d066e06ca1b0c31703a506ce22c81b286bf12ac308408185da02021aec4a90c21094e03b81cd029a12920bcc26f04a5050e145814281ab0e1c06a411d82f204721adc4ad10c90d661f684d886ab0fb41e8435387da0f3a1a8c3ed09bd0d3e1f6835e86930fb41f5407b882201ea1a2c40b00f50d06207807a867f103403d433b882601ea0bdc17b00f505fe0bf807a82cb059403d416982d201ea0b5c16b00f50cd61df807a82fb05f403d433386fe01ea196c38500f50c961c1807a86430e3c03d431f880601ea18bc35d00f50c56202807a86270d6403d4311880201ea185c3ff00f50be6203807a85e30f8c03d42ef87be01ea176c3e100f50ba61aa807a85cb0f1c03d42e3878a01ea15ec4cd00f50aee1e1807a82e305c403d417582ea01ea15bc3c900f50ace204807a855f0e2c03d429389a601ea140c4c900f50996268807a82ef05dc03d4245871201ea11dc22d0a7d06ce213849281b710ac3d8407b907a01ec32540c984ea210203dc6bb0c3218cc2fe807b0cc2036c35b8265054a003c01d818108b21cc414785c50ade12c411283a30426047a03dc0c901b6099435082b3051a18cc03d81dd0b8901ee00085a304d6032405f807a81b717f413282450b8a036c11d86610d76186405f864b051a18cc13581b302da0a041d182928477036c30c85fd04761aea06dc2450d42168c00086610b8a0abc11282b70d7502b63fd8745015a036a15bc0010d9a1982157c6a10bfa168c000866104961aec26782d5054a18ca122c6a1048a099211dc24b04ea133c11d4293896a0992122c3b90242192a11bc245046e01da0cac08b0dd903b612184e881931864132864b0192171425581dd0d41032627685a30bfa0324330810d0c3218b413980ab0ade0a4c0ca8701006203b406687090c650a4e2fe80c90cc2069c316810d0ade065c0db8632819303242d185fd0526212c30c42938c9609942e281dd107a1a82064c619000220b2031c16100c5003e0af854a800f001c00787770956032211dc23b05a205e40e9418b8d9a06240e6818a80f704342f0868d04b606642ec807a850700b425f4265906e1ae2129c25302cf059c0e640d582aa035212ec02d0979095e099844e84ab04b426a825108c604cc25041438536050c160425384520b441508240845309bc16982d904aa07da108c229040902561698211026a025403b411d849e1e02001c0030239070e00181c2808f000c02340458006011210ac0030429093600187aa8483000c3f3419f8006067a11dc0030ced08d600184da8467000c32d423180061912117c00308e908a6001851c8317000c0c54225800616f2050c0030141084e001863e8417000c19942058006184a101c0030bed0806001831683ef000c2df41f18006084a0f4c0030acd074e001851083a3000c22e41cd8006090203bc00300ed072e22c86a4804b189401285b2838f00042ab84ab0ac5018e34a806283870b9403141c18e1a018a0dec79b00c506e6379806283671e3403141ab8b06018a0d4c6e500c5068e3938062830b061403141918f52018a0c5c54900c506262cd8062830f1e5c03141838ef2018a0c0c1c300c505860dc806282bf0704031415585de018a0a6c48100c505162448062827b1214031413388f2018a097c1bd00c504b621c8062825710dc03140738846018a038c42100c501ae20f8062805b11fc031402b85aa0b4c121827a801b0ea41b4400b8ee614f2001c5710ae601cc038806b005a0034001802b00160cd43f0887904ce159400084ab0df904a600981e8814b02942594127851e12ca03dc07b058904261a6822f093503be02184d680c7186c031863481d30e9c25840b38766157a037c28f0e61018e356806304ce04243d680ef00c6099c0848261007601bc0df88710166171c0b9825d0bfd02ce0848063016601bc00382670f5a12ac08680c904b501be03784ab0d4603a403182670476096a090c28f0969042603182a50d8102ce03180b30d81041605c878880c712a433180630b4a0004090406384d6018c2e380bf020a0424077825a824b02e412d406380c61afa090c4ab0d450426135800f01a6071c13040ef81de17fa082c84b0bfd03be0d681a50a8d) (ReplayFast.packedGroup 6 0x173431084ab0d520ebc258805508a20354069830f0632040c1a98019023d071e04785e28013004c00440af8206113a032c0af06d1004600085908013004400481c70ad500fe0ee80650b6d00be01f802e843308640174211842200ba10dc259005d07d60fa802e842721040174205846e00ba076c0ed005d06ae0d5802e805700ac017406980d200ba01cc039005d00f601e802e8407084c01741fd8b0200ba0fcc203005d07be380802e83db07bc01741e783da00ba0d2c239005d040e0f3802e80b3016401740d58dc200ba069c1f9005d016e02d802e819307f401740a988ca00ba053c1a5005d0176123802e801f092401740058d4a0014254800f0d86169c02e86650c6e218c07d86ae80bb169c00786c30c6e05f413a802f0192081432781dd0b9202fc397821310ee0c0c06982b30151003e361800f0cca0ebc1b485a704ea00bc064801505c21a04055825b10ee03543574015875e0d9a007c6c310ce1eba002c2450d4a00142e481dd0c9d001635280010cca18dc01786c504ce0a94081854b001e060400a8853044a001438780a700ba0b3a0d3c32d067d06360d3802e811f193c30e808f0b9221ec36184ab03ba1a92047c6c50c3a092c2d382330d4a000433282b1011e12a4361821b03a61da4228802f034e063210dc2b10436092c2d382330d4a000433286ff059d08ce1b182530c39086e30e82330d86050414e8665044a05dc0b9823d04a615e41eb824304361da42288699005d08ce12585a7095a08cc00086f70c3908ce15886650fde0894153823285630ac4139861c80ab015401742b18cca187414ec24b0b4e0004129c4ab0d49092e30e884b005d091625486c28487131425e81d306a107ce0f9802e8463170425585b0845f1bdc30f421d8e46182a050c17d04ca02820e8c02f04060b52050c275014106a60e8802e824706a4017408f84ca048c047421588ce00ba095c3130256094a103c2930971076632a802e83af11b4017406780ce09820e1c327005d070615e82ed09850286050802e835b06b401741bd88de00ba0dbc49b040e124a06ec0dd005d0686235802e832b0b9c017408d8146181a02ec1150406023402e418b899e062a03cc33500f1064e009800900220b720c4c5a100021a7a00ac8530fc6005203cc18905c601e20c4c827056e189a0bdc205005d05a6000858e81cf092c01740a581ce0932003c4450b96116405281c90b66001c017413b8c5a00ba09ac243005d02e6136821501121882042c16503110206042824c80a70af4040404582b6014a00bc01710e500be2f5802f008a099c2f4402f8c0a17a4017804504ca0a9401d8067020500be01780450c0a0a942f4803b020612a43018067099e1bbc3004095886a2032033c09505a1015e09a8076805f00bc2fc40458bd2011425585f8808b17a405c8067008a1d242fd404580ce09ac30284a90c06007c15585ed00ae00a40ee87af0b5e0c8402240b98bd2019c2f980b90952010430140b9817217ea061c2bd050502e613580fb0e66030c05c815f0635037e1a5843301be0fda09bc4dd05b60b5a07dc26b065a0d0a06bc01f04d60ad407d80d70d6503ee3a486b281af1ccc10e82b0815309ac07d401f84d6035c130826b0b0e04dc05480d7037a14a4428801f01e902a613580d70172098409d80a881e706c438540ef894e187a051c0a304e204bc39940a38bf604bc35982710e1603bc26b87ed007a01a42a8403f807e0762005c00b0df501260bd816900ed009e12283130675008601385b6803b01241c680fc800f16b43168007003a028c0e040078c5a069c1398007036e1c2407980d703410076139862d034e14f4121801d00421a240eb81f30376147a0b5c607032616ca068c19d0ce90226044816b0b5600043b840898c7609a40b58669032a12ac35484a9045e1b1c36c825b003202ec3b1853b036e070c16482cb03ae02243aa876909ba0344302419589521b1c33485cd0ca61d443b9863b0e621b1426e81950c09070e0fb8787046106a626e829c82d706a4342804909561aa413b8309038605ac2e682e905fd05ae05f816a85ff06a434282ff0ed5070e0d481c30d090c260d486850642070e3b584ab0d52070c2e683b105ff12c422c86c508761812174c3b90ed506a60d4876a83d310ac1708416835312ac35481a90cd2212425a83b90b9a070e4258604835312ac35482e10c0a12ac354884b0c5a173405583b906d9000e0018614831305d403b416b82e203f2001c0030bf1048e15481d3033e05fc16c408f84e60b44169816b033d000e37b82ff0c8e18bc001821104ce170410281cb04960b440fb877302fd000e32e81a90c5e12b417f845103961aa40168189050607440e182e70556023c1938317012e000c0fc831903ce0d4c091811e8353170417f81cb0c5e0bfc22886a9005a12f43ba82ef05e20b9c18b82e90afe07a40d4421982d605fc10181d305a107d60fe81f501160862182c27500650c0e05f8742843304dc10c42ff8dee191c17f81270b810bfe15f865d042218ba105c30d063211c20cac247034e041c10580ed000e07dc15081948423099c10842e783a2128a16dc16b02fe01da10cc21900ed0afe3698646854705dc105425389ba05fc0b58252850b0c8c230412985ce14bc0944259857a088c0e882bf05e20a12056c4ff05cd)) (q (ReplayFast.packedGroup 6 0x61a009c4a909aa00b40d0801307360762009c4d5005a06140a481cd028a01dc0d780cb012e064c009806b00e604b40e2409781ae13540168185029206841a480cb039a051403b81af094e095423182c7020e128c086837106e6024c04b82d904f603dc057c0bd016e02bc10041af88d20d5c2514007800e03240d7810a83eb06d425c41f185c201420f7c33303220dda08dc0550235068e1eb80cd034507ae011811e83c7018400c836e83bb11cc0c141d380aa026208ac0a9032904360868354800f0454003411b8236001a08bc117000d05960b2800682eb05d400341cb856e001a0e0c2e5000d06fe19a800682c7058c003405580aa001a02cc059000d02f605e8006818b0314003417382e6001a0b6c16d000d05be0b78006816f02dc00340bb8176001a05fc0bf000d06e61e58006836b0f3400341118222001a005c4c50015068625e800a830f13040054185897e002a0c1c4c3001505e6178800a82b70994005413d827a002a0acc3e700150556243800a82930aa40054145854e002a087c2ab0015037e156800a81bb051400540cb854a002a016c02d001502d625d800a810b133c005407d8996002a036c18d030d01a60f881f4805f00bc32e406781ae21ea022c085000d010e177800a807b0a04005401b84ce019c01d4017805e00042c7808d0c1200bc0ae861f0036010c005803d01a60b3400b83f706960004307858f0c2e06143034017891a01b42e8842d00020e94022866b02b601a41fa84f703c6126424d8221041a11cc20a801705e60bd421e818a808b0a6415c83fb0a260d34277815508a613cc40d81b5002d010e0ae861f0ba210b401783d700860fc41f7800b007a034c166866b09320a5c065404382ba187c2e8842d005e010c02282cc808718242e8802f02ba187c02180d3008b00f4005404380da011402182970cd60fcc24c849b088201f40c1856108ed01f6389822080db052414d82c28087002c000858f0c0e0f5c06f860f0c2e0e1c1bd401b8ba21824017815d0c3e000431087f30a9a1fc40c18043007a034c166868f08621e4c3ac829700d2006c1eb83f30f6d01a61fa81b90932110424d401b8862055427981790a0e037c00b801b0366114c40d81b480371f641b383990036027405a403d898e00f403484c107ae1bc400383cd01b900f60d084c701ba00f41d1806c808700bc2a686090fe61fc40bc854f0c42057430f831d075a010c06984c7034201a401e806d87ae12ec09f83f7068e0652034c4c709821e84339839b01b9010e180810e807b131c12e402f805e20cc0ac86a6805f00f42ef800b0006131c15e86a70c8e1b4c146845f08ae1fc43f9802e807b01f42cf800b0c5e09c409784d70e1601b4021803d00d2155a03ec7c300fa05660e582be80fb191c001800b057a0a3436f828d0c2a000c00582bd02b20a6c14c862f103e149c2ae881503661f4403e85df01e202ac01c41ad857a002a0c8c2ed0015062e175806a830f04d40f9411f823e001a08cc119000d05ee1e0800680b7016c003407980f2001a0bbc1ef026a1cf40f9417183ba199a095c7670c1d0496058861480af097c130818100ad048e0d883d4820f118c12b82170321035e00581a1040e068406b82f105260c2c016819481af0a4c12e40d3800a187203cc10d00f1008601085d6818f049c2ea40c3818e001a044c0890bad03063b985d4814302842eb82670ba502862c5808980021c62031c171000d018606080068017002c31040198576001a005c0190cd212a4005863a80bb05dc003400b8112179c0058770803312ac35480010b56035c31d400b8d8e099c02e86c501ce00642d58213020e1374069816f0596090401d8807037e002a02ec6c706c6123422c805d000e049c329405d8d8e08441ac817709620e8c0198303017e080a029c3310ba9013615a82790df21742003c007046100be2ae854d0365001e2e685b5000e16dc22285cb0ab600ba003c4450b9600bc2da805309620e8c2d8804d014209941b180070b5a00cc10c82670b65014e22285cb08b200ba026c4450b961bbc017c5b10b9a01342d680530b6e00042c482770b9204b4031805d005e0634092853c80a7172402685ad025a11142e582510b9a00b42678187094a114414181d30ed20c5a026c42d009a16c42e484450b96014c06183a3024605040be812b0b1201842dd412386c60c1409140c38b920134029817b08a2173407384dd005a030c1b084a282f7111425885ca80a701342e485cd088a172c1d7818b0d9616ea026c4450b9616dc02684450b9617242e6802d000216243d782bd0436170c3ea805302f60ca4313417b857a070419682ed052e1cb419f410584d60412052c26f02f6090415081a505a10066052822502b219a43b781410c4218ec13380e700310296310876b035a029411283b307fa0c8c25841ad8c421dc4112876f0d8e0ebc42b40a5891a188411280890bce06b43b6876f0ff61b1c1d783fd03d608d41d7842d0d96066c05241ad844a188431d876f0d8e1acc25586a9000200343ab866901561734073826704b6084400c80a7035a0b2c3d68528844b188425586210d5208942e686a9000219a426e82a30c7508963b786c701620ee41b441f783ae17720eec5a900021a9a081c599000219ea069c7bb09aa137400cc6c7059e0a840fb86530ee6) (ReplayFast.packedGroup 6 0xe6216800902b600c402340118072188c03780e508b2002404b817f0022044a01cc00902b600e42c8801b0b1d013e0a68144808f017416a4039801200e40ad81d9034a01161378606807f04f40c2403d85aa07140fc403982b605f413a823c806b1164019c1270c1100c611181f9092a05e40ee401985b60b52008c00900ba12ac0ad801104f600ac09f82d880230064004805d02b60abc030810703c60cec08c82fd01c5002600884a70022210c0188011001212ac100845108b2023c0d6803c802300240088031005e000439280a30dc60046018802f000200240338191006601cc0088035011e06b40b4818d04d2013c024804700ee040c18b803f07460ee40228340806b00cc018802f000200240338011091a05a40c68269009e01241028077006a011402a8039019207cc05d820b08961ee40e0810b023500ce0048031035e019c0178063035a00cc0474063805e0d6c3758191065a0d6c031878b067d00ce019805f0481019e0338188802300440174067814618c202fc18d04ee064a027c0df0f4900c610e860b095600c2024c1bb040d00fe170885c807b00b40d540318012009e305802f0c7a189401f80388013009c02780270bae00244118845005d009e01884ab004e03bc0184027806212ac01340378fe206ca013c027001218240a182910a4e0eac0a886090fe204841dd81b28063009c004802f000200c44118072806b00040198072806300c40178027001200d401e81ad006e0014019886d0f260a5c3a48638806f001401986b0806b00c40138009006a00dc25480f701a500de116832b032200dc1838186806f12a44364035805e009c411800880670a441dc852a8063009c0048031007a187c01e8711035a1cc40694031804e002430b8191065a00c430f8067017a061c10f804900bd00c6411802e804f182c391860b095600bc41c8009801200c42c5802381121742004c031006a002401784a7006612ac13f861f001206b401784a7004605040b28175035201dc0a687ff0c120b04369829708a208640c14023885a00242c781ad091a00bc2538019004e183c01b80230ffe18243e886d30fe21fd422f841503f60bea011c019035a009c307858f012a06c4011858f012a06c40558739019a07bc3e586068047006408c811f00460dbc19980e104c6181a019c031006a002401784a7006608ba039c7250b5100ce0188035001200bc25582410c3900261b180010e4a05c40048033028205940ba807703fe164c14682c1058a0a6c11582288013000403985a7035a0d8c0df81c1001204cc05e818880e70d8c000872502e2014622c80da806b1cac0188667006a182c02881ad06c601cc019816502ea01dc0a6807880e706b40df81c100e604cc03cc0bd0cbd00d601886650c1600d4028c4ab005d00d630584590b2a0d8c25883a3006a0664019816502ea01dc31e803f04b609f408780dd030a0be40054035885a116425883a90746206c42a87df06c6021c3ed810106ca08d4019814102ca05d4078882b00ee00d40ff816080630144027805100c60354017803101ae06b430f80b706420c4c19d807b00f205e410140b7817e035c05b80d7085e1a0a07bc02d017a1ac206ac4ab01dd00c6028821d085a018c1b180d3045a00c401e81cb0972114410a81bd095219cc02187bd068100c630f80bf01aa0c8405b803080bf064403d80bd068e11cc11d4031817e10b4031822d03aa00c402f80fc81ab02fc341842f016f066412d805f84d618e2028c051005e12ac05b805f0c3902de00c8063035a009c083405f80a200bc255824280a3017c02880630ba202fc2e9826b003e096c0c085ce8127141408f405180be03dc2ed8051035a07a422885d1017e175414685d3096a007c1d1802d030a06840ca831f01250146170836300a2034a02fc0f700c6017c0d680d506420c4c19d807b016e05e40d48195029a00a40e9807681ab018c0d380bf01aa06640cd825b04d6091422b845f0c460a3425a82950746065c08c85170fe203fc0f040d5834e02fc0d68063085e18a4320801f051a035425a810f074603ea0d3c1ad00c608040f8841506ce0e8c30b8191034d07c621687bf0c1d017e1b180f701a6017c0f842458da6188a02fc06306421164116842d0f3e0e8c369849b068e017c1a2424388b2080407b41f188b207c4369864084831164100c6d30c1103ee100811e81ef182c05f80fa81c70cfc07b819101c503ee31280fb0cbd04361368241026a0432120c0cb04da1e1c16d423d85b208e6169813f829207e208bc13504da0b3a049c13f00c6010c087807700aa024c3cc811681ab06140c38133029a05e403b84b30352015422880d4820f00641578061020d08de16a817903f108ce0ac839f03f2046c118c09705a90896021806a839b0734374422186820a1c251421b85aa086618a84a2837303740c2405b8372016c08f4217812e0b3a108c17300ed069616882d3034a0b6a106c17f0779081e087825e830309ac3858105030200a202bc16d00ee043c02b420382660452100c05500ed07ae253802e83b3032c30341c582f2061a0d7c0a30c71064e05f825a828b032c0c2410d8196056c16b401b8196006a083c1eb03c502de01681ad016e02a406b832f050e209a05ec191034102de1cd81a0812f05240a2807680e70024338406b8196))) (q (q (ReplayFast.packedGroup 6 0x24003800b0002007c246842708b2003c0e4802305e60d2c306843d092611cc0c54023803e11643b486150c1e182422c842710361da405984b1074600840a38419033a105c16f84e1019e03ac055836f0702185a010c42708b212c4059810901d2206c3b48021033a009401182270106125411a8209041e0a2404e809e804b055c1fa81b7004705840568416801f00042e8800f0c0d008622c84270831007e072861d010a039c00b801f039209ec0ec82d502c605cc0278076803f187400b85d104da181a005c0070002002400580210b1e00740e4802302de0e8c1d7801f0c2a015402c8061012e046416781f9027203e407a838d0095008e00b879f0c39005e04280e7002d00862c780450001007e1d183af023e018430a400b801618240038773001100763b9860880170004004801f00420074042858f02de174430a81fd00c2002c04b805b069e015408e40218b1e0134000401f800e000400483af003e0074042879f038d007e026858e803b007400b81350b15001e0008009000e12a400f873b0c72032c13080cd0042053c07580b10ded008631c80cb00761cec010829f0f5a1ac2010c15f047d007e0008007095216a431c80cb01b2143200ec01702de08e2009c18d026a09cc07682d9012e01a4045809100da112c0bb4011819614ea003c0ef000d003e065826d022e058c0b9804900ed001e30f8007001e185400483b10b1e04940a7874d0a2a03ac30b81a30c1d003e000807d014a181a003c61f000201f400f81c9000e003c13d80cb00d600fc0dc801100fa05ec00e4011904207d4339400f80fa005c007801103f1001e00f80130c2a000403e816f085a0724010817b036a19cc10a803f027a02bc0034021800205bc03e84b9004211440de8215015619cc09582330342061c1d0847301ba0524088849303f20d1c014402180fa12e408f805503da08c2009c00100261872003c0010292025c0fc8055000d007e00085d10172181a00ec23302b2084200dc2b500360092008c09702c6004200cc273002e093c0cf809702c60b4a00bc2d105b205cc04b4015802a0b440b382d2802b05240e68096802301f4169400b80c20072000c001094e000400580110011002e3958001802e005400c8017000200bc005801f011e12ac303812d005a04bc038401f8032005c000802f08b212ac1004017802e16a40d7800a802f006400580090042005c04d84ab0119005e0178017003e115c22f881d0082008c02f859280470ebc0a982910eb20ff42ae808080430064004800b00a200841da82910a55008602f808c803f1da401740198cce1df4013800a802312a400b400b801607ac00584a906c600c4395800b8016008c008800b002b199c30f80010ded00460058011000200bc00484ab0ffe18243e8855d0a4e20543fa803680230064004400d876a053c1fe885701621d1c0ed8855001a052c126400b801612ac2e8800b10860044255800a8023008400487ff0c12153429388150aba1fc43f981b28017002c2eb80090bca0e74017400b8022008400a8009001600c4216802f02e2007c135814100561234328803307620a2c36b80650fbe05440a183fd0eb21fc414b813102c2097c27385030362066c40d818f03be0a12019c26b00ad00c600b8008801700bc0ae86ef000a20742c98141075e0fe41eb801f006201dc087814d001500c6402816c805301dc0148098802b008401780090e520044010802f0012005c00a817104d610b401881930ca21b5c14b87490d6100c6135819905ee0414091870a8057005c0b8826b01a608b4328802b1026064a015c26b03320bdc07981ce802b20742c98017103a09ac00f801505c219043d78291042602fc12d80a703021bea010c0090cce00664178020802300240088639005e20743114011805e20ec01040098022002400c815b03490066008800902b6025c0bf800f05b10046004801104da09cc303401180120064133800902b600440658145044a01ac015803105b612e40aa81bd0ce500c60ad817906220742015c00902b600f200cc011003212a413d4019801209d4303401180320024008802b02b603b430f402b802200240868019002200240ad8031011e0944015813705ae01d40a68183062a056c12884a30306010c0768115006500ae0088031011e0064004827304a2056c01582db029a060c10d8043015200ce0eb867280570024139827902b600aa018c019002200240ad803300620692019c15b026a011a018c1c900de014a00cc009012e056c008820d0012004413981d880230044004815b0032006c30f40198c720046004815b002200c40e380e7006600d40c1814d003100ce0048031038e039c0ad803305aa010c0bc815b05b60c540a68195022a07da019c04302f2056c04b80b5062e070c08a85dc8063002401a8459084e056c0188032806b002406585d28067031c0234011802200d4004815b00d600ca01ac00902b60044019801b00720b6c30e814d006900e60ad80cb046d00d60ad8144806700240ad8033030e056c0bc804303f20b5416d83150c6e05340ca811503ae1f1a019c00902b6052404b81f902fe18dc18b8033005a0882019c317008602d40e181150f8d0046216800902b6116400880cb003600c401980468063056c018401188b200240ad80110072076c00184ab0069) (ReplayFast.packedGroup 3 0x96c0d883b30332034404387db012a04a2008c4590ed202ac061862f0196099c13080cd0c8e1ce407581470041003e000800b000e00240088013001e071a009c08500260302008c0090002001c005801501ca006400b81c708b21da425585df027602ec0628557002205aa00cc2730141005e04280170032028200ac0010016001c0048023076a00540908592802b0ed413a8015003a007a00ac08500290076377801d0b71008e00480070016000400d8459004601fc3cf402384ea02fc0c9816f012601540f382168037002c000801f010a006a00fc4ab00090076147852a801f0ed43cf400b8012002c00e80068017)) (q (ReplayFast.packedGroup 1 0x4003800b002a003c00883b50f3e12ac0028085001a000a008c0150012003c00380010016006c22c876900220794216845901d2032c133803b0962) (ReplayFast.packedGroup 0 0x12)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2189392 : (runProg 6 (evenMask 217) (s2189392,get4 s2189392 0) p2189392).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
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
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h3 h22 h26 h28 h33 h44 h50 h58 h59 h60 h61 h64 h93 h94 h122 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u63 := (R u60 (R u59 (R u57 Z3000 57) 59) 60)
  have u51 := (R u60 (R u59 (R u57 Z3001 57) 59) 60)
  have u43 := (R u60 (R u59 (R u57 Z3002 57) 59) 60)
  have u27 := (R u60 (R u59 (R u57 Z3003 57) 59) 60)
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
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have good : Claims4 f s2189392 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R u7 Z1132 7),Z2465,(R Z4013 u22 22)⟩,⟨(R u7 Z342 7),Z1449,Z2839,Z4110⟩,⟨Z602,(R u37 Z1875 37),Z3386,Z602⟩,⟨Z807,Z2251,(R Z3930 u51 51),Z807⟩⟩,⟨⟨(R u65 Z66 65),Z1177,(R (R Z2642 u113 113) u123 123),(R (R Z4033 u26 26) u63 63)⟩,⟨(R (R (R Z410 u25 25) u41 41) u137 137),Z1584,Z2907,Z4133⟩,⟨Z705,(R u37 Z1907 37),Z3604,Z705⟩,⟨Z891,(R (R Z2325 u105 105) u125 125),(R Z3952 u43 43),Z891⟩⟩,⟨⟨Z182,Z1217,(R u37 Z2703 37),(R Z4053 u93 93)⟩,⟨Z479,(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R Z3260 u123 123) u125 125),(R (R Z4161 u51 51) u63 63)⟩,⟨Z758,(R u101 (R u71 Z1997 71) 101),Z3689,Z758⟩,⟨Z958,Z2365,Z3971,Z958⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z1390 u89 89) u123 123),(R Z2777 u22 22),Z4072⟩,⟨Z541,(R u50 Z1726 50),Z3317,Z541⟩,⟨Z785,Z2060,Z3825,Z785⟩,⟨(R (R Z1046 u5 5) u22 22),Z2414,Z3992,(R (R Z1046 u5 5) u22 22)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u7 Z1145 7),Z2473,(R (R Z4018 u26 26) u93 93)⟩,⟨(R u71 Z361 71),(R (R (R Z1473 u25 25) u61 61) u157 157),Z2850,Z4115⟩,⟨Z632,(R u37 (R (R Z1888 u5 5) u33 33) 37),Z3425,Z632⟩,⟨(R u1 Z814 1),Z2260,Z3939,(R u1 Z814 1)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1191,(R u50 Z2659 50),(R Z4038 u27 27)⟩,⟨(R (R Z436 u89 89) u105 105),Z1589,(R u122 (R u121 Z2979 121) 122),(R Z4139 u63 63)⟩,⟨(R u7 Z716 7),(R u101 Z1933 101),Z3613,(R u7 Z716 7)⟩,⟨Z902,Z2335,Z3958,Z902⟩⟩,⟨⟨Z187,Z1222,(R u101 Z2729 101),(R (R Z4057 u43 43) u93 93)⟩,⟨Z488,Z1641,Z3293,Z488⟩,⟨Z768,Z2025,Z3696,Z768⟩,⟨Z970,Z2371,Z3976,Z970⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z1422,Z2793,(R Z4078 u63 63)⟩,⟨Z557,(R Z1761 u114 114),Z3322,Z557⟩,⟨Z791,(R (R (R (R Z2140 u41 41) u44 44) u58 58) u170 170),Z3896,Z791⟩,⟨(R (R Z1075 u69 69) u93 93),Z2427,(R (R Z3999 u22 22) u26 26),(R (R Z1075 u69 69) u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u71 Z1161 71),Z2486,(R Z4023 u26 26)⟩,⟨(R u71 Z365 71),Z1516,Z2875,(R Z4122 u51 51)⟩,⟨Z683,(R u101 Z1895 101),Z3495,Z683⟩,⟨(R u65 Z840 65),(R Z2273 u124 124),(R Z3943 u27 27),(R u65 Z840 65)⟩⟩,⟨⟨Z141,Z1202,(R u60 Z2665 60),(R (R Z4042 u27 27) u43 43)⟩,⟨Z453,(R Z1603 u93 93),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R Z4145 u43 43)⟩,⟨(R u7 Z725 7),(R u101 Z1940 101),Z3644,(R u7 Z725 7)⟩,⟨Z917,Z2342,(R Z3962 u26 26),Z917⟩⟩,⟨⟨Z284,Z1226,Z2753,(R Z4063 u93 93)⟩,⟨(R (R (R Z519 u3 3) u27 27) u43 43),(R Z1654 u94 94),Z3300,(R (R (R Z519 u3 3) u27 27) u43 43)⟩,⟨Z772,Z2034,Z3756,Z772⟩,⟨(R (R Z994 u28 28) u148 148),Z2377,(R Z3981 u26 26),(R (R Z994 u28 28) u148 148)⟩⟩,⟨⟨(R u71 Z327 71),Z1428,(R Z2800 u114 114),(R Z4094 u51 51)⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z1814,Z3328,(R (R (R Z572 u28 28) u44 44) u140 140)⟩,⟨Z797,Z2201,(R Z3904 u26 26),Z797⟩,⟨Z1121,Z2439,(R Z4004 u22 22),Z1121⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u71 Z1169 71),(R (R (R u50 (R Z2563 u49 49) 50) u58 58) u178 178),(R Z4027 u26 26)⟩,⟨Z386,Z1555,(R (R Z2884 u64 64) u184 184),Z4129⟩,⟨(R Z701 u94 94),(R u101 Z1901 101),Z3545,(R Z701 u94 94)⟩,⟨Z864,(R (R (R Z2299 u41 41) u61 61) u173 173),Z3948,Z864⟩⟩,⟨⟨(R Z163 u3 3),Z1210,Z2680,(R Z4048 u27 27)⟩,⟨Z469,Z1609,(R (R Z3208 u94 94) u125 125),Z4151⟩,⟨(R u71 Z742 71),(R u37 (R u7 Z1971 7) 37),Z3665,(R u71 Z742 71)⟩,⟨Z947,Z2348,Z3967,Z947⟩⟩,⟨⟨Z290,(R u122 Z1330 122),(R u50 Z2764 50),Z4068⟩,⟨Z529,(R Z1658 u94 94),(R Z3311 u124 124),Z529⟩,⟨Z777,Z2054,Z3816,Z777⟩,⟨Z1022,Z2386,Z3986,Z1022⟩⟩,⟨⟨Z334,Z1437,Z2833,Z4103⟩,⟨Z595,(R (R Z1843 u44 44) u164 164),Z3375,Z595⟩,⟨Z801,(R (R Z2220 u105 105) u123 123),Z3919,Z801⟩,⟨(R Z1126 u94 94),(R (R (R Z2458 u44 44) u64 64) u176 176),(R Z4008 u22 22),(R Z1126 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u7 Z1135 7),Z2466,(R Z4015 u22 22)⟩,⟨(R u7 Z343 7),(R (R (R Z1469 u25 25) u61 61) u157 157),Z2841,Z4112⟩,⟨Z618,(R u37 Z1879 37),Z3388,Z618⟩,⟨Z809,Z2254,Z3932,Z809⟩⟩,⟨⟨(R u65 Z68 65),Z1182,(R (R Z2646 u113 113) u123 123),(R (R Z4034 u27 27) u93 93)⟩,⟨(R u65 Z415 65),Z1585,Z2909,(R Z4135 u51 51)⟩,⟨(R u7 Z707 7),(R u37 Z1908 37),Z3609,(R u7 Z707 7)⟩,⟨Z892,Z2329,Z3953,Z892⟩⟩,⟨⟨Z184,Z1219,(R u37 Z2710 37),(R Z4054 u93 93)⟩,⟨Z480,(R (R (R Z1631 u28 28) u64 64) u160 160),(R Z3262 u123 123),Z4163⟩,⟨Z761,(R u101 (R u71 Z1999 71) 101),Z3690,Z761⟩,⟨Z961,Z2368,(R Z3972 u43 43),Z961⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z1391 u89 89) u123 123),Z2781,(R Z4074 u51 51)⟩,⟨Z545,(R u50 Z1729 50),Z3318,Z545⟩,⟨Z787,Z2117,Z3854,Z787⟩,⟨Z1050,Z2418,Z3995,Z1050⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u7 Z1146 7),Z2483,(R Z4019 u26 26)⟩,⟨(R u71 Z362 71),Z1503,Z2855,(R Z4116 u43 43)⟩,⟨(R (R Z651 u69 69) u93 93),(R u101 Z1889 101),Z3427,(R (R Z651 u69 69) u93 93)⟩,⟨(R u1 Z817 1),Z2262,Z3940,(R u1 Z817 1)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1199,(R u60 (R u50 Z2661 50) 60),(R Z4039 u27 27)⟩,⟨Z440,Z1597,(R u122 (R u121 Z2982 121) 122),(R Z4140 u43 43)⟩,⟨(R u7 Z720 7),(R u101 Z1936 101),Z3632,(R u7 Z720 7)⟩,⟨Z904,Z2339,(R Z3959 u63 63),Z904⟩⟩,⟨⟨Z190,Z1223,(R u101 Z2736 101),(R Z4058 u93 93)⟩,⟨Z490,Z1642,Z3294,Z490⟩,⟨Z769,Z2028,Z3746,Z769⟩,⟨Z976,Z2373,Z3978,Z976⟩⟩,⟨⟨(R u71 Z319 71),Z1423,Z2794,Z4086⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z1765,Z3324,(R (R (R Z569 u28 28) u44 44) u140 140)⟩,⟨Z794,(R (R (R (R Z2141 u41 41) u44 44) u58 58) u170 170),Z3898,Z794⟩,⟨Z1108,Z2430,(R (R Z4000 u22 22) u27 27),Z1108⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u71 Z1163 71),Z2487,(R Z4024 u26 26)⟩,⟨(R u71 Z367 71),(R (R Z1525 u22 22) u26 26),(R (R Z2880 u64 64) u184 184),Z4124⟩,⟨Z696,(R u101 Z1896 101),Z3500,Z696⟩,⟨(R u65 Z843 65),(R Z2275 u124 124),(R Z3944 u93 93),(R u65 Z843 65)⟩⟩,⟨⟨Z155,(R Z1205 u22 22),Z2666,(R Z4043 u27 27)⟩,⟨Z455,(R Z1605 u93 93),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R (R Z4146 u43 43) u63 63)⟩,⟨(R u71 Z733 71),(R u101 Z1941 101),Z3645,(R u71 Z733 71)⟩,⟨Z918,Z2343,(R Z3963 u27 27),Z918⟩⟩,⟨⟨Z285,Z1227,(R u50 Z2754 50),(R (R Z4064 u63 63) u93 93)⟩,⟨Z522,(R Z1655 u94 94),Z3304,Z522⟩,⟨Z774,Z2035,Z3757,Z774⟩,⟨(R (R Z995 u28 28) u148 148),Z2378,(R Z3982 u27 27),(R (R Z995 u28 28) u148 148)⟩⟩,⟨⟨(R u71 Z328 71),Z1431,Z2806,Z4096⟩,⟨Z574,Z1818,Z3351,Z574⟩,⟨Z798,Z2214,(R Z3906 u27 27),Z798⟩,⟨(R Z1123 u94 94),Z2444,(R Z4005 u22 22),(R Z1123 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u71 Z1171 71),(R (R (R u50 (R Z2565 u49 49) 50) u58 58) u178 178),(R (R Z4029 u26 26) u51 51)⟩,⟨Z387,Z1556,(R (R Z2885 u64 64) u184 184),(R Z4130 u63 63)⟩,⟨(R Z702 u94 94),(R u101 (R Z1904 u69 69) 101),Z3550,(R Z702 u94 94)⟩,⟨(R u50 Z868 50),(R u101 Z2304 101),Z3949,(R u50 Z868 50)⟩⟩,⟨⟨(R Z164 u3 3),Z1212,Z2692,(R (R Z4049 u27 27) u63 63)⟩,⟨Z472,Z1614,Z3257,(R Z4152 u63 63)⟩,⟨(R u71 Z745 71),(R u37 (R u7 Z1973 7) 37),Z3666,(R u71 Z745 71)⟩,⟨Z948,Z2349,Z3968,Z948⟩⟩,⟨⟨Z293,(R (R Z1335 u89 89) u94 94),(R u50 Z2765 50),Z4069⟩,⟨Z531,(R u101 (R u65 Z1692 65) 101),(R Z3312 u124 124),Z531⟩,⟨Z778,Z2056,Z3820,Z778⟩,⟨Z1023,(R (R Z2408 u43 43) u63 63),Z3987,Z1023⟩⟩,⟨⟨(R u7 Z339 7),(R Z1444 u124 124),Z2834,Z4105⟩,⟨Z596,(R (R Z1844 u44 44) u164 164),Z3382,Z596⟩,⟨Z802,(R Z2221 u123 123),Z3922,Z802⟩,⟨(R Z1127 u94 94),(R (R (R Z2460 u44 44) u64 64) u176 176),(R (R Z4009 u22 22) u43 43),(R Z1127 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u7 Z1137 7),Z2470,(R (R Z4016 u22 22) u63 63)⟩,⟨(R u7 Z344 7),(R (R (R Z1470 u25 25) u61 61) u157 157),Z2843,(R Z4113 u63 63)⟩,⟨Z626,(R u37 Z1880 37),Z3390,Z626⟩,⟨Z810,Z2256,Z3936,Z810⟩⟩,⟨⟨(R u65 Z69 65),Z1187,Z2647,(R Z4035 u27 27)⟩,⟨(R u65 Z418 65),Z1586,Z2910,Z4136⟩,⟨(R u7 Z710 7),(R u37 Z1910 37),Z3610,(R u7 Z710 7)⟩,⟨Z895,Z2330,(R Z3955 u51 51),Z895⟩⟩,⟨⟨Z185,Z1220,(R u37 Z2716 37),(R Z4055 u93 93)⟩,⟨Z483,(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R Z3263 u123 123) u125 125),(R Z4164 u63 63)⟩,⟨Z764,(R u101 (R u71 Z2000 71) 101),Z3691,Z764⟩,⟨Z964,Z2369,Z3973,Z964⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z1393 u89 89) u123 123),Z2783,Z4075⟩,⟨Z546,(R u50 Z1732 50),Z3319,Z546⟩,⟨Z788,Z2135,Z3866,Z788⟩,⟨Z1053,Z2420,Z3997,Z1053⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u7 Z1148 7),Z2484,(R Z4021 u26 26)⟩,⟨(R u71 Z363 71),Z1504,Z2859,Z4118⟩,⟨Z652,(R u101 Z1891 101),Z3469,Z652⟩,⟨(R u1 Z823 1),Z2264,(R Z3941 u22 22),(R u1 Z823 1)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1200,(R u60 (R u50 Z2662 50) 60),(R Z4040 u27 27)⟩,⟨Z444,Z1598,Z3158,(R (R Z4142 u43 43) u51 51)⟩,⟨(R u7 Z722 7),(R u101 Z1938 101),Z3633,(R u7 Z722 7)⟩,⟨Z907,Z2340,Z3960,Z907⟩⟩,⟨⟨Z247,Z1224,(R u101 Z2742 101),(R (R Z4060 u51 51) u93 93)⟩,⟨Z493,Z1651,Z3298,Z493⟩,⟨Z770,Z2031,Z3752,Z770⟩,⟨Z982,Z2375,(R Z3979 u63 63),Z982⟩⟩,⟨⟨(R u71 Z320 71),Z1425,Z2795,(R Z4088 u43 43)⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R (R (R (R Z1791 u3 3) u33 33) u43 43) u51 51),Z3325,(R (R (R Z570 u28 28) u44 44) u140 140)⟩,⟨Z795,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3900,Z795⟩,⟨Z1114,Z2435,(R (R Z4001 u22 22) u93 93),Z1114⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u71 Z1165 71),(R u50 Z2560 50),(R Z4025 u26 26)⟩,⟨(R u71 Z368 71),(R (R Z1526 u22 22) u26 26),(R (R Z2881 u64 64) u184 184),Z4125⟩,⟨(R Z699 u94 94),(R u101 Z1898 101),Z3501,(R Z699 u94 94)⟩,⟨(R u65 Z849 65),Z2276,Z3945,(R u65 Z849 65)⟩⟩,⟨⟨Z158,(R Z1206 u22 22),(R u60 Z2667 60),(R (R Z4045 u27 27) u51 51)⟩,⟨(R Z461 u26 26),Z1606,(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R Z4148 u51 51)⟩,⟨(R u71 Z736 71),Z1958,Z3661,(R u71 Z736 71)⟩,⟨(R (R (R Z943 u3 3) u27 27) u51 51),Z2345,(R Z3964 u93 93),(R (R (R Z943 u3 3) u27 27) u51 51)⟩⟩,⟨⟨Z287,Z1228,Z2755,Z4066⟩,⟨Z523,(R Z1656 u94 94),Z3305,Z523⟩,⟨Z775,Z2051,Z3810,Z775⟩,⟨(R (R Z996 u28 28) u148 148),Z2381,(R Z3983 u93 93),(R (R Z996 u28 28) u148 148)⟩⟩,⟨⟨(R u71 Z330 71),Z1432,Z2810,Z4100⟩,⟨Z593,(R (R Z1839 u44 44) u164 164),Z3352,Z593⟩,⟨Z799,(R (R Z2217 u105 105) u123 123),(R Z3908 u93 93),Z799⟩,⟨(R Z1124 u94 94),Z2450,(R Z4006 u22 22),(R Z1124 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u71 Z1172 71),(R (R (R u50 Z2567 50) u58 58) u178 178),(R Z4030 u26 26)⟩,⟨(R u1 Z392 1),(R (R Z1578 u27 27) u63 63),Z2887,(R Z4131 u63 63)⟩,⟨(R Z703 u94 94),Z1905,Z3551,(R Z703 u94 94)⟩,⟨(R u50 Z880 50),(R u101 Z2311 101),Z3950,(R u50 Z880 50)⟩⟩,⟨⟨Z179,Z1213,(R (R Z2699 u114 114) u124 124),(R Z4050 u93 93)⟩,⟨Z477,Z1620,(R (R Z3258 u123 123) u125 125),(R Z4158 u51 51)⟩,⟨(R u71 Z748 71),(R u37 (R u7 Z1974 7) 37),Z3668,(R u71 Z748 71)⟩,⟨Z952,Z2353,Z3969,Z952⟩⟩,⟨⟨(R Z296 u69 69),(R Z1388 u89 89),Z2767,Z4070⟩,⟨Z535,(R u101 (R u65 Z1698 65) 101),(R Z3313 u124 124),Z535⟩,⟨Z780,Z2057,Z3823,Z780⟩,⟨Z1034,Z2409,Z3989,Z1034⟩⟩,⟨⟨(R u7 Z340 7),(R Z1445 u124 124),Z2836,(R Z4106 u43 43)⟩,⟨Z598,Z1857,Z3384,Z598⟩,⟨Z803,(R (R Z2222 u105 105) u123 123),(R Z3924 u43 43),Z803⟩,⟨(R Z1128 u94 94),(R (R (R Z2461 u44 44) u64 64) u176 176),(R Z4010 u22 22),(R Z1128 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u7 Z1139 7),Z2471,(R (R Z4017 u26 26) u27 27)⟩,⟨(R Z360 u136 136),(R (R (R Z1472 u25 25) u61 61) u157 157),Z2847,Z4114⟩,⟨Z629,(R u37 Z1885 37),Z3417,Z629⟩,⟨Z811,Z2258,(R Z3938 u63 63),Z811⟩⟩,⟨⟨Z87,Z1189,(R u60 (R u50 Z2658 50) 60),(R Z4037 u27 27)⟩,⟨(R u65 Z424 65),Z1588,(R u122 (R u121 Z2978 121) 122),Z4138⟩,⟨(R u7 Z713 7),(R u37 Z1913 37),Z3611,(R u7 Z713 7)⟩,⟨Z901,Z2332,Z3956,Z901⟩⟩,⟨⟨Z186,Z1221,(R (R (R Z2722 u49 49) u61 61) u181 181),(R Z4056 u93 93)⟩,⟨Z485,Z1638,Z3292,(R Z4167 u63 63)⟩,⟨Z765,Z2011,Z3694,Z765⟩,⟨Z966,Z2370,(R Z3975 u51 51),Z966⟩⟩,⟨⟨(R u7 Z316 7),Z1421,Z2788,Z4077⟩,⟨Z551,(R Z1734 u33 33),Z3321,Z551⟩,⟨Z790,(R (R (R (R Z2138 u41 41) u44 44) u58 58) u170 170),Z3868,Z790⟩,⟨Z1056,Z2424,(R Z3998 u63 63),Z1056⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u7 Z1149 7),Z2485,(R Z4022 u26 26)⟩,⟨(R u71 Z364 71),Z1510,Z2869,Z4119⟩,⟨(R Z674 u142 142),(R u101 Z1892 101),Z3470,(R Z674 u142 142)⟩,⟨(R (R (R Z833 u25 25) u49 49) u145 145),Z2267,(R Z3942 u26 26),(R (R (R Z833 u25 25) u49 49) u145 145)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1201,(R u50 Z2663 50),(R Z4041 u27 27)⟩,⟨Z447,(R Z1600 u93 93),Z3178,(R Z4143 u43 43)⟩,⟨(R u7 Z723 7),(R u101 Z1939 101),Z3635,(R u7 Z723 7)⟩,⟨(R Z914 u114 114),Z2341,(R Z3961 u22 22),(R Z914 u114 114)⟩⟩,⟨⟨(R (R Z270 u5 5) u22 22),Z1225,(R (R Z2748 u113 113) u125 125),(R Z4061 u93 93)⟩,⟨Z494,(R Z1653 u94 94),Z3299,Z494⟩,⟨Z771,Z2033,Z3754,Z771⟩,⟨(R (R Z992 u28 28) u148 148),Z2376,(R Z3980 u22 22),(R (R Z992 u28 28) u148 148)⟩⟩,⟨⟨(R u71 Z321 71),Z1426,Z2799,Z4090⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1799,Z3327,(R (R (R Z571 u28 28) u44 44) u140 140)⟩,⟨Z796,(R Z2165 u105 105),(R Z3902 u22 22),Z796⟩,⟨Z1118,Z2437,(R Z4002 u22 22),Z1118⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u71 Z1167 71),(R (R (R u50 (R Z2562 u49 49) 50) u58 58) u178 178),(R (R Z4026 u26 26) u43 43)⟩,⟨(R u71 Z369 71),Z1553,(R Z2882 u184 184),Z4128⟩,⟨Z700,(R u101 Z1899 101),Z3524,Z700⟩,⟨(R (R Z859 u89 89) u113 113),(R u37 Z2278 37),Z3947,(R (R Z859 u89 89) u113 113)⟩⟩,⟨⟨Z161,Z1209,Z2679,(R Z4046 u27 27)⟩,⟨Z467,Z1608,(R (R (R Z3184 u58 58) u64 64) u190 190),Z4149⟩,⟨(R u71 Z739 71),(R u37 (R u7 Z1962 7) 37),Z3663,(R u71 Z739 71)⟩,⟨Z945,Z2346,Z3965,Z945⟩⟩,⟨⟨Z288,(R u122 Z1329 122),(R u50 Z2758 50),Z4067⟩,⟨Z525,Z1657,Z3310,Z525⟩,⟨Z776,Z2053,Z3811,Z776⟩,⟨Z1017,Z2382,Z3984,Z1017⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1434,(R (R Z2832 u51 51) u63 63),(R Z4102 u63 63)⟩,⟨Z594,(R (R Z1842 u44 44) u164 164),Z3359,Z594⟩,⟨Z800,(R (R Z2219 u105 105) u123 123),Z3910,Z800⟩,⟨Z1125,(R (R (R Z2456 u44 44) u64 64) u176 176),(R Z4007 u22 22),Z1125⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u71 Z1175 71),(R (R Z2641 u113 113) u123 123),(R Z4032 u26 26)⟩,⟨(R u1 Z398 1),(R (R Z1579 u27 27) u63 63),Z2894,(R Z4132 u43 43)⟩,⟨(R Z704 u94 94),(R u37 Z1906 37),Z3598,(R Z704 u94 94)⟩,⟨(R (R Z885 u22 22) u26 26),(R u101 Z2317 101),Z3951,(R (R Z885 u22 22) u26 26)⟩⟩,⟨⟨Z181,Z1215,Z2700,(R Z4052 u93 93)⟩,⟨Z478,(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R Z3259 u123 123) u125 125),(R Z4160 u51 51)⟩,⟨(R u71 Z751 71),(R u101 (R u71 Z1988 71) 101),Z3670,(R u71 Z751 71)⟩,⟨Z954,Z2359,Z3970,Z954⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z1389 u89 89) u123 123),(R u50 Z2770 50),(R Z4071 u43 43)⟩,⟨Z538,Z1712,(R Z3316 u124 124),Z538⟩,⟨Z782,Z2058,Z3824,Z782⟩,⟨Z1041,Z2411,Z3990,Z1041⟩⟩,⟨⟨(R u7 Z341 7),(R Z1446 u124 124),Z2837,Z4107⟩,⟨Z599,(R u37 Z1873 37),Z3385,Z599⟩,⟨Z804,Z2250,Z3926,Z804⟩,⟨Z1129,Z2463,(R (R Z4012 u22 22) u51 51),Z1129⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2189392 ok2189392)
