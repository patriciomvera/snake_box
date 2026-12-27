import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2487989 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3326221) (lf 286725) (lf 286725)) (lf 53330676293663) (lf 35738356211743) (lf 1144036915530088606)) (node (node (lf 1187857) (lf 3277119) (lf 1187857) (lf 1187857)) (lf 15369281699) (lf 125908377182341) (lf 57731273482311)) (node (node (lf 117108257235077) (lf 3457381) (lf 117108257235077) (lf 117108257235077)) (lf 1417261) (lf 14698586323) (lf 139104127393965)) (node (node (lf 120407194837147) (lf 1572928) (lf 120407194837147) (lf 120407194837147)) (lf 3691405347) (lf 9224371956933029675162) (lf 2072701))) (node (node (node (lf 4630814725) (lf 3490073) (lf 4630814725) (lf 4630814725)) (lf 123705863954589) (lf 106115691405471) (lf 123710025113761)) (node (node (lf 14026940553) (lf 3260743) (lf 14026940553) (lf 14026940553)) (lf 30239724199971) (lf 1044953874766020804) (lf 1071984270166999238)) (node (node (lf 47830836387863) (lf 3375473) (lf 47830836387863) (lf 47830836387863)) (lf 1062946280693907596) (lf 990910679573217476) (lf 140203773452463)) (node (lf 15944730714125) (lf 169328347856916) (lf 68725718556701) (lf 69826438225983))) (node (node (node (lf 9731907717) (lf 3178789) (lf 9731907717) (lf 9731907717)) (lf 8265006124671624773776) (lf 9371810785588483047582) (lf 6913024035)) (node (node (lf 12013723795) (lf 3424597) (lf 12013723795) (lf 12013723795)) (lf 15637733541) (lf 6241755205) (lf 7449960491)) (node (node (lf 963857191877664914) (lf 3441021) (lf 963857191877664914) (lf 963857191877664914)) (lf 12819243183) (lf 999917878962176150) (lf 1007699)) (node (lf 990879889489084556) (lf 1396149973036613654) (lf 139103053717709) (lf 1153061708313116862))) (node (node (node (lf 86321394720901) (lf 3375413) (lf 86321394720901) (lf 86321394720901)) (lf 12013854883) (lf 1153027620231053472) (lf 59930162274341)) (node (node (lf 46732801155093) (lf 3211615) (lf 46732801155093) (lf 46732801155093)) (lf 58827831861283) (lf 6510223437) (lf 68726792478765)) (node (node (lf 88520954912905) (lf 1277980) (lf 88520954912905) (lf 88520954912905)) (lf 4362477585) (lf 6376104027) (lf 8389615707)) (node (lf 10805829783) (lf 11585104751532957843482) (lf 12913153249393756520478) (lf 3293443)))) (node (node (node (node (lf 1335429) (lf 3260687) (lf 1335429) (lf 1335429)) (lf 35736342732817) (lf 34638576148527) (lf 53332689952801)) (node (node (lf 5435957261) (lf 3375425) (lf 5435957261) (lf 5435957261)) (lf 12148121765) (lf 21878325319) (lf 61029808365607)) (node (node (lf 117110136348821) (lf 3408231) (lf 117110136348821) (lf 117110136348821)) (lf 90673421184014633310388236) (lf 14698569875) (lf 1135037413930401964)) (node (node (lf 102815008776339) (lf 138552827412566) (lf 102815008776339) (lf 102815008776339)) (lf 12282405043) (lf 53332555816989) (lf 1711436586065690716))) (node (node (node (lf 13221568645) (lf 3244315) (lf 13221568645) (lf 13221568645)) (lf 88521223381137) (lf 140200686117047) (lf 141302345441441)) (node (node (lf 7674638256168252833928) (lf 3195211) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1324114368627269666) (lf 1044953874766020744) (lf 1071983720075411622)) (node (node (lf 10256632915856673923090) (lf 3482023) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 3288719403) (lf 990910679573102740) (lf 7449976913)) (node (lf 10478164982626875818004) (lf 99517816152213) (lf 123709890978005) (lf 1720444884026638398))) (node (node (node (lf 1122437) (lf 3227943) (lf 1122437) (lf 1122437)) (lf 2617548835) (lf 1441187619047604256) (lf 15772459235)) (node (node (lf 1220629) (lf 3359063) (lf 1220629) (lf 1220629)) (lf 127555161342116) (lf 7315496973) (lf 15906726115)) (node (node (lf 18143619768341) (lf 3359103) (lf 18143619768341) (lf 18143619768341)) (lf 16040452267) (lf 123709622509781) (lf 679987)) (node (lf 2214846491) (lf 100617327796375) (lf 9298167940976811344076) (lf 141304358772929))) (node (node (node (lf 112711552966797) (lf 3506485) (lf 112711552966797) (lf 112711552966797)) (lf 1351717) (lf 55531042021381) (lf 13134568224772871192612)) (node (node (lf 83417800140907063963435012) (lf 3318163) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 96218878664867) (lf 14027432081) (lf 8389501005)) (node (node (lf 972861642219094152) (lf 1409068) (lf 972861642219094152) (lf 972861642219094152)) (lf 12953460911) (lf 6376087579) (lf 8523833403)) (node (lf 12819095707) (lf 855786745484361882) (lf 123710025195735) (lf 3424517)))) (node (node (node (node (lf 872488965) (lf 3178773) (lf 872488965) (lf 872488965)) (lf 53328528744465) (lf 69823216705567) (lf 12986944728738600452128)) (node (node (lf 3288604689) (lf 3506497) (lf 3288604689) (lf 3288604689)) (lf 15369412773) (lf 14564253893) (lf 13208364209916567371814)) (node (node (lf 7822230220957885309074) (lf 3539303) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 97318390292645) (lf 51132995624981) (lf 8523735147)) (node (node (lf 981871590655615122) (lf 138553766936676) (lf 981871590655615122) (lf 981871590655615122)) (lf 12550856883) (lf 53332555767885) (lf 141304224653533))) (node (node (node (lf 11074183301) (lf 3391773) (lf 11074183301) (lf 11074183301)) (lf 123705863938193) (lf 105015911309471) (lf 9445746397716005126304)) (node (node (lf 5570207763) (lf 3490125) (lf 5570207763) (lf 5570207763)) (lf 12282355879) (lf 1794253) (lf 15638257893)) (node (node (lf 118207768879251) (lf 3539315) (lf 118207768879251) (lf 118207768879251)) (lf 3154468903) (lf 52232641372183) (lf 7449747505)) (node (lf 88521223397525) (lf 99517749035156) (lf 121510733455517) (lf 141304358887615))) (node (node (node (lf 1253513) (lf 3244331) (lf 1253513) (lf 1253513)) (lf 6644097059) (lf 1441187619047604256) (lf 15772442787)) (node (node (lf 29139004465171) (lf 3490135) (lf 29139004465171) (lf 29139004465171)) (lf 127555161325704) (lf 15906513101) (lf 16040943787)) (node (node (lf 1261021641035644936) (lf 3473791) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 8781505959783715651750) (lf 123709622509721) (lf 2056371)) (node (lf 2080595991) (lf 104465887019158) (lf 1826911) (lf 141304157438144))) (node (node (node (lf 253969) (lf 3424567) (lf 253969) (lf 253969)) (lf 29140078338053) (lf 15369609413) (lf 130307497435301)) (node (node (lf 117108257235091) (lf 3440993) (lf 117108257235091) (lf 117108257235091)) (lf 129205167038635) (lf 1728595) (lf 59930162339885)) (node (node (lf 32437673631771) (lf 102266795671606) (lf 32437673631771) (lf 32437673631771)) (lf 12953460881) (lf 14967087323) (lf 16980599019)) (node (lf 14966841503) (lf 1126002723126591642) (lf 123710025162911) (lf 3547567)))) (node (node (node (node (lf 2483134469) (lf 3277079) (lf 2483134469) (lf 2483134469)) (lf 87046200935750735069642768) (lf 96114251527134608856825886) (lf 141302345490653)) (node (node (lf 10805715085) (lf 3195205) (lf 10805715085) (lf 10805715085)) (lf 125905692565637) (lf 15638077637) (lf 131407277777123)) (node (node (lf 1237015) (lf 3441003) (lf 1237015) (lf 1237015)) (lf 130303739076749) (lf 1531270608053633044) (lf 69826438324327)) (node (node (lf 1286173) (lf 139654889193596) (lf 1286173) (lf 1286173)) (lf 12550824083) (lf 53332555702301) (lf 139105000063196))) (node (node (node (lf 1122313) (lf 3359007) (lf 1122313) (lf 1122313)) (lf 123708011454617) (lf 140200551833775) (lf 6913040483)) (node (node (lf 10403094675) (lf 3277139) (lf 10403094675) (lf 10403094675)) (lf 127005875364007) (lf 1679437) (lf 1925227)) (node (node (lf 100615985488019) (lf 3219847) (lf 100615985488019) (lf 100615985488019)) (lf 7449468967) (lf 1540282755446259734) (lf 1657385143260479536)) (node (lf 121506572230797) (lf 34638307581975) (lf 123709890928797) (lf 140203773386943))) (node (node (node (lf 24740957888517) (lf 3440941) (lf 24740957888517) (lf 24740957888517)) (lf 11476967587) (lf 106115624206496) (lf 55531981545509)) (node (node (lf 29139004497941) (lf 3195229) (lf 29139004497941) (lf 29139004497941)) (lf 32438613270563) (lf 15906611405) (lf 7315742821)) (node (node (lf 84122774184073) (lf 1245208) (lf 84122774184073) (lf 84122774184073)) (lf 4362477615) (lf 14564368537) (lf 137454121795762)) (node (lf 6375596055) (lf 1531963) (lf 53332690001951) (lf 3227907))) (node (node (node (lf 1302673) (lf 3391803) (lf 1302673) (lf 1302673)) (lf 10773132750418740527108) (lf 15369543813) (lf 1044961022799544484)) (node (node (lf 86321931657349) (lf 3309923) (lf 86321931657349) (lf 86321931657349)) (lf 837765199746654370) (lf 6107619411) (lf 139104127639725)) (node (node (lf 10404368998033204142098) (lf 138550679928886) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 3959857203) (lf 14967070931) (lf 17114816731)) (node (lf 35736342749213) (lf 35738356244527) (lf 140202699612319) (lf 3227913))))) (node (node (node (node (node (lf 286739) (lf 3162383) (lf 286739) (lf 286739)) (lf 18143888220177) (lf 69823350956087) (lf 1843297)) (node (node (lf 1140957193) (lf 3309887) (lf 1140957193) (lf 1140957193)) (lf 99517413499043) (lf 1026937276964839556) (lf 61029942616135)) (node (node (lf 117110136316053) (lf 3506533) (lf 117110136316053) (lf 117110136316053)) (lf 26941055131685) (lf 14295916691) (lf 1135037413930598604)) (node (node (lf 102814874558611) (lf 1736788) (lf 102814874558611) (lf 102814874558611)) (lf 3691405331) (lf 1810525) (lf 1711436586065690716))) (node (node (node (lf 78582687194285503361908741) (lf 3522841) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 106113677910169) (lf 140200686117051) (lf 141302345490593)) (node (node (lf 11879587985) (lf 3293511) (lf 11879587985) (lf 11879587985)) (lf 56628540137507) (lf 972891882010476680) (lf 1071984270166999206)) (node (node (lf 47832447000599) (lf 3408241) (lf 47832447000599) (lf 47832447000599)) (lf 1062944631225090188) (lf 990910679573217428) (lf 131407344877742)) (node (lf 51129237069845) (lf 1387137825643986964) (lf 68725718491165) (lf 1720444884832075870))) (node (node (node (lf 9731907717) (lf 3309861) (lf 9731907717) (lf 9731907717)) (lf 8265006124671624741008) (lf 9371806279240076607646) (lf 7181459491)) (node (node (lf 14161207443) (lf 3473749) (lf 14161207443) (lf 14161207443)) (lf 11879637129) (lf 5167947789) (lf 7181459499)) (node (node (lf 963870386419859607) (lf 3473789) (lf 963870386419859607) (lf 963870386419859607)) (lf 16040468655) (lf 972895731106496662) (lf 1007667)) (node (lf 990878240020267148) (lf 11437260579116744491030) (lf 121510330736797) (lf 1148555359906676926))) (node (node (node (lf 95117487743109) (lf 3391797) (lf 95117487743109) (lf 95117487743109)) (lf 15235080355) (lf 140750441808032) (lf 13134568226422340206660)) (node (node (lf 29139004465157) (lf 3244383) (lf 29139004465157) (lf 29139004465157)) (lf 10994520702001000833058) (lf 6510223377) (lf 8389501029)) (node (node (lf 720660063086346376) (lf 138548935098396) (lf 720660063086346376) (lf 720660063086346376)) (lf 11215908654132681342992) (lf 6241869907) (lf 8389615675)) (node (lf 12819112095) (lf 11585104749883086422042) (lf 12913288357932669026334) (lf 3326211)))) (node (node (node (node (lf 1335443) (lf 3293455) (lf 1335443) (lf 1335443)) (lf 53328528777233) (lf 34638576148511) (lf 1585320401457348688)) (node (node (lf 2214731785) (lf 3408193) (lf 2214731785) (lf 2214731785)) (lf 11611185285) (lf 15503909063) (lf 56631493189671)) (node (node (lf 117110136283269) (lf 3424615) (lf 117110136283269) (lf 117110136283269)) (lf 11068532859376786292748) (lf 981902380739747986) (lf 1135037413527748780)) (node (node (lf 120409073901723) (lf 1835104) (lf 120409073901723) (lf 120409073901723)) (lf 12550840499) (lf 68725718605909) (lf 1711436586065690716))) (node (node (node (lf 10000375941) (lf 3277083) (lf 10000375941) (lf 10000375941)) (lf 106113677893785) (lf 140200686117039) (lf 9445746397716005191888)) (node (node (lf 1204243) (lf 3244363) (lf 1204243) (lf 1204243)) (lf 11745419427) (lf 1044953874766004360) (lf 1908841)) (node (node (lf 10256777031044749778962) (lf 3359091) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 3288719399) (lf 1761367) (lf 7449976881)) (node (lf 10478164982626875817996) (lf 12148162724) (lf 139103322218715) (lf 14093884496544365527102))) (node (node (node (lf 10268844169) (lf 3260711) (lf 10268844169) (lf 10268844169)) (lf 2885984291) (lf 175926223028272) (lf 15369789603)) (node (node (lf 15944596496403) (lf 3408215) (lf 15944596496403) (lf 15944596496403)) (lf 1044931881714614408) (lf 100344827939109294114897932) (lf 15906726059)) (node (node (lf 10330320810210796666888) (lf 3383707) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 12819226791) (lf 14564384981) (lf 1666398938913718322)) (node (lf 2214846487) (lf 105015642742935) (lf 8265136760400524181660) (lf 141304224555201))) (node (node (node (lf 918820095555379332) (lf 3522869) (lf 918820095555379332) (lf 918820095555379332)) (lf 29140078338083) (lf 1459212463857246212) (lf 13134568226422339960868)) (node (node (lf 83418980732527781374738436) (lf 3342687) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 102816082665643) (lf 123709085556881) (lf 8389500973)) (node (node (lf 972865490711134344) (lf 138550008840236) (lf 972865490711134344) (lf 972865490711134344)) (lf 12953460909) (lf 6107586587) (lf 8255266875)) (node (lf 14966579355) (lf 1126004372998078634) (lf 140202833862875) (lf 3449251)))) (node (node (node (node (lf 1409359877) (lf 3195157) (lf 1409359877) (lf 1409359877)) (lf 53330676293657) (lf 69823216672815) (lf 1585320401457250336)) (node (node (lf 5436088337) (lf 3522881) (lf 5436088337) (lf 5436088337)) (lf 15369281669) (lf 13356277897) (lf 13208337187768711561254)) (node (node (lf 7822230218758660702340) (lf 3309929) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 130304007577771) (lf 46734814781461) (lf 8523735143)) (node (node (lf 981886983952629915) (lf 1884262) (lf 981886983952629915) (lf 981886983952629915)) (lf 12282388643) (lf 68725987057749) (lf 1153060609606910172))) (node (node (node (lf 13221666949) (lf 3440925) (lf 13221666949) (lf 13221666949)) (lf 123708011454621) (lf 140200551866551) (lf 9445746397715736690848)) (node (node (lf 1812127763) (lf 3211601) (lf 1812127763) (lf 1812127763)) (lf 15503581351) (lf 1925325) (lf 15638257893)) (node (node (lf 100615985504407) (lf 3252619) (lf 100615985504407) (lf 100615985504407)) (lf 4228243499) (lf 1540282755446358086) (lf 7315529777)) (node (lf 88521223397517) (lf 12148048020) (lf 139103053766813) (lf 141304358756543))) (node (node (node (lf 1155085) (lf 3309867) (lf 1155085) (lf 1155085)) (lf 6644129827) (lf 175926222913568) (lf 1053968771944571042)) (node (node (lf 46731190509587) (lf 3539287) (lf 46731190509587) (lf 46731190509587)) (lf 1400875) (lf 14832738501) (lf 15772442795)) (node (node (lf 1261025489527685128) (lf 3506559) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 1450033) (lf 14564384921) (lf 1859795)) (node (lf 4228112411) (lf 100617260679318) (lf 53332690034775) (lf 3162371))) (node (node (node (lf 385041) (lf 3506487) (lf 385041) (lf 385041)) (lf 55528894341157) (lf 13758931077) (lf 1062977070778040516)) (node (node (lf 99516339626131) (lf 3490145) (lf 99516339626131) (lf 99516339626131)) (lf 102816082649251) (lf 5839167571) (lf 68726792233005)) (node (node (lf 32437539397651) (lf 117659958689846) (lf 32437539397651) (lf 32437539397651)) (lf 864788446912544912) (lf 14832853203) (lf 16980599003)) (node (lf 8191210140627843104918) (lf 9224227823600260169882) (lf 140202833862815) (lf 3383707)))) (node (node (node (node (lf 4630618117) (lf 3375385) (lf 4630618117) (lf 4630618117)) (lf 87046201075363972919820304) (lf 96114251522628260181950494) (lf 123710025212065)) (node (node (lf 11879456909) (lf 3227973) (lf 11879456909) (lf 11879456909)) (lf 125906229436549) (lf 15638143173) (lf 128108608643271)) (node (node (lf 30238247673875) (lf 3457387) (lf 30238247673875) (lf 30238247673875)) (lf 792728653582860428) (lf 12544200348022960848916) (lf 69826438291503)) (node (lf 18143888236565) (lf 6863008549520194945170) (lf 68725987057693) (lf 140754468831452))) (node (node (node (lf 13745036271621) (lf 3522847) (lf 13745036271621) (lf 13745036271621)) (lf 123708011454609) (lf 140200551833759) (lf 7181475939)) (node (node (lf 12013707411) (lf 3342675) (lf 12013707411) (lf 12013707411)) (lf 1035927981531652258) (lf 5436448837) (lf 7449976939)) (node (node (lf 118209782145171) (lf 3375485) (lf 118209782145171) (lf 118209782145171)) (lf 7449600047) (lf 12617996332616565440534) (lf 1657385143260282928)) (node (lf 720662262378037388) (lf 1396149973036711974) (lf 139103322218701) (lf 1153061709118554334))) (node (node (node (lf 42334217805837) (lf 3457325) (lf 42334217805837) (lf 42334217805837)) (lf 12013838499) (lf 140750441922736) (lf 59930430971973)) (node (node (lf 46731190542357) (lf 3277149) (lf 46731190542357) (lf 46731190542357)) (lf 58826892337187) (lf 14832738445) (lf 8389501035)) (node (node (lf 119307280507029) (lf 138548666662936) (lf 119307280507029) (lf 119307280507029)) (lf 35737416605713) (lf 15101272217) (lf 2056315)) (node (lf 6375858207) (lf 11584834533905444192282) (lf 69825498701855) (lf 3252619))) (node (node (node (lf 1433745) (lf 3440955) (lf 1433745) (lf 1433745)) (lf 10773348923200854310916) (lf 125908377247941) (lf 1062975421309026468)) (node (node (lf 99516339658901) (lf 3375461) (lf 99516339658901) (lf 99516339658901)) (lf 1053937981860438178) (lf 5839151123) (lf 139104127590605)) (node (node (lf 10404369013426501148690) (lf 123157785346106) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 3557187619) (lf 14967070875) (lf 17114816699)) (node (lf 53328528793629) (lf 35738356244511) (lf 140202699579551) (lf 3178765))))) (node (node (node (node (node (lf 141839281831940) (lf 3211535) (lf 141839281831940) (lf 141839281831940)) (lf 35736342732825) (lf 69823350956079) (lf 53332690051153)) (node (node (lf 2214731789) (lf 3326271) (lf 2214731789) (lf 2214731789)) (lf 125905692565667) (lf 1630279) (lf 61029942616103)) (node (node (lf 99516339626117) (lf 3539301) (lf 99516339626117) (lf 99516339626117)) (lf 59926672416811) (lf 14698602707) (lf 1135037413930598572)) (node (node (lf 120407060603027) (lf 138552693194836) (lf 120407060603027) (lf 120407060603027)) (lf 3959840803) (lf 53332555817045) (lf 208915598884972))) (node (node (node (lf 10000343173) (lf 3162395) (lf 10000343173) (lf 10000343173)) (lf 123705863954585) (lf 106115691372719) (lf 141302345474265)) (node (node (lf 14027071633) (lf 3342663) (lf 14027071633) (lf 14027071633)) (lf 56628540203047) (lf 1044949476048404616) (lf 1044962122311188646)) (node (node (lf 47832446984211) (lf 3441009) (lf 47832446984211) (lf 47832446984211)) (lf 1062946280693858444) (lf 972894631594852500) (lf 139654017663150)) (node (lf 51129505521677) (lf 1387137825643986964) (lf 105180088500219139439820828) (lf 1720444884832075838))) (node (node (node (lf 10268778629) (lf 3162407) (lf 10268778629) (lf 10268778629)) (lf 8265006124671490523280) (lf 1581121) (lf 13060772241828668530722)) (node (node (lf 12013756563) (lf 3490133) (lf 12013756563) (lf 12013756563)) (lf 15637815463) (lf 7315628109) (lf 109412288176133265261609002)) (node (node (lf 963870386419851410) (lf 3506557) (lf 963870386419851410) (lf 963870386419851410)) (lf 11745452199) (lf 999917878962077846) (lf 811091)) (node (lf 990879889489035404) (lf 105015642841255) (lf 139103053717661) (lf 141304359002337))) (node (node (node (lf 95118293082253) (lf 3424565) (lf 95118293082253) (lf 95118293082253)) (lf 15235113123) (lf 1613893) (lf 13134568226422340206628)) (node (node (lf 46732801187861) (lf 3277151) (lf 46732801187861) (lf 46732801187861)) (lf 10994736874783114616866) (lf 1513262256791060496) (lf 7315693645)) (node (node (lf 7969714099905612644488) (lf 139648446742556) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 11879702701) (lf 6241869851) (lf 8523833451)) (node (lf 14966595743) (lf 94905178124557991190806554) (lf 12913288357932668993566) (lf 3350935)))) (node (node (node (node (lf 10872832132) (lf 3326223) (lf 10872832132) (lf 10872832132)) (lf 53330676293661) (lf 69823216705591) (lf 12986944728738600452128)) (node (node (lf 3288473609) (lf 3440961) (lf 3288473609) (lf 3288473609)) (lf 15369347237) (lf 15436792007) (lf 61029808136231)) (node (node (lf 6641530511650192507012) (lf 3457383) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 11068532857727317475340) (lf 1744981) (lf 1957999)) (node (node (lf 120409073868947) (lf 138553498501216) (lf 120409073868947) (lf 120409073868947)) (lf 12148170915) (lf 51133398294557) (lf 208915598770268))) (node (node (node (lf 11074117765) (lf 3326235) (lf 11074117765) (lf 11074117765)) (lf 123705863938201) (lf 140200686117023) (lf 8302034753247350751392)) (node (node (lf 1543675923) (lf 3260747) (lf 1543675923) (lf 1543675923)) (lf 12282290339) (lf 876635) (lf 7047274597)) (node (node (lf 10256777044239291965458) (lf 3391859) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 4228259887) (lf 52232641470535) (lf 7449944145)) (node (lf 10478164980977407000588) (lf 12148162708) (lf 123709890977949) (lf 141304358985919))) (node (node (node (lf 10268844169) (lf 3309863) (lf 10268844169) (lf 10268844169)) (lf 6644080675) (lf 175926223028256) (lf 15772475619)) (node (node (lf 29138736029715) (lf 3424599) (lf 29138736029715) (lf 29138736029715)) (lf 127554490237064) (lf 14027432133) (lf 16040943843)) (node (node (lf 10330320810210796666888) (lf 3408255) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 16040452263) (lf 119311441764505) (lf 2056419)) (node (lf 4228128799) (lf 855784546461073558) (lf 9298167940976811278492) (lf 141304291885280))) (node (node (node (lf 918828891648401540) (lf 3359031) (lf 918828891648401540) (lf 918828891648401540)) (lf 55528357404707) (lf 1459221259950268420) (lf 130307497681061)) (node (node (lf 86321931657363) (lf 3375457) (lf 86321931657363) (lf 86321931657363)) (lf 102815948431523) (lf 15101206673) (lf 68726792429645)) (node (node (lf 972865490711117960) (lf 116560312827956) (lf 972865490711117960) (lf 972865490711117960)) (lf 11879686289) (lf 8255135771) (lf 8255135803)) (node (lf 12819095703) (lf 1126004372998078618) (lf 123710025195679) (lf 3482023)))) (node (node (node (node (lf 2483101701) (lf 3211543) (lf 2483101701) (lf 2483101701)) (lf 53330676293649) (lf 69823216672799) (lf 1585320401323032608)) (node (node (lf 5436219409) (lf 3547567) (lf 5436219409) (lf 5436219409)) (lf 99517413499013) (lf 14564335815) (lf 13208364209916567142438)) (node (node (lf 7822230220957683957892) (lf 3359083) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 130303739125925) (lf 1531274456545771588) (lf 7449927727)) (node (node (lf 981886983818403986) (lf 2064508) (lf 981886983818403986) (lf 981886983818403986)) (lf 12282388627) (lf 53332555767837) (lf 140754468946156))) (node (node (node (lf 13221798021) (lf 3490077) (lf 13221798021) (lf 13221798021)) (lf 106113677861009) (lf 140200551866543) (lf 9445746396616225063072)) (node (node (lf 82814444134824463330082835) (lf 3342673) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 15503646887) (lf 1925339) (lf 1908967)) (node (node (lf 118208171548823) (lf 3449251) (lf 118208171548823) (lf 118208171548823)) (lf 7449468971) (lf 1540282755446358038) (lf 7047094321)) (node (lf 86322065875085) (lf 1499191) (lf 123709890928845) (lf 140204578824383))) (node (node (node (lf 24740152582149) (lf 3326251) (lf 24740152582149) (lf 24740152582149)) (lf 87650737709102135901454371) (lf 141300197744817) (lf 1876069)) (node (node (lf 46732801122323) (lf 3440987) (lf 46732801122323) (lf 46732801122323)) (lf 25841543503907) (lf 15906480325) (lf 9224444023324234498218)) (node (node (lf 1261025489527668744) (lf 3539327) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 35737416622125) (lf 15101272277) (lf 1859763)) (node (lf 6375596059) (lf 104465886920854) (lf 69825498701915) (lf 3187075))) (node (node (node (lf 385055) (lf 3522871) (lf 385055) (lf 385055)) (lf 55528357404677) (lf 15369674949) (lf 1062977070778040484)) (node (node (lf 117108525670547) (lf 3514795) (lf 117108525670547) (lf 117108525670547)) (lf 129205167055019) (lf 6107603027) (lf 139104127639781)) (node (node (lf 50031738724379) (lf 123157516910646) (lf 50031738724379) (lf 50031738724379)) (lf 1466419) (lf 16846135515) (lf 16980598971)) (node (lf 1318945) (lf 1564735) (lf 140202699612375) (lf 3178761)))) (node (node (node (node (lf 2483200005) (lf 3408153) (lf 2483200005) (lf 2483200005)) (lf 88521357631641) (lf 106115691405495) (lf 141302345490649)) (node (node (lf 10805715081) (lf 3211591) (lf 10805715081) (lf 10805715081)) (lf 8412526040113556504708) (lf 15637979273) (lf 131407143526599)) (node (node (lf 47830433718291) (lf 3539307) (lf 47830433718291) (lf 47830433718291)) (lf 1062946280693907620) (lf 1531274456545656852) (lf 140203773485287)) (node (lf 18143888236557) (lf 1482805) (lf 68725718556749) (lf 2089087))) (node (node (node (lf 145136608681988) (lf 3178785) (lf 145136608681988) (lf 145136608681988)) (lf 8264866511433774596240) (lf 7084410014100092207262) (lf 6778806307)) (node (node (lf 14161191059) (lf 3375445) (lf 14161191059) (lf 14161191059)) (lf 11879637157) (lf 6241787981) (lf 7315742763)) (node (node (lf 118209782210711) (lf 3391869) (lf 118209782210711) (lf 118209782210711)) (lf 11879702699) (lf 122610110881943) (lf 1657384043480219696)) (node (lf 8117288054694580748428) (lf 1396149973036711958) (lf 123709890863261) (lf 1153061709118554302))) (node (node (node (lf 9887797112474236461060) (lf 3522861) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 15235063971) (lf 140750441922720) (lf 59930430971941)) (node (node (lf 29138736029701) (lf 3342685) (lf 29138736029701) (lf 29138736029701)) (lf 58827831877675) (lf 15906480269) (lf 7315742765)) (node (node (lf 88520954929289) (lf 100066027552796) (lf 88520954929289) (lf 88520954929289)) (lf 4362477613) (lf 1008925627905638552) (lf 8523849851)) (node (lf 86441664369572614550798358) (lf 11585104751532957909034) (lf 69825364451415) (lf 3260675))) (node (node (node (lf 1433759) (lf 3522875) (lf 1433759) (lf 1433759)) (lf 11611185315) (lf 117111747289221) (lf 1062977070777794724)) (node (node (lf 117108525703317) (lf 3391845) (lf 117108525703317) (lf 117108525703317)) (lf 1053944579064430763) (lf 12470404365078758055954) (lf 139104127590573)) (node (node (lf 87421711769747) (lf 1523770) (lf 87421711769747) (lf 87421711769747)) (lf 3557187603) (lf 14698569883) (lf 16846250171)) (node (lf 35736342749209) (lf 69823350956091) (lf 1008928926708973726) (lf 3195149))))) (node (node (node (node (node (lf 1204357) (lf 3244303) (lf 1204357) (lf 1204357)) (lf 53328528777241) (lf 69823350956063) (lf 53332690051105)) (node (node (lf 3288473613) (lf 3350935) (lf 3288473613) (lf 3288473613)) (lf 125906229436579) (lf 21878194247) (lf 61029808365639)) (node (node (lf 117108525670533) (lf 3359079) (lf 117108525670533) (lf 117108525670533)) (lf 11068532859376786292772) (lf 14430134419) (lf 1067481769849749676)) (node (node (lf 120409073885339) (lf 1753174) (lf 120409073885339) (lf 120409073885339)) (lf 3959840787) (lf 68725987057755) (lf 208915598884956))) (node (node (node (lf 11074084997) (lf 3195163) (lf 11074084997) (lf 11074084997)) (lf 123708011454623) (lf 106115691372703) (lf 141302345474257)) (node (node (lf 14027202705) (lf 3162443) (lf 14027202705) (lf 14027202705)) (lf 1324087980348203042) (lf 1044953874094915720) (lf 1071984270166769830)) (node (node (lf 47832447049751) (lf 3457393) (lf 47832447049751) (lf 47832447049751)) (lf 1433647) (lf 990909030104334484) (lf 139654017630382)) (node (lf 10477894764999764770828) (lf 169328347742228) (lf 105181121531399715726917660) (lf 1720444884831944766))) (node (node (node (lf 10268778629) (lf 3211559) (lf 10268778629) (lf 10268778629)) (lf 1335331) (lf 35738356162593) (lf 15504023779)) (node (node (lf 7748434236364146507923) (lf 3539285) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 96768164659336) (lf 6241755149) (lf 16040960235)) (node (node (lf 1253401) (lf 3539325) (lf 1253401) (lf 1253401)) (lf 12819226795) (lf 999917328870719638) (lf 811059)) (node (lf 1302559) (lf 105015642841239) (lf 139103053652125) (lf 141304359002305))) (node (node (node (lf 95118293049477) (lf 3473717) (lf 95118293049477) (lf 95118293049477)) (lf 8338730055520019054755) (lf 55531042086981) (lf 13134550210374361710628)) (node (node (lf 46732801122309) (lf 3293535) (lf 46732801122309) (lf 46732801122309)) (lf 10994736881380318601250) (lf 15101206733) (lf 7315693613)) (node (node (lf 972865490711134356) (lf 102266124582956) (lf 972865490711134356) (lf 972865490711134356)) (lf 106114751783085) (lf 8255168603) (lf 8523833435)) (node (lf 10671579287) (lf 105015911211163) (lf 12913288357382577635358) (lf 3416479)))) (node (node (node (node (lf 1089541) (lf 3358995) (lf 1089541) (lf 1089541)) (lf 35736342700049) (lf 69823216705583) (lf 1585320401457348640)) (node (node (lf 5435957257) (lf 3473729) (lf 5435957257) (lf 5435957257)) (lf 12148056197) (lf 14027382981) (lf 13208364209916567371846)) (node (node (lf 7822122132367603810436) (lf 3506535) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 11068532859376786243596) (lf 51132995625029) (lf 7449960551)) (node (node (lf 837756402579759250) (lf 1867876) (lf 837756402579759250) (lf 837756402579759250)) (lf 12148170899) (lf 68725718605853) (lf 141304224768237))) (node (node (node (lf 13221601413) (lf 3375389) (lf 13221601413) (lf 13221601413)) (lf 106113677893777) (lf 105015911309487) (lf 9445746397716005191840)) (node (node (lf 1812111379) (lf 3342667) (lf 1812111379) (lf 1812111379)) (lf 15503515811) (lf 181426532859980) (lf 197919140266084)) (node (node (lf 100615582834835) (lf 3424627) (lf 100615582834835) (lf 100615582834835)) (lf 7449485359) (lf 52232641470487) (lf 7449944113)) (node (lf 10478164982626875768844) (lf 99517749035156) (lf 139103053766869) (lf 141304358887647))) (node (node (node (lf 1187977) (lf 3195179) (lf 1187977) (lf 1187977)) (lf 2886000675) (lf 1441187619047604256) (lf 15504007331)) (node (node (lf 46730922074131) (lf 3473751) (lf 46730922074131) (lf 46730922074131)) (lf 127555161342088) (lf 14832771277) (lf 16846282987)) (node (node (lf 1261025489527685140) (lf 3441023) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 16040583343) (lf 15101272279) (lf 2056403)) (node (lf 6375612447) (lf 104465887019174) (lf 9298154428528259072156) (lf 141304291655872))) (node (node (node (lf 918828892453707908) (lf 3408183) (lf 918828892453707908) (lf 918828892453707908)) (lf 55528894275619) (lf 14295867589) (lf 125909316706469)) (node (node (lf 99516071190675) (lf 3408225) (lf 99516071190675) (lf 99516071190675)) (lf 129204227498147) (lf 123159329734800) (lf 68726792429613)) (node (node (lf 1269787) (lf 1474612) (lf 1269787) (lf 1269787)) (lf 106114751766673) (lf 104576584825608357357961242) (lf 17114833147)) (node (lf 14966579351) (lf 1126004372998013082) (lf 140202833862871) (lf 3514795)))) (node (node (node (node (lf 4630585349) (lf 3227927) (lf 4630585349) (lf 4630585349)) (lf 87045020344130017658339344) (lf 96111964126363120197550110) (lf 123710025212113)) (node (node (lf 9731940489) (lf 3178821) (lf 9731940489) (lf 9731940489)) (lf 125906229502117) (lf 15638143175) (lf 13208364209366475784230)) (node (node (lf 7822230220957885309060) (lf 3391851) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 130303739125901) (lf 1531274456545771540) (lf 8523735087)) (node (node (lf 981886983952621714) (lf 2080894) (lf 981886983952621714) (lf 981886983952621714)) (lf 12550824099) (lf 68725987057741) (lf 140754468946140))) (node (node (node (lf 7231862348606289805445) (lf 3522845) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 123705863905425) (lf 140200551866527) (lf 1859683)) (node (node (lf 10134659219) (lf 3227987) (lf 10134659219) (lf 10134659219)) (lf 127005875298467) (lf 15705260236) (lf 1908965)) (node (node (lf 118209782161559) (lf 3187075) (lf 118209782161559) (lf 118209782161559)) (lf 4228243495) (lf 1540278906820018198) (lf 1657385143260479568)) (node (lf 121506572230805) (lf 30239992635415) (lf 139103322218709) (lf 140204578693311))) (node (node (node (lf 24740957921293) (lf 3391789) (lf 24740957921293) (lf 24740957921293)) (lf 11208532131) (lf 141300197744801) (lf 57731139264581)) (node (node (lf 15944596496389) (lf 3490139) (lf 15944596496389) (lf 15944596496389)) (lf 32438747504683) (lf 13758931085) (lf 1941613)) (node (node (lf 88520954929301) (lf 116558433779736) (lf 88520954929301) (lf 88520954929301)) (lf 3288719405) (lf 123709622493337) (lf 1728691)) (node (lf 4228112407) (lf 855784546461073558) (lf 69825498701911) (lf 3195139))) (node (node (node (lf 148437157003280) (lf 3359035) (lf 148437157003280) (lf 148437157003280)) (lf 55528894275589) (lf 14295801989) (lf 8707908163813707907236)) (node (node (lf 117110136283283) (lf 3539297) (lf 117110136283283) (lf 117110136283283)) (lf 129205167022243) (lf 5704933395) (lf 130307900350637)) (node (node (lf 50031738740763) (lf 1490998) (lf 50031738740763) (lf 50031738740763)) (lf 3691421747) (lf 14832853147) (lf 17114816747)) (node (lf 18144022470681) (lf 35738356244535) (lf 122610245099679) (lf 3211529)))) (node (node (node (node (lf 4630683653) (lf 3424537) (lf 4630683653) (lf 4630683653)) (lf 106113677910173) (lf 106115691405487) (lf 141302345490641)) (node (node (lf 11879456905) (lf 3227975) (lf 11879456905) (lf 11879456905)) (lf 1368103) (lf 15638143185) (lf 127008828350631)) (node (node (lf 30238650343447) (lf 3285391) (lf 30238650343447) (lf 30238650343447)) (lf 8707655931444491223180) (lf 119311307530437) (lf 140203773485231)) (node (lf 51129505521691) (lf 169328347856932) (lf 51132995575837) (lf 69827243663423))) (node (node (node (lf 84122371432581) (lf 3359011) (lf 84122371432581) (lf 84122371432581)) (lf 8265006124671624773784) (lf 9371810785588751483038) (lf 7181492323)) (node (node (lf 10403111059) (lf 3391829) (lf 10403111059) (lf 10403111059)) (lf 11208532105) (lf 5436448781) (lf 7449960547)) (node (node (lf 819742003801809042) (lf 3416479) (lf 819742003801809042) (lf 819742003801809042)) (lf 11879702695) (lf 999917878962176198) (lf 1007715)) (node (lf 990879889489084564) (lf 1396146124410372118) (lf 139103322218653) (lf 1153061709118423230))) (node (node (node (lf 9887797121270329483268) (lf 3178801) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 11476983971) (lf 1153027620231053472) (lf 57731139018789)) (node (node (lf 46730922074117) (lf 3162463) (lf 46730922074117) (lf 46730922074117)) (lf 58827831894059) (lf 1712209) (lf 68726792478821)) (node (node (lf 119307817394327) (lf 123155772080156) (lf 119307817394327) (lf 119307817394327)) (lf 3288702993) (lf 1794139) (lf 8389615723)) (node (lf 10805829787) (lf 11585104751532957909018) (lf 69825364418591) (lf 3285391))) (node (node (node (lf 11678236816) (lf 3244351) (lf 11678236816) (lf 11678236816)) (lf 12148056227) (lf 125907840311429) (lf 1892455)) (node (node (lf 99516071190661) (lf 3424613) (lf 99516071190661) (lf 99516071190661)) (lf 1053944579064422562) (lf 14430150867) (lf 130307497500845)) (node (node (lf 102815008792731) (lf 138550948364346) (lf 102815008792731) (lf 102815008792731)) (lf 3959873587) (lf 16846119067) (lf 16846119099)) (node (lf 53328528793625) (lf 35738356211759) (lf 1144037465621479582) (lf 3244301))))))
set_option maxRecDepth 524288 in
private def p2487989 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x112a50cca1910ed2e5e2808520972b0a0433a49499292252c4304b938c9219ca5c8c1010a492e3e0238477094d2e3623785209717028c1a1807e8fab1f5445384ae97131c4c2eb87a8970f24e43eb4b8586c2138c39e4b838d6a12325c0c3ed0af61f0a5bfc75d0f092df61bc83a516f727dc3c24b79926a25025bbc6c70e4a0d3c1a483ea848b122c52c87530d4908fe11f807904892dd60f5857b0bfd2dce279853496e303841d087490a312dbe31c869096db1da41ee4b6b8e861e9a4ebc9d7073d2da61a68343059d2d9e3b183f70f0e27ac2274b659282230649a88c096c70dac59c4b61881a0ef25afc4f10a812d763a1878696b720d45acc07f16af05fc21883ec906b0bac41a4b5586d211645a9c34b059d2d4623a8672969f13d42c5851a969b1c4c39b4a618f8e29825a5c48b0a8d2d263258674915322a42574b4786fe0fdc1ef4835885e0faa3f7c7ef10692d161c483ac96870de41d24b41886a10dc03f4b3f86f22c2a59ec7c5167717bc3df4b3984fa0b1a59bc2ed07e126661fa840313320fb259ac0fd1667171427f852293331dd43bd8998964f2c9c0d34ad5883e2b52598c5d70f4d2cbe0ef83ed07e22c260f18b08965b0d9403f4b2b88660f42594c42f07992c9e4dc8832964b1d4c2914b2381e60eb2590ca3b163f26bc1d54b1d89ce18d258dc5690aca184258cca4912752c5e167825705a12c562c98614962710741e84b11856201fa587ca170a312c36176831c9617285c1d24b09868e01fa583c28105992c16323867296071bf433a4b0185060eaa418c93f10612bfe54c83a695fb1354269879295f70ad41664af98ede1e4a431c3a70fcf1f9c43148a1923e228257bc0ef075d2bd63bd83f294b3122c2a147e78fce2962579c75d15e31bbc3c24aef8b422bb63b1878695d71d043c34ac7861e2b1c3c24ae99252250a573c36b05120b42572c4750cf12b8e13e836505560b2a570c2ad07260f4a56fc2ad058d2b761bb83a28fdb1fb44804adb88521ef256cc38907552b5e18d831d09ba01aa56ac42100fd2b4e480892911852b46158842507a92b3e47a8944959b0d04565c1e300fd2b2614086788fdb0e943f68866906f1fc441b48bf917e24fc4914ac79286216e494885a958b0da403f4ac3924623f649f88fc95830b44167825705392afe16983f0957b09fc1d54abb88460fb2266c4a9094e13342414a9f8b2a2a7a3f5c7eb11e12ae62cd81ae95131d4c3258a890a492ade2798518956b17bc2a04ab38b421e2a558c48b0d492abe31c8992955b0dac4b44aab902a2aa649c8826954f222c42bc93f10ad216642c8864954b03dc5434aa38e8a1462550c38f01de0eb242cc93510b12a7e30a8a5b94b622fa54ec36b05120b1a54dc6fd0f292a664da888a952f15640788168952b24e44274a938bda16024f7c9ef10612a461c583aa951f156c4c54a8d8ab2260a545c22300fd2a26078800c950f140c06348ff926a23fa542c7eb11821472541c6850f492a06081855902d129fe2a9898694fb1adc14882cc8d131a243d2484b923e212a527ca4f089529ee52488ec94f31d5433c4a7783d6064253ac40d0f4d29ce1de8a71829e29be436894b103529b638a870f14d701dc257880514d324e44544a67879e0f4c0f681408a3f1d4c28f867894cb16e42914a638b8a1e5a530c76f0f29297e4f5845294bb2244479c8f511e524f6307893d14b724fc4774a599116114a52bc4ff0a8529564f4892294a729244904a51871e03dc1d64a4f8f4a28a65148948921724d448548758fe221d2526c595041a183a525c4810cf529264a58948948f0eac1d680f7135d29164858935129d290e1c483d094831dd43ac4907920e1a4251fc5030eb128f632386b30d4528ee1c7838d001928e60f380bf027d28de2eb860e946b17443d14a3389fe1502518c94f10e324d44384a2f8a6a28b64a78a2b926a2332514c94b1111289e1d08a258fe221aa511c4ff0a7d28860a88a1f90c624fc40e4a1d8dae1e1250dc74b0f0e24ac50cc94b1275285e4fa8868942b03c42818522942716843c34a11846e01fa507c7f309e22836495874a941713cc2d08516941301dc01e8803126e1fd2503c1090761203603283248fcb01dc3f2880c940b166c3074a0384d20e7a500c273073d27fe12f82ba93fb0a7c165430587ba1e14182844a938b271428b49fb89e61d2a4fcc3790f160e844fbc9b9128127d63f788c493e70de41d049ed842627b24f8c9eb089927be49f888a93db11343c389eb911627a649f893c93cf0a441d749e58a121d624f1c94b120d278644489df929621b24eec9351119276e00280770fae24e440247ff835e06a402f81730ffe1f6e00287d98fb61f624ecc66513af219c4eac9291201274e1bc839e93a30ddc1cf49cf86ee0e824e6c8c70892224e3f88892939716bc4e4c5c1096d271e08c83bc938b222c4e1c93f117d270606483b0937f001425787d9126622aa4dec5b70f2526ee4468377073e26e63f588648fc700143f287e2936f1d8c3c249b5927e218a42fc803126e217a4d9c289075526c61c983d0844308c4110807e935f09fc147800c935b096400649ab8e8e0eea4d4c0ef0019269e15287150d21269609385d9080214d43a483bc934713842cc8614934316242e9860e933f11d4290499d86ba112a4cdc27f0019) (ReplayFast.packedGroup 6 0x211649b8844904b24dc4124895926e237a0eec89503b9217644a885c917324d445c4023926a008a45bc93f116d20e649f883890f324fc43c480f91ea203a265c8f50995234647a88d0907724a441d48d59252249a45dc929121922c64a588b084ab252c12a48039296200a05ac94b01691d2e498874a917324bc3a548b7925a1d2a362c9190d8922c648a86c4907f2474362483b92361b1241cc9170d89191647c86448adf23542b7480f91ae15ba27ec8b709f9202e45d84fc900f22e427e44cb9162132a12ac83f04a9077641d81dc900720e40ee40b5901e02d203bc80b00ed1fa640180768fc3201c03b40238fd2008a002c7e100091f763ee800496b70e445ad4b818efe2e0233bc6b30ced30be2808c2e971f15645c74bcd8df22f3241ac39110692d861bf8b6094fb014453e480988662022580c38d160127fe1a289fe97630d2463641b7836e2ec2675c4ed00fd2dbe3898b6e99d3306c3c34ce78bde18ba672c48b0d41338e27981230a6933862458c2298eb20641f7c3ef00ed2e1e0028b87102929a62d08c7490131dec3e144179012105a1a8c2b306a112be2578a6911c11f5e3eb800499bf25244f94cdd80820b1a66dc879127e253243ec89510f91f3630187cc90ef252c43b4acd81462b3266cc36d1659335e09d83d08fa7001413d87d3126e2102506c94b1419335617683ea99a71df41f54cd186da01fa3ecc179000a1f644144ccf89da18b2427c04502d5209e49c8827109e05e400182e4999b04f41e84ccb8ea21efa2bac5750ae21efa607cc0f0741332626c84db0641331e3c38cc593ee0e9a661c751079d33062f787c2997f04dc2a24cbd87222de63be82f107d521965bc88649977098c13087589973012c0b14cb783220fb241ec83d00ed32d60648164842f01dc10b883d900624dc41e4cb3851a19f2658c71d0f7931d60728c74995f03944f948818916151220cc4191013220403b43ef923e20221f4c3ef0ea20fa2656c5d718c12de65bc8aec995715d42bb83ec995301940dd4ca785160b42483c94b120d173e0cc85ce994b03946284ca3809e02a2435c89510d60e7a650c75d0f0d327e0988540993b1b5c33e4677851a191c33b4c9b88ca032428d4c9989e6145a64bc0290cf132561e883cf02662c42649c2b1079d31c63ae8c70992300c408a4c8f89a6133c2504a358e1a28d2646c05102d9322e22e846303da2b12644c427084a01fa643c37115891b3e3e087bf0ea21b3c1e782b50e45321621c843b00fd320e09b816a990304640f94c7f809602a263ec6490ce92b3e375878c918b2314567878c98f71d0428a4c7989e614da63bc029058d2eae0248baa98eb31c41d04c7382321502638c86516f21e1a637c1190ba21502636c6d105f531ae13e82ed063531a6176826698cf060c0df4c65809e0b3a631c4f90ba614ca630c75d0f4d317e03282290389317649b87d30009226e499889a98b7014416747f992661fe2466c64f0eb11fae30787eb119905361bb80d9029931662a185450a0a17fa62bc36b08b531564f1893a98a703942798c518742313e50b8516989b1d8c625c59b0f0d22be45784ae98930e2c1d84c4782a631164ee845298871b5c3cc4c4181c230ee4108154829b0534410cc3b104130fe1bb8c3d81c20e8261dc8f510d20e8261cc377077d30de2e28522986b03641d04c3389fe30c62a58522985f16bc2c04c2d8b7215542944acb87a60f441a58aca879b0f3415f83ae9827304c60f4c2b8eae0ec2614c389075d309e1d787570a493096436866495a714645698662984701442534c218c7e19044df4c1f8b26145a60ec3f706fe11244f08ae898371d0428b4c19823e046c4ed4c1789e6305628b8c13918a23d44a2878698230e8c607c7490a2d30363c58c0b96ca145a604c8ff0cc5301e3c28c0594aa1cf2574c1230779299e1568a6690bf0dbc1b3807e86c70d8c42f80769203081c30a486d95d22402411c6e30f09207e49a881e8fe31fc44114805900a01da3f9c86d0fe6300e444844c980318e43474bff82120eb2539c20501b629ca5e8c2b517a12ff626884cf0f352fee14883aa97f322344ce4bf794ba1852455c8ab095d2fd6102844c93f713cc28a492b8c7213cc28c89fb117a252c4954bf3826e150a5f8c607029d2fbe0708bed8426053a5ebc0bf17ad2fae3b7899695472a8c3334be986ba114a5f3c21308992f961fa83ce97c704ec1e94be181c214625efc13707a105760ae82c697bb0ab41e748ad91b61f7e25787df11592f6e3a7846f0a9614825ecc34504be0bfa5ebc1e7032d2f5647a882097a711e433c4bd187a60f3c08c83f5179f053c22489dd93ba207a5e6c2f106452e5632386b317292f2e1c483d2942308945084bc9826e0f4a5e3c64709161ac43524bc586ba1bac5e04bc38d660b225e0c76307ee1e145dfc9eb08952ef63328bbb8e7e1e12527c743149d2ee61f583e90efe079c0c84bb78426297c3c248a789c2138c257805d114e24dc3fd4ba58b5e2e925dac0e1074d23264a588c897670e4420e83ec976302e45d7c57703212eb603b841b1103202448f888097570a4c1664ba983ca2046051807e81d7001407587d3126e20425d3c47b0a412e9628085269747191c23a86b10cf12e8623d84b6973f0a4c2408678973b17a4282853e973707d42264b998806)) (q (ReplayFast.packedGroup 6 0x38ce100844c9c630ddc0708c1f1c5f285c1d04e2d83ea05b2715c0db1c5316846058aee9c4f0d74375844f13d61e12712c44d153235e24eec34b069a1ef21a2c0dd10c6114c00a89dc84bf0d1412f4e2381ba384c0aa881d136a270c1d1802117c1388613b83a29c27005400b8e1299ab0e5c66a4e1f8732060c1f64dcf95d2373c6714e1d81ca387212fc25f05f538762018a929c370ddc20183bc9c330a245484e17936a270c5b84e1587120f3a589c3911625384e58783a29c2306a40d781d300be1ff44024be5853e2f92707c1e1027d33ae31786350be633aa706c5a90bd618ba486c90d09a633ba705c7430f49382627c84fb137d381e1c98e05872a0032701c121023a276a700c38107061f5a6ffc4751bfe19e2511c5ef144537fe3a985248fd71fac6714a5f94be1e326fecb7f1bf7295439c4df993aa250c3c24df78bae1e8a6fac78513ee0e7a542c0db0b422a145774df38cc61d1428a4df187be02cc6f7c3dd07be1af40bc882d905a22ba6e7c8d110e529e614b8a791b9d37066e0895c9bdb04ec2838a589bd7164c54287829bd3138c1088b149bcf05c40fb81a894db1cf439c84e309c229b26f2c40d06fe34c45188ae89bc7322422e49ed8b2627b26f0c40b08121f826efc509071e1d62542ca85128120361b7880c9bbb13dc28c4ddb839607643074dd987f637642264387870e13dc45b4dd983920f7a6cec37f023e36726ebc8ab0c7a1f6a6dac5ef1b69375603381c49ba72a544024dd18c9e0adc3514dcf852e0eaa1f2c37f07c91aee35d8a6a9b9b10343d243e5881a0f926e5c3e307ba074c0bc4dc9841e114a6e3c7110f4922b645685a49b8b10a41e84dc383a20f7a6e0c105001936fe2ce86e90f0536f6049873c9b770e3c0064db98c8e1ac433a4db7841e351a6dac54f0c5d36ce28287589b63099418d4daf8e1e1a3a6d6c37f077936ae10787e09b53192c33d4da78e821dac3b68da59b0a22ba6d1c1fd0899368636082e49b3f225c44a85e69b3b102c1de4d739ac235cc37288a89b37033c4df4d99871210a41e74d978dca1b6433088af0fc613dc06785189b2b17443d34d93882a104c4024d91926622aa6c7c20b0c293636106844c9af735ec28b88db9b0a236a6c5c5850c1d362625e84bb0a39246e45787d50fc6225c1c2891b08d9361e27085910c15361628b84c10a31236e3ef88db0b4d360e0108d818fae211a6bfcd7b0bc135f637e87989af713d42b085169af303844f94b87970e04b26bbc1cd039e1e9a10dc83d043510463b485db082135d63b4840f0e2e1e926b9cd610cd6119c4544d71835e14740298465006d35be38686a29adb22e44a74d6b852a0eca425c76907ee0dfc226888913be21dc5248b6107762db41ef8d650f4e1e9408d811f0672093c2b481790552212c4154d6981c2350a6b3c6e5115535961fe8d2c9ac71c4c3d14d618db218ec3324d5f8232053a6aec4f50b0a145a208c4110f4d356e23886b10ce5356652987389aaf00e40aa4d558ee21bd43cc4d5385a60c2a6a8ca99073d353e1fe8bf49a9b174429a4d4b861e0c1c02e82dd0faa1fea6a4c46308ba109c42f4d4393e60ff46a14d478fce27ca6a2c9f30426350e54c844c9a83227c499848707461a3c45d88669a7f101420387e09a7b1da41fe8b309a771b1c3914d39816e05024afc213040a257a69bc8c9103534d656187389a67036c2ca85168187030c3ac4d318ed22cc2697c29b17a534b63b48d229a572cc44b94d298f4628b42994d278b0a16444574d258ed20ff42258a291a471c4c3d24d218fc2227c2444bf1824613cc430886911922f544fa8ce317e2145a68fc02d0389347626f873c9a37252c1d14d1980ee0fbc429882b05ca05e41f24d178baa176c535425585b2190412a40b589ee046c05a4d1589ee145a689ca310f49344608280f300192c8e1c78b229a1f04645b04d0d8236053a685c4e114d534263608d07800a214c1724aab82f22aac0954d0589161a84681c7530a7d34063cb879b0ee21dcc67fc701096d33f62b487d899f70b5c4ed4cf990e6234429b49dd93ba055267bc71d0d4133d62cd820d035133ce0f380bf028933c6032831a99df1d3c2914ced86b21b6c5354cc98fca23aa65ac119196931b61c8827d055a0f4c1e78133085e01fc025836d058d30be20e8b7d86d611625bcc2ed19a612da57ac39916f212da55dc3991956170c0c184b70efa0fb2549c37711ea0e844a5c9b510dd24fe3bf858092731dfc0c685e90b0124de3248758926b0e442198af490830e64420493386f60df43ed44d79262332419084d70a4d24c626c84d50a4d24be3bf88e707d924b61c8843312531dec1f549278ef62aea48fc5010efe062c2d48a92923b18ec50648078baa175c45787df100e1f8c48dc63d141924661cc8a86922f1e343c2858f0b461d7c4554915872e0fc2486c74f0a4923e63ab852691eb0ddc1de48e986ee0eea473c18d001921061cb800c84f731743ed884111561bb413d48df8ec62df2443c773185d2216443888490ab221c42a482d910e20b2400c887100101de4748076800b23a400248d991d2239a451c8e911451f7648f87dc89fb24cc27e48499266212240bc933102d227e499889e915324e445447d792721f5a46bc93911b1226649c8898902724e440947fd92721ff23f4c9370fd1) (ReplayFast.packedGroup 6 0x129205fc0bf1e813e1e1e782cf009e3222778c7130dc61ab4778873907ea24841e789e3053e3d3251ac48b19ca28d429f471b880a1c6c3d24f8580923e0e14982d09f0313442774de3841a16546f14ef18eba1b8c7784f7f87660eb413f828f1b753df62c985d70eba2504478894f0f06182c3948df69eef1c4c3568f7696432c8c7be8b20957b0e3455e4f7d820a3de27bdc40d1a613dde3718dfc918b036c2d088c50a2d37063ba8f3292bb25745918f77071a00346e08f79851e0eca7bbc95d16460eac1d6827f1b813dd63b48d3d06fe35b27b9c5830f2d3dc638686a69eab3d544a64f6d89e6175c7b68713053e28ba436c6e310da3d727b7ceff08b13db63898f4d022e242c08c894f07a20fd45c44f6b881a34b27b4c52301ee00327b3c94115e53d961a382fa9ec7107422d4f6189e6036c2d086ef18193d7e36582fa9ebb1b8c7ac4f5b9b2620142ed87a68a271e0c4a088ff0cd2144c50d4f598c721ab43324de39bc6183a7abc9c319313d2e1ca8c891e9601fa7aac9e915e53d4e4f18f4c822f175c3898f4d121e242c468894f022e14d27a8c37f081a0f0a7a7c6e318ab1c4c62a8f4d8c721ab43484f4b82720f427a4c04f05a13d1e6858f458e6222c27a1c215088e0f74125832913b53d060f381409e7f22ac16f87e09e7b17ac3bc87be89070e4c15b83d2805300a42414c0b874a1d246058b5c9e7721a44dc89f5128233a279cc6010c59027e164809f0599255e07280d912ad3cde2eb8f35841a1d742cd893c98971d746254e698bae39a25f1c39517c53cce1c583ec9e631d043d14f2f8dea1bec25b481183be2042796c6b509161a9a795c77f096d3ca61a3834b04cd36ce3bc8db29e4f142405c85809e4b306c3c14f238ebe1b7c3c24f218a323c7e3a286628cc319846cb84f50a313c762c485d50c1d375e31d8dd69e370dc41b48c8900fe3c6609983d49e2f04bc54b4f15984a2bca769c58f1da53c4e13986ef073e3c463a187849e1f08247424f0d826605aa785c16d03c205a2784c32d0c2a183c04a81db0fc10cbe197832b0d213c1e15a83ce9e0b01441684f0384de09dc49987d701a20e82780c26f0fb53bfe117821f00fd3bf6046808f0e79332e214845d08b6332c5c54efb811e022c3094ef98302160277bc86f13be27a44448ced08993b5e1358eb899db100467685871dad3bd63af86e10f0933b63c3878d0ec233b2779c21308a53bc63568d129ddf1b8c5bf4eed8b26313a436c86d16fd2bae4f489c30b262bac60f4a2182460ddc0708a2118793bae6308ee994522f9a773c805128e1f5c772ca2504de0e7a771c36119db1ba4676413f83de04fa75fc3a11d7e1e1a770c5930c1d29ee3d38a7b0c1d3b7e0848a649dbb054476dc0cf01be1f5a76cc58b14d535660848c2b14c9344e69187131ab11a8635286a1053e1c3468988e89d8b232463c4c638ec2318c76287869daf165c7594ed58c8e192c15d4ed38ec21e1a768c6e90f193b3e3c38785098a161c4554ecd8eba21bc43889e9129e1e1c3038c609d97270c28a4ec98896114c71a83ff042a29aa34ac7130d293b1e0f781449d8b27a44654ec38bb2174c5354ec182320f4a75fc0c90b06148a75ec3a7073e03744994ebb8b7218ba75cc8050fc21f5c49980cd0741332e0f081e519953016602878c989f03846278947128228944608c0e989f03845ae8787187a1d046274eb7814a128a75ac405080e29aa758c6db1d613ace1ac8ced14d63ac63af87849d5f0d841ac812117593ab623a867c9d571c5c3888a6a982713cc2c98c12927b24f43c34ea9804a00c41664ea7805200d41664ea58516019c192831b0d960bfa751c20714093a8649d8a491a453a7e1a7843e9d3b222c4f4878c9bc7378c4774a458b06148234acd23148a1a5262acc5516fd3a6e2a083d3069607c421f4c018d5a1c4c6004b6f8d5a2dba74ccb7f080627c274bc4a31d2b11943314e938b261e32665cccb07a13a463a58a0d144a22f449d83a50a3619843c54a7194e223d2747c5430a7e07bc05b813e9cbb39745f34e8d9a461cfc3474e6790e621c4468894f1ccd3a2e52e861298b315142a18c590eae07c46664a5b94b6183a517c3cf07a60fd408c8a2f0f513a263f487fb00b93a1e0b680b702893a161b084529cef1d9473b4e838e2e1ea2740c4f30a6539fe202835908a1359e36c8d669cfb04640b54e7b89fe148273cc7131a461ea43b28d169cef1d9c5354e7582321512739c1010a4a00a40b44e718b5e148a737c7670f452e4623b8b909a17138c6854e6d82462ba43a485349cd70ccc5d64e6997ce22244648a491ccf14d43a08b309ccb121429c4e6381b23986410814e93c3278447a4e5f841a03942298e5d95320e8272dc6e70e7139663b985af0f2d259e68089669bc7270c28b41178e8237da088c111000e045a562ce591bc6322410f8ac508b539661178e5786e2118a537c3bf14de054272ac6090a71394e2ca84f30a2e14cc4e188ca9ca323444344e4f936a30f2726c0e11525392e13983a69c9328344304e478ee61e5a722c5351a6e053a533c38d14cd390e103814e9c83134c33e4c27850a0a640064a55875e309c1c7838d14a938fe32386a49c7b1d5c2914e3b89022e9271cc54b0a4919c629386710f3138de2ac852494ab120400647898f12295439d4e358802))) (q (q (ReplayFast.packedGroup 6 0xcc7034d519aa2114a5e3c993130e2f1c4c750b188ea14a2857c98312c217144ca50ad8c1e12f430950ab87fa1132854c39107a5429e1c48bfa9ccf175c73350a5802e2822851c8491a7d42861378eb8a13f0e445ef509d842a3a1284dc76907bd363e2718d8ea13303644e7509789e6039428b509584562df2849c0cd01ba1f8a726c1231c99210e3b18df884f300144218278a12342443c34dfd8e2637f2848c3df0896423e2b28ee2a11b09244ed508b820a422603381c2a10f1ba4842c5a30f19420e1fa8cd4a1031bac3c24f659eca0fb283fc22b08b140f681e83a6a0fb03ec5a2507b8e82358a83cc4f10a6941de28a8b6596ca1e0a83ac12f07a541ce1448c48a0e30fdc6c64297852e3122681cd030d5141be10a87e4a0db0a24503506b851600ac192506985120eca821c37f2085419e23284a4a0cb0ddc20183ba90b32164183506386ba34d2830c37713af3f2413989d69a6b1b9c7e486ad1a69417e7dc8fcd00fd417622589eb15e5414e0eb814ea06740cc7ac4f2b9532273a5dec867137227544a08bbc856f0adc1e74c11929a1e9259bc0e10b261e0c4a38941144a23046084a1f943e053a18cc31918d60bb418c8b37072e414c0bf83e907e22b3479584d90381416e3be877b0e4941664ef8a491c36415e63787a686870d0c392505581aa1f5a5bcc0e112b12cde176831904fa0c8a18cc009166e01a418c8b7898d30abc634491585da002459b891516f20fa4034817f20a733646355051931e1b8c4ca4cd18b7218b248ac31920a22b341a0891503d2334248ac2ed00122cdc0e089150b8612da695c6f71a553ca61bb8ae886330bb40048b37072e01a403284b715aa2d0432889150efa07a45ad84411e520d3c18c86d4a0a30bb40048b37072e09f46358cf100d212dc32889151e5207a403f504f8e021be425b4d2b8dfe12da4bacd2b12e9413623785c30a41412e23b81070a493c4678883a0a09303641028862a08f0ddc6a88b98a08b1e5426c8796a08710341dd5041936a27a45ae83a0a07f0e2c1d6503d81c624ca81dca1f074d2cde0c3877f10822cda330c0e11c4219841d1503981c2145a067c0cf1a2940de453873ca06b107c1f450338e2634d2818c5bf205f2fac3cb502d8eda229a815c347063540a613889329ecf26e47b350279c8e12da812c5932029408e0c381c0a043164c28e501f86f23eaa80ec34b058d406e3d3833b0f4540663be841f05ea0faa792c9c313d23c9280bc9c3182140563778273202924563be8914a02b1d8c5a189f70f15404e3bf818707d9334e3658cd2993f141c64f501187de2064096500f8dda40362cb878c982f1d747918b7f0f0e1bb42c38a6a907b168460b4219907a08626bdc7a50e2235ea805c3f507ee1efc3bd897c98d30e5c327827d18d1402643a89049adf0a7c6b74c538b2a314a803c77d0d960fca802c187127d3e7e3568f9e816b033c05a470b8b261d743c3893b149237dc46484f30bae14cc4a288f316620cec5b981d70c1e182c04987e1113e1c4c24447058e0a12cc3854eb386c23aca709c0e71c253e061498f809d4b00247524a678016299a5bcc39716f109561c28254816b0e0c05a418d8efe063266ec36d19b93e4e35b8f929f0b1adc7c24d5b8c8e356a49cc50712712cbe03c8b2e99ef193467b4f2b8efa3caa801c44b08a60fe410a87e09b5f13d427b87e3114a22bc2438dae9a370ddc0708d1b077d40065748fff90ea1d2a7fec5710c013fee07f828f075d051678581449ff30bc41f84ff793aa3f227fac4750a493fce1fb8a92904320847f74ff18df21e527f7c1231c851fce3f988e89fdb3a542904feb93ee1e327f4c079009605140b545e391d6178a7a3c7331e8d3f9e4c184ff130d3d9620f83f104b20bea497c5d71b9d06360c683990016001c25a892f1eca0fc27f2c09301221cea7c0c6b708f23e4c7c0867c9c0b2eac70283ce9fc71adc7a48f4b1f9e00343aa8bd29e930dc47a44fe190fa2db27efc6fd06493f76083800c9fb709cc4b44fd1883a0e441e74cdd85163372558c6b5056a122c55886a506e20da47e844978a8e125c2a04ab1856a1ad47ed8ab097571adc5d54fdb8eaa0ad435a8f869fb31adc3394fd788ea2e4e35b8b929c7f1acc71f4fd58ee21bd43ca49918dd626427e9c90b129e34b2330c26f0cc13f463aa8fce95871b9c7e48ac316993f3e6448ccd00fd3f361c882b1085e0f3a7e5c64f00193f2613986e71eb13f1e1b8804105a13f1600480251d5200cc1688679067e191c15d4b19963234b241dc83b12a13f0e32782af0d453f0628185269f7f07a421f4d959b2a151a7dec5070276151a7ddc18303853ee61e981ed079d3ede3ae87a29f533ea46144fb58e1e0b743624c0d89e6168406d8c0c9f671dbc3df87bb069e3ec639186c70f293ebe28587588fdb1b9c13987ed1eb13eb63c58941118223fc6f94fab84e60e92615c503135e30aa7d4c2691bf13e665cf84811f3219247d3c5c31f4b16c425b4fa3817e24d27d0c2b108720f3a7cfc6e30c721a4c484890f13d223443c287410a6d37e63718df91eb93e761648027059d3e6e1b68041194d2f761c98bdc9f332e7c08387530a4d3e5e28180b70a4d3e563b18c0c9f27012423c84a49f230ad41e94f8f80ca07027c6c26b0fb53e2e3758b7e9f1311947a0c4df0072) (ReplayFast.packedGroup 6 0x1adc028813702d60e443ba909f15962b340528f8505a212ac08a866f017a1d628c2c9870bae2ca27c0c2f51f02263a89ec13722f22b8489e4f8180a2461c35b8b07001a461407c848d1f01461e09780ed02d146168889178a2c30de48b049d98e861cfc4ec518385e2460632486d497cb1c4c4f18a491e9a2f945c4517581fa45d262cc13718b145fe07e85c522fb33bc8a4515583ae14d2241c483130e175c1c4898320fa2584106859509e6183c47688c9149214d469e811912fa0f448aa83f5195a2652241c389026e45dc2419142a2ab0e248aa87750756002c004864f04b245f43ac83f10afa142a8bec137090600328adc17f22b545e609b917722f205a274dc13709fe381c74d83d0a2f70e4409b84ff215200341318a40a2f3011c7035177826e05a40b3809d159545d62e28cef0f3145ce04a8612a2e311dc01b4b5f96be145a594cb2912c1362e2ea8d8aa2df22e443d516d953242aa17ac2f5132d394e13e8cd9058d10fe0728e528483078c120843ea2d70ac416342f585ea262a882c44d089602441aa82189f0311e48828f80a2d3007407542f5a2c60bd28b3c70b1329458e5a28abd22850bd617a89809a3f011407c8d1e85eb0bd45465117906e23da83dc8c9149241ec29a51138eea1f3c5314f7d809608a40b142f585ea26543858a7e9be30fd41fe909f12f9347e0b18343843a445a17ac50d068601446f88119025e04cc0ad815f132629fc2eb8b2916e625844648a2b11da253c69e897d07221dd47be807f056210bc1f582f3067a0bd400682c721de347a7bec5d701022e246b18d870eca1d9c75a4df180a214341a1899314fe175c2798b2912c237c41ba839507260e44703897d001e03e43b483fd1a7a3df48b18955129a16442c2887d116e0f7c0598c209be30f4c6f882ad22252c4658883d49b2b13c43a08d948e371e9438d87191a2d44ce2ca820d14f61d048995165855a00328b1c00d12fa01143b483fd02c607d453d4c118c7e1c6445b8c10a2c339244e9515f81ca314c3a18c12981f26d44e18c0ea2bb317c03f4129903204a28adc21d037532a60c18ca900fd45662d981bea2af0d3c87a5155a2862d1284bc595212d066e0cd83de9ba721dc50683df07c618ec1fc8dd305c9454e05680eaa2a3175c15a8b310f460fd438683cf0eaa43d28a7c1f904121f828a6c8a31099452e2038e329d03175c740503da07a0e7a8a4c7cf0f2d451e7a1844a97970804307434386860e2415a8bcb025e056c8a2c9af075d450e077914181fe003289fc7750f293df62eb8d31145a2dca1a1c9810ab2265c4c5834312c229fc2eb8b288687154c4c1898b056a014435a82cf130e13cc4cb85d7056a0d0c24285331456253c7be8d3d132a25f41c8905f215237c4517809b02b61c340e290f50c9a43ba1a1c6a50d4e19341a1483d8eba20f254cca9913a537c60af8df0a27b03e40064b599b1a28a469e4b2992de260c279913285732d6415c8b289be308a45654dc39b8637c25bac3950a0e04ec5ba80c6a277009c01a84a4a2730424599513781ee042c00651358306031a739c1370a9a39cc0064bab856a2eac703513381ca378a658c777196144c6018800ca25f0ad478d82ce984b30943c2512d808a05b2895c7790bea1f0a15bce07056e0032894c77b1c3d134e26985c88903120414c867aa24f0ad41ea5125809605aa545c2351515448e877896088e711cc25b512193961e6288fc293223b0a040064b03851a2c0a88dc4710cf144660b3816d026a440a864c3ff2191445e114807e8f6f1d443a783d10f6e150288ac2292227058c888c0f901da0032870c137220e01fc3ab90e0a21f0f4c1ea910da202381a885c72121e92ce666e836d16720032884c5b5096d2e5e33d86ff0dee12dc2d48b96999b01fc6428ccca20f321464a4b07855a2c1a882c29300c200da44ac8950ff5090603d8240807f00fc0b64f4384023d0a881c04d00fd37ee6fd8784a20301144278169159a00c416350ff81fa25827b8c29f090a3dc287ece0719ae003287dc2b51c0b2f7470250f98eee12da87bc76f0f8a1eea87ac6a917061a8a879c0c90a513f7607a8fdca1e31c7432686a899971f1c3b78ccaa1df16cc2e384b6a1db1bd433d50eb856a3e7470350e98dae1bac33a90e7851a25a2248c5230922149a872c6b30c8e2e7c7038758a1c710cc1c883d6a1c317ec2a04ee59dca251a67bc5e71a1618424e4c53f1d1e33dc2fa89c90a45437e0df81c303c20264121504d89fe152c82650dd8a0e1d6286dc549174239ea58ec5b50aaa2c7223dc47b0dfe19f223ec5c308f943663cb90450b5e12da595c39116552ef65de839ea1af16ec86ac5ab096d434e23b8528a1a31dec1c8875896cb164c5b24ccb99962b6a675c22119d5433e064814ea19b0d74779413f827e14fa865c5b9217f13fc85f4a1d928228724ecc9d9073d43261ac844aa18f06ec0e28577032d2dd65ba854088ff1bfc23f447d820e11f4294447f853211fc33e4cab995612da862ccdd001942de15a86b50a9e37b42458b9d0d4a193432784b7216e0032861c5210066148a3f3c35d0fce30f25b2cb65183d028605080a7059d31c6638839ea183115c1e850bf8a96267a85ec7710ee612da802c505200942ee68085bb0b5612dc85cc7711fe142de23984e7094142d623c800ca167)) (q (ReplayFast.packedGroup 6 0x468c2089172a347051c09588150fae09244e9917388e625f203ac9df20ca386c5248377131e46840a3917300e94686073846918f6466650b851ca2e70ddc7ba4075853e046429580750546264c35a824498eb14ac2019173131e09cc4e8886110d226e44ef8a4913ea223470d844b089a38d463a835b06aa035427b8d151b0a46628b9c52b0caa42242c191490ee63cbc8d2508986ee100c7ba9089111238d48d1508986ee3dd420189df1492386c8328c751116224460788f301ce422263ac44b1c6a0d6c1aa8c750255422614f807505462f1a7bac0d522e53d0e10a8451012a185263dc0e71c4120664c188191301297655e91431efd20668ce84031e8629fc4b785d7102625846c68a5d1499204e07d8b2301d326bc1d9401f803e145c3a0917f0f4a206419c83ee803f02b409588151032204c1f780e90672007c63d4f4393063d0c4c04ddd81aa377203ac7e30fba1f5c40c812b00ea01c46ed8f5b0eca349a7a1d1a1233a0ddc1ce8483080629fc8ac84f3231204940938961234e263c239897d0ed23dd469e91a90c7a255413b87db112621f48018f43215511ce02883191efa00341458067179a43bc844818701f211cc01b51a993a6252469e5159841a45628d3c6fd234a43bc3b887cf153546963e7879aa343260c8ce89691302100c53f85d72312049c0928f71a346277c4648a491ee2419474087a90d6a46828d1c8611112273c4e8844b01ce09ac1ad835513b53dc62eb840313be23245248f7120ca3a043d491a18d1a264a8cfc7131a6946762418976a3370e2c55e89a9875a3fec4d451998c0e39dc3d35197926609ac1cf519587321d6282bc9df1492415c47a5169849204948b44915922a1d5c3a785010a0600341f5847d05e212da0f4c3eb03d20fc282cc40320b1290632783971481464e19c8d0a98df277c52483bd18de31828c8c20d0b36443a681ca590916340a8c7c4790cf92c963898b24a313399c47a4f7193be23245248f70a30f3aac73b87a4a30b1ea43d387671d5545fe27984f70255345606a8d1483d307a40c84d6b81fe35aa4f2c39913c93dc64748e811ee21ea27bec77501da0e640c18e1f07e20bc41758f7d037606fc03485b3096d45e61cc81831ff212da8b9c4f718a145860338bcc9ceb121473a4b0d85062c328acc98312de455e0728f2b9e5611328a8c4850d2545062668035094d44f6143829b0019340e08c83c1077a0a7c3a18b6b0f4a17443868d02a11303e48445135811e18527e5c0ed1f9544ce07289cea0df0804837510f93e2328263dcc7b0f4942d63ba91489f970e640988b289efb078c2204f53830e456279ac09304313a861c58a409c7f02448b944d380ce07140dd80370aee134a6f8c40307fa25c2594c507226928be3b19160890705644cb42f587120144249899a82b32604028815907120bd4249899b145e262c1c484930906266e08183af1ff6266a517c2f502b2124c517848d231a262c4c38993131e260c1c48f6c964b278c52486910e7e358a517c13722f22b848a0449381de04bc0b442419ea622f20acc98b1302056417a89950eba090415a9133221e261c099870b22a2260c4a689e916fe3284625858312c203f42948b2521ea28bc5c18493059e2e2c0b64a2f9c7e4142120c995145e261c2eb82411e6a2582120c9950e16260c07e8c8d132a0904099870b130603f42eb875d03ea08a449e807f0b063f34294897d1a7a25344f48b7f08ea4142120c70b0482260a517c9930eba42d46f889611d42312a2ccc70d21e9090607e816902ce3df40228e07159505664c0859905ea0904899898712c2175c1068b29130e175c15a910f025e0464517888911da183c2c18159079e0adc3ab90c282b3183c2c182b5221e04cc1fa844f06a63f2c025815900fe2c948ab4fcb856a1ad41674a2f8bae232452485350e8245422ccc2f5048244cc15a87810332443c4c38119025e04cc5178983215e03f42cc9113164a1d5c87a8e9f079d28be2eb82b509e614d4515894f1a7a25f41c8905f145e012c114870d02da43d407c8fcaa2670ad409b8be3224e2b84880800ca16b45e4076913ca0c71c4c8314f8180a230de23a86b7094d2f964c786b7094e2c1c85a459981fa30da194c7cf0f2909064b782f51f0201448bf8241230a264c4c38961226604640978133065113ee4b4913f0df24362194c20d0bae18e45f2897d0ed20ff41bc8d3d14f625544a689530b3216244498a2510fa22dc479844f07be2db427d861302e2068c194809514d60e9440282e104ee1f5a5f2c3911f9a01fc08b8be5053e23ec59c8fc912d144ce0288e7395c205a454b8c5982020032120c96f22fe04dc17a805102d6461c14f8f8115c239cc62c848522f237c44c9898312c218e48c4824107a21d5c2a085d122654626028813715c239cc4c18df102d6427c5668595019244cc2e8854109e2141c0068517006222f416889e30d561a4a8c3d0a904820f528bfc0511f020bd48c3913d22fe25bc4c98987130618e4279918912fa1da41bc8d6d1a7946261c88f6c9f030bd47c09189091a263c8c6c0510d6e2c1c25484a708f20034703812f02d60294565518985ea45e48c4898e9ce704dc27f8a971ce54626028813702d6462c1208acd23123e1454b917aa317014409b816b07a20f543ab8e07056215045d48f84a313) (ReplayFast.packedGroup 6 0x18546c58889111629244e18c1b1b12386a844c0111d11015602a83fd08060fd484489771e8725f46e08389207e02e458f49ef88a627bc0d44d4f87160faa4b3c7970eea259a5e5c96906130e244d9405580aa25842ca8ebf01b6084c1848d8d1112222c4488a491062270c47981af0a3a306c6c584c300ae386a184c05512c2165475f80db04260c244aa894d12a6224c3f889c311e639fc0aa851d17963d0c852430992d201544b085951d7e036c10990890612222c44688911386207c4798c1b02aa362c5e586151c5a1e940478eaa861325846a782d59c3225f202acebf0f9e366c4b4835d0332084c2288889111622344488a4910ae207c4798d8b1c5a0b542c1879720521e6c3ad897d0dae015470d42d5842622444798e2d1b16222c4e18857111229241ae8bcb0c2a138c8c38e1b0eb61d043b280cf0f2a145c45786d701be20043f1805d05aa0c226cdcd01217243ba02ac30f060e015404182dd05b2366c0aa4b2987162ca48a2508d8522263a844d05912dd40162d990049d7f007c4ac441794d6105c75f8d5ca0f31bec3cc5059825a2602814c7750f2d386e3d28e1b0f4d054e77d815289fb24cc27e8a0ca0471684887501789ee283238dc71b16d53156371829f18a93f2e4da90410742162c6c84f758eba03845da88631372083c4a08ca11b7e3ac476c4f679af20ff4784c9b917f120e60708831136a303c0d38c3d176a160c2c6859f00321d0c3a3837b06fa1e643ed86d710713c0e61e902917693afe4638a2515b93a3637c82f1063939c62d99022907322ac38888389c5f119c28e4e2d8b22138430a4e1b8bb63aaa6f8c5c71bbb1c043cc4d31936a405a096c983025a007c4c589591dda265264fc2b5147904b600f8959130604b42c1898b042635a485a897c97db1f5c3fb803c825b007c4ac898b130603841098c0f11162074477914b17ce114c5f6860f08063c242eb8817025a31d61be8f7498df28043778fea96b3007447a80ad16b130460808a88973703547178ddc966b2cd463c401f803e265a5acc44b089a23a4048832b21192cd644e848896631bbc74c4599853e1662344c75d06ee29a42018c110d122184444893b13a2273c5988b7f1942007406a858b0b3a09ec61082490e9621d4832468986ee100c4ef8a49141a1a248324b318806113488281cb1aee28c470d4af783f2134a555c71313c629247464a8184fa0abc16549758ed23594692895506c20d644498a2510fa11341d08dd912e9298e3a08d851ced29561c78af693371924876401f803e262a4bac0e5043125ce7b38a0092bb1404738401f9302297400f493185222952241cc2b0a45104608183b314a226ba00fc931003e120c4ae841112dd25764b7801f09fe120c498895d12ee100c1bb899518de1d741bb886112763afa4aec96f0a9a1046286814712ee100c1bb8995130e4644208493194c6007c081903f155625cc241895d080624c44b0898716b225f24b9c10309fe148c2d7897312ea327c4cd838d172200324bac1e50bfd25ce0818c8c92bb040c8cd895d1be225c41068769166225cc4ba85d712a629ec0288a8111a2160c08c90790a452cc627f805115022e440988a3b133524c63e7893094c72cc44b749318b8a03f4531879b0e9e1dcc3b88931096d2cc6555919d0806007c59a89870bae46240938b9b041a36343f98889112229244798b310f522684309876523252e6e3c0850d12c242bc07e917c966b100c0a3852b09fe2cd44b0820d0fe6100c6c6888913be386c44888f3111626d44e889cf0492007406480d10fae148c40a8583179604aa555c559003d134e40287e11e0640f200fc01f130510466568955144a21d44e7839f077645a470d40759c5a113a00fc075090626044bb8fcb1a6225dc20181470a5626544b08593003e3b341bb8411194231c4555894704d2011407c84d311262e6a00fc14718ea007a82bc37714d13f2e201820d22ae3dc652e896e9d9b25bc14483b301f703ec4b0401f92c225bc07d83b312de0a442958403028e26544b489af131e164c7e586ef15e641744be8e99127625041ad837f04023b3452488c1003d34c68b3898698eb26543858c74882326543ae85930f0e25f4208893a98eb0ddc4ca859318e225a4139908895573f2c18c800c941f22bc00a87e280eb260c03a898090330924154407594ba01d44b7401f8776007c1de4075a33a100c40c848306ee45644b08075130e175c2799189024a049c08c8a0f12d2469c4c78b0f1556218444488bd11da31d42c8858508e6415c4be4c758a2e183c06481f500a20592555d19d0806120c5248d3122e5283e2eb84031ee110463b483770806277c43b8a491c360f7c20887a7016615a45554075a33a100c8ac896106ee2064241814718ea25a48d3898f00ea160c2c88585141e21844448c7b08e625f44f9851101aa415e3b48dd722de451a507d1a7131e0ddc201848313be21dc70d905720b22c3c6eb8a0f0eb64522587c0e708d22c3c63d5059816611cc84d897ca0af13c43a09056941f0ddc507905880eb263c4b4852b080645644b08377234201d44308889117a23b468a8bcb234621bc43c8473228e25f28d1ce1b234641925e5c5db1795451e3b490ab228e274a03ac377131e46844b4852b080645644b089df1492386c832807511ee23bc51289c31a2a)))) (q (q (q (ReplayFast.packedGroup 6 0x10141fa845306ba25a41f683eb02de0b4c5d588c714c62aaa5d5ca25106e40f41d081a7003224ca555c0e51b0a145c2c1858d1afa29ac4c7863f09a61b6445888609097160c344cd7d12d119de1c883f50f022d148b383aa8a23081406d814e839f073c4ca44318f522aac3a18767077a14c42f041cf909610c407081cf238625da0e7ceb5109610c4663899301c22efc4b4875d056a073c5bf86d70dc6414433b8a3d08ca1c343d2894d13862f1a0e7c75d1276251c524889318c21e9422681cf0e2e2dc2218ceb510961d7402a8603086225dc1bb8a6923662dfc65090510a223a144c9451180aa180c3448511239910c64ac8eb5177e25a442580550c063b645bf9051051a10c44be897513260ad43598bab1f722f0c04f8b2c886332842c1875d142625846368d83222210bc218915c9db31d7449d89472366292457b8d230f4a263c64fc9930e1a327a75ac407080a212c02a86031db2256475a899316e22dfc8288e858d66191c8744b71928e25044498a25118230f45da8e8500422dc25e3cab7178d3a161bd8e849db30ff44be840312ee0e441fa8055213e3c1c24689932146263c2ad918c9b070e443ae8a13194225842c1822d197a404c8e984b6969313cc1d083a70e8e0dec1be8691054e360c28c4a1b841e0d84228484b9436475c8118bbf12de25a4144910f12fa2b644bb837f109607f41078ed913be21dc5a49043049e2db276cc88912763b625a4c37f0eba277c43b8a4916c20f7c5b68c610f4a35d408d8b48a21f475c5df896912de286c811910ea3530c6480983eb1c3e0bac178800d044212dc03391a8a3af100c1fe83f512de25f44bb838b1e0e264c8518bfb131d458e4b4910f85aa41a250dc0550c06458c50d910ea3ab24ec4a38a4911261e94397844a977f0d745df8f8aa21f25648d98ecd1f1625a250dc75d0b42284c887893b128e08240fc89df1492224c69187a508961c5c1ae899312de25644b487e1102e21248be897723aa25f45b0904306fe45fc1548251143547561448c6922860eca8bed17d00a9458e201896f12b2458c4bb48db8eca1d9c3a088daa3a701a488881c4a3a307148e7c06700194736201875d1a4625244e74a31946235928e5c94d13862ada5e7c20501b62f3a8e4c6c90ca5331e3ae8cc71a46471e4a48d78a38b100c57b91b2a387273c4dc888d12823b62663c0e10eba1c4c6918955129a224c4f490410896331c2264e7593be2aac73a83bc9adf07f46b74e8592663ae46d58e84a383039457b88c712aa348c3a187410eca1d9c1d089b9111a112c226836106b207e453584670b3e146a57bc893144a112c226836106b22bda851c7130dc61d745bf886d1eee24ec1b0835913c629245b787a50492100c85151bf90920a9a8dec5bf20513b167628860a3771f844ef884915d20f041c082a8946328c45b051b9839e08626d5c1fd1b5546de1ee91b5849e0aa28d9c75d1276251c52488930f4a3184225844d0e2e073c1b082189b7f060c8d681be998f36fc2c5835903fa331a75ac7130eba0ff420284071d6a0d8469f8b4f2366331e7718361100a2a541ae8eb3115224ec4a3863f11622894171837b18792d3e070858b169e331a75aceb5236716746274eb581c23ad41078f7588a6222c1a28fca9d6b101c2028f750e261d7469f87e5116a2d3c75a86db1d62250c46a91b189ca1cea5a7c0e10b161e1c4a38941144a230461e8b4f235f00844994ed98eba36fc2018b99219211343c38eb106c207f476c51ad8b5a16f48bcd1790efa12da7e5c9e91d623f2a811c205204546ae4f58a1292eb0de41fe8974a35316f40e250a3a1460a9a8d3c38907a602dc58f51a5804a0b1a0bec13902fa031a8d1ce1f135d43f65ee90fca3270ebc8c982c6a33b15dc0c95193808a28ea78fcf1f0a35462609a816aa30f13b41b94e5b809605b26e8c35d1cb50d0602882b50d6a0b3c87a8dd10eaa00341e78ea90682440a8bed17d0712264c15a83cf07a63ee4097918721ea0d3c03f89af0d6a027a141c29505060032881c55b1422059c0b681332205461e3278ffb001945f61c48551026e45dc570914293532c044d451738b3a22a28b4c58b0f0d02f67508a91207e02f4898483d907a258265bc4b50efa32da8b3c99522861dd412c83eaa29715ac27b817a80ab01544c54d6f841e201268cc9df1492410c6b787a496931b042b48d18850f0a1c5a450598306437c7dd80c700d21d3c284917880ab1e74222850d20b201544b74d898fea00f24f7c21301b616544f7405580aa09a41d98d8912c22af46884ebf86fe25f26c4cebf229636228acc30920d60c9418e810f09b601ac17580b900f211046e0514b80aa0ff41348a9112f9451e688896085ab25a416a89609d7f11143ce8ebe80ab1e74222850d00a928b65168b6aa26b141c09d854093db38644b442d58632344202ac01f20b201544b789ed05aa25644ca85931942251c44990cc85ab0ff416a8968a20b20c440e49ed92b226543ae89eca1db178446c884ca1730b4c18350798b8e41e269bcc791a6e054202ac05513153efe66485e091b7236c60d434b87120ebc147827f135e43f409d850717c6031c1a58fbe9b13165406d82131b1a426c44888f30426362285ac0311359426e4468891103e23cc89a815497ef0d842718bf708a1386e00b803c9b13) (ReplayFast.packedGroup 6 0x46440b84af00aa073c4ba89690df21c0425b85e90a0a2d2a4bac19d069625dc10280db08061144446881f02aa222c4e1885710622f3c08f81cf0716205c29580550c0625d402b805b00b246146bf8a1b91c61fe401e44af895e236e5908960895f0d2c4c9897708060674257897d1aca28a45fa44af8696205c2958977039e1dd425748738f224562257c19d01b608144c981cf095e0d841ac835d12d221cc4aa894d12a21fc44e188bb0a22055408f87e5114a28242438017180214745a4898e90e71c4c02a86030806067469187a90e861d9c539811f1f7d12be0ce80db040a1c4c02a860308062f3c228811f1112222c52489c31a461ea43a087650ece35fc6c284ae902f0d2c4bb80550c06100c0ce81cf130e048c40b867f146225842df88db12fa0dfc5b08dcf10e6277c43885df11a222244a78c79143635d469048db92c21e043ce838b0eea1e645bb88db07620a244d7827f0306387c1f883471ebd236e4b08987024613cc0648d11055e1ad435384850a6e232c51589c3129e236c6bd87a69463067409184f30806081406d8bcf0a2239141b083591036177c8dd4817869625dc0ce89870246264c2468817146225f240bc1cf069625dc02a819d0246100c4c987131026206c28889610b7e23ec1c587750f321b5c40b83b104d20a447ac898e902f073c1a5897700aa0674091840313261c4c409881b0a2225842df87750f321b5c49088bd0c06032416a88db02a20d746918d1300721cec8e586ab09be419a409c9df1492382c574434b833a073c1c4884b12c20814409830912d20d743ce844500aa205c22889871112292459182b5234e40fc1a54b238712264c38987a90ba22c7c2a7913490972c8c58f4817833a073c409830912d20d741c4820501b62f3c228888913c6292440b8bd11325205e3898d2d0f5225f42988a9118024232409c3f507fa3d0a0d2c7750b7e067e80990791aaa12da0cec1a5102e212c0ce8889111621dc52489b512b22584409819f12dd06764258817033a015430181a5198d354e52489df089611341b08cfd99fa0862663c97712fa1cac855844b21920244265484b902e06740d281cf00aa1e74222897712b2258411685bf0e56331c4b4899d111626d41bb877513a20e8413980c9131e3d4c4254cfd839635dc66dc7430779331e7be8319195f44448e84c5f93be21dc524914f109235945e3c37f0ed246dc8214817902e222c4da819d12ee44cc3954a639492277c0ea81d116d60ef24bac775035e069c2c1816f0f320fc436b8d52902f0694395899d089611340fc835906c203940ce80550c0606940e7897712d20ddc70e89cf229e20143f2886110d2219c5128817109223ac4ef8a4913ea27548bf906512ea1cbc53187a492eb2924218899305521acc1248251131e35cc3b3874a901f13d4407473188ce1b9478f443193be1c4c2188d228e573dc44ac419d834a25640ce872b0e6222244458877149226d44ba819f975e25f43b4837913e6274c3d383dd07be039c125819e92eb258483e896e8d671acc6634731834a1cc4395819d00aa180c225836106b2132e22684cb12f91cc60ce8959034a112c1ae8ecd12d11cae4ac819d034a073c02a877512c241f42df896f18be25a452780c91f9a440a265c21920661da41bc87a719b637620cfc1d519f906764ac8bc7033a22244458a49136a25f46b2917d195e25ba0cecbc7034a112c1ae844d03f2024402a860312fa25a43b4830912de0de407289750742264c4308869056a21dc52483df0f4a067c0ba819d0e1a1cac3988eab147a132c233898ea06711342258091237136be2798daea047039c82a4bf7842a2fda7e2c5532315360e1c8905e8dbb1b746c14ccf8d6a333a46dc75d11b5318e2c38c629f6b1ab48194eb58422426a15cc39105713a1604190889b071dac7da4ce185263f12561c6ad15852e6e1be8b9a999f154c670417d872a05f25abc39116ad2e462ac8b90997308d465c4c5f86322d6c8888c5e998f191c5814bc7839e06944ac8bc700a9327e02582c6978f1dd43ce8a5d12de03945278969106a2f1c4c987272382263c6be86fd0b7616ac8c184b6978f31b41c882b52152417c09790c4949f26741ae8889111629244da83a7074209cc3a18a4f131e348c64f49a992d226a44b74baf81aa0df41d04b498b0635f233bc01b00bd156e09e807e834b100c1fe83f5039e01544ac897d12ee1dd41c8867712de3c1c4c981a512c216fc1f681870ab625a4831898f10973cbc3cc455b872246a46369110834b0fd41fe897d080625dc1c88f0713261c4c84f848d130e073c33b896f080a0154222819901ca0694444888b13c626d44e183a704d22d24355855b00a2212c16684a905a20ac48c341a587fa25f420189770cee25bc1fa83911e0e264c84f89871e1e0692555c20908a5212e02883910eea20d41f68a1122063c3405c819100fe2ebc2bd8cce834b34fc07284f3080e10141fe8aab088e06943a18e770b3e31420d2c80515520394279897d0eea069445e88c71492289441b8d63207a134c1d085dd131e0df4499817b003209c442581ac834b03943ba8d850a2e14642c1858d034a29ac31f8bc310c2219c506885b12662f1c23489691afa263a5e3c6dd04e20c3a5e1d03d235e0e82555cd3f01ca1c4c1fe897d080625dc1c88775080e)) (q (ReplayFast.packedGroup 6 0x1a7e579835b128e1f845128ebc8d3709bc13b8273040a0364226888b136a27a41d08b7f1e463b4c1be827a8c4b1ba4456459f922a167a30cc20501b22bfc226459f86321312265d0c31ed113162dc8a65218603d400644738806048c7344441821230ac76f44318bae3baa104c3b307560e3468841cf8dde3c520cec5a92211066e0788c588207066c1348959020625bc3ce8445003e06942ab819d0b6e28540e7800d00a20d044c78273041225a44bb8403086225f422089930d6a2a04571835314222e64444888b13be26d45b08cb5139d1106081896f0f3a25640d2819d0336111400f855704d20d044c7820904e625a44bb8403086225f43018d651a4a25541b0835911262bdc2654431888a007c2ab85b7039e28540068c6908e60adc4c989610dae413c31c86ad15ee14044828fec833b066c1348959020625bc3ce8445003e06942ab8603132a01441a0898f20a2428c5bf8993033a1ad457d8976868311d435b8ae5182237fa15bc7750f3106768e289468337040c4b782b712ee100c3ce844512b2007c3018431020625bc15b89770806066c4c7815912d225640d2879d088a007c0ce85b70aae28540e7800d068231a435689928337040c4b782b712ee0ddc2018959034a1e74222801f033a16dc2ab844112d21acc37e8483132645d44be8d6512c21da44aa8893144a21f4226819b074d120e3ba8d7c8883040c4b782b712ee0d74823443192fa274c8b68861137229244468d7518be331a1a0c19d0eea040c4b782b712ee100c0d2879d088a256400f85b70c06274443088671372277c52489d5111a23a45cc90c9089a354c1b081f9229e1f9442488eb0f3210c436b82a904a2199215bc959034a1e74222801f033a16dc2ab8a15039e01440068209131e1adc583420992b201440d2810312de1e74222801f0b6e155c50a81cf001a0ab42208e5312d208248318e9b13260d0474f82b688830894786420992b20694081896f0f3a111400f85b70aae28540e7800d055a381c8bd8c6d12d2418c4c98a411f9a3ee46c18501142213b479c41cf8202434a0cec10312de1e742228959003e180c4ca875d039e25dc201837713a231c443089b9136a277c524888d1282067447487a5089a2dfc10481f91da6168c19c86ba839f2654081896f034a1e742228959003e180c0e784750d6e110476c8bbf16fe25a436b8cb2888325643ce8445003e06942ab8f8107ea0ff47e2897d091a0e4478341cf932a263c0e783f507fa25f41c8834b9e0e428c4c941cf932a040c4b789590f3a111400f860320a23b645bf4035806a00320d2c05513050676445886f129a2e6422688e901220cac67e41298fba04a20acc9bb133900fe080803e820701543ce844512b2260c081801f0aae05644ca85b7090505664ac805513061e74222815912ee007c2ab8403020624c43ce8445003e155c0818c2b0a46160c3ae898f00a205b43c381f51422251c449844f06a61d748518e27132625a415982892325056602a879d088a25644c182f50aae0562096c4c51bdd01560d2812d00aa06744be8d791ad21da47b3837910c208140fe887714922db41ef8d750f4a1e9c2b48d6f0e22209a0d2c34b12dd04b602a83fd12f9044e15a83d680ab0694096834b039e06740a3879d0a1a111402a896f12c203840898969133a222c52789b507cf273c4bb41138b7e1dd418c811303e2003403383e706da0d9403f822102fe07020f8c3990306387c1f8834705e2088422081c11b7e07c40348f27096d0f9e14580671d1a0c6c19282eb0e02088473884b6822716fc3ba8b5b0b3e08c4032836d038207140c183e7022600c467841a588060fd409681cf0eea0d2c0ce805512de25844bb80e107220fac0d282d3131e18642cf896904e61b9c42c83a68b3f0e4480987751c3e2d6c18c91a9197a0db42cf46198722404c3ba8e1f06a60d744b48319235232f42cfc00d19fe41aa096c19d01b60d2c0e7879d0a1a11144b7812d0c3222244458a49136a270c5da83a1175e273c3a1874906f625dc2cf8a4f16d6348c3d2896913261c44359898f04ee1f8c85b89870bba36922cfc34b12de067406d8619111626d41d0837b0e8e1d0c1ba8baf176a20c44498205039e1dd41ec83f50c4a25a41f583ed05a605bc0d381a90032160c2cf858d0fc635f4457898f0e221b6441f4625880e2ebc06d82051e0620a469f8057034e06bc2c6817a8c330674102844d033a081473f8453033a0d2c4b78205039e1dd4201897707220fd41f6816f07d60b4c41c881d06c234fc0ce80db040a2eac4638407100a1ff43fc835d080605540a786192022386c5cd461981b613cc55b8d851786005c02f8b268a8f0f441d583ad157a04ec89844af8da609943294451871637041d583ad157a00c405c800c8697236c257867f102e14ac1a5897700aa180c201819d08a225f41bf876917ea22244ef8877149236741ef8d750f4e05d48768bc688a306741028199095e205c1a5897700aa100c0e781470f3a14342a384511112292430c4547888a0d4c1ae8969051242ec624887305123a346248c690eea1e6438084b7127217a42828581001a3a8451c80250a8e1a7c34d82ca8c33073c3ba819d01b6081440b834b12ee01542018bcf08a2046444589c312ea1e543cc85830c3218945af4975833a0d2c4bb8403179e) (ReplayFast.packedGroup 6 0x10c0d282990f0214341fe90af131e2584498896f0f321b5c0818555028e1e741ae827320c62a644c9897d16ae101c0fa842f0a06140427f81410c020ae42768cd0885f2904262440788a6218c44580c9136a23f4616839f08ca1d1c33443fd931e040c10283fd126225bc06c8d4312fa010c3ba81a502061e7422287cf146213ea1fec043034a0a642aa85b7020608140cc898f028e24c44b780d91462350c4b4897d07220adc41a90bb0df21c0425b850112ba247c861810d00fe3c9c05c84ed0c460fc418b831319450d2e1ae8bca853315542db874f171a42f2096c123130d010e0818995034a143414c898b008604b44bb8473130e3f9c2a590bf0b062d72096c9950086040c14c898b042606941a5896f07fa10c42269191025a2584220897c87fb101c0d2804308ea265408182991316084c3ae83fd12fa10bc4b086b70882175c49e8583133e2b242944441872214344c38fe7217e41344038fa4885f0ff44be839107ea0d2c4b78103053206940218475132a262c2868b231e6e09a44c38fe70d6e42fc33e880709b232aa203c9950086040c14c898b042606943ae854b130e175c79b893d12c2160c202c4750d6e3e6420282811fba3f04006440588ea147c57285270797192c7ee434b834a010c34d8389034a010c4ca81030532262c109875d0a96261c2eb834b14f6166c4b08291140d0d2e0d2804308ea0fd41fe897d0696258408489bb227a140c55d852686970a644c581a50a96261c79b89948087040c14c898b042606942868995131e0d2c4b786df0d3e25dc4b48043080a10c422691911dd6261c7f3812d12c217444be8319226a1504439842f001a0f2c66e855a880b010c0818995069625bc34f8969034a143414c898b0dbe25dc1fa83fd157225f443989608087040c4ca834b12de1a7c4b481a50a1a0a644c586df12ee084c3ae8147088a152c4c385d708623cdc527893d080e10144b0897d0b060c6448a83911fba1aec2378069001a070c0e2800f02fe090c0408043182e34fc01b8947126609a4435434b932a040c14c898b042606942868441069625dc2018b31232228b44b489611fce412c51d906c869720e44b483890882265414c898b034a040c3ce834b23222f9c4b088890212281c5248283195a2dd44c34839932a040c14c898b04261d741a58e2688830a644c581a50206152c4c3844108e625da220c1a50532262c4ca854b130e3cdc4b08109071211044b48a0705061aee14c898b132a3cdc4b085d70206084c3ae8147088a24f4527858320b225f2220c299131626540d2854b130e3cdc4b08af31276292441c8d3d12f90a6614c8b0712dd0a660d2844110b211d42aa81030d7628a44b48b9705320a14134800d0c32140c2628960945328a435dc1a50882216423a85550d7625a41468b96960f11040d28aff8aaa1a6a42cc5550ea619240ce899e8d77069422084750aaa21644a38893144a1adc35d89610b7230b44cf8ac99fba1d4c56446bb8206081406c8453074e0d6c35d48599f16265234dc4750d6e0a4433c8dff0c9644da220c9950206263c220896f0d362d644bb41f18b72155418c8fdd185a33bc23b81f100191a6e081898f132a11044b7869f12d206942aa88590d36258449c897d020604b4225844d0d3e0d646b78a95160d24e62dc8873063210bc7ee8221102d2166081898f132a11044b7869f12d206942aa83f507fa25f4439810315fe258234fc8590d3d11064ca898f034a1554081844112d224c44bb82891ab2258410289389263291c0d24441932a11044988976888326545798947112606942aa810306961134102844112c10d2e1c4899507ea0d2a143c287227a463c006491587ea0ff448a897c96bb100c7758be70ba22224445854113be27a408c8b5d07792ae6202840704262ae2516c12314592d661bb84030eba1b8c4118e991276251c8ea81fd13be224c5128bbd16b2273a516c5d714592eae4da9098954f3bcc5538306973714845bbc46f096d021e04381ae96d71d4c32784ca96bf1c4c6e84b4982f6069a593ca4f12f92ae606c859b189641044a3888b144a20dc22984d3010e2ae2591cc4b01b23312583c3790eba1b8c411893b23aa21dc5248bbd16da1e941378da095ff1d744118947144a224c102869b08a639fc203836109a5293e1fe8a4e95f7348c4c94a9987fa09cc54c899c95c73f7440b4a2d9cce2ba45168e6c948f0e245234a73821226ec0df8183135d299636583f0949f3ba469e4a3186ba09cc8244a29977e2652508c109140e375451d49bb8716281a4bac5870dc124de1c88bfa8d7709c413586ba902f0c640e28dbf239d1b8637986e1115d201e3be89368ddb162c27a8c148dbf100c109875d06ee113440b8e991dd6397444482770dda1b7c066880690e7245423ec3190b8601a423e88729273414474c493188062efa34fcaf304e641744a383550d3e224c6d14915872232f480984b68d371a6c30c41cf84e6073a439c00d01ea3eea42cc405080e2bcc13989470d3e224c51284531d7a36aa413c9af013d07c68d681f0825b209c096463f8c7e1a3a41cc39117fd209e10280d91a8504b61bc83fd0eba22244458877149226d44f483df18c227cc5bf8aed03aa15a4066812c902f100c4dd8be68ff3081406c8f2a8fbb0fd41fe859f12f91aee20384051d71))) (q (q (ReplayFast.packedGroup 6 0x12e4258883901c2199c1da888512c20644102893510d625f41b08d46910b12e407083b500aa16f431681f510d60d842298d47111625f420d89b516b621fc781896890d7038402a87e1175a1d8c6bc8d47169e26e4431c9411d6507360e69052907301c44b748139af226e44a080e115da13ec2ce8eb11d6636dc535480792de3bb44c542519db6380412888b68ccf199c4bb41d7839a075c7224801989e1674070820f06c23dd2333c07107fe10044b78c3f137222344a086668f4f12dc25c8a6a8e37038461f86cd8246287a35dc0e119c639444e740899a5625a2038c3f50d7602243a88bdd00e225f43ad86cd1e0e264c4c384f30e3638ac8a383ae8e3709a414886f39bf2263a366c3f50d7602243a885468d7701c44be83f712ed199e27d81059d6217a45358eb31b91022604480f380aa265a044c07112fa0fdc1fd83f907ea0222061c28f185102264be876300aa25dc0618961040a036c57785a1128e25044a28837118223cc0d781a91932014c0ba80f31316199c30a85e701123322079c9870712180c38d880f05123c1c7d08ccd0e460db436386d1063d030e4be87630f021114061898b0426164c49e85d10fa21efa061c97712fa051c061810503321aec14480f30765030e1c4876312d21c6c4c386eb06ba1e1449d8943119223541e783d1056204647838b730ba21f0c38687230e721b3406186f28e3725a4301852b101e1c34375835d0f0a250c46a873907120f4409d86f38d560e247838fa113261c8c35686c7050e263a35dc9af14ce451c1d941058712335c4d783b3020a43f234fc57b14ed12fe3868808870320245c08a76816b16743d3407180e208148b18071088e084c10781fd040a015405a838080bb0ccc02e43818dd60f645d68333070213ec77a85e900bb22a43ea88b30ff6017442b89230d3d01761858307003201721c0c33306761bac4a3894310ba235418583070e76006425f805d0ffa22cc34f40b580e2111c1fa83ff00aa08141c0820f03fa36ac05a8d6e87031dec5908964816b1bac1c583ed07d605bc16980b5070213ec77a85e911510e061c080010dd624ec4a3894113be2174460830b060e3a24124859d09860efc0a4851c816b02d427d8ef522e61e3205ac93b128e02d442e87db06160064183469f80e60cec8d8407180e2168406d871b0d7501c634f871b08a6222c4f484fb1dea1bcc37587850eb60154229888b10ae0e2c1fa83eb05a60c2c183801907b2201c4578801110a01c402e480788a6222c42b83f5111a207c1ff8401100d203e4c58cc1130d201e1c583eb05a60c2c1838e8504d227040aa46f38b3a1bcc52f407180e601c420d47dd9676261a3e7d1a312c11e9e379878c84a309441df471b86ba1a7e1fa91630e36222c34f832d08a51c6e06d86de8d3f1a7c8b146df8b4220c44f481a9142605bc3ad8f328d3f168406d869f0d77114c44589c313d2306c509469f8b42036c34f894712821fc441b88c102aa06bc28e808d0022130c708469f8b42036c509878d1836231c3f8883702aa06bc046801109923842333caeb11de3b82300c7610b16203a2f4c59d1da113ee3b0916888e746bc5da440781922d121c2c38505b22db2201c28907610aae155826686531df453242b98efa3fe214cc3791c9227ca0f8c1030357039c0d2c271074d040e8cb87da818f0e245ef4043834a031c4c7804308e60694063898f08ea010c85f89870206101c4c54103857225dc2018a2d0205031e02181a503e216dc3ce84450b8242f44e580c712d21be419440c7834a040c15c89770806010c0f885b7131628b44c3854b0a1a3f9c2e2895f0f0242bc2c18d8d1112222c4ef8a49106223f4300899309f606bc0d580c902de14942328477018e03644b740c78c7228ec1d88269135e031c08c82990ccd13ee0d2850d057225dc0818403008616dc4c58a2d130e152c3c090af1b1a22244ef8a490c02264c02b805900b6132c3a1871a89970eec1de82a5054630620f8c1a5057225dc081840303e2262c51689870a9611143ce80431cf611bc85e914885330ef41e08743150507c615c89770806040c02181a50a1a1e74222855505321e64265896f06ee1fe44b0815912d21be438081f1096e25f44ae876901920e8454988610246277c524860115f5056613981588997010c0d282990f32155415c89770806040c28684fb12d21be438084b70a023b7c2658961040a113444489df14921a7c4c386010bd2264c69186ad0e8639d234fc9df0246204c5b0871312fa1666634899289f706942aa82b912ee100c081850d06ba2e64444888f13be292446a84fb13262dac300852b0246204c2cc83c08c03261c7f38d0289f71ab45af44c58ff22582218c99b13950ae602181a5057210c4239c5af13963cbc7eb444181b2084c23a835d219a4124446889104d2207c4798ba302aa184c2468f40886311140818043034a0ae4217898b0f3a42fc8a489870eea2c9a217c4750b6e101e2aa8859133e14041fecf2f1fb10ae6021879d088a0ff44b082b9080e25a43e78d9a880f0ae44c581030426010c0d283fd12c2263c3ce8445126225bc139916d222625f215cc0430f02069428683fd215e25842aa8299126225bc3cc82b912d21f7449c8df10df225f425b876906f2257406489f310c221dc52483df0f4e05bc2e888868573) (ReplayFast.packedGroup 6 0x78e23981e30fce01543618beb0aea204e00188131af226e44468be7131515d62198574902725ec109881288e7258402a886b0d85078e3f386c312c2078c070887f0b06303c4458d9b08e521fe02a902e88e725a4866898a83c70e7402a8beb000611142df91bd03c611ca21ec5911c5d078e59e85ef1b6a078c87b834f087920ce1bb837912e111ce23989869027000c712897c8fcf236c4b746c38d86265214cc76305311b0e46d896f00061b0c627844d0896162c2ce81fd06b22dc475946c381c2222c820859d136a2ed470b80211f95169e4b78c3f12ed11ce4b78e4d12ed114621983ce883727c43c243c186620f021fec35d12d10fbe4ca8aeb13150bde1bc8c5083af081406d81a88007000c079408d91de183a02ecafd0df62c12001c3ef011a084c107820505ee038400184f303ae01544098beb00ba0fd44b0898b0f8a3cf43df85d10be6106c4be83f91af20de46b787e510c221a462888d710ee23244fa8b73156e36146d384650b4e28342b2863707c6094c7018b0f07fa263a20dc52b028e387c0a08b2a87df02341098205102625844c589770f8a0fdc8de897c811b0bdc001871b01c213cc0eb8055011a207440f89b51386223461e8d79156e114c239832d10fe106a046c2f701c2000c27981d7029e05541f7897d07f235e41bc8d4710c221a47118c51011a21dc4fa8e030fca36146d38a0d0c86094c535856507c50fbe00182f701c2053c08c871b165625da001c05510262fac1fa8003167a261a001c833130e245422882f700aa204c5f580e107ea25dc001881b103a207c4da89c3181e22344788baf176a30f46bc8d5d0b22165422983750e861d1c3a4837b12fa25841968be120260084239892d137e21fc16986b9083612dc0ed90790c26263c36c8f4480070bdc07081cd029e0fbc196800287df0d14229888b136a2ebc4598c3c800703840aa814f039a23646bc83791a8e218443487e7011a27d440287e520220fbc6d38a95000613dc17286c31419236602a8bad0836427401d887f11b2222a228c91507ea204c17b83f707fe10040708c3f10d22f540a7811b13ea35744dc888d0fde0ddc61d845312fa02344028aa902f620044b09129123e0e5c006800f08a1247e0468c3f00aa2fac1f582d307dd24561fa805510262fac59e898a91b324cc72748b386f62e1a1f7c21310d223cc4fa8bd510c2038402a83ee9073138c30a44519412055217bc45110260bdc4b745758f7a1e5c2ba88be880f1b441a4872285ef0bdc1a588b30f8a262c1098ef3111a207c41c8407029d20e61fa883905ed22ce17b83f500aa2fac27987bf0f7a17444598961040a036c52181191c8922fe82287950d8e12da459c7970f2a1b1c87742f780aa2fac1fa88bf11661f144bb898b07ee0ffc200897d071637041f5816f05a623644b091292026245417b9147228924564b0821321de12dc15b84b91be21b5c4b490cd06ba222c62388571d0a0c2a46cc21301b614448828800916701545f583f50f7e1ef41fa897707ee25f41c58dc10af622ca45fc12312ed22ce1f590450da212da131c26300163eba228c451130d21ae3e2903088a3204c228896f07ea0fdc435488389ea145a435c05517d62cf44bb834b13163bcc446881f07120f4408c884b0a222582409c05d1329201e031831e88a311444b746678bea4012228c97d00ba0fd4403866708a22622333c05d0cce0fd440948398232290a409c38b07d6290c5a28ad9027642d2403c987100e204c419c2131315204e409805d0cce201c41943ef87de23946ae81550bce184c50480170a321d043a28f469067051c1fa8dc1147205bc4c5897707fe100441c80db0b2a20044198831103e230444581550a3a4274852483987160fac1698dc112c2458c8098b2902fe43341ae80c9228e06dc445888d05ee12dc6218857103e12e41858e8502a9204e403805d0cce01744c6838b07ea0fb40b78b211c32258c4b5835d13dd201e02e866707ea201c1c589890f8a41143ca879707d61b2c86a480780ba199c1fa8b3b0f8a2652400c5950351199e3b7877b12fd017602a805d132d01c60fe820f1cd5017602e8071100d187e1da897d175a438c04089dd00fd017641c805d0ef625f41fc83fb102517963688105926a02fc595405d907203842f284f303ae313c2c5852b0cce0ed41fa8147100204141fc897d0722017430e80bf07d918761c8811280bb199c30188390bca13cc627858b0b3a168407081d710020ed408283f912fa017419387230c39017619683f50d7232f44b486eb00b9075e0ed81d68c3b1794295848d10722004627858b09e6038433383b50f020fd43e187bd0ba217cc30f861d03ae0414193833b065a01fc02784a909461aac35b846520a22adc45f8738820b01545d68105137235e22f2c3f50c06203c38689870cce42dc4c9886b0da2220c48a85e49107199c1fa83f911651806820888a8bcb20e440988390c06199c1da805512fa2eb420d8935041e0d8443f888302de114c44f88d91122121c2f28601123d21ae2f7854f0cce42dc89a886b13261c3441c83b507ea12dc391855f173a0c9c1a48485122a247e02a81051372242c61e8d790e8e0dec20d8697237e21fa082c88d12820412435c66707ea12cc2738723064e01ec03e834910d624561fd88b392fa22161c883ea90d7)) (q (ReplayFast.packedGroup 6 0x67a038c0131096263c4b489950fce25bc13986ef00e225f43b18b7b13a501c64ca83d912d21f9c4b782730dde0ed43ce83fd0666219c4dc885b111a0c1c229807108950cce13986ef1e263af44a3889310ba114c2258307066636aa425c01312d226543f3896f0006260c456884b0e9a1d3c3ad877b0ef21ddc4be8ba10a4e03247ee89f3050226e450e867a915b000c4c189950fce25bc2dc88d71315212e0098969132a1f9c4b788d71095040e4998102909725a44ca87e712de0ff437588ad12fa1d8c1bc884a915b262c00189830d6e3e6442c88be90971e1449d894710ee224c5128dd908a626744f989d3041e0fe406e8ed6897b297c229888b111e27a446a87851d621cec3b084bd11591f9e001812d948e260a009c01312d225dc3f3896f10962364096898e91b309cc4e8484b91b20d6c4c5412d8332000c3c090af13061dbc48a884b025a000c85f8982922b0fd41fb897d0f323cbc809839710823f7471d47e791b2262c1098003130606643c090af12ee1dbc3cc86d7219a0d7444588570fce25f460e89870a9644e246cc00303321e04857876f0f8a1e5a46bc213219a1bac1ae888b14be2edc1a289b50b2e161c3a1875f1156040e1d080cd020522ce20083ff213a1f3c4a38a25139e274406e90a090d709243e947cf9de64274676435b93722234866430592fa04263b190808027004c109896912ee2654084896f06ee21ac1ad83551dee1f3c1de844d023e222c4da830490d7084c779888b136a27a44e889cf1dea09ac13880cd0fb61f8c76787610dc226fc2cb8a5e8f9f10041ff835b19da27dc18241098006260c1098603028e04244be83f70ec6113444589e90f9e2bc44c747cf87ee0dfc109844d1112277c57489870006222c4f489830dd61e342c190be821304240cc84450ef60e2c4dd89af05221f3c0c18a87131e0fd486f86ef089a160c74e430593a209ac435401392ee262c4ca8969002625f41bf83f7000618ac1de876310de277c43c89e911120c12009c00312ee262c315899512d2260c2dc801303ea29cc4b7837707fa1bac42583ff1b562124459898f20c209cc500886110ce277c42d83bf236a0c1a45fc8bf05022b9245fc00d108228fa459c0031306262c2dc86b7080a216423a8ae50a520a047ee487f8a92288a435c9d104e23ae2425c9e11339204e1398df88027004c4be8003130625dc4c583f706fe18ac2dc844d0fba22244b789df02122ba44c38fe70a92148a36fc35d1ba2264439c46cd8d9a273a009c00312ee262c3158969132a260c3bd83d90dbe0d743758453188e222c0098857136a27a43f3896f019a1f744e881031d620ffc200826b10a21f84173808306151f9e1c589bb04d226bc1838183157d1f764f0844c8dbf000c4c5862b12d2053c1ae8c448c57260c08c8123130e3f9c2a48ab48c0309dc78045f988ce3b0a2f4c5f91df1169e158843907ad144653582a1137d13ae28884eb0f791446033902b1d4913ae0338ea506920c6a21dc1f313be271a1f7c1c3013206fa1a5c319096e45e4006828b22c1078e28285f50a8103ce020828b006d000e00180f283af222444589df13d20ef43a18822831f1804226405581b6282a001c18f03c6015406d820500061134445888d112220c44e1881f11e6075c4c5851102aa268c2ca8eb5100204640598c0f0a3a25bc1c48f91089a222c41881af002222244c98389007a0c243fb8b2b07a625a444c87d712fa0a7c236826d04a9075e06d8003040a113444589e900aa1f144ca85a115de41044be896f08661b7a02ac0db040a000c02a8977089a222c44688911062270c40f88f303ae1f144c5851102aa29342ca8fef1d6a20040ec81af0a3a15a42f3801b1435063e0f1818f01b60814001898b0b2a0d2c1f7844d111622344488c0f103e23cc4b78511149a0e2408c85d11f223eca1f7c1e3031e0d2c4c5859501b6081400180550fce14ac5fb844d111622344488831103e23cc40081af0a2205543078ddb002215a450d85e68697262c06d800307de222c6c6418f8fba01540f185e90b4e2fac06d82050332000c0c7898709e621ac2c185bb0b5612dc658843312fa0bdc4b7834b138a11220c7c5ef0f761c7486b85ef0f761c7459e8c85086610ec275818f096d13ae2f784eb0a9e18aa3eec1e30bd2036c10280030fba261c279884b086625f4435858305ee25bc1a5881290d717a402a81e3205e169a425c1e30bd2169c02a8beb0f7a3cf445f47dd80aa078c2f485a717d617bc59e87bb08723ec22d3c0db040a000c4ca85a1089a169c445875b0ec6270c4be8c9908661f72416cacd013a0b3a34ec07f190a1c843de418f8a0a16040c783951f7a1a746d9481388923d5c44544c9835e13243c545e983c6075c2f487e780aa2fac06d8977130e048c288881d13863dcc64c45e983c6075c2f790f700aa2fac3f388be83af08140018977132a168422685a71112222c3a1875f0ec21d8c4ef883113d20ef40eb85e9023e046c416817a8fcf16ac3cb46c380b2132a2d3d1ab089911ce4b789610712212a0f1c0030d861f9c07081e30f8a204c23984331316084c5f38889111622344f189b51386303c40f8baf176a30f46ae859117de055400a874906f6046462e89bf17c2438c30e8897053e264c3878f4d08d911ce1ce800313162f9c44589b50b4d) (q (ReplayFast.packedGroup 6 0x17f2217c9950fce25bc1da8003130610bc4b080d908fa1d6c3bd87790eee25f41fd83b70b06101223ec3f50f3a1efc59d85d11316166c82083b7111623bc84e84530c220d643998bad0f1a074c4a3883719e910be0018983132a10bc3bc8777096e170c5ed440593e610144dc898b1282436c220c823131d10be001898309fe0fd43f3896f088a051c3de87bf167617d42fd898b079625f43b183f907f6101406480dd019a10bc218ccb10da21b1c38f899300fe01941b6831f04d20a34379442f92fa0de43b184b70b8601a4217808100f6201439187d721ca263c772882285c31d8c75886db0c860b84458893a885f01fc12181bd17ae065c06285a6880b27cc1db8d471372165c2c3886287972d6c1c88873197a01ec29e81130e4509ee1bc8763089a22244458877136a27a41ee83df13e6274c576878504961af4057856501ba09ea038c01300e2000c4c183c18ede035e7f890d880e325dc00980d7130e01c44b7899506ee048c001898300260f2c0fa820503fa084c4b0898b07820d14794897d10de277c3b1887913d222248488784879726543ee84010782258406c89cf137222344a084531da63b8c8428eb287830fd41fb897d0ef6000c4c180130632387c7ee800d00ce0a2c0249170844308841a2420987ea0fdc1e0897c80e3000c4c18995051225dc4c38123041208141e5844d03ae263c03884750d6e32721e5c3f507ee25f43bd83c19892335489b43458b720c64571430b92c216e440b897d0ec60f7c0bc856b0ad214d206bc99512ee000c4c1801309fe035c4b7830b131e0d144c590510a960f2c20288b30782222c5d58960880b084c1bb87dd0fe62f9c08c829f111615044da85fb1406027c59682c887830d144c580031306004c1fa83f720160f044be85f50d5a11f44c98cb1096d0f2e10983770d561ad45de899304ee09bc1e087dd0fe62f9c152888f183223545c243c186ee2ef4137827707fe1004459888b111e26d446a8b851d710d1600189830c5615242f7900b0fba1fe40fa8ebb12c10c2e4bb8013051a0f044b080d90ff20d144e7898b1372223418543c180260a3400189830a961adc57283cb1bfd040e3a687790eee34ac5d0867a81af26544bb800313060a241e0905101ae0814202898b0b36040c3c6897d128e1dec6248893226e420c6c64405800618ac2f7900b00e1035e180916301ae25f41a98bc08783000c4c1854b0d350d160018983054f1adc42c8ae484130a24104896082070fdc62689eb1b19035e144830112c2458c503875109d628ea039c3a710ce27547ae401381ae0ed40098003130625a44b082050782261c08184050f8a262c1ae90cd1112223444889e3103e23cc4d089a30fce25bc06c8a31068a41240a78155131e09a4135811d137e1f5c3fb88470d6e2e8c220803d15ca264c29880730c6e1c3c1538696880b1dbc4c38961040a25a400189830fce25bc06c840513160d748669049068a2234448826b103e23cc0a789a1134604744df86b921b110163b7840487fb01644df41038026258410289690006260c06b8995148e25bc1fe86eb08a641244458271136a27a408189168783004c06b83c10006260c4b0896906ba10bc4b78a312092263c1348430885f1f9c06b43c18006260c4b0820512d226541ae86eb08a6222c4da89e9148e25bc06c8f10876f2bb41d8c9f713e5067e06c83771041035e0cf80130006260c4b4897712c20d74217898b219a223440f80d712de03648248a311fde09a44c78431130d035e217898b219a223440f888b10ae222446489df06ba08144bb876f076e261c0918fef183a269462380c901ae25f41c583b104d20a444c786e7154e0c3c169805707d628241fa83c0876f25dc217898b0aea433444588fd0006260c0a384ff1096263c373854b0d86264c35686390f9e0edc2c446c38a9613fc24589c88b134334446881f0d850ede0018983219a223c46a854b0dce13fc44588311112278c4ef835d040a046408f8a5714b212144c986ad0c7229b43498b850b120eda425c00313060a44218d0bf08ea10c22bad0cd111a207c1ae82050aea261c7f78c1d019240fc4be45758d56433444888f3111e2354446881f111623f41ae82050006260c27f86b7131e1b9c35a854b132618e42ba86c30f9f032474a85248d8708140a7457589fe1aac08c811f092e29b42e885890c1d0ede1dc83b70d8606ba224cdad12f910be00189830ede1f14202c5b70f2d0d6e1bb8e60861725043e7419f802625a44bb8961132a067c4c786ef040a000c1ae8bc508a6297c445859b0b46163c42b89e913163c8c31588af03ae21541ff84010fca015c187830b04da0b9a0cfc969002625841028977033e25bc06c89cf066726e44468be8833f25a44b089950dd625a4102800313060d74229888b13d21e342cd8aff131501c622688891116277c4f48cdb0f09004e009896900e2067c4c786e70006260c523896f033e263c199898b04e610144be835b13a5101649682d306ba2a9a199c2730006260c2e2876f0f8a26f42ba86d712fa274c43389b913aa22341ae8f5913260ccc0fa8555163a383467584b7087232c2199c003130611241fa87bd1e7a32c439084b704422c720cfc00313061714217819f12fa262c0018983148e25bc109835d0b8a10146a380c92161067e3b783910866) (ReplayFast.packedGroup 6 0x1f6a081c077132a004c04687e712de000c4c1830104f611344be888b0ef60e4421989b513d2040c06480d923522582081c99507420e9c3a182690f0a0a9c8284077802602343f3896f0006260c03b81f5040a07f4109896113160d144be83f91b5635bc55481030192037406687db023a26543b1898b1306261c11883791276251c43b8a2502f2274a08ec5b910fe15242f78529091e3342081c42f132901de4ca8013003202343f3896f06021114081877b0ef21ddc4be83f907f61f4425b875b0e9e000c4c1819d00ee032406e80cd121a149c2a48ba1130e263c41180d9044101de2028077130d040e00c84450fa22654009808d0fce25bc1da83010f3a040c06c81a7130e065c4a38eb11da6047409084532092222c44689b52082207c1d085a302960dec1be8a0e824326541808197128e3ac4769811d01b2075c12681db1cc61d24722411d81b2075c08e8121049a114c824888b106226d482083a10b460dec298419781b2075c44981971d5e114a126c35906c22eb20d3c9950fce25bc08180d903ae25f400189830f3a13fc2a485ef0a8204640d341d793e60fec1db8d471372168c2c78862834f1f9c4b783b50006260c18083d905ca26540cb894701b2263c41187431cc10046008805e832f03644498a250fe220dc22983a70742052c1ac836106f60df400a8bad18ba074c3fd81a9034e168c02f4103932a1f9c4b780031306051c4b0810301ba03340eb8987032e25f43b183f907f60884118c78505ca4142110c3791276251c43b8893144a114c1cf8361100a3ae45548179849a092c50683e309f205e20ebc9610c060fd44ca89830a561524865880f1272263c828870d12fa12f43b1837907f20fec1b08ee71045040e1808103130e065c2b5897c832f15a411041038a92432c49c898f12fa1d8c4f989f7104502364ca80031306004c1808977032e02343ad877b12fa0fdc13d844d12de222c14489e9020611020cbc003130607d410281fd042625844c585b90c560d144be876307ee0dfc089896f018a23d406e80cd10de26d443c89e913a20f7c1ee8aed049615943ec411385122842046c9770032000c0098445011a044c4b787dd0c561f42089c995088a1f440018983089a223440f888913be0a244bb862b0226261c57481d706fe263c4be90cf052d044e4bb814709fe17bc2a48541147211241c58c490eb20fc41329136811b006422287d10026000c4c18977011a25bc1fb897d07ea0064315835b01b225841a286290b3d023614482088033000c4c1801307820062038c28b100d006603880031306004c4ca87e712de023400c81f5040a07f4107821312c2262c2dc8345046225f44c3876306f20314064818f07be05bc0de806500d2321479e90f90225063e06280dd06f21d8c43d88771372222449d89d308961e141ac8ee31d7213e412688b8822725f43b18f3d0f7a1efc2f98431096e01a40de8bd7032e0e5408985a70e4503161bc876313e60edc43089b910ee22344a083df0896423c3c24019802601c404689950fce25bc00189830602051c13d844d12fa222c446877b086620c44da89e9103e1ef43df8eb1018a15a423e896101b2186476983a1031e0dec1be85a309d626fc3688019126a05bc0d340c588661dec0018983079617bc4b0898b01b2166c0c7408d932a1f9c4b7800313060fd404681f5040a084c4b0898b0b720d1479e897d018a1d443bb84b700d210bc06481bd17ae0f42062c003130602340fa8213131608144b085b90462261c1a2897d07f236ac4ca876307ea3cf4223820f03fa1f9c4b787bd0f7e1c342e885f3085e032406e80cd02921f6c17080c519621b44363871f132601fc032836d05320c7c6fd828d04a71ab44c740c5930625844c5834512fa1d8c2dc84b70f4e12e403484f9037a14d40b78bd7032e0314515856f0226094c4c9442f8ec6262c4c189f313722504411898f05cb0a3415342318a92339a046c9950fce25bc0018983060210bc4c3808d0e9e1dec3bc877712fa12dc1fc83fb00ee032406c89610b8611bc293408d885e261c1fa89950fce25bc18087bf0ba208c44b080d9011a262c172856b87f20fec03b408d81b2166c820808c85cb051c4be85690fce25bc4b083f50f7a1efc2f982e503a6179479e896f12c2036425b84eb0972207441889b513d2069c1d083a71d623b4c00c8d908ad30e441758fa30b4d0b9606c814705ca0cb42299049111620c44da89e920820e847588ed306f6168c1be85318fbe26fc4158019169113ae4b7896101b21ef43918d5f0c390b964be83b50f3a2eb430f8081017e01fc175893484630fd43df85d10f7a1c342178987132a1f9c4b7800313060c0423e897d0ec60de41fc83fb00ee032406e80cd0462262c49e85970b0e0b9484e84e31d150b964028a6b05c21f5a118c99512fa1d8c3df87bd0be610c43df85f31e7a260c2dc860312fa06643de84b700d20b9403d82310e4606f45eb8197018a044a172c9950ec61c3403f869d06ca0d244c98299097a1e141b0893b100a1f5c32082e1141a13e43d342998dae4144146831e84a70de43b187e5100a23743eb85a50c8213e42b28a2f0e96092c43e83e280ef0de43b189f3076e351c43089b906c221dc4a080771d621e144298ee309f2159414c83e304a60b9223ecb5b072201ec03c90130442)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x198c35a8aae89d70b9422e837115a9111e0288137088e2b4454544c58ede10a43e387be84971da412544c3883a221225ecf3b139d12e62c98aec88df1f842378a6a89070a0456f415f9516057c568447d8ab23e02237c6011ac11126755819d0e71111e2a98c828883118c22e836f15a910c63b086ec885f01147c1440f89fe1534291440584d231c2201c37907c50fe61c78aa487af1d842c3878286531da453a41f7823e07dc0a741b7871640fc5488421036e0ca47b243cb840606ba1e0c10b07650cf62ca890086230c4419e82fa874f118c22e8427190d0df61c982ad193e441a1bdc3df14321e121aacd2b1b510d2e3c389750f0904d609a8164868b014435a82cc863f01442a681371ce502d677a80b509f622aa00fc5050a7e2e742fa801e862b1adc8c74313824603841bb88bd118e277c51287f11e520efc1d18151029e073419b80150617022c504430986f21da450642fd8a0e04c42a142e98b362b3a172c46308b608d456a42e18ed20f7c5b6817102e633ea153cf5519590a66656894d13d2312a125c1b5003a2db41ef87a50d82092c0578d06815b06d400e840d16c2410c5b687a5015a092468442979d623b4c8438a6b1d662aaa0abc157016e383a13dc3410d6e2e7c88e4267853e23a2132c6f1061e130c3354257977a27643a38c2484a31da46e6424d929237da121c0d91fdd08fe05c83ec8463164c3ae85d709e628b409187eb19c61054209821111a6232c40288751386307c06f82508443270c4f48ce884270bf4133420f86c20d6410c42098e721cf438a8f34840b1c3c31f41f99da6112c22681f91d6507f61bc8a0083c70e244f341d9802225620ebc0db1fdd06d620783dd066a1e920d3c4b1096a1c1a0cec7a30f520cb473b4197855a394a0cac38919ad05160a28168831f0acc885417983c205020a4c66f0eb1048612b825b079d04760ec88f482270ffc1aa844a81971d541ca8b9f0019031615a8f070eaa1a92046c6f718f901de3a887c280331a3439b4013872a335a008c013000611140a38983003201dc3c0876f0f8a262c109808d12de031400880c901b225848578799209e14042f48ba508ee032c7038759022601941b683ef030a003413e8db08227090c03f81bf017e169a065c9870006260c0a389770286048c065897d07ee1f72065c319030e24640064011803201dc3e2898b00260234062898712de000c4c18147019625dc00881131a8a25f2089c43302250046009801900ee1dbc3e2898b011a25bc0628987019625dc10987810006260c180814707ea044c4be837907f20fec08e8583215e351c4f98c3b06c221a440287ef11e61ff40d789a3002104764b7898b130e032c4bb811d0242258209dc28d0d6e3ab2090c379042635f43cc898f0dae413c2af8d4713e630ec1b0886910ce28943f48bd511e627543fa814f134629ac3b5863b0e9614bc309803d0e6a005c331411d9316084c00189830f32413c28089f310d22f540a7811913623f7429384771c0e00340c28a8682271dbc1c88835197a0fb44e580bf056e187482787231701032e10986cc818b25bc0018983018a032406c89610a962cca062c96f0006260c06280cb12fa1f144c58d4512de000c4c180c5019625f429587c51316084c3ce83f907f6044c08e858313961ae46a389f306c221a43f287ef11e623ac0d4817519ed04763e2896f018a000c4c184ff1862000c4c5821312de260c065897d02260fec1fc83f50ede047485f898e823b0664001898309fe14ac4b78213028e351c4f9836110c21f944f1854b114a430c2438e07021a1d6409d8ded0c6e0f5c4c9829f0d5a1a4a089c3f5130613fc3b7878112c242bc3cc86f9209e04748958d4706a630c47ee81b5072609f4466831b05d21c8a065c4ff0ede0e442198835125a43441f68cbd19aa272c24182b70ca6413c18a8313056a187489588e70ab61a6402082ca818b000c4c184ff0f8a262c3c08977018a25f406580c901b242bc61840cb87ee3512062c97701961314001898309fe051c1fa80c50b8216bc4e58af505e20fa451c869f0207152c2a040c589fe1dbc0a38799209e17d4062893e81971dbc6f886670695023600c80770f8a262c00189830ede1e040098445028e0c24144897704120234064907308061d541ba875714760e3c00781031b1a22244ef80cb15d230c44c340cb92fa1f144c58d8d112223cc444887713be11140a38199047e032c109876f0006260c2c185af13961e440ca86b902260b4c1ee83db0eda05c41dd89a317ee1442089c6d5063a1ebc3d8871f06da01fc64083bc8207260c4b090af0226422c0ef824300f60db4752408d8026000c4c18077061225dc3b78289041200643e2898b04261134444888d13be207c081897d06fe2ba47f383bd0232023409083b2811b02344c34121821603dc51d800d0eb2413c3289120823b17d44434103861225dc144876f0602051c83989bb22c60e2c08580f71fde00344c382ed07e207a4062ca39011b152c0f14077803211143e88077132a004c04687e712de000c4c1810303ea08140fe820f12c20d144be80c501920524090811d130d0486001898312c20d144be80c5019a037406483790ec6180c0c783df02422bb475887850aca1892090c961068a25f41bc876307ba24ec4a388c9144a0c2c4e988290496) (ReplayFast.packedGroup 6 0x1dec0768e1f168210d421b8229195127c6456868d13df0a7c4f5c1191871279e5478c8c8317062c1f449e185660b223cfc093042e183a35fca490d7e12246fb889d0eca22a235fc79f141a1a1c35f497f87162fea35fc6bf0912227c455484786d22a2a11fc0bb047d167e14988468127024c30743b9853e0ee4732859e8d0f292446485d70e8a14cc39f86871bed1fd6028855902d9024e049860a84371f2c4bf4151829e086c0a847d58faa1fd220cc2b51fa1022e1dc833701b2273c4348bd503ee05441ad808b083127761c790dc83130e643fc818900fd0dbe1b78063064927662c980e1166e1d0c5858c1a9393306476e8804827f1d5c1c7813e938f1adc572497f92fe25d24e2cc8919263f3a4e0c6ef0f1926f65288abd078326bc1e0800c867f0cfc15d472989be1ca474b49bb938623f46f943cd81de04bc1e641f1975e07c2122c29f023209124d2c6e12019266e213813907a9264e04084ca932318bc2678632931b2d345298d2c86230e2c22d845d190e2cbc0ef877d07d22a4455e83109317382429a497f991208ec1d3497b82e605d44df497588b611741138c8692e30fec719496b864a0c7404c8b088e0712c425a870292cb077c1f44963844e08ec03f495f8ec627e249cc04f059524ce4e88867137227544a08bbb0cd11c8604e807e809b04dc11c816b0e4201346448bde8b5314042d4899e91cb07fc53548a191422392376c4ff0dd911ae235889b115524c617786f90639103e2078a15028924b61bc83a110c2277c6ce8bf115d21c6c51084090437022c10d492796f2260a3b9d0bd0d6e1dcc3a684710ce51dce3b98f2e923f010c4c0412983a204a2086c199021915fe27684a28afb15f42bf87589233164c56748e38bce081647188e1113e22a42438204922b1f1c530845b08ba0da45d486db0f812436113807e920313b411d863284ff0e2413f82ad17ba3ee46448c87009e0b1a475cb77095515e62b885790a41239e15782cc91bb0a4431f48d78c3215a45a846ed89161bb2466c61f055e22b2301c603117f16dc3cb481f951e08e431a437b8ec60dea0dac76903690e062198380902f154c40f4733846a1cca301c555102d1576301855c847b180c11e45cd8c0617322e5c6030b95172630185c88fa3180c3e844ef8c0613ba2ffc6030bfd17f630185fc8c6718cc4c5462d8c5a262a318c631131518be317898a8c6b18d44c54237846e262a11dc23b13150896112898a844f089c4c545ad8b5a262a2d5c5ab131516a62d4898a847308e44c545518aa2262a2a7c54f1315189e313898a8c4318844c544ed89da262a30dc61b1315185e30b898a8be317c44c546238c46262a2f9c5f3131517b62f6898a8bd717ac4c545ef8bde262a2dac5b5131516f62de898a8b7716ec4c544e789ce262a2dcc5b9131508b6116898a8b7f16fc4c545578aae262a2dbc5b713151f163e2898a8f931f244c542338466262a3e5c7cb131515562aa898a9167136472046478df6191a40bc74f0ee21dcc40b48ad89161622443c28d0c850d062ac83408da3321c2304495881a1b42247c495091e1492442c4750ab22a220aeca8b056205745684881851a0c7243fc48b1d1d02b61bc876315da0edc638893b13be21dc52480ac883704bc59541c98ec62f041bd841b0392083a439c04b220d218e1d0839f01a2180242cc39520e91bde17886f70645214e2328a848b4b1c342d2484b855e0d12423c6b717a520d611a8e5a8cd7187433543cd87122b4465c8a8b19120f340b146998c3a014434c447d872211421a0c475068211f41408293091a003427f80f10a4920ae325800c8a3f11d46ff851f0a4d20862b48758903f122c17e462b8a9618aa408c7751ec610745d9845d06d22042347c4850d1d205e4e58b9a901f00d463b46f58dea3f5a170c38505c1201e3ab8a8b046a109464a427b8ab209ea101c15502a2080c60c47fda0862d84154811b1b011fe656a83ec8fd7115478c8c868fcf0ad41a247df9a3e1f3e099807e8f4f0acc03f474b806204323a4ca2712210bce22082e50446217a155c39705e60aaa399c37118fd07a600582ed063207a2393c4ff0eb11c8e56a807f165e1162390ce07026e213a38ec2af0b3d1bce2ed8d770c1d1bb62a5853e8cff036472145438072052a09fc13f0a8512be33f84ae880f19fc203418f831e264a1a2c34513251b6e33f8d3a818b03144c9405d80ba264a368cd1913251b365b589928d8734144c946bd9f86264a35ac67f23911ace78389928d631acc4c946a99502264a353ca3d13251a9687d89928d4743ac4c946a1a24e264a34ed0f113251a6e66789928d3344bc4c94697a1ea264a346c881132519ee55889928cdf2d2c4c9466b946a264a333cf2d1325194e35089928c9f33944c9464d960a264a323cd5b1325190e6dc899286a30d444c94641972a264a31fcba31325091612289928c5729644c942b38566264a157c2af1325122e24589928c531c844c946258e3a264a30fc64f13250ad615a89928c3b1ad44c946198d62264a2f4c67f13fd179633f8722857719fc15d45a58d52264a2cfc6a71325163e35189928b131a944c945758cfe1c9a2b7c67f0ca515ae32689928ad3191c4c9448d8cfe12322a4c38b124d14c61bb8ca48a5f12248a682a882a708440a9451181ba388227dc6ab08ca)) (q (ReplayFast.packedGroup 6 0x9a4144896f212e039459f419781fa2604021899708360e5488380ef025e169c1a18961046e012c54b8983018e25f442c82b506da020414f81f506020b4435586b7131e18e44d480f389e60de484b80e5117a23046f189e3141a23c42ec85d30d221dac716871514d503be09480fd1302010c4cb80c701e60e54097841b220e25f4025836d222a058c0b58961019203bc50c896f032e425c1068595118e289441b8b43035e09a402982d1093e31fa094c0fd1302010c4cb839310e6111a079c00d008a0a2c1b2812912c2444403387df02da10cc0794129808a0a2c1b2800f01fa26040218997018e051c1da831f220e321403f875507120e440998f0d0b3e25bc0cb897d151a263c84b80e5041a13cc45e88c71192289441b8b43100209bc0b78173025235340f9431f818e011407e898106da018c7cd8c7f063e137c24c820d080e03cc4b78a19153e425a223c00b07260ab459c910687b712147608c78832f0f6c11b822500fe0d9414582b1032e216400643db87b6057c097813300fe065c1b2828b0019063e15a80c70a56441c642875507aa063c3e743db951e0f6a1f0c6b705a10f6e2fc812f00f2065c006831f86da018c17ec4ed0151027e1c98281013e441a03bcc8500ee441a0b0c17502e229aa0a4c7470e7e0f7a09bc3db0e860f82063c9870aa6261c09b8ae1088e031c17e800c818f261c223813715c20034343869922ee0584249850717920ad418f8acb014a08a404080c9053e031c56681f509361204021896f1306265c4b08b2b0f6e16544be8149131e1ab431c8379090a1a4c4888909144a20dc4e188fd074a09cc13782770e621ffa223c9870d322f2415a8687026e2b2c114808122ee0584064829f018e2b340fa849b0902003c07f803105a21aac34f8cbf092e12147c280431fce25bc4cb8961088e263a34fc687130e1a648bb8137159608a4064849b0902174434f8bf309e23f9c6f189608d3f031c3438acd130e1a648bb816100620b4435580ff001e2f2415a831f026e2b2c114808101920a7c0fa849b090212147c28043131e25bc4c1899712c2111e31c8b2b0b2a1a4c4be891112120de40ae84468d33031c4c38137078a4432343c987026e01440b5449b930e04dc2a8849b1c0e17e4565815e8bf3012c11b816a8937261c2a880c7026e213c8808237078a2b2a063c987026e2f7c3ab80c70aa2381c2a0884f0be208dc58840c7930e427c4be80c7026e1a8418f849b0902010c31c83d505620a7c5ef875706ea004c570896f001a260c4cb800f008a347c4b080e5041a16542a98bf30a82213c8708169090a2ea40408c9105a21aac0ae869312222424223ca25106e270c47e83a50e62111a24dc98717be1d54703859f131d120607e8980888f09bc3ff41498d6e0b440a484aa8867126c7cd44258ef610cc1c883eb07da1a7c184440781fe018c07943cd9f0a029c7c9436586ca45aa184c40706110e9e37e84808497274c12589f286131f0c404877717b1030e07f80c282cf0114653415d86f21fb207ec1670456057407e87f482bb059c0ae83cd135e25bc88f898f0d3218e42238987130613cc1d3911104fa25a47e488fb084a10a420e8997061225f2212c16713060e9c5ee9110874f059c115869902ba0f3488f898f088e261c02887eb13ce04cc643907f04b310a41e38f6d132d059e0ae83cd135e25bc88f898f0d3218e4223898700a209a44b0825912fa059c4c18c9109e603943f58b4310c221a418489f5132e425c21483a682cf05741e689af12de0de488f898f0d3214340b380c9143209f450741678ab21fd40b38835100e10945c885f884b30f340ae8259001a1a1c01885591f9a059a343c15d079a0964006828b12d210744b0911f131e26bc4b78447130e014434c898319221fac343883da12e3fdc46147eb95a22a2c0b1468780a20e9e11c8a8f074d09661c8841d02ba0f3412c8bb913610f36223898700a2057413483cd1e2e04bc4b7898315a22a2c0af8163019203b44b09097118e28945a18a1c8bf3381c64a43a782ba05b4018812f04d21a642fc87cb0f9226544cb800d10da0a044c7415f80a22a3c0b5415d82ba057c1d3415d908e05722fcc7eb08c1057e508815f0bf20ac41568a8b02ce1a1c4c3883d0f921f1c8a18a19222226544b7915f12c120f64cb815f0bf20ab4158816714222a2c34389870192287c3e58a19222220f44ca4a1f82be17e415682b102ce28445458687130e1a642eb8ad912de28648888961212e22f40288e7d20f51fae7868c868d0f04dc89289c482cf2a2c41a87cf02cd17e63f582c7009632245088c9482bf01440af87eb058d057e5468a7f09e61a64547805102be284414f82b1055a1a1c08c812f0266056c0068c8700fe3e147e38081131e126c08b8037132e018403187c712c225a44ca859505d224ec4a088c913c6230429a8f4d0a2a1c3c38a85f88d0f0ab427986991b8a058c4cb9143222225bc4b09097117a1a1c1848a1d962625f22b8c5710bf9286e3ac87c30a0217f2508c05114220b1c0ae83c508b128660cd8982942716841104a1180a20e241ba87550d32321c78d822302660b140b190b30cf203244b7836b131e283e3f689688a3f1adc28f4a0b955205ea503c237044a01fa0f8c503001902d64f481f10169280e11b84ed0c6527fe276863493f3) (ReplayFast.packedGroup 6 0x25bc3aa83750eae0e5470386a302321a5c0a0800f00923aa475383530e1a07bc05186a5131d028e242895904e6028c49389831d8a0e92051c273090a143424784910956160c2aa80a3132a42bc26280d9132e0e943b4824c814709cc3738763202a1e3406c89470f12318c42e84e309c2352a050c4271912321c632409f8ad61b5203bc61d06d60ad43518f8680eb010c008899680c7425c0728b0a807f1d542cf8e06806f018c4b480fd1302010c4cb80c70a560d7401b803f0722106c2288129135e447c15a82c112de263c24686ad1f921b9c47f89251a3a44ea01fc03704d2018c4b480fd13020d740218997018e25f403a83750eae0e241ca8e0712de447c4c786e7007e063c7e4890510ba0c1c18782d705b201dc31c8fc911fe1b74492890311e623ec35686e7001e0d745c2873d09c22e447618e09130629348168a0c807f0e5488f898f1c0e00c4022838912de09a4063852b0142028c1e283c702c600fc04f40a39c0e01141c4896f018e14ac05186a1007e058a051c38912de381c00787570eaa04641e480a31722260a051c0fd13020204373835d018e14ac27980f30d2e187438680c5090a31e446988cb119e21744e188d5060e0c3c84b873b05ae0b7427088a71d123b0c100817707f60772050ce07006208dc4f3407580c625a407e898112fa00dc0218997018e441c03c804b00ea002c097885907a2445415a83f512c202844c7829112de028c11b85f90aae058c4c180c9032e084c4ca40a392c2002c1ae8043132e0834227888b138627a484b82e9130628644ca8503150e1dbc8ce86708143002c097911512c2216414f80ab000e25a4134835d0caa1b9c356829d2286058c0fa8237089e2224445889113c6095442b88fd11e63d34187826513421c3c1fe407581fa26040218997220e012c031896912fa00dc13480c7135e447c4b7898f00ea003401a800f006204cc0b680a313ce1acc1fa82b50dce0de407e89810086265c883804b01020d74063861d151a028425283db11a6224c512885d089e0e94183820101aa0b5c16c89da826703f44c08043132e441c02580c70a5600fc15a86b3013f1874416403f84522584246815d01ca00fc4c1407592d2447c4c786e701fa26044b78043132e441c025897d04d20d740638bdd07ea027c7ac815d120a0324449807501470d7454684f301e5027e07e89810086265c5ee83f5055a25a488f898f0dce25f44b78379220e012c03c826906ba1874167882d0136027c4ca876311be0dec56380c90342431c4b0409f84ba03f44c08043132e0ab4063852b220e447c4b786970e1a2f743d887b50c4a1ee430e8589090a012c167809b105a0284570811907ea25a44c786e712fa0de4040826906ba027c0cc90ef0c62028c1d280c90fea06f44c1816f17ae039c1ed855f11a6232c43e885d11fa05246a584670cd1028e43088671372232446a888d0e763954227409f92fa0de4134896121b2260c64880e513ce0e9450b9096806f018c01b87e712d203f44c0812912fa028c02189971c0e441c025835d018e056c4c7809f001a04cc097896f07a244541fa896101ca065c4ca8213041a273484b42138ede1f143cb87950b563cba0cbc4f31c51027e0ad898f01fa26040218997055a1adc04f415b818e14ac246896901fa2604094897d014613cc02189971c0e441c025835d0dce18e435680f312de04cc570837d014e0ebc064815b09461194569413394aa0032094ce0701fa260402189970836459422840f38dce09cc7e4890510ba0c3c48189f511f618e4040837902ba283407380e50eda352c23384c70a29028e07e89810086265c703910700963e844b480c70a56260c07982cd058e216423e8b83014600344be8129151a1fd45f282f5019205744b741298c3e1a7410940f3930603f44c08043132e381c883804b055a3c5c006403780c600da077c70d1bf500de022896901fa26040218997018e14ac3f3848d006e2a3c03b9107046e15fc061c03302d901de00380c70a5612340228a8f17ca1d5c1c48391172225bc4be898302ba032407289e700c308b44b04037818e1f9c007896901fa26041ae8043132e00dc883875506ea1d5c1c483910b3e2e444b7897d131e260c7e48d3504e6057437386390d5a13cc47d890511fe1c3c0728a0d10ba24943b69037061d00de07e8981018e14ac3f3848d008a00244b4835d079a263c37386390d5a00fc4c18077018600dc07f911112de20f44b0403780ee020402280fd1302031c0b1803700c2026c4b082c7041a0a7c1e480f31ff625ba061c4f308ca00cc331816311f6240c47f8119119227d449285350a2a181439e4077810203f44c08045018e07d411480a312c20b1c14f80f3018625ba01fc55908ee3adc01f4063825203bc0cb800d008a0a2c1b28a0700ee15640cd84771e1600dc031807e80ef260c18f80c70252003414587e701de01141b2834312c207d407e89810086265c03b808116720a7c0798d6b12dd03ce35684f30c72010c4cb909701ca03cc45e8de312fa278c2e884bf1e9901de0639107190a01fc1c4813303ca25bc1ea8077212e0a7c3868240863f031c2958129001a0a2c3f3848d008a263c5f286b7079a3e4c547847f09dd065e077812f01fa26040218997072a169c1a18961220e08dc025841b12fa031c54b8983032e))) (q (q (ReplayFast.packedGroup 6 0x86c04b8c5708b2028c0078e0721fa261c065898f022e046486040cb8ee61bf46be8fd71395003e4b7803712b200c415881291dfe258406c81f5043601dc062802113060ab414f800f130e032c3aa837501de0e9c4c740ef8e922dba065c28b138a02641b78fdf0f1e1ad43ac400f801e00c414f80c500ee00dc4ac85d71f0a263c3568b6f164a242c40d88ed129e055478e90ad1ac63bec01e87650fa9028e3ab850309fe05e41e840a1853e0ac41568021007e26542ba89971306256410d80971ede25a4010898312de0ab44ac896101b2028c4be80a102ba1d4c2818501131e003488f8f2f1495028e4b0820707221dd41f68459098605bc0ef825f196e334c003879921fa160c4c381a9222e28da050c96912de25844ac80d90042260c15682b112fa0be40ae898f08b2028c35b80a081471dcc3cc9181139502863b980cb0eb20f4433681e10e420b4201fc781007e107422c845b0f9a258a01fc96f12b225f401f896101b20ec44cb8f4f131e1d744c1878502121b5c09d8968807f265c7a7898f13063f744b783790d6e3e1423a800d0a0605f4293807f0b0610147a4402192de0ac44ac8021132a00fc4cb80a112c611641fa841d12fa0de4096815b12d102864ca8eed12dd00fe010899512b225bc07082b1007e1f242c98f3b014209a460540a1804226544ac82b112de038401f87c908523dbc4b7895901c2164c11088ef085214344b08111040e3a8c2e88309014225f41c889288143164c3b18aed1826251c4a08987106e230487e80491ae100fe21486cf08c217440fa8eff12c625842c9822111de2812010c95912de038428682ad05620a7c010897d083a0e4440887751ede02843e384590e46130c1f68961132e02642ca803f05f6028c7ef8325095e15f482740a384d20a34698898f12122dba01fc41d07221dd425984b519a6172c3cc40218a1a0ac401084290f8e1dbc56d80a1158a1b6c2f284b3096a172c57c402192de0de44ac80e1055a0ac414f89970e261da401f83f50142028c00690fd0156261c2798df712aa253451289c3116e0e8c6ae8d85156e008461040a39f0a263c5b78911144a35e201fc03f12b102863e58121121a118201fc0a112dd00c603b812901de25bc0188983006e00fc1e7895907ea10a420e897d0143265c8e38d2c807f03bc018896f006e249c06280771c0e0e444be803f0092263c163828b02ba25a2018c0ef0252031403b803712b202844ca809707aa00c41e783950726381c09c813d101e028c22c85c5047a16da09cc39507aa05e422c403192b2025c1ea8079009e0b1c1e78757072a0e4c7038141006a00c471c412184761f2c230409792de10744be8429132e1da464483f5132a04844aa894d144a21f447e809712d20de41ef816f027230d44b041398b8a08bc7c74097883a25f41bc8429132e1da4644808107ea14347e483df131e05bc09c8961215e08bc0e083ef012e120c7ee413986f203640d282e0814303bc4b78129018a01dc01b80a112d204e420e897d06f2056e21489970eba10744be83f50f0204844aa894d10fa27a41ee878505a61b5c4409050827302844b483cf1c0e0a2c02482c681433f444be80a107ea10a44cb812d96320422050c0a11c0a263a090c3f5085234b44cb40a192de14344ac86390dde04b47e8897d06f21d8c05088fb120a23fc43b8a0d144a250480f878b01b20374066856309fa202c414909305b2372a050c96f04e618e432a83010cca1aac1648f9d0142048414e412d92de09cc096813907aa04640ad899708fa210c4be415b8dde18e42eb81cf16fe24ec4648a490a721a0c7db413987ea10a41538996825b25bc1398139025a0526214845a825b25bc139812c82731f24096c86d132d03be096812901de26bc5f189870522263c13480771b32265c1c48e1507a60964087c86d04362652077c1290712031401b82c701de0ebc0978d11004a043c4cd80b715a2013c03f40ef84fe04a2062c03712b203141a9807706d6321c1b4837112d203bc09c829f055a0b0c15e82c515b225bc0ad898f02923d2c006415ba33e3f244cb88fb0f8e1dbc4f18adb0e1a3d320a4c4271fc600fc3b98479062a167c24684a50df63cbc3a984ef0bda0f442d581e70b0104e603b80ef190e109c1b5896906a6266c1ea81ef098a265c099896f233e0522099c9af15b103be643842706d625a41a98139132e04cc1ea8fb903de00fc12980ee8267321c2138bdd06e20da47a5800d001e26541b5896906a60af4162815b131e05dc6e28b2b071225f4099896e82ef1ab43758427023204f40f781e7130e0c2436789350f9225f43b181091bf6301c6fc893b0e2a1c3c27184e104da2324761898a82b7109c5ee8f4b001a01247f1803f08f20c5424683d1094a07bc26886cf09de1f2209ccc8706a604e40bb815b131d05de7bb899482b7109c01f83d082732654389836b12d21bac643842706a604e409e81e7091a056c15682bd07920034778898f1f260c5426f873b124627a42688709200e0c120adc9951eee05264c7803f1f7103be1c8897d0ea2265437587631bfa265c07787c282671d8c409412fa26e30a2094c981006e03ce03a895880ef00dc4ac8077018b01d44c04077806e01da051ce0711f200c48d2407780ee25a420c897d056a19ec30e89870142385435983d5018a) (ReplayFast.packedGroup 6 0xbea191c32312d10c86190896880d301a44b443598dfe25a21aac70112d10c7618e8968864b0c944b4434b8dfa25a2145c28b12d109f613e8968852b0a544b44289851225a21a1c77507d50cee1fa899315a90ce63b98a9a863f3f4c5b7431b80fa088c88c42e58a9a0b92175c2eb12d10b9627f8a15218600320f2c5950bae0792090c12105c90c2613782771a0d0c1618d88e918720fd408c909516fa08d456b8045005605a217cc051058d0bd619c833b11d104760ed811c858b0c6c4b442c3902e122c30e8041171e0032160c7651b8d0af60b580b702d90ad63a98b9111090ab61aa8968854f277c52490430f4a0a7c2d242a1a0060d643f0429d86fe283214dc29122350a3e14d861917a50a363eb8148850b15544cf4283960225a213fc409054223a2132c6b7051a3c1210dc4f304362dca0c5c421031509760918edb166909661fa845a84ab13cc0918cf915d1094e1418c4905062c34192802b001909362d582418b7612da11ec9b91282218443b89df06ee1d742068aed136e2d842cb8dc2846f1bac6fa4221850a25a210dcecb1195085e3758feb13a1084e43289d28403048c0708d3683d73bd41a58761134a3b220f3c24301b240ea0f2ca5b212d078e31c8d6d1ac507861bc8c5283bf03842eb84f3145a048c671837706262fc420a8e45119e28ac1d185191b0a19846ae821111aa253c32f844883bb2c5c15d41d58bb245520e9c5d7149223246fb815d0f521d0c3a086bf0a65073e1bf840d16d906f62c98782834b43240658888818712a426684a7014a030a0d0c7570e9e141428383eb19aa0034178847f096d065e3eb8d92832b1b5c3ca418f8c72119c6d7417d937225044db412d881a04b20bcc0d91c9505de3ed81270fc1056e0ad861482bb1754737415b8ac2184a0a4c201042a201209ec76907be0e144bd413b86f212b416e876b08060f740e987d88273003c4bb41338ed21252097cd5d137d04a63a6856b0f2a41143834121908e13aa08bcc8718b504461598c5a821f2a3c11c816c82171f2c301410588ee042c29241038af607ac2fe40ef8aaa16a2065c9e313be269c15283ff1355031620083bc817f085441c40a7944a224c57b8f0f2192100426940a380a20f82050c7cb0f3501de39c80770e6d02460488dbc812f0e0c80b40958f461e9420a85e081271dcc3cb40798ee62082026c239151e013422e84630852109c64480a714063ff431a4077812a0d8a038c64b0502271a020c61d119900fe2ea87671b16406c04986f3042d00de4638a25187d00c602c805706fe0b82010c3f508b1004e38c82dd1fc220fa007c0770252003c0098997004200c41348291021e263a018cad9001d0086007803100ee00dc010848d214e2b6415f82c1051e291c2ae84cc8043004c4cb800f073a00c414f8077006e2564010897d0ed211cc8538133040e263c523819513060fd42ca899714f617447de84850d5a1a52010c00f071204a420e85468027003c1c48031055a0ac409480c500ee00dc4ac879d0852245401f899500e20104009852b032a43f44d78fc7025e1aac4c181490f5e00844be8f6f07021522010c0210971004e038804100f204a400783891b8a031401882b1085200fc01b80bf0bfa152425a8bd9002501c6094800f0852031401882b10712371403f81e108b1010603c8129001e01dc2148915018a00c4158803f0f3a0ab401b89590612004c295819521fa26bc7e386ab132a04bc4c18593004212e43c6897d126e4142010c5931276251c4a0894513c620dc46088f3076603248a38883040e3a8c40089a303aa238a009c129001e01dc2148915132a0e246e280371a7204144be87631f52078c4c7400f80620ac409480c500ee00dc4ac896f0042260c00784290026261c04b803f00e213141848995020a25f43b180a1131e01048288df90bb2028c22c82690e0a026418d40a192fa25bc2628995085200fc22c8eff013a258406c8c4d128e28945a1826907c100fe3e4803e80e301e421482ad056215c42fe84b50bca01c41e480a081471d8c4db8df9128a09a413988f312d23a8c4068960814305043bc84b514363e5c23a856e80e31de415884b50bca2b6c3e389951b8a2cac703897d17b21d8c7c2898f0e0637e40388fda812f00c415681290562003c7a5800d00fe071c03b803712b203140108983002612342148f85009211dc04b84a301421b3c02087c8814307bc2f98dc509de1d5c26790c2812f00dc03b80c5025200c4007898f0d5a25bc31c81c712b200844c18013130e10a414f84450aaa01042e881e503de11846e28b2b0f8e0dd44be899520a21d8c4db8df91276250c4a2827313c6283446a88f31e9a13e404b4041806e01dc06281290062003c4c786ad12de18e44ac80211306004c4c38429053e11142628309132a41440208119017e3e7c49a897d06f21d8c4db8df91276250c4a2827313c6283446a88f31e9a13e4296809794da1c5471f8362808310a46e28b2b0ea225f43e189b70e1a241c49d4013856213fc009807f0ab617ec08140138852004c87e896f05620a7c0208ccb08b2265477f8963014a2584212859b01b225f4576893b128e278c5128b4304d23d247c2854b08ee1aac4c784a30c72454201fc96308c1003e4cb803700ee031409480310042260c15682b1053e256401f89950142)) (q (ReplayFast.packedGroup 6 0x16f62de89608b5b16b44b0421d843a258210fc21f12c10196032896080cf019c4b040f981f22582083c10712c106c60d88960845f08bc4b0422984522582115c22b12c117162e2896081db03b44b040f581ea2582034c06912c1170e2e189608b8f171c4b04187830e25820dcc1b912c106060c0896082ff05fc4b041b3836625820c2c18512c1060e0c189608bb31e743e644438f3a110a2e9c79d0bfd17063ce87248b731f0c4cb45b38f76265a2d8c7bf132d16a63de89968b4f1f044cb45a58be6265a2d1c7c9132d166631289968b2f1c7c4cb4435886a265a21bc437132d10b62168996885710ac4cb44398872265a2bfc5f5132d15f62fd89968af718a44cb44238846265a214c429132d15d63d989968adf1ec44cb45658f5e265a2b1c7ad132d15863e389968ab71de44cb45578eee265a2a4c77b132d151e2a58a3288fb1ab423e45398e8a36ba27ec72d0e51004e3b58012859f000c167430984e60c22131c26104c506be2ca81ae89a30dfc268445588aa4072228c41514c511363bf89e4813f1df404f42c585120b120f4c39703d10a3e2b4828e81470a440514315951e280a15acacd08a10a6e2d584fc85270a4c18a427b866246d2120c6b70535083e120879283d70ad413d41cb86ee01d4135899d1112222c4ef89b5016a0ef48a989ce81670ddc03a83f70ec602cc444820f089a37640e5887b10e20ef2059c76307ee0ddc4ef88770a720ef40598b46810b27444dc888d21922504433885b06ee01d41ae899d061e3544200808503d6086229ec9d113722504430887713be0ddc1fb876304262d1c4db83bd0aca1ba46e1453989a22f1443541f9a26626e40fc4335866a342224cd0c9093113262d184c88a6717ac4cb44778b8211da296c9830a4b000c4ac45198f8a265a28bc7c71ed6265a27ec7cb1c8d0c66545854d03364462125ca4910ee0de412541af81b6081c0d7425b84b6143450c831889f314ac0288a7f1e0a135e64382232311134e0d58baf1f1a0e7a268c3f70775133e0f7816a813f0bc404f43e78bde265a107c763111224ec226844b0f0e26dc10785871dc50f2e1f3896e85c30dfc01883cb05c10b1655682c4899b425c53f40c3930e0104245861d2286014453f869b1e16030c24987a71d4d0a0e1419143080505160068047028907160e2896089830dfc45c447ba086252c899417d82fa27ca0dfc1bf12c10ffe5058d9287e73e9c4b043a987e625f218cc25b1fba02ec1d4874a855b16cc4b042958b622582015c2951efe009401582a786fa2ab45ec82c4845b1d4c3b482a683b316d45d3401186ee1e0432a891f1302265c8288011045a25f40ec827313a205641ae8c6f046e24cc433840107fe35443b0875f0982216c5358085061d08b61bb83f7136e072457b894683b3260448f899703b21e0432a905106ee0c644a3878d0b0608b44b081f9122e26e4431422d845a0ab218cc377144a029c1d0896101920c64116847b055a00342d685bd00ce12dc8ad82f10959131e06d80d912d90b6616c82dd137d13162338469123505861ee83df05ae058205ac9b50169130e0b681630a7a3b1a013c755004e325a25fc757172112b6223828b0589120e27f854b1fe9088623a80ef044105d63b1887b12820f741ef878b05ae05d40b8848289571d1432b8518892f014462d84330566125c00643038606176c7a341fb8bae1c4c84b81e5041622f446081fb149223c46fb8b891b0e104c73b429780960af47f441db83b601da0fcc88d128243248438297080207e2101c1f705ea080c77e8a088947084477e815489371dcc344427b88ea09ec07885031c6d126671a87e0892f2a2c15e432d8b722582195c3790ec608da119c23312c10bd617a873906560cb4474449589fe18aa132caad04c9124e0208817001903fe07f912c874f08e41d344918ed624721a7c34f140d123e1bb8972883721041f642ad86324444633841a84430884156403781c2168401b851c89071f9437042cf81c224b2062c127018907ae83781ea83bb077416744818ca20bbc36a40d389ee034c28b447f955a118a0c7c469031d037e23480df154511f64f488fd0c721b8c74a837f0ec622dc3c584f1148910963b884248673135426c8520860b0ce44b44301860a25a2132c26512d1094e129896882cf059c4b441a78602069a094c301025106860d0896888f727e44b444779bba25a2239c93112d111464b5896888931bdc4b442f385e625a20f4c1e912d1111e66c89688883221c4b444338d5225a2213c59912d106de18081b6884b3fc44b44421888225a206bc0d712d110768278968811b02344b442b9857225a220dccaf12d11066358896888133a344b4440788f625a2202cb0312d10c6618c8968880741a44b443fda0d625a21fdccd512d10fbe1808f64831b0c040c643e198ae25a21edc9b312d1097e180825e87ab35244b443d3984e25a21e8ca7912d10f3657a896887932df44b443c790be25a21e2cd0112d10ec626b8968874f30bc4b443a398d625a21c9c30117610e465e6896887072d8c4b4438195ce25a21beca9d12d10dce1808ac080cb01944b44317862e25a21b3c36712d101be180806e85e30bc44b442ef85de25a21b7c3010e110db637c896886d70c04383406780ce25a2176c2ed12d101b6180806c86cb0c041b942fb8602) (q (ReplayFast.packedGroup 6 0x53621284b68117022c4ca4143955a0cc2045c0110b46022c0a185a70297117422d82271715050e00885a30cae10aa0a0c6ef06fe1d8c06d85a102ea1e2c460893b10ee0f7416e8e2f02c1022e00885a5190e022c0a0842e8117068c1a781470b4a0f9c0a18011190e14cc4c785a30272261c09183650dde022c1ec876306fe0c447b08193130615540a683f908c226bc0fa89630c360eec23e886f103a0efc14f82c7059200e424e90f3029505362aa85a5190e14cc2d1896f04e607f422f886703ea18844ea814d00723d640d643bb8d9a15ec1598696862300442d28c870b460cc2045c9870272048c2d1844512fa0c444b78377140221844ef8ae9077e022c19843658022068c2d183e0835b093430e88ea83470044215823b084625f41fa834f07ce17444c78987027206b41bf886f1b9e260c0d189bd12dd068e37181a2869f00442d2834f0b4610a40a086d0869f00442d285a3069e1b4411c8958869f16941f3842b04761ad44ac41a38ec626d443c89e913e60f7c3c580c902de068c2c181be866308cc22f424d8aae16642d441c98b4608e40e4422589da207a107c5491a9d06b61fa84231d7e2ba2063c3e70466168c2a789010c6618bc21584e70b5a16c4062c557096d006614189588023004435480188023004403ec0f3130100464c7800f0021006600c807d1302260c00189590a322fac4c7800f12ee03142a88619069e09342cc90610e55031603e89811306000c00789770032261c395835d131e1b9c001895904e6418446c837710c2219c4ef885b018a0c1c187869900b2015c06383f507760ef4198824f024a276a063c51917d616c42d485a50d61006603e89811306263c00189590a322fac141800f12de1a640728977226621844f1801907ce154430c85b1069e1c341fa824d1526166408c86390d5a151200cc00312b2003c34c828312de25dc899886113be261c00c80c681970ddc31c8a0d13be3fcc24884d10eda049415189be803344cc430837709e618e450686ad0196277c06289b9111a3c3c00c87e50ace178a00cd13310c20ddc2798639141a1ab406589df018a03944dc888d10ce23544ea886913ea1fbc4648f0f0fca1fa43f088b50ff6006436c86e514d616342b681ad0cee146a00cc6ad0c7213cc33286630c02119c09284e50a76006461c40c7951e14645f5861d018e16cc3588599044a093431740c7850625bc4bb83770a322fac2d285330d6210742d483f507760a7c2c7856b041d01f64c089830a4a260c21c807d0a56031c4c7801180223dc203ec00f132a26044c786ef06ba00444b789770d6616844e0893b128e25044f1889311fe014435f807d03ea281c5b3844f12fa0fd42a483650d562da42dc4365931e27044a188d50dbe1c342dc407d80a22a3c37789e7057a1ad48a18fe9135e01f41b282c705a20a7c15786ab170618e47a684fd18091afe2d286b503ea297a35ac051151e3a1c0af4439931e2604296800f087118d631a83eb00fd10e6141896f00232654008897685630ac421c46b380c203ee07d89e68d632a3c2bd8599140e01fc12689fe869f14645f583e70c3218bc1a785b08d532fac28c88be879f16fc3cb43958a921a3a190c63507d60c840e241418852168c07e822712c60ac456883cf19860e5430a83e702811a962bd8a068d4743fc3fa46a18466168c34fc42308b906ce0d984ac87c70f8c58d87d88d3b07fc2ed8a7a8393118c22e842d078d02ce1fb80750ec60de429e81c901661ba407389f31fe60edc430858b10ee370a34cc5bf0a3240ba34ac6c90d8e193a347c39705d917b61aa85ec8d13061c2fd81c115aa1a1e18b83e88d072ea422d467b8a9e0f9c4f842ff80120bfc2564671885616c2336c5bf0f35136e26d8324836f1dd481481b7227d13763fc817f00fd01ae26e806a86cf116c22e836712c5195e11d8e568ca30dc421541a7834e066221cc439079d18d62a484370c690fae2a4843507d518d60bf83ec8643019403f402d86420c74016806a8c63155c2d8462b8eaa34bc51d462987ce16c21b5c6c706d510be21485a308c10fae17583ea867f0024754833f085d0cde283859f0019080607084f30246095463c820111a6384c512887508da2b741df8897066e211440c4625a0b60e640c183ec822304445454495823212520f7c54b058607ba014cc8f0051187e2798313207118661f385b28097012c215c42d085601fa30ac4290b6118162a581ee8c07355c252418b896a01f417d818a8053128401484a883c3260c4c3897d03c225ba2ffc22b08c517f62d590288bf701940e045d38ba204643374535820e07c20edc7131276250c4f18a4911aa269c6b181db1a450bb617681e9030e0fc2257c4af0d6a0c8a081c1030b710ee652488c90246175c1dc85350e1a3cc21dcc8c913be048c2eb8a2d077230e20f7c4ff092a1bb443f81ef12ba174a2fcc5fd0b6517d683d881a8573060c15c4047808e03e40b645458d1e15120a8cc1911ea07340a845f3809e13b403280a88bdf24ec4a38a25049517b6034832484bb13cc260863d04b917ae20981508bcb169403f41f382fe07ca2e5c0fb1efd080e06c8202833306642e545cd8332173208ac199022901be0cc806e80d706640354191833206420c9c199032506ee0dd8960838307044b041c3838625822dfc5bf12c1) (ReplayFast.packedGroup 6 0x260c2c980b112fa1524211838b07da05fc0c18c8701d206c422c40b18d5a1b9c31c81090ec60dfc058893b1bf228344f1826d031d07560d38371190e10ac10f845c83730dfc6f084ca834f116c231822f085506965f5800702b2158400888db137a068a0c2d147075a3de46dd412f8b2a036c069812e82b3263c4b782731f922414512813592de274409c410392de04e44938adc81f3035c00340f38ac21172075c0fd046a0a5a057cbeb0ac20dc4643842b015d01ce4c78011000e051c39580fd12ee01cc02882731f920ddc48288ff144a25041d282e9019203944ca8983151a15845f587f5106a103c545842b1396165c2d4407381ae08ac4ca8f710dce09cc7e488ff00e625040648e930fea260a06bc22b0ac2117432885fe819704642a14007800e2602047c18f1a6500f63fb88e1007a179c047860c800f03cc52e8006815f15f42d8401f96a60772003c01f000e00444c7896f04e6083409c833313a1029e50489c8803f236c4c08075003e2562052d1232051007e09c8981000e0d74008898f0dce25bc139801f17d6056483088d907ea0fdc4308867137225f44ef885b111a014430e8307061e427422982d300a612640fa834307d221241cb827b066230e40e281190b8e448c0528599020501163a081d4805f15240c1875907da0fc421a86d305f5007e4c080f314ba001c4b78139131e09cc4c086e7010a2652003c139130203cc4c08011000e08340578beb131e0a0c4b78377003e1ab40d2802f1306035c05388f7120a01143cc89cb0d72032c4be907107ee222444587f310ee26d415189d1074209dc0688d07034d032e3cc89cb0b5e11dc0f4819b05e20a0c4b7855900a2032c1fa83cd068612fc00640cb85e208346c687dd111604644da816513a209a420482b512ca111a022c98f0d5a18e436b841d0f22198c2808465151a1482017c377041a165407291572266397c1fb840110d2219c1b087ef13ea27544008731100a384455484692296146a00fc28312de0ddc4c08011000e08340578beb131e029c463801f130600bc3cc89cb0ad6166412b897d07ee1fcc14f82c30d2d00be008828312de0ddc20e802f084e25f4838888b136a0e8406480ca805f066c065401f850625bc84b8e5f099a261c1a9849309161a6c145802f003e10741924007930201d40228959015e2fac00385c50f3243fc286841d01972a344ae40078b96263c057898100222fac4c1896f000e448c3cc91230d5a06941aa84b701d625f40c282a30196261c53f85050afe31cc1fb8ff30fba039c06a828c8197061415183f70d5a06941bb84f301f22c3c2c880cb026a1f5c24881491805032e2798baf01aa032c43040eb872a0cc4075400797d60db40038798826b0ddc27980f9161e1f8c693400786da00442e5896f054225f41fb8beb0f2a04d400340f986ee468463a8bf70fb61f5c3f08149024e1f72003c5cb131e25bc4be83f7030a0a8c25a86ad034a0ed400380f9001904d61b6837717d609f4239848105de0d4c223856f0aca0c8c225821d037210ec44440f98b06172c4b78377015646845fb87db0fae12643f0814911221f744798dda800f01442e58007001203e4033828b073612bc1928759088e142c10e813485430e54150800d05ef0e6415c42a180ce0a2c1c84045815e01145f585c50f32143420e89590a0243fc5468522842b14142bf866e808b260400c896f0a5a260c057898117d60d3c4be8045042a448c3cc4215931e00440c2829f0ad616643338696830b0fdc3f984d1042a21bc4ef89b511120a844e84045930202bc1a7897d07ee260c0088beb131e0db420e91230abe0bfc022818506ee13cc58780c9066227cc7f982f7048e21840928591069106161b69123083a2fac18b818507890c5e10e8181037d061630e8051088e10cc00681850a1206fc0e1858104520c5c2ba856506a201fa1a4c491137d011607c8067008a0a2c0e281f5043a1fcc223861d13f90bfe4c385050afe16040c0849300ce12b417f8bd90692199a1a7c39504ae448c19880eb083a0ada198c0f901da0032075c18701d6070c0338840864308a410e807e8623119c4dd41358aa604d2052c553091612a4052816484af0db404f40af930201d4057899481631e347d689410e7e3022057c959131e02bc3568981002200644b786e304ae00644b786e30622260c09c87d10ab20b0c190897d016214f2190c5490662170c14a84b7049a166421b85f886231b8c74989471126289484e8baf027227443008498815f263c0088981003225bc05786e304af166c3c68947014e04e2057c9591302263c0088321003225bc371825704de09dc2868311015e25f2188d0ff131e260400886e304ae09a41ca855900a20cc42c1878d128e224c84e8311015600340339170866343fc71e80ea85432ebc4b8860105410c86371801912de260c749894311aa2e144a38a251126095c5d783118c02126409c41a7826e268c4bd40a5814a13ba0d1d0450f2a069c3cb409f8b32027a075c08b064102c613b826f015f0de43b189b71276251c43b8893144a376484e83a101d602c40578dd2811708a431a40118022022c2d186570856068a0fec57b0b5106b60c7851c83472fac2d1845d0296169c30d8796832725f44c3896f12ee0b3c4c14175930e25bc4bb861f130505863ca904506d5))))) (q (q (q (ReplayFast.packedGroup 6 0x10341948b61045a174a039c46308b608bc56a405f8d8204f201cc5910de20c4200dc6ef01ca2acc4fb8faa8023260c4c38fe70a9621fa003c55b0189000603980070002006c01c87810022263c4de8aad0806260c064859320a23c944778de9019a081c716805f12fa1524211838b1e6608fc1e48253165e1c0c0c8405f8b263c944778ea30ec631345428431181a251c23488371bce06bc2f3889500bd03362c980c9073a458c8a3897d048e1d8c3c18deb16ca250423484f309ee23fc4c382791eba0102039c0010032006e4b7801b0072001c008898f00e60364103859b0dc61e344a38a25106e06a40b7895f074225f41ba854908460fb2043c107001901ce0008007003600e4008898f00e625f421183950792087c117807f0c6a0bac1cc83e903660032039c6e3088a1d8c1bc89b71276251c4a1894513be21dc51288d511e6021c1e481f5043e08bc1e3807f001e04e419383790796367406680dd073e09a41378eb909c601cc35586ad13c1021e1fa842908560dec032822f02de06ec06483ca80e701dc19a83e2803701cc4b7895902b200e43c08001000e2ab400d897d0a92108c1fd83c9143208d4545822313060fac175875707320fa41d881910e0600b200dc0070002004401c898f1306006c4c1813906f22ab42cd86e30f1a250447f893b13be0144546808702f203f45568f5d04d20b1c14f85e90601021e02881390ec62ab42cd86e30f1a250447f8947106e24ec4f189df088a1fd40b580c90336046413e8383029e0a7c31c86930d220f0c4d3848509fa102c60383630416021a0bcc61d0221006e0038001155a263c356814f0036058613e819a82b3256407280390022166c3c08001000e05644be842320a20f243c681f51516251c175883707d205bc4004159807200444c78001000e1b8c749894111fe230449d89e301ca237c137827704d20de43b1859b155a3c143558731029e18e429c8e9080e7001c039815882b70194399415992b202a64c1809d84561a8a039c50d0002001c01c8781002225bc039895920a22ab411583c907ea108c215856300a225f403280a909d20274007883302de0dea04ec065045617ec0dd85c9066215cc65d8382807300e40ac899481330a2455683e108c6108c21582b50132027416286cb054d056600080070ac21094015c28907b62a440158a3a829f1874782414d829e046c60c87db0946138c0ad8d66821315ac2cc858e807300e44ca8001000e15845f58e5908ee15840a640398072265202bc4f10ba500e60ac8001000e015c008898f0212058401c898282c32fac2b0842907aa18540fe8682807325dc556859512de255c5f5856112b205d401c826904de058412685b10afe107425b84db0f3505861bb85952342081c1fa842b14e2020408d8c5d1b12310201cc3770b2a468430f820715ba34c4434881d11de27d40aa814f03ee147421e8d5d007200f408c84651152187424582150d7212945fe84b68213260c09c896f12ae15840b0827707c20ddc899886113be04244ac416197d6158456e886713aa06547ac41598002001c2b0847f07c208d4215410987ea264c21540f9955a17fa079cdd70cc9015e003800100ae01ca06fc6ad0c722b74434886717e227d44ea843d1aba358406f8d41115501ce55681a680af15844ca401b8c3a1fd454583690221000600d800100e600444c786e701e6015c4ca895905d2251c4a089450fe22304479861d0362032e103859b01b6231458a80551dc2147427884df130e1744232848b0cde032c25240f38002001c00d80730022263c30e805712b204240ea8159137a260c4ca861d027215ec2cc856f01f203ca0acc751157a451c1d641098d7a061207cc20f0716189412f882709b903ce4be8763021224ec4a088c901e6261c12e8c1281e701040c2405794ba000200dc00100e6001c008856117d61e5c09481610b5216cc216857113ba236c0d18727071a0f02000c96f00ae00044c78011132a006c09c408f80a2187454687f51e16321c088401b8b360ddc637400180ae263c4b7827300222654377801b026a256443389b910b627544a089b70f0a403c79183d713b2000200dc0070456006c35189828037001c1158995131e1bbc13980110b26006c4be842308b21e341a98c87128e05fc42e90b907d1006e4ca80110b2604e41bb898f0dde09cc0398763204a1e2c06480d501ce24ec4a088c10a261d1431d863d00a214543f1816d098a229453f848918c5000639f88af0cd22154235800100360c3c186835705cd015e4b7813906ee03cc4c78273011e256406c83a510c2277c00880571306079c7f3898700e6001c5f5856101f209342d889cb0afe1e4c25b854b067103e61bb807307ea12541de405782f221a447989f50fde2f5443089df04e6079c1bb80d9040e16540d78801188231d48d081f71aba015c01e8a0915521f5c13f817a81e7001c058c561034e0dc4643842b043e03ca047c0070ac2023c090897c811f03e44b7837900e6001c0478983151a02c2047c98f04e601cc00380110a1a018c4c38a7f00a2187404740b197d6158402882c301d610ac0fe85b11516133c03f408f8916450427c4073834a056403980070022263c31c86e70d5a02c44ac899505d224ec4a089e3118223fc7ae866304da023c0d8c9bd130502c64ca8139137a) (ReplayFast.packedGroup 6 0x8ac07c83c900a205b40b581ed132a0cc413e83830bda115413090bd05da110a01cc013131e1aac3568aad02ce125a018c7cb0cae08e404e40238092129a010c61d0a9e122c020866b094e141c00dc0490019004e00d89bd0026061409c401b8072004c4c185a100021d744c78823128e20dc49d8a490086260409c800f007e006c4b780530c3a025c4ac80db1ec2261c2a78041091604fc011897d00620fd40108c870be21a343618a3907260fa2010c04313020fd44ba802103ea258c31181a90566406429f816f05921d3c1f740318eba31843d285d10e1a1b0a011c0db0b4200043ae898f1046251c41b893b10ee250420682e1028200c413a84690076008a04bc61d04722a3c02880ff057a00344d788e680a700043ae898f104624ec52486391bf23ddc691809704da09d41af819680370ddc00d403f8272260c00980010eba263c01c8823128a23cc4a088c1128e1fc451286e70e1605e430e80cb026a030c4ac4013802626f400989950002010c4c0810b007225bc4c78273001e04e4000803f00a6051c0f38605130d014e09c896f007e18740008377131e09cc286800f008626044ac855900a20b0c0478987019203c4080819b074a0dcc1578861190e0d145248223135a3dec0b5897d19e607b41f4403f86ee275c4c74013800204e400789950072010c4c0898f130600fc1ce8a5d0e56036c02987cb12ea0fd40db897d0ed20dfc0098129014e261c279812301e622f464c8ab71b0a160c2c684690f2e1d4458f80ab1bae45bc06e40f393be21dc4648f51039e0e1429b82d70a5d02f62798001131e2ba46e78255200221bc2ee84890c76270c44e8d851151029e30e87cb000203cc053874f0f29004e01c813906fe00043b480db14ba003c4c786e70c72004c05e898709e61304495887b08d2119c09e40bd8002263c31c837f0dce004c356852b0a9e02f447d8f590cc609a413a8467075604f409f887b090a242c60040bd931e18e4000871306fe1da443b89e31492041c1ef8c010f5613d40b8848711421782029c0db000204e40218981131e16541038053017a25f43b4840d0d3a29ec2ea819d105e22f447681af087a363c0188eab10f22534128419d840e1da42ca840d14f6175434e8877149200c46ba82c1035e342c41888ef0679065624580c5029502f655e8775207e2a441c580bd135e15ac05c83ee8297081c2ca80db103622f447681550a3a3e2419e40538b2a000409c898f0dce014c4be8775207e2a4413489af1f6a3d6411f835706be23ec48183f5149227d421e8e7880a7263c356863900021b9c3b4840d06fe004c4c6831f14f6138c27082a51a2d00fe4c18139132a00e44c7896f04e60ddc07283a510c2219c4ef89d51f9200fc000804313021f2c30e8039027206744ac8053130e153c0ca897d0252195c3278ad50295067602189810f9608e4090815f1a1e25f201fc98f12de00e409c837704e6260c07283a510ce27547e4861d00c6261c01f8158832b11ec1228b6080a70ddc000898f09e61aec7268a210e362c3c2ef8413061500fe4b78983007e014a01cc8db0071029e30e854f091621fc45683b3057e450201cc00100721d744c78823128e289405341858002263c247896e82f300044a188d5128223fc49d8a4913c61d744c786e70e2618e43568f5d1ac6269c39c873702ba0c0a09ac98f014f25bc13981348073000402189810072029c0858994814f00040218981132a00e43e5866d0b7e08cc4c788db027225bc13980a712b2249c081886110d2219c4ef8bd513aa3f2430e812901e6261c7948123039a17aa079c64f0d2a22b41a685c0814f2604112809d9916057a01cc8db00721434857896f0a1a00040218981131e04e40078377008a051c4eb8a010c3a21841dc8011930e00446194045813a256201cc8db00720114053405381c2263c13980010dce014c56e40a79306051c4b789270002263c13986e70272040c029c86110d2219c4ef8a4917aa27d44ea88d51aba199425182f51ae61cfc7ad4045807200fe4c786ad0d5600040a3896f04e6010c3738983124e04e408181df10c221a443389b9130e277c5248bd513ea23cc4ea88d5091610f425580c50cd21194234803f008a014c39d84df0c12180a01fc03f014e1cb427187a30f521d942098415082d029e6ae873b0c261c5c388821111c9014e38687a104ce199a022c5db06ae0d7c3978d17014e39dc16d86c4807f0d7c39a872f0c2607fc0ce403992b225bc00080431302014c022861d02b2263c13980fd045601444c18139130e0ddc0bc83a50002175c4c782730dce032406a80e702c604646798b73037e232c4648a2b0b0623f401c88ed129e00fc0794045931e25bc13980010dce2b0c3898f59233e138c27088fb06ae23244f18a491802057473c817f090e175c6fb8045033905fe44e88a511521f943b285db1ac5014e4c786ab0d5a05644ac898f0d5a1aac4b782730002010c4c086e701fa08ac02889830272261c1bb85d702f20e940648163023233cc5b981bf0376234c464858300a62174476860b0e6a0c3a0bcc5d700862604115886110d223244798e8116e6361c242811903a6058c386871d0661056624589590a560004021898114fe13e40289140820f1da414e405f86fe10340e7805f04a1037616c81ce819b122c062ca4913be)) (q (ReplayFast.packedGroup 6 0x41442f789b6804304e405087810076004c0008043130201ac05580d301ba41441da89590eba263c01981750f0624ec52480210c721ab40ed40218a9e004c000803b00862604556803904661874245802100d2189c0144033802601ac000803b0086260411980d30b0601a406e896f06ee256407080a10f0241441da875d131e00cc40d8861117a23ec490810318f6024432f8ab717c2261c278854f0d5a21fa048c26f06ee038479080910a1e19647ff4033802601ac0008043130208cc069858300d202842ce858b01ba25bc1bb875d131e278c52480330c721c4c50686ad09e6081404a4033949223244ef801300d60004021898101a62ab401c80dd12de0ddc4ac80e101420ed43ae898f0042261c2798123017a14dc5068c39082618f429740218a9e122c74787530a0e0084019800c81bb08cc1c582d500d216f42d684b7057203a2069c0a10f0241444ac897d01a625bc070817c81a701ac46d4069838a06fc03480670306061c25b80c5001902ae0008043130201ac119801308fd028600980010086260403589950f9616fc1e2406b827202840358013015627b44b740ab81562562050c06b0142004c00080431302265420e87cb0bf902860008043130226543e5913e80d725f44c780a10b4201ac4b780e50dc6257a035c5a100021da4021898100260a2409c8aad01a61e2c49d89df10ee410c0e7829f05a60df4162831d0092013c03540d38dc6263a050c0010086260400980a1013a2652050c0130002010c4c0822712c608ec1e38995014216ac2dd80d3083a00b2069c001008626043e58013068e0d9a050c00100862604009899501420db41aa87cb204d024617a81511dfa02440aa40cf955a053a03bc0130002263c31c8713134e01da062c77d03d1029e0928176810f2d0c0b9830880770004053891f00a2004c000898f0472279c043819b007631541c140a78002247c0098001131e256409c89bd12de021c37180ab065a08cc053897d136e10342f740a7955a00e402b80a68157263c000909913ee3bba043c0871329029e0e281bf00ce060c006409d8f9611fa043c7cb0b6e0f1202bc0f5010d00e634783a30efe1df403484b680573d244e240258002010c4c08013155a00943ae87810072263c4c18139001e25642c98231130e1b8c04e85d9037a24ec4a2848b149223cc379802b12de100c064846304b22d940ab8d948057260c4ac86e3037a25144798de90b26250446080cf1286235447f893b13be249c1bb843d1aba00ac17a846e805700ac6f590210cba2c2a015c65f0cb62762012c9950056000402189810026187402b896f08062af41ed8381004a36ea02bc61d0002260c01c89590272263c070837703be261c24580a70b2a06540a591a100ae09bc062843d01561c4409740c5840e231c46087f111e219fc0aa8d8f02362fb2055c001149205744c7826f06ee16548d080e1002634cc21e80d31836365c3a2812f0c021e94458885108260b8a02bc595040e038456e8d3110d2207447789f50cfe183c02b8d32814f04e401c8959130600040218981131e077c4c380410c3a004c053897d0eea02ac145800d03060e6415c87f9224608bc2fd40ab8eea2ab42f682d11e92102425b804915aa061c20d40a7827200e44ac89830002263c0ef898709160ddc070839d0ed2103406286531036218445e89210c6e040c21e8d5d0cc209bc0538c7b01560ca416086071a1a26fa055c76912aa253443a887d070e36743fe87d9137e0b7c1f240a7931e09bc070843d00021da48d0869d1a2a1474300865f137e128c38882c11e7e20ea015c001132a1c4c0098043130200e44ac813913062ab44c780a7015625bc01584b3096a1dc41b681990f3102ae2ca80db040e1ab41bb80df234209bc05540a780021c4c4ac8013132a04e44c788db12de03841bb81df01be261c134827704de17b4053897d00e6102489184b7030e141449f82b70bee1a241178457019701fc061c2eb07d102ae2ca80ab1a6614746ae8d97031e24444f187f110ea248410140ab8d5a18e445e88c7118623044f187f111aa23c44d3814c814f0004389898f0d5a18e43b48251014e25344a88591116e22ec29c40a780021c4c4c786ad0c721da4128894d12a2270c45b88bb035900e600080390086260c053898100262ab43c080010c3a059c2ec849301f2096414c8986814f04e404ec98f0c7200043ae80130dc61ab40ed81bc80770abc1c1403980260a0c4b78983007200040218981155a051c028861d02ce316c0ac8433022204e414f8987001a0ddc2eb845907ea00ec08c812702c603b40f29097087e082c45e8d2114923a0a01dce67078500e60008043130203f40098aad050625bc4c78051007229fc09c84f30bae07ec1bb81e304561da422c897d003e2b5424f815a80730004021898100761654009828312de0394556898f027207ec4c3803904d209dc13782f9053e2dbc484890f1216270c479894f1836034c6c781971a4500e602880010086260401d80130e2600e4141896f007e1b5c09c899500a625f43ba809d063620d40b4807f15aa04c417583e90f3215dc0c8409d85e62ab41fe8115047e115c15e405396862524128403f931e18e400087131eb23ed447d88ff13c629244928c01065e05745a6848709c2138c0bf403b930203f40098aad0002) (ReplayFast.packedGroup 6 0x260400189590336265401389810026260c4bb896f00ca004c4c1896f132a009c4c089770b2612f407380e5019231d448f80131306000c4ac89950b26187407c81770642012c4be84b9042624ec09e89df04921342032c0b51116164c25e81131c6a085c84e826b20462012025c069009615dc0dd806700ca210431a40278026260c4ca8593021618740138183005a052c46d80a112fa066c36b84650ec625643c580db128223048104027932a0444013404b824a1722013c96f12ee009c07c80131306164c48c8217016a3bb44a3826910de25645128a8b139e03241a28051053e27ac0b1402781f2187400989830b26009c545804a804f05dc556896f0c3a004c0858959124e05d41db897d0a92108c0b08427029a02242268759001a009c168413388ca0282088c9950eba25bc30e80131306164c4bb810b20ae3bb46508959127608ac099811112f9026e30e810b089a061c00681c1012a0abc04d82c8808b00a4022404b955a05dc1e4804b05a103e62bd80f883430e6403c419d8c3a02b60568abd1efe0e3c067800c830301b403f81810381066e0558aa1055e0544006414b805a03fa088c5d909d5032e0c38689045e087c56a80ca81f30acc0884013801e004c4ca8025029603e406c8501174a096c03c41678ac2059a017c399005d004e4bb801301f205dc13483770216053c281832b046e25f43ad9194833301fc2d285b880030cfc00041979daa00020cac82b00010646315800081670cdc0004011802202ca0c7c011040106160ec8000804f009c000418392fe00020bfc1eb000105f6241800082f308840004177a1ce00020b9c6f5000105c6132800082df0f4c000416d869600020b5c4190001059e1828000811302240004161888200020aec4070001056e120800082b30a140004157893600020aacff50001054614780008127024c000414fa23e00020a6c1a1000101c603880008147028c000407980f200020a5c8d7000105167ea800082831dcc00040ef81de000209fc9c7000104f600887d2826b147c000412f88920002094c59f0001049e1a08000824b22cc000411b8c8e0002088c6a70001042e2b48000820f193400041018c82000202ec05d000103fe321800081f318fc00040f5a1620002079c293000103c68538000811b023400040ed850e0002075cc37000103a6202800081c742fc00040e19fae000206fcb93000103767ec800081b33cbc00040d39f260002067cce1000103361e88000818b355400040bd80221912056cbfb000102ae53e8000814319e4000409585020002048c4790001023e008846c810f0d64000407b8df6000203bc673000101ce33a8000808b19f4000404380221aba01fc64b000100ce3248000805b0a44000402988e20002012c4750001008635b80008027000446e896e80231954000c00f004200944bb804312b2000448f8045002600a40198713137a25bc5568377131e18e40088a8d00a200fc4be8769081a094418f8955129a0a7c43e88fd116e0be41c181cf09e209a40cd82d31eb220d41d886d7005900fe0198a8d0026000448f80450eea11dc01f80eb15aa0fec0cd814512ba0f3201fc0130002247c3ba847702422ab4008852b007e23ec03989cb0b5e1e4417880c5005a01ec18c407389fe004c000891f00a200cc5468aad131e0b9415b8521162e1b5c27d403f931e1ab400087130042247c0098aad13c629246008b6f02ba121c14f889f05f2359c134803e8087011400080290e2626f44b78073130e01dc021897c80ef00444b780d9000209444a483ca80e70004010801100d7175c12181230be9010e0108011040e263c0098001123e1ab43898aad008614ac035886110ce278c52488d518020574243889f1ace01dc2ed8415023e1144401406b8a9613fc3ba801112de03640a3898f0026000448f86ad06ee18e42888add04d210244e582b71866148486186d7021a119411f866320120cea014c9bd12de00444ca80210002312c4a38a252132256449d8a490eba0114014897d081a348a022c977008a2564000891f0066004c0478161019d011600089bd12de00840088045130e090c40d861d077101164de896f0042051c00080450c0a2652022c377131e000400880330042004c3c0875d189624ec4a389df10ee2924512909912b200a44be840d036a073c7bd825106520f7c3608fe7130e17440b980870a9a15040718119066a093c1e140298002247c00980210bb20bca008c001123e003c4bb804500d600a40098073012a024436b89bd12de0044000840d06f200844c78d2d131a25542718a2510ea14442654011802601ac0148073000201140108de50b8a051c0198010813b03344c34095800200844c786ad12ee37940f7898681230004010806b008a004c01480730b8a1e644bb90bd1bca2f6c4c340738b8a25f44b38775056e1a3c20e80570d12061c22b8687038501ae007899512ee00a44c786e3002626f44b78021000201ac4be840d015a26dc2c3893b047a092a035c013155a008400085d900e50116022802880771a3c198806880671434014c0250043008401d89828043004c010828312de0004021898100520e9c4bb837704721084556809d0792265456a875d14d2019401c87330662189c034402992fa004c010828312de00040218981047204e4206809d132a))) (q (q (ReplayFast.packedGroup 6 0xa601480168037041400d40298a9613fc082817d003703dc0ca802d027d005e00780030032166c00d896f12ae25644bb8983040e38c41e58377006e303c620874109ee13d443489b906b621bc00b87ef1282047c0d784c90352023c0418897113620940dc817a803705f4064854b01c6009400c859b0042033c08680b70a8e15e42e68045024a2b3c4b782691989006600c801b0466265401480c70b46013435a842d08b900a60b88003151e08cc09c800f00de0084028815f0a560af467986b5029e04b40f682cd12fa17a41f4401b91b600644ca8959003625bc09c800f0dd600a44c18c3f137225045bf86a1018e064a014c32d005201c402b401b92de01944938003046604e4007804700361c4c4be8cdf04a101960128555065a05e429485350a41006600c8a5d003226544b78065001e25dc05485930456008402889191276251c4ef8a2500d101be0288021130e29fc0374069842e01a44e7406f857a053c27c4069819209a40b189ef059901960b8801880bb008408b401991b600644ca896f1dda256201cc18d029e000c0c3818d096a008401c818b001a321c02482cb0576097c81a4039830e1dfc25a8021007e0aac1cb84dd06e224e412f83f0803700845568177008a00e404684b70efe061c00d841f0185006e0018021057624e416581890035006600c8982808b05dc0108087008900664de8018808700cc25b4019932a00644b780710272015c02080290066160c09f8269042d0106038805707e600a601281350a4e140c0a7401980e200840bb815d011a12dc14a80570269000e0078002802b05043ca80930b560362009c04101250016048828b0141000e0098005000601e428c8141151e01bc04b4013800a000c03c805d00f9000e0018995002a26040098983008625dc014810b02b5000e03c8019096e166400380151302004c4c1800312ee2654021802912b2042c30e81510c9e04241318aa10019010e0098983002a26040018959000a018407d80050026260c00a8981000625640308019132a01e44bb896f002225f42a48043096e16f401d86eb06ba02d4042888b124609c40e5811308a60fd4200821901f202040328fe4808701e400a8981132a25dc0028013130625bc008897d0a920064001859900861bac1ae80b5010a222c13881cb0226114c1fa8401043216e407c80810bc9010e03c8089013d00a60fc896e803301e42ad8013130600544c08003132a25dc085861d003225bc0fc8028803312d425880191bbe0dbc0764029800a004c4c180151302000c4ac8a8f00f214cc03085ad0c5a13b425a84b1132a25dc4b7801112fa061c49f87570c6a1bac1b7808504d203fa00ac00500f201a44ca8043000a005403c80130216187405e80a50b9e00a426c8076817b168c2ad8533062a19c2021c00500860052052c079000a168c112881f0856139c12684b6802b25644b7807912ee0014085861d002a19ec0638bab10dd005630e896f0026249c4ac897706ee260c085898702ea13cc09183130b3a2f840c784850912162444e829f1132346c5378015011d01e6002891f00f202763e581410536025e06c879480f301e448f8005013a025c4ac409d80f2060c4be861d021600b405088db0026260c429899480f301e44ca875d123e2654002809d04720294021409d92ee25bc009898312b20274375878513ee30fa04ec08902c101e64ca897712de0ddc3ae891f0026260c00280bd02e2256453485ad00f225f46bc82cf013a218205ec4b5096225bc0098983132a247c4bb80050dd60dbc5bf80f3128e289461f89590472010c54780510136043a03cc97712de0ddc009898314d2032c0b0406f8a3205042d585330c5e1a942d9405d80f2059c28c81410216187407c805d12c602f4216842b190e04a4037804f05f902f628c81410b62093429984b6814b004c0858129151e01444f3809b857a045203cc7cb02820f3a034c14b0c3a042c01680a109aa168c04c8f4906de10ac12640658e1a0662023c5a3155a050c2f9842a808708cc5478051057a011c0068095109500160ce8004808305148914027828a0292002c96f00d20014009898301ca16544bb837700ca009c05e80d903c2042c094821500f20104060800c800b01a44be896f002601940138977130605ac058898107ee3c244e88baf035609a413580ff000a1b5c4268913133a010c444888f13be235426882f5055101a60098983013616544b7802712ee01a44c384f30a61026e013811b002625bc03289771306042c0b580f9025201a4058898700fa0c8406280d9055a026c0c040c58282042c07f80dd0f3209a4232858313a2285c4fd4065833a019205ec61d01fe041c134846523320e9203cc50500f10196032897712de0ddc009898302161874062897d081a1da405e89870916194a05ec769081a13cc7bd8955129a254c43e88b711a2073c1c28e8105ba122445180bc818b01944bb896f06ee247c0138013130601a44c385d7022225646298051024201a44c3810b0252046c30e8013130608ac5aa80c50b061e4408080dd066211940b181190435031606284b7031a06040a78f488223261c2eb8013130613cc30e897712de0ddc0ba8313077224bc091859117c2206c4768413082a054c690818e80d3042c094804101660684006406582d6009e0098983004e) (ReplayFast.packedGroup 6 0x14c1fb899d1112222c44889df10ee26d447984d1077a01340288039007a1f8c3eb813b102a05240208029023a074430883df026e13843b682d88017001c00591230f22008a005c00702821e6406c818700390016004800102da25bc4bb837702ee0014029820d00320d4c023897d07ea011407982b708122104655400582ee055c891802101190006004800712ee25bc4ca800500b2016c008897d00020d743758055010a222c437892304d243244ce845307ea1004024804300161cec040802b187200d40278119005a017c01f82ab00fe16940f94001800e152402d8395000216b42de84b705ee05bc012800c800b25dc0048995002625bc02c8004802700244b7837700aa006c4458947213a38d48648a2500ae1f82002c007004226540bb802f12fa0e5402f801300c21d541cc8005001900be004803712de2bb41db821307ee24ec01789df11d200c401c813c800300ec00040138026012a030c08b0001017e19880008037246400d405d93f6006a008c0110035016e030800080b307e400d405789a6006a02ac0b50035014e72f801a80a306ac00d404f951e0002001c48d0005002e0058209000501365d7801a8093002c79a4047a2ae006a021c00b04310106693801a807b0a9400140398546000a01bc593003500d602880008063035400d402f81ce006a016c165000100ae34280028053002c095402580ce04bc25b40238066008406f8073012a00d4059802e803f00040df81c3045213bc069806c803b15fc282893e8037004c4c1401980060ddc10683f720e21fcc44582a3136a0e7c4e7801d01a204f2009c003024e0002005c07500110006000807c801300044c04007923e000600080070062001c52e800701fa000c4b780130032260c000856112ee0ddc003802100a2035c00d898700c609a47828f49059a321c1b4842b0576065c111800b001201cc08a86db0986169a00dc00300a200840008561028202bc62d801f03ba0d342d440138006006c4b7871312ee00644c18377000e051c00084450042014401189870bae13cc0fd801304562d540ee8353190e071c012897d0a2e1da42068955129a254c4a88d29116e21d443e88f311aa1a043458f51039e361c39c82d71b8616143cf40258006001c0288021000208ac5aa81dd06e2050401c84dd031203641cb80f30019008e001800700a2008438989770032260c00081410a56154c27c806f04d2053c1158a8b044604c4072836900ba05a4029801f0bd202e405d83a8803705c400340198006049c003c001013a001c00bc0f10049001e00080170162001c4ac89830b2a006400080170162001c0b3852b001e260c2ca895912de081c26389770796303c1bb835b10d223bc6288c41023e1fbc4fa8028800f000400b80b112b225bc003802a8033003c0ba4017801e005c4ac896f12ee260c49380190006165410383770e2644cc6078c7518a20d6c43488ef129a1d0427a811f0fde363c12880371a45006600180010026260c4bb896f12b2006400d80d9007225f461f89490a2d006e010896f124e260c0a087990b06448c01980df00e61194134851d142e040a00cc021000203a40ab8045055a010a00bc00102e6001c001898712b225bc09c806b0081001e0b989cb01c500064ca8003002e006400382390002104401681c90b461a7c0118983091a1684375897d130e1d8c279878b1282230454789e71936006a016c007000200f41414001800e00040018127000d000607e8003002e08e4547801900420002011c0170b4608e4547801907ce18bc4c880bd0b9d006e0108c22800301444f380010135001e00b80190036008c01685a31306256406d8007130e13cc2d08183013225f43758f94800f008c01680170b46153c1f38901085618a43a6815b000d00b6011802d007b000c09c8183025a25f2016c28915b2009601080ac8047006c00c8959130616844c18c4f12dd006e4de80030036123400b8019005a008c00b85b50b4615540778025004203ac250804f0c2e10ac2d384b70d8e0382016c003002e006c24680190eba008c2c18787128e28942aa807101d601240f88155019200b2011c55502b203d43a985030045006e00b855509fe05f4023801b01c6160c01e817c808f155427f818501de168c1f38901096e10ac318403d819232844a38a25005b003c1e540238252043200bc995002e03f400b80190046261c01e8411130613cc2cd919b12fa1d8c2088983004200b455080ab014603b41b486d7032e04cc83b403d92de05fc0b88983212e230401e4023932a005c0118019002e05fc4c1896f01ca00840b884f9027209a41bb83a5137200f64a082e88047154c02884d70145005e0018019008e256c1038017131200f42468021005a06447a483af137a03244c2855d0b2a326446388c10fe223c40eb8979146e0ac47a58a67001a02440114047807a005c00c8021005a060c4de89591306261c09c897d00aa13cc1bf8763117a283460686370dae01ca01ec019002e25644b7802b8272067c4c34017802e2652014c4f5035e147402c805b007a22640474017802e00a41c48021005a00aa01bc3ff100100a601480170a560064010818312b225dc4c1897d0ec6036c103859b15de2a1449e8431142624ec4a3846511de253443b8837019a0cf40d78de70976016402f8d9f011d)) (q (ReplayFast.packedGroup 2 0x841bb835d00a6000401380030b06448c3c8803301be01cc232826900ba285c4e84003801225bc4bb8377000a0d7402980010016000c0a087810f32036403d8187003e032402f89cf072e26e44cc8bf8801700244b7897706ee00141ae8053000214ac006897d0016009a006c00912de25dc1bb800506ba) (q (ReplayFast.packedGroup 1 0x14c0058987000625f41fb899d1112222c44889df10ee26d447984d1077a01340288039007a029c09d87e3008202fa001c0090016261c4bb896f000a) (ReplayFast.packedGroup 0 0x17001e001c00080030a320052001c00912de25dc1bb800506ba)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2487989 : (runProg 6 (evenMask 217) (s2487989,get4 s2487989 0) p2487989).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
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
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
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
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h44 h56 h58 h59 h60 h64 h84 h92 h94 h100 h122 h123 h124
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have good : Claims4 f s2487989 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3380,(R u1 Z6 1),(R u1 Z6 1)⟩,Z768,Z1559,(R Z2434 u103 103)⟩,⟨⟨Z334,Z3610,Z334,Z334⟩,(R u84 Z894 84),Z1758,Z2597⟩,⟨⟨Z481,Z3780,Z481,Z481⟩,Z1076,(R u121 Z2096 121),Z2799⟩,⟨⟨Z629,(R (R Z4076 u60 60) u124 124),Z629,Z629⟩,(R u57 Z1250 57),Z2325,Z3158⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3437,(R u1 Z45 1),(R u1 Z45 1)⟩,Z788,Z1582,Z2470⟩,⟨⟨(R u71 Z367 71),Z3647,(R u71 Z367 71),(R u71 Z367 71)⟩,Z928,(R u100 Z1865 100),(R Z2641 u123 123)⟩,⟨⟨Z500,Z3826,Z500,Z500⟩,(R Z1126 u94 94),(R Z2164 u122 122),Z2850⟩,⟨Z657,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2348,Z3231⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3488,(R u84 Z179 84),(R u84 Z179 84)⟩,Z808,Z1604,(R u57 Z2503 57)⟩,⟨⟨(R u65 Z427 65),Z3710,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u84 Z1000 84),(R u37 Z1910 37),(R u37 Z2716 37)⟩,⟨⟨(R Z541 u67 67),Z3876,(R Z541 u67 67),(R Z541 u67 67)⟩,(R u71 Z1163 71),(R Z2219 u123 123),(R u57 Z2924 57)⟩,⟨(R Z702 u94 94),(R (R Z1366 u28 28) u59 59),Z2372,(R Z3262 u123 123)⟩⟩,⟨⟨⟨Z284,Z3563,Z284,Z284⟩,(R u65 Z851 65),(R Z1657 u92 92),Z2560⟩,⟨⟨Z456,Z3752,Z456,Z456⟩,Z1041,(R u56 Z2025 56),Z2762⟩,⟨⟨Z583,(R (R Z3977 u60 60) u124 124),Z583,Z583⟩,(R u56 Z1202 56),(R u37 Z2278 37),(R u57 Z3111 57)⟩,⟨(R u71 Z736 71),(R Z1471 u30 30),(R Z2404 u39 39),Z3325⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3386,(R u65 Z22 65),(R u65 Z22 65)⟩,Z772,Z1564,Z2444⟩,⟨⟨(R u7 Z338 7),Z3614,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u84 Z901 84),(R (R (R (R Z1788 u3 3) u33 33) u36 36) u39 39),Z2607⟩,⟨⟨Z485,Z3786,Z485,Z485⟩,Z1099,(R u121 Z2109 121),(R Z2803 u120 120)⟩,⟨⟨Z637,Z4145,Z637,Z637⟩,(R u121 Z1265 121),Z2333,(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3445,(R u65 Z65 65),(R u65 Z65 65)⟩,Z795,Z1586,Z2480⟩,⟨⟨Z386,Z3663,Z386,Z386⟩,(R (R Z940 u3 3) u20 20),(R u100 Z1869 100),(R Z2646 u123 123)⟩,⟨⟨(R Z514 u3 3),Z3830,(R Z514 u3 3),(R Z514 u3 3)⟩,(R u7 Z1132 7),(R Z2169 u122 122),(R u56 Z2862 56)⟩,⟨(R Z675 u30 30),Z1322,Z2356,(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z3501,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,(R u1 Z814 1),(R (R Z1627 u28 28) u30 30),(R u121 Z2519 121)⟩,⟨⟨Z440,Z3716,Z440,Z440⟩,(R (R u84 Z1018 84) u92 92),(R u37 Z1915 37),(R u101 Z2732 101)⟩,⟨⟨Z547,Z3880,Z547,Z547⟩,(R u71 Z1171 71),Z2250,(R u57 Z2928 57)⟩,⟨(R u7 Z707 7),Z1381,Z2376,Z3300⟩⟩,⟨⟨⟨Z293,Z3569,Z293,Z293⟩,Z864,Z1732,(R Z2566 u58 58)⟩,⟨⟨Z461,Z3756,Z461,Z461⟩,Z1050,(R u100 Z2050 100),(R u56 Z2767 56)⟩,⟨⟨(R Z596 u92 92),(R (R Z4014 u60 60) u124 124),(R Z596 u92 92),(R Z596 u92 92)⟩,(R u84 Z1213 84),(R u37 Z2291 37),(R u57 Z3118 57)⟩,⟨(R u71 Z745 71),(R Z1494 u94 94),Z2409,Z3332⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3412,(R u1 Z36 1),(R u1 Z36 1)⟩,Z776,Z1569,(R Z2459 u64 64)⟩,⟨⟨(R u7 Z342 7),Z3618,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u84 Z905 84),(R u100 Z1846 100),(R Z2616 u59 59)⟩,⟨⟨Z489,Z3792,Z489,Z489⟩,Z1103,Z2124,(R u56 Z2808 56)⟩,⟨⟨(R Z647 u69 69),Z4156,(R Z647 u69 69),(R Z647 u69 69)⟩,(R u121 Z1274 121),Z2340,Z3198⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3452,(R u65 Z69 65),(R u65 Z69 65)⟩,Z799,Z1591,Z2485⟩,⟨⟨(R u1 Z396 1),Z3677,(R u1 Z396 1),(R u1 Z396 1)⟩,(R u84 Z948 84),(R u101 Z1891 101),(R u100 Z2676 100)⟩,⟨⟨Z523,Z3841,Z523,Z523⟩,(R u7 Z1141 7),Z2188,(R u56 Z2869 56)⟩,⟨Z679,(R (R Z1339 u94 94) u122 122),Z2362,Z3246⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),Z3521,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,(R u1 Z827 1),(R (R Z1631 u28 28) u64 64),(R u121 Z2532 121)⟩,⟨⟨Z446,Z3722,Z446,Z446⟩,(R (R u84 Z1022 84) u92 92),(R u101 Z1934 101),(R u101 Z2742 101)⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z3884,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,Z1177,Z2256,(R u121 Z2941 121)⟩,⟨(R u7 Z716 7),(R (R Z1390 u92 92) u123 123),Z2382,(R (R Z3316 u120 120) u124 124)⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3575,(R u7 Z304 7),(R u7 Z304 7)⟩,Z881,(R u100 Z1750 100),Z2586⟩,⟨⟨Z470,Z3760,Z470,Z470⟩,Z1058,Z2064,Z2772⟩,⟨⟨Z602,Z4034,Z602,Z602⟩,(R u84 Z1225 84),(R u101 Z2304 101),(R u121 Z3136 121)⟩,⟨(R u71 Z751 71),(R Z1498 u94 94),Z2415,Z3339⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3427,(R u1 Z41 1),(R u1 Z41 1)⟩,Z780,Z1577,Z2464⟩,⟨⟨(R u71 Z362 71),Z3633,(R u71 Z362 71),(R u71 Z362 71)⟩,Z909,(R u100 Z1856 100),Z2621⟩,⟨⟨Z493,Z3805,Z493,Z493⟩,Z1121,(R (R Z2141 u44 44) u58 58),Z2817⟩,⟨⟨Z652,Z4167,Z652,Z652⟩,(R u121 Z1280 121),Z2344,(R (R Z3209 u94 94) u122 122)⟩⟩,⟨⟨⟨Z141,Z3460,Z141,Z141⟩,Z803,Z1597,(R u57 Z2490 57)⟩,⟨⟨(R u65 Z418 65),Z3703,(R u65 Z418 65),(R u65 Z418 65)⟩,Z961,Z1905,Z2700⟩,⟨⟨Z531,Z3868,Z531,Z531⟩,(R u7 Z1148 7),(R (R Z2195 u44 44) u59 59),(R (R u56 Z2881 56) u64 64)⟩,⟨Z687,Z1358,Z2368,Z3257⟩⟩,⟨⟨⟨Z264,Z3530,Z264,Z264⟩,(R u65 Z843 65),(R (R Z1653 u92 92) u94 94),Z2551⟩,⟨⟨Z452,Z3743,Z452,Z452⟩,Z1028,(R u101 Z1939 101),(R u56 Z2754 56)⟩,⟨⟨Z574,(R (R Z3957 u60 60) u124 124),Z574,Z574⟩,(R u56 Z1191 56),(R u100 Z2264 100),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨(R u7 Z723 7),Z1447,Z2389,Z3321⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3591,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z885 u20 20),(R u100 Z1754 100),(R Z2591 u122 122)⟩,⟨⟨Z477,Z3773,Z477,Z477⟩,(R Z1070 u69 69),(R u57 Z2076 57),Z2788⟩,⟨⟨(R Z621 u5 5),Z4048,(R Z621 u5 5),(R Z621 u5 5)⟩,(R u57 Z1242 57),(R u101 Z2313 101),(R u121 Z3143 121)⟩,⟨Z761,Z1555,Z2424,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3382,(R u1 Z15 1),(R u1 Z15 1)⟩,Z769,Z1560,Z2435⟩,⟨⟨(R u7 Z335 7),Z3611,(R u7 Z335 7),(R u7 Z335 7)⟩,Z895,(R Z1763 u97 97),Z2600⟩,⟨⟨Z482,Z3782,Z482,Z482⟩,Z1077,(R u121 Z2100 121),(R Z2800 u120 120)⟩,⟨⟨Z631,(R (R Z4137 u60 60) u124 124),Z631,Z631⟩,(R u57 Z1251 57),Z2329,(R (R Z3179 u58 58) u64 64)⟩⟩,⟨⟨⟨Z61,Z3439,Z61,Z61⟩,Z790,Z1583,Z2471⟩,⟨⟨(R u71 Z368 71),Z3649,(R u71 Z368 71),(R u71 Z368 71)⟩,Z932,(R u100 Z1866 100),(R Z2642 u123 123)⟩,⟨⟨Z503,Z3827,Z503,Z503⟩,(R Z1127 u94 94),(R Z2166 u122 122),(R (R Z2855 u103 103) u120 120)⟩,⟨Z659,(R (R Z1312 u28 28) u58 58),Z2349,(R (R Z3232 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3495,(R u100 Z180 100),(R u100 Z180 100)⟩,Z809,Z1605,(R u57 Z2506 57)⟩,⟨⟨(R u65 Z428 65),Z3712,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u84 Z1002 84),(R u37 Z1912 37),(R u37 Z2719 37)⟩,⟨⟨(R Z544 u67 67),Z3877,(R Z544 u67 67),(R Z544 u67 67)⟩,(R u71 Z1165 71),(R Z2220 u123 123),(R u57 Z2925 57)⟩,⟨(R Z703 u94 94),(R Z1367 u59 59),Z2373,(R Z3263 u123 123)⟩⟩,⟨⟨⟨Z285,Z3564,Z285,Z285⟩,(R u65 Z853 65),(R (R Z1658 u92 92) u94 94),(R Z2562 u58 58)⟩,⟨⟨Z457,Z3753,Z457,Z457⟩,(R Z1044 u5 5),(R u56 Z2031 56),(R u56 Z2764 56)⟩,⟨⟨(R Z593 u92 92),Z3978,(R Z593 u92 92),(R Z593 u92 92)⟩,(R Z1203 u20 20),(R u37 Z2281 37),(R u57 Z3112 57)⟩,⟨(R u71 Z739 71),(R Z1472 u30 30),(R Z2406 u39 39),Z3327⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3388,(R u65 Z31 65),(R u65 Z31 65)⟩,Z773,Z1565,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨(R u7 Z339 7),Z3615,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u84 Z902 84),(R u100 Z1799 100),Z2610⟩,⟨⟨Z486,Z3787,Z486,Z486⟩,(R Z1100 u30 30),(R Z2112 u97 97),(R Z2805 u120 120)⟩,⟨⟨Z641,(R (R Z4150 u60 60) u124 124),Z641,Z641⟩,(R u121 Z1268 121),Z2335,(R (R Z3183 u30 30) u58 58)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3446,(R u65 Z66 65),(R u65 Z66 65)⟩,Z796,Z1588,Z2482⟩,⟨⟨Z387,Z3665,Z387,Z387⟩,(R u84 Z944 84),(R u100 Z1870 100),Z2647⟩,⟨⟨(R Z515 u3 3),Z3833,(R Z515 u3 3),(R Z515 u3 3)⟩,(R u7 Z1135 7),Z2170,(R u56 Z2863 56)⟩,⟨(R Z676 u30 30),(R (R (R Z1336 u92 92) u94 94) u122 122),Z2358,(R Z3237 u59 59)⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3503,(R u84 Z184 84),(R u84 Z184 84)⟩,(R u1 Z817 1),(R (R (R Z1628 u28 28) u30 30) u64 64),(R u121 Z2523 121)⟩,⟨⟨Z441,Z3718,Z441,Z441⟩,(R u84 Z1019 84),Z1931,(R u101 Z2736 101)⟩,⟨⟨(R Z567 u28 28),Z3881,(R Z567 u28 28),(R Z567 u28 28)⟩,(R u71 Z1172 71),(R u100 Z2251 100),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨(R u7 Z710 7),Z1384,Z2377,Z3306⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3570,(R Z295 u69 69),(R Z295 u69 69)⟩,Z869,(R (R Z1734 u33 33) u36 36),(R Z2567 u58 58)⟩,⟨⟨Z462,Z3757,Z462,Z462⟩,Z1051,Z2052,(R u56 Z2768 56)⟩,⟨⟨(R Z597 u92 92),Z4015,(R Z597 u92 92),(R Z597 u92 92)⟩,(R u84 Z1219 84),(R u37 Z2294 37),(R u57 Z3123 57)⟩,⟨(R u71 Z746 71),(R Z1495 u94 94),Z2411,Z3333⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3413,(R u1 Z37 1),(R u1 Z37 1)⟩,Z777,Z1571,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R u7 Z343 7),Z3619,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u84 Z906 84),(R u100 Z1848 100),(R Z2618 u59 59)⟩,⟨⟨Z490,Z3799,Z490,Z490⟩,Z1106,Z2126,(R u56 Z2811 56)⟩,⟨⟨(R Z649 u69 69),(R (R Z4159 u60 60) u124 124),(R Z649 u69 69),(R Z649 u69 69)⟩,(R u121 Z1276 121),Z2341,(R Z3205 u122 122)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3454,(R u65 Z70 65),(R u65 Z70 65)⟩,Z800,Z1592,Z2486⟩,⟨⟨(R u1 Z398 1),Z3690,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u84 Z950 84),(R u101 Z1892 101),(R u84 Z2677 84)⟩,⟨⟨Z525,Z3854,Z525,Z525⟩,(R u7 Z1143 7),(R (R Z2191 u44 44) u59 59),(R u56 Z2875 56)⟩,⟨Z680,(R (R (R Z1340 u92 92) u94 94) u122 122),Z2365,Z3247⟩⟩,⟨⟨⟨Z247,Z3524,Z247,Z247⟩,(R u1 Z830 1),(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z2537 u97 97)⟩,⟨⟨Z447,Z3724,Z447,Z447⟩,Z1023,(R u101 Z1936 101),(R u101 Z2745 101)⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z3885,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,Z1182,(R u100 Z2258 100),(R u121 Z2942 121)⟩,⟨(R u7 Z719 7),(R (R Z1391 u92 92) u123 123),Z2383,Z3317⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3578,(R u7 Z305 7),(R u7 Z305 7)⟩,Z882,(R u100 Z1751 100),(R Z2588 u122 122)⟩,⟨⟨Z472,Z3762,Z472,Z472⟩,Z1060,(R u57 Z2067 57),Z2773⟩,⟨⟨Z605,Z4042,Z605,Z605⟩,(R Z1232 u120 120),(R u101 Z2307 101),(R u121 Z3137 121)⟩,⟨Z754,Z1499,Z2418,Z3341⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3432,(R u1 Z42 1),(R u1 Z42 1)⟩,Z782,Z1579,Z2465⟩,⟨⟨(R u71 Z363 71),Z3635,(R u71 Z363 71),(R u71 Z363 71)⟩,Z910,(R u100 Z1858 100),Z2623⟩,⟨⟨Z496,Z3806,Z496,Z496⟩,(R Z1123 u94 94),(R Z2142 u58 58),Z2824⟩,⟨Z653,Z1282,Z2345,(R (R Z3210 u94 94) u122 122)⟩⟩,⟨⟨⟨Z152,Z3467,Z152,Z152⟩,Z804,Z1598,(R u57 Z2493 57)⟩,⟨⟨(R u65 Z421 65),Z3706,(R u65 Z421 65),(R u65 Z421 65)⟩,(R Z969 u67 67),(R u37 Z1906 37),(R u37 Z2703 37)⟩,⟨⟨Z535,Z3873,Z535,Z535⟩,(R u7 Z1149 7),(R Z2196 u59 59),(R (R u56 Z2883 56) u64 64)⟩,⟨(R Z699 u94 94),(R (R Z1363 u28 28) u59 59),Z2369,(R Z3258 u123 123)⟩⟩,⟨⟨⟨Z267,Z3531,Z267,Z267⟩,(R u65 Z845 65),(R (R Z1654 u92 92) u94 94),Z2553⟩,⟨⟨Z453,Z3746,Z453,Z453⟩,Z1030,(R u101 Z1940 101),(R u56 Z2755 56)⟩,⟨⟨Z576,Z3958,Z576,Z576⟩,Z1196,(R u100 Z2267 100),Z3105⟩,⟨(R u7 Z725 7),(R Z1468 u30 30),Z2392,Z3322⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3593,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z887 u20 20),Z1755,(R Z2592 u122 122)⟩,⟨⟨Z478,Z3775,Z478,Z478⟩,(R Z1072 u69 69),(R u57 Z2080 57),Z2796⟩,⟨⟨(R Z625 u5 5),Z4058,(R Z625 u5 5),(R Z625 u5 5)⟩,(R u57 Z1244 57),(R u101 Z2317 101),(R u121 Z3144 121)⟩,⟨Z762,Z1556,Z2427,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3384,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z770,Z1562,Z2437⟩,⟨⟨(R u7 Z336 7),Z3612,(R u7 Z336 7),(R u7 Z336 7)⟩,Z897,Z1765,Z2601⟩,⟨⟨Z483,Z3783,Z483,Z483⟩,Z1080,(R u121 Z2102 121),(R Z2801 u120 120)⟩,⟨⟨Z632,Z4138,Z632,Z632⟩,(R u57 Z1253 57),Z2330,(R (R (R Z3180 u30 30) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3441,(R u65 Z63 65),(R u65 Z63 65)⟩,Z791,Z1584,Z2473⟩,⟨⟨(R u71 Z369 71),Z3651,(R u71 Z369 71),(R u71 Z369 71)⟩,Z935,(R u100 Z1867 100),(R Z2644 u123 123)⟩,⟨⟨Z509,Z3828,Z509,Z509⟩,(R Z1128 u94 94),(R Z2167 u122 122),(R (R Z2856 u103 103) u120 120)⟩,⟨Z667,(R (R Z1313 u30 30) u58 58),Z2351,(R (R Z3233 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3498,(R u84 Z181 84),(R u84 Z181 84)⟩,Z810,Z1606,(R Z2511 u33 33)⟩,⟨⟨(R u65 Z430 65),Z3713,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u84 Z1003 84),(R u37 Z1913 37),Z2722⟩,⟨⟨(R Z545 u67 67),Z3878,(R Z545 u67 67),(R Z545 u67 67)⟩,(R u71 Z1167 71),(R Z2221 u123 123),(R u57 Z2926 57)⟩,⟨(R Z704 u94 94),Z1378,Z2374,Z3293⟩⟩,⟨⟨⟨Z287,Z3566,Z287,Z287⟩,(R u65 Z856 65),Z1712,(R Z2563 u58 58)⟩,⟨⟨Z459,Z3754,Z459,Z459⟩,(R Z1046 u5 5),(R (R Z2033 u36 36) u39 39),(R u56 Z2765 56)⟩,⟨⟨Z594,Z3979,Z594,Z594⟩,(R u84 Z1209 84),(R u37 Z2285 37),(R u57 Z3116 57)⟩,⟨(R u71 Z740 71),Z1473,(R Z2407 u39 39),Z3328⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3390,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z774,Z1566,(R Z2457 u44 44)⟩,⟨⟨(R u7 Z340 7),Z3616,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u84 Z903 84),(R (R (R Z1817 u67 67) u97 97) u103 103),Z2613⟩,⟨⟨Z487,Z3789,Z487,Z487⟩,(R Z1101 u30 30),Z2117,Z2806⟩,⟨⟨Z644,Z4151,Z644,Z644⟩,(R u121 Z1270 121),Z2336,(R (R (R Z3184 u30 30) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3449,(R u65 Z67 65),(R u65 Z67 65)⟩,Z797,Z1589,Z2483⟩,⟨⟨(R u1 Z389 1),Z3666,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u84 Z945 84),(R u37 Z1885 37),(R u56 Z2648 56)⟩,⟨⟨(R Z519 u3 3),Z3835,(R Z519 u3 3),(R Z519 u3 3)⟩,(R u7 Z1137 7),Z2181,(R u56 Z2865 56)⟩,⟨(R Z677 u30 30),(R (R (R Z1337 u92 92) u94 94) u122 122),Z2359,Z3241⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3505,(R u100 Z185 100),(R u100 Z185 100)⟩,(R u1 Z821 1),(R (R (R Z1629 u28 28) u30 30) u64 64),(R u121 Z2525 121)⟩,⟨⟨Z443,Z3719,Z443,Z443⟩,(R (R u84 Z1020 84) u92 92),(R u101 Z1932 101),(R u101 Z2738 101)⟩,⟨⟨(R Z568 u44 44),Z3882,(R Z568 u44 44),(R Z568 u44 44)⟩,(R u71 Z1174 71),Z2253,(R u121 Z2939 121)⟩,⟨(R u7 Z713 7),(R Z1388 u92 92),Z2379,(R (R Z3311 u120 120) u124 124)⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3572,(R Z296 u69 69),(R Z296 u69 69)⟩,Z871,(R (R Z1735 u33 33) u36 36),Z2574⟩,⟨⟨Z467,Z3758,Z467,Z467⟩,Z1054,(R u100 Z2055 100),Z2770⟩,⟨⟨(R Z598 u92 92),Z4025,(R Z598 u92 92),(R Z598 u92 92)⟩,(R u84 Z1220 84),(R u37 Z2296 37),(R u57 Z3124 57)⟩,⟨(R u71 Z748 71),(R Z1496 u94 94),Z2412,Z3335⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3424,(R u1 Z38 1),(R u1 Z38 1)⟩,Z778,Z1572,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨(R u7 Z344 7),Z3620,(R u7 Z344 7),(R u7 Z344 7)⟩,Z907,(R u100 Z1849 100),(R Z2619 u59 59)⟩,⟨⟨Z491,Z3801,Z491,Z491⟩,Z1109,(R (R Z2138 u44 44) u58 58),(R u56 Z2813 56)⟩,⟨⟨(R Z650 u69 69),(R (R Z4165 u60 60) u124 124),(R Z650 u69 69),(R Z650 u69 69)⟩,(R u121 Z1277 121),Z2342,(R (R Z3206 u94 94) u122 122)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3456,(R u65 Z71 65),(R u65 Z71 65)⟩,Z801,Z1594,Z2487⟩,⟨⟨Z410,Z3696,Z410,Z410⟩,(R u84 Z952 84),(R u101 Z1901 101),(R u100 (R u84 Z2683 84) 100)⟩,⟨⟨Z526,Z3861,Z526,Z526⟩,(R u7 Z1145 7),(R (R Z2193 u44 44) u59 59),(R u56 Z2878 56)⟩,⟨Z683,Z1341,Z2366,Z3252⟩⟩,⟨⟨⟨Z259,Z3525,Z259,Z259⟩,Z833,Z1641,Z2541⟩,⟨⟨Z450,Z3737,Z450,Z450⟩,Z1024,(R u101 Z1937 101),Z2748⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z3886,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,Z1184,(R u100 Z2260 100),(R u121 Z2943 121)⟩,⟨(R u7 Z720 7),(R (R Z1392 u92 92) u123 123),Z2385,Z3318⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3579,(R u7 Z314 7),(R u7 Z314 7)⟩,Z883,(R u100 Z1752 100),(R Z2589 u122 122)⟩,⟨⟨Z473,Z3763,Z473,Z473⟩,Z1064,(R u57 Z2070 57),Z2784⟩,⟨⟨Z609,Z4043,Z609,Z609⟩,Z1235,(R u101 Z2310 101),(R u121 Z3138 121)⟩,⟨Z758,Z1553,Z2420,Z3351⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3433,(R u1 Z43 1),(R u1 Z43 1)⟩,Z785,Z1580,Z2467⟩,⟨⟨(R u71 Z365 71),Z3644,(R u71 Z365 71),(R u71 Z365 71)⟩,Z915,(R u100 Z1860 100),Z2632⟩,⟨⟨Z497,Z3809,Z497,Z497⟩,(R Z1124 u94 94),(R (R Z2143 u44 44) u58 58),Z2843⟩,⟨Z654,Z1288,Z2346,Z3211⟩⟩,⟨⟨⟨(R (R (R Z164 u3 3) u20 20) u36 36),Z3469,(R (R (R Z164 u3 3) u20 20) u36 36),(R (R (R Z164 u3 3) u20 20) u36 36)⟩,Z806,Z1600,(R u57 Z2497 57)⟩,⟨⟨(R u65 Z422 65),Z3707,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u84 Z997 84),(R u37 Z1907 37),(R u37 Z2710 37)⟩,⟨⟨Z538,Z3874,Z538,Z538⟩,(R u71 Z1158 71),Z2203,(R (R u56 Z2885 56) u64 64)⟩,⟨Z700,(R (R Z1364 u28 28) u59 59),Z2370,(R Z3259 u123 123)⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3534,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u65 Z847 65),(R (R Z1655 u92 92) u94 94),Z2554⟩,⟨⟨Z454,Z3749,Z454,Z454⟩,Z1032,(R u101 Z1941 101),(R u56 Z2757 56)⟩,⟨⟨Z577,Z3963,Z577,Z577⟩,(R u56 Z1197 56),(R Z2272 u124 124),(R u57 Z3106 57)⟩,⟨Z728,(R Z1469 u30 30),Z2394,Z3323⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3596,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u84 Z891 84),Z1756,(R Z2593 u122 122)⟩,⟨⟨Z479,Z3776,Z479,Z479⟩,(R Z1073 u69 69),(R Z2086 u33 33),Z2797⟩,⟨⟨Z626,(R (R Z4062 u60 60) u124 124),Z626,Z626⟩,(R u57 Z1245 57),(R u101 Z2320 101),(R u121 Z3149 121)⟩,⟨Z764,Z1557,(R Z2430 u103 103),Z3373⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3385,(R u65 Z21 65),(R u65 Z21 65)⟩,Z771,Z1563,Z2439⟩,⟨⟨(R u7 Z337 7),Z3613,(R u7 Z337 7),(R u7 Z337 7)⟩,Z899,(R (R (R (R Z1787 u3 3) u33 33) u36 36) u39 39),Z2606⟩,⟨⟨Z484,Z3784,Z484,Z484⟩,(R Z1098 u30 30),(R u121 Z2106 121),(R Z2802 u120 120)⟩,⟨⟨Z635,(R (R Z4144 u60 60) u124 124),Z635,Z635⟩,(R u57 Z1254 57),Z2332,(R (R (R Z3181 u30 30) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3443,(R u65 Z64 65),(R u65 Z64 65)⟩,Z794,Z1585,Z2475⟩,⟨⟨(R u71 Z370 71),Z3661,(R u71 Z370 71),(R u71 Z370 71)⟩,(R (R Z938 u3 3) u20 20),(R u100 Z1868 100),(R Z2645 u123 123)⟩,⟨⟨Z512,Z3829,Z512,Z512⟩,Z1129,(R Z2168 u122 122),(R (R Z2857 u103 103) u120 120)⟩,⟨(R Z673 u30 30),(R (R (R Z1314 u28 28) u30 30) u58 58),Z2353,(R (R Z3234 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3500,(R u100 Z182 100),(R u100 Z182 100)⟩,Z811,Z1614,(R u121 Z2516 121)⟩,⟨⟨Z436,Z3715,Z436,Z436⟩,(R (R u84 Z1017 84) u92 92),(R u37 Z1914 37),(R u101 Z2729 101)⟩,⟨⟨Z546,Z3879,Z546,Z546⟩,(R u71 Z1169 71),(R Z2222 u123 123),(R u57 Z2927 57)⟩,⟨Z705,Z1379,Z2375,Z3294⟩⟩,⟨⟨⟨Z290,Z3568,Z290,Z290⟩,Z859,Z1729,(R Z2565 u58 58)⟩,⟨⟨Z460,Z3755,Z460,Z460⟩,(R Z1049 u5 5),(R u100 Z2048 100),(R u56 Z2766 56)⟩,⟨⟨(R Z595 u92 92),Z4001,(R Z595 u92 92),(R Z595 u92 92)⟩,Z1210,(R u37 Z2290 37),(R u57 Z3117 57)⟩,⟨(R u71 Z742 71),Z1487,(R Z2408 u39 39),Z3331⟩⟩⟩,⟨⟨⟨⟨Z35,Z3401,Z35,Z35⟩,Z775,Z1568,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R u7 Z341 7),Z3617,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u84 Z904 84),(R u100 Z1845 100),(R Z2615 u59 59)⟩,⟨⟨Z488,Z3791,Z488,Z488⟩,(R Z1102 u30 30),Z2122,(R u56 Z2807 56)⟩,⟨⟨(R Z646 u69 69),(R (R Z4155 u60 60) u124 124),(R Z646 u69 69),(R Z646 u69 69)⟩,(R u121 Z1271 121),Z2339,Z3186⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3451,(R u65 Z68 65),(R u65 Z68 65)⟩,Z798,Z1590,Z2484⟩,⟨⟨(R u1 Z392 1),Z3670,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u84 Z947 84),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R (R (R Z2671 u20 20) u36 36) u60 60)⟩,⟨⟨Z522,Z3837,Z522,Z522⟩,(R u7 Z1139 7),Z2183,(R u56 Z2866 56)⟩,⟨(R Z678 u30 30),(R (R Z1338 u92 92) u122 122),Z2361,Z3245⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z3519,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,(R u1 Z823 1),(R (R Z1630 u30 30) u64 64),(R u121 Z2529 121)⟩,⟨⟨Z444,Z3721,Z444,Z444⟩,(R (R u84 Z1021 84) u92 92),(R u101 Z1933 101),(R u101 Z2740 101)⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z3883,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,(R u71 Z1175 71),(R u100 Z2254 100),(R u121 Z2940 121)⟩,⟨(R u7 Z714 7),(R (R Z1389 u92 92) u123 123),Z2380,(R (R Z3315 u120 120) u124 124)⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3574,(R Z298 u69 69),(R Z298 u69 69)⟩,Z873,(R u100 Z1749 100),Z2577⟩,⟨⟨Z469,Z3759,Z469,Z469⟩,Z1056,(R (R Z2061 u103 103) u120 120),Z2771⟩,⟨⟨Z599,(R (R Z4031 u60 60) u124 124),Z599,Z599⟩,Z1222,Z2299,(R u121 Z3132 121)⟩,⟨(R u71 Z749 71),(R Z1497 u94 94),Z2414,Z3337⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3425,(R u1 Z39 1),(R u1 Z39 1)⟩,Z779,Z1574,Z2463⟩,⟨⟨(R u71 Z361 71),Z3632,(R u71 Z361 71),(R u71 Z361 71)⟩,Z908,(R u100 Z1852 100),(R Z2620 u59 59)⟩,⟨⟨Z492,Z3803,Z492,Z492⟩,Z1112,(R (R Z2140 u44 44) u58 58),(R u56 Z2815 56)⟩,⟨⟨(R Z651 u69 69),(R (R Z4166 u60 60) u124 124),(R Z651 u69 69),(R Z651 u69 69)⟩,(R u121 Z1279 121),Z2343,(R (R Z3207 u94 94) u122 122)⟩⟩,⟨⟨⟨Z87,Z3458,Z87,Z87⟩,Z802,Z1595,Z2488⟩,⟨⟨(R u65 Z415 65),Z3701,(R u65 Z415 65),(R u65 Z415 65)⟩,Z958,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u100 (R u84 Z2689 84) 100)⟩,⟨⟨Z529,Z3866,Z529,Z529⟩,(R u7 Z1146 7),(R (R Z2194 u44 44) u59 59),(R (R u56 Z2880 56) u64 64)⟩,⟨Z685,Z1355,Z2367,Z3253⟩⟩,⟨⟨⟨Z261,Z3528,Z261,Z261⟩,(R u65 Z840 65),Z1642,Z2544⟩,⟨⟨Z451,Z3739,Z451,Z451⟩,Z1025,(R u101 Z1938 101),Z2753⟩,⟨⟨Z573,Z3951,Z573,Z573⟩,(R u56 Z1186 56),Z2262,(R u121 Z2944 121)⟩,⟨(R u7 Z722 7),(R Z1393 u123 123),Z2388,Z3319⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z3589,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,Z884,(R u100 Z1753 100),Z2590⟩,⟨⟨Z476,Z3764,Z476,Z476⟩,Z1067,(R u57 Z2074 57),Z2786⟩,⟨⟨Z615,(R (R Z4047 u60 60) u124 124),Z615,Z615⟩,(R u57 Z1239 57),(R u101 Z2311 101),(R u121 Z3142 121)⟩,⟨Z759,Z1554,Z2421,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3434,(R u1 Z44 1),(R u1 Z44 1)⟩,Z787,Z1581,Z2469⟩,⟨⟨(R u71 Z366 71),Z3645,(R u71 Z366 71),(R u71 Z366 71)⟩,Z917,(R u100 Z1861 100),Z2636⟩,⟨⟨Z499,Z3823,Z499,Z499⟩,Z1125,Z2145,Z2847⟩,⟨Z656,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2347,Z3226⟩⟩,⟨⟨⟨Z178,Z3477,Z178,Z178⟩,Z807,Z1603,(R u57 Z2499 57)⟩,⟨⟨(R u65 Z424 65),Z3708,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u84 Z999 84),(R u37 Z1909 37),(R u37 Z2712 37)⟩,⟨⟨(R Z540 u67 67),Z3875,(R Z540 u67 67),(R Z540 u67 67)⟩,(R u71 Z1161 71),(R Z2217 u123 123),(R u57 Z2923 57)⟩,⟨(R Z701 u94 94),(R (R Z1365 u28 28) u59 59),Z2371,(R Z3260 u123 123)⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3545,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u65 Z849 65),(R Z1656 u94 94),Z2557⟩,⟨⟨Z455,Z3750,Z455,Z455⟩,Z1038,Z2011,Z2758⟩,⟨⟨Z579,Z3973,Z579,Z579⟩,(R u56 Z1198 56),Z2276,(R u57 Z3110 57)⟩,⟨(R u71 Z733 71),(R Z1470 u30 30),Z2401,Z3324⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z3609,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,(R u84 Z892 84),Z1757,Z2594⟩,⟨⟨Z480,Z3778,Z480,Z480⟩,(R Z1075 u69 69),(R u121 Z2093 121),Z2798⟩,⟨⟨Z628,Z4063,Z628,Z628⟩,(R u57 Z1248 57),(R u101 Z2322 101),(R u121 Z3150 121)⟩,⟨Z765,Z1558,(R Z2432 u103 103),Z3375⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2487989 ok2487989)
