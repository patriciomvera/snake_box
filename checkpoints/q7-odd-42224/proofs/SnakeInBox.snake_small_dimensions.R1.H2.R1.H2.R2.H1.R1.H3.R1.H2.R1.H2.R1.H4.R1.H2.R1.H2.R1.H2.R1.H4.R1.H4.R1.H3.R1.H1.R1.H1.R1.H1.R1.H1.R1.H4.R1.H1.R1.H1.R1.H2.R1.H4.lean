import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s2376024 : Store4 := (node (node (node (node (node (lf 141841429446662) (lf 7449468971) (lf 794719) (lf 3211591)) (node (lf 3288473609) (lf 1107989974220062870) (lf 128108474212521) (lf 3506557)) (node (lf 6375596059) (lf 581699) (lf 2023635) (lf 1278031)) (node (lf 1368103) (lf 15906480269) (lf 3350935) (lf 15436611648))) (node (node (lf 13221798021) (lf 3288719401) (lf 141302345441489) (lf 3424597)) (node (lf 14161240211) (lf 4362575917) (lf 7315742821) (lf 11543830572)) (node (lf 88521357631641) (lf 918844288368394372) (lf 140754200477912) (lf 123156577386536)) (node (lf 1384489) (lf 6510223377) (lf 3162395) (lf 16913031292))) (node (node (lf 92918464454789) (lf 106114751733905) (lf 59930162520101) (lf 3514795)) (node (lf 118757994471574) (lf 4228341791) (lf 139104127639725) (lf 15301640199)) (node (lf 2617548835) (lf 128107132035271) (lf 2072701) (lf 16644407340)) (node (lf 32438613270563) (lf 136903761928345) (lf 3309867) (lf 16912449615))) (node (node (lf 112711552966797) (lf 499763) (lf 9076843046387410583718) (lf 3482023)) (node (lf 981886983952621714) (lf 35738221944865) (lf 7449976881) (lf 13423018056)) (node (lf 3020202019) (lf 1925315) (lf 210014909087806) (lf 13087752250)) (node (lf 90673421238059478307602444) (lf 8389402717) (lf 3359035) (lf 90673421238059478307602444)))) (node (node (node (lf 1597573) (lf 12819243183) (lf 778271) (lf 3375433)) (node (lf 9731940489) (lf 94905178124558541550665754) (lf 1925227) (lf 3408255)) (node (lf 10805829787) (lf 1728707) (lf 2056371) (lf 1884316)) (node (lf 10846928735012479320070) (lf 647239) (lf 3383707) (lf 13423370312))) (node (node (lf 188423) (lf 3288703017) (lf 1859683) (lf 3424599)) (node (lf 1252030385236402182) (lf 11658900736126696767532) (lf 59930565189677) (lf 12483354682)) (node (lf 123705863954585) (lf 12027628456416746422278) (lf 1024123) (lf 138549740404776)) (node (lf 10920940892388331929636) (lf 1008921229322190992) (lf 3178785) (lf 125357748158536))) (node (node (lf 92919001391241) (lf 1466419) (lf 13134550210374361710628) (lf 3342691)) (node (lf 1269787) (lf 106115691405487) (lf 139104127393965) (lf 2031623)) (node (lf 6644129827) (lf 8560262142083443769540) (lf 14020088513050138345532) (lf 12214362166)) (node (lf 102816082665643) (lf 6376104027) (lf 3375413) (lf 16644833376))) (node (node (lf 1433745) (lf 34638307581975) (lf 7047258185) (lf 3391859)) (node (lf 87971467575436) (lf 1441187619047604256) (lf 7047094321) (lf 15302066276)) (node (lf 6778331173) (lf 6241787981) (lf 141304224751809) (lf 123157785346106)) (node (lf 95119232770189) (lf 139103053766813) (lf 3244349) (lf 95119232770189)))) (node (node (node (lf 1597587) (lf 16040452267) (lf 53332690051105) (lf 3490121)) (node (lf 14026940553) (lf 1126004372998078634) (lf 7181459499) (lf 3539327)) (node (lf 12819095707) (lf 55530505183301) (lf 16712130791) (lf 100066832859176)) (node (lf 127005338443943) (lf 1695943) (lf 3178765) (lf 15033983072))) (node (node (lf 1237127) (lf 3288670225) (lf 15504023779) (lf 3391835)) (node (lf 100615985488019) (lf 4362592315) (lf 8389501005) (lf 1105987)) (node (lf 106113677893777) (lf 44535120453701) (lf 1007723) (lf 11543273516)) (node (lf 128104447385737) (lf 22817767492) (lf 3326247) (lf 15033172047))) (node (node (lf 7379454313395251101828) (lf 3959873587) (lf 8707908163813707907236) (lf 3457381)) (node (lf 102815008792731) (lf 105015911309487) (lf 909419) (lf 1278104)) (node (lf 11476983971) (lf 8560262142083443753096) (lf 140754468946156) (lf 13893025846)) (node (lf 129205167055019) (lf 14832853203) (lf 3506485) (lf 138553766936676))) (node (node (lf 1433759) (lf 1396149973036613654) (lf 136904835916005) (lf 3449251)) (node (lf 120956816408716) (lf 141300197630113) (lf 1657385142991847472) (lf 11275567144)) (node (lf 125905692565667) (lf 14027432133) (lf 141304157438144) (lf 138550948364346)) (node (lf 130303739076749) (lf 139103053652125) (lf 3408193) (lf 130303739076749)))) (node (node (node (lf 11074084997) (lf 8781505959783715651750) (lf 1585320401457250336) (lf 3293515)) (node (lf 7674638256168252833928) (lf 4362575931) (lf 16846282987) (lf 1278087)) (node (lf 53330676293663) (lf 125907840344261) (lf 141303956299993) (lf 13087604776)) (node (lf 127005875364007) (lf 5436448841) (lf 3326223) (lf 1884355))) (node (node (lf 40134926016521) (lf 106114751783081) (lf 15504007331) (lf 3408225)) (node (lf 119307280507017) (lf 4362592303) (lf 59930162339885) (lf 1695751)) (node (lf 123705863905425) (lf 12101532530700077006856) (lf 16980599003) (lf 13892943916)) (node (lf 1044928033423917192) (lf 188022797156374) (lf 3506473) (lf 1884239))) (node (node (lf 95118293082253) (lf 12282388627) (lf 131407277777063) (lf 3375473)) (node (lf 102815008776339) (lf 860289795624386718) (lf 131407344681134) (lf 12483493946)) (node (lf 1351717) (lf 1925325) (lf 8255299679) (lf 16644489270)) (node (lf 90671650296583557193433100) (lf 1810525) (lf 3424567) (lf 90671650296583557193433100))) (node (node (lf 1187857) (lf 855784546461073558) (lf 136904835915945) (lf 3391869)) (node (lf 2214846487) (lf 1153027620231053472) (lf 811059) (lf 12886179904)) (node (lf 125905692565637) (lf 15906480325) (lf 3227907) (lf 12885549120)) (node (lf 1062944631225090188) (lf 1135030266232406172) (lf 3522881) (lf 1062944631225090188))))) (node (node (node (node (lf 1106053) (lf 7449468967) (lf 6510338079) (lf 3227975)) (node (lf 5435957257) (lf 9076653868811560468630) (lf 136904835670185) (lf 3539325)) (node (lf 4228112407) (lf 811075) (lf 2023603) (lf 1695900)) (node (lf 25841275035683) (lf 8707854109071898083468) (lf 3416479) (lf 16644571200))) (node (node (lf 882795696314450053) (lf 4362477615) (lf 8302034753247350751392) (lf 3473749)) (node (lf 945853788618670227) (lf 8389140541) (lf 8389501035) (lf 12214255623)) (node (lf 106113677910173) (lf 1026930679425286276) (lf 136905708339416) (lf 125355600674856)) (node (lf 26940786663461) (lf 123709085556881) (lf 3195163) (lf 13422420040))) (node (node (lf 92919001325701) (lf 797232803100295312) (lf 59930162274341) (lf 3539297)) (node (lf 118757524684936) (lf 4228309039) (lf 139104127590605) (lf 15301927012)) (node (lf 2885984291) (lf 119310502125705) (lf 1711436586065690716) (lf 138550008840236)) (node (lf 58827831877675) (lf 136354476007624) (lf 3391789) (lf 16913129596))) (node (node (lf 918828891648401540) (lf 499749) (lf 9076870068535266164902) (lf 3506545)) (node (lf 88521223397517) (lf 1441187619047702576) (lf 7449944113) (lf 1245263)) (node (lf 6778298403) (lf 1925339) (lf 210014908956734) (lf 109963645616186)) (node (lf 97318390292645) (lf 8389369933) (lf 3391803) (lf 97318390292645)))) (node (node (node (lf 1204359) (lf 16040468655) (lf 123160269275294) (lf 3408201)) (node (lf 11879456909) (lf 105015911211163) (lf 7315742763) (lf 3441023)) (node (lf 10805829783) (lf 1859779) (lf 1859763) (lf 2031772)) (node (lf 100616656707747) (lf 778319) (lf 3211529) (lf 1695811))) (node (node (lf 319495) (lf 35737416605713) (lf 7181475939) (lf 3490135)) (node (lf 87421443301523) (lf 1564735) (lf 8389501029) (lf 12885426183)) (node (lf 88521223381137) (lf 927851487757353094) (lf 8389615723) (lf 100067101294636)) (node (lf 10920940888539839889416) (lf 14698569875) (lf 3211559) (lf 15436677192))) (node (node (lf 110511187435657) (lf 450611) (lf 13134568226422339960868) (lf 3375461)) (node (lf 50031738740763) (lf 106115691405471) (lf 1067481769849749676) (lf 2031751)) (node (lf 11208532131) (lf 7969930299079227113608) (lf 1711436585126035516) (lf 13087719478)) (node (lf 102815948431523) (lf 6376087579) (lf 3391797) (lf 138553498501216))) (node (node (lf 1695889) (lf 1396149973036711974) (lf 7047258153) (lf 3424627)) (node (lf 990879889489084556) (lf 1441187618913386528) (lf 1657385143260479568) (lf 1884312)) (node (lf 6778363941) (lf 7315497029) (lf 141304224555201) (lf 125356808634426)) (node (lf 130303739125925) (lf 139103322218701) (lf 3326269) (lf 130303739125925)))) (node (node (node (lf 1597603) (lf 12819226791) (lf 53332689952801) (lf 3162443)) (node (lf 11879587985) (lf 1126004372998078618) (lf 16040960235) (lf 1245191)) (node (lf 12819095703) (lf 6778593349) (lf 16712130743) (lf 102265856147496)) (node (lf 127005875314855) (lf 1827023) (lf 3162383) (lf 15301640259))) (node (node (lf 1368199) (lf 4362477585) (lf 15772459235) (lf 3490139)) (node (lf 711652314142883974) (lf 35738356211759) (lf 8389500973) (lf 1597575)) (node (lf 123705863938193) (lf 40136939708425) (lf 1007707) (lf 13087637548)) (node (lf 792726454291169416) (lf 22952001606) (lf 3375401) (lf 15034081376))) (node (node (lf 1155085) (lf 3959840803) (lf 1044961022799544484) (lf 3506533)) (node (lf 120407194837147) (lf 105015911309471) (lf 909359) (lf 11275534376)) (node (lf 15235080355) (lf 12175328519692063703106) (lf 140754468946140) (lf 123157516910646)) (node (lf 129205167022243) (lf 14832853147) (lf 3522869) (lf 2031846))) (node (node (lf 1695903) (lf 11437260579116744491030) (lf 128108608659657) (lf 3187075)) (node (lf 120957017759884) (lf 106115624206496) (lf 1657384043480219696) (lf 11544002604)) (node (lf 95119098552453) (lf 14832771277) (lf 141303889002688) (lf 12885450816)) (node (lf 792728653582860428) (lf 1135030266232520908) (lf 3440961) (lf 792728653582860428)))) (node (node (node (lf 13221568645) (lf 1450033) (lf 1585320401323032608) (lf 3342667)) (node (lf 10403111059) (lf 4094124077) (lf 16040943787) (lf 11274616839)) (node (lf 53330676293649) (lf 112713432342661) (lf 141303956185305) (lf 109962437656616)) (node (lf 6715398561535624495238) (lf 6510223437) (lf 3211543) (lf 2031683))) (node (node (lf 1188972292932182022) (lf 106114751766697) (lf 15772442787) (lf 3440993)) (node (lf 119307817394313) (lf 4362592287) (lf 110016824868412175078228012) (lf 1695879)) (node (lf 123708011454617) (lf 119310502125765) (lf 16980598971) (lf 123156845821996)) (node (lf 1044931881915957384) (lf 136904298930377) (lf 3522857) (lf 1884367))) (node (node (lf 112710479126669) (lf 12550824099) (lf 9076870068535266394310) (lf 3408241)) (node (lf 120409073901723) (lf 1581121) (lf 131407076245678) (lf 12886147136)) (node (lf 24741763391523) (lf 1794255) (lf 8255299647) (lf 138550679928886)) (node (lf 90673421238059478307651620) (lf 6510321755) (lf 3473719) (lf 90673421238059478307651620))) (node (node (lf 2214731789) (lf 1107989974220161190) (lf 128108608430249) (lf 3416479)) (node (lf 4228128799) (lf 140750441808032) (lf 203417839222834) (lf 1278019)) (node (lf 774711505958748292) (lf 13758931085) (lf 3252619) (lf 13893107776)) (node (lf 1062946280693858444) (lf 1826911) (lf 3547567) (lf 1062946280693858444))))) (node (node (node (node (lf 1204357) (lf 7449600047) (lf 6510338079) (lf 3293511)) (node (lf 3288604689) (lf 1531963) (lf 1049465172316979368) (lf 3359103)) (node (lf 6375596055) (lf 1614019) (lf 2056419) (lf 15033663584)) (node (lf 30239321546787) (lf 1695823) (lf 3449251) (lf 138551351017536))) (node (node (lf 1105927) (lf 35737416605737) (lf 9445746397715736690848) (lf 3359063)) (node (lf 1237015) (lf 68723839311917) (lf 7315742765) (lf 12214919222)) (node (lf 123705863954589) (lf 1026932878448541828) (lf 140754200363224) (lf 15436415016)) (node (lf 26940786663433) (lf 123709085524113) (lf 3244315) (lf 13893173320))) (node (node (lf 110511187370117) (lf 864788446912544912) (lf 13134568226422340206660) (lf 3228003)) (node (lf 972865490711134344) (lf 4228309023) (lf 139104127590573) (lf 1884167)) (node (lf 6644080675) (lf 128106595147913) (lf 1711436586065690684) (lf 102266795671606)) (node (lf 10994736874783114616866) (lf 123159866572952) (lf 3457325) (lf 125359358771296))) (node (node (lf 9961593105864873607174) (lf 169328817618980) (lf 9076870067985174806694) (lf 3539313)) (node (lf 121506840682651) (lf 1441187619047702560) (lf 7449747505) (lf 1695896)) (node (lf 3020234789) (lf 1053962173398220994) (lf 210014103650366) (lf 12482895930)) (node (lf 97318390292621) (lf 139103322218715) (lf 3440955) (lf 97318390292621)))) (node (node (node (lf 1335431) (lf 11745452199) (lf 122610177917086) (lf 3424585)) (node (lf 10805715081) (lf 138001528610971) (lf 7449960547) (lf 3473791)) (node (lf 12819112095) (lf 1613893) (lf 1728691) (lf 16912711804)) (node (lf 127004935774371) (lf 909391) (lf 3227913) (lf 1695939))) (node (node (lf 581639) (lf 4362477613) (lf 6778806307) (lf 3539287)) (node (lf 100615582834835) (lf 35738356244527) (lf 7315693645) (lf 12886007872)) (node (lf 106113677893785) (lf 1035941177349128326) (lf 8389615707) (lf 102266124582956)) (node (lf 10920940892388331929608) (lf 119860928987282) (lf 3227943) (lf 16644636744))) (node (node (lf 110512261177481) (lf 483379) (lf 1062977070778040516) (lf 3391845)) (node (lf 155035032076315) (lf 106115691372719) (lf 1135037413930401964) (lf 16912449543)) (node (lf 11476967587) (lf 8560262138234951729288) (lf 141304224768237) (lf 109963377180726)) (node (lf 129205167038635) (lf 12765696389844770185242) (lf 3424565) (lf 15436906596))) (node (node (lf 1302663) (lf 1396149973036711958) (lf 57731139051561) (lf 3539315)) (node (lf 120957017759898) (lf 141300197744817) (lf 1657385143260479536) (lf 2031768)) (node (lf 95119098552483) (lf 5167947789) (lf 141303956119745) (lf 15436562490)) (node (lf 130303739125901) (lf 123709890863261) (lf 3350935) (lf 130303739125901)))) (node (node (node (lf 873787397950718084) (lf 16040452263) (lf 1585320401457348688) (lf 3195211)) (node (lf 14027071633) (lf 1126004372998013082) (lf 15906726115) (lf 1245319)) (node (lf 14966841503) (lf 6778626117) (lf 16577781943) (lf 105564391079976)) (node (lf 127005338427555) (lf 1958095) (lf 3211535) (lf 15302418532))) (node (node (lf 1630343) (lf 97318524526761) (lf 15369789603) (lf 3318163)) (node (lf 819742003734659206) (lf 35738356211743) (lf 7315497005) (lf 13422362631)) (node (lf 123708011454621) (lf 57729796874309) (lf 1007675) (lf 109962706092076)) (node (lf 1044931881915957412) (lf 22952001558) (lf 3408169) (lf 15301640271))) (node (node (lf 147339658526733) (lf 12550856883) (lf 1062975421309026468) (lf 3539301)) (node (lf 102814874558611) (lf 864796144299262110) (lf 131407411994799) (lf 11543969836)) (node (lf 15235113123) (lf 1695949) (lf 139105000063196) (lf 125356540198966)) (node (lf 1053937981860438178) (lf 14698569883) (lf 3359031) (lf 16913318012))) (node (node (lf 1695919) (lf 105015642841239) (lf 128108608659625) (lf 3219847)) (node (lf 1302559) (lf 140750441922736) (lf 1007715) (lf 12215091254)) (node (lf 125905692598437) (lf 15906513101) (lf 3187075) (lf 13087801408)) (node (lf 1062946280693907620) (lf 1008927827197264028) (lf 3473729) (lf 1062946280693907620)))) (node (node (node (lf 11074117765) (lf 35737416622125) (lf 141302345474265) (lf 3375445)) (node (lf 12013723795) (lf 8389107771) (lf 9224444023324234498218) (lf 11275395112)) (node (lf 1297071879269629968) (lf 125907571875973) (lf 1153058410315186392) (lf 11274936360)) (node (lf 8486285992611741450374) (lf 6510223433) (lf 3227927) (lf 2031811))) (node (node (lf 1188989885118226438) (lf 97318390276241) (lf 1876069) (lf 3473761)) (node (lf 87971199107208) (lf 4228341815) (lf 139104127639781) (lf 15033171975)) (node (lf 8265006124671624741008) (lf 128106595147973) (lf 16846250171) (lf 125355869110316)) (node (lf 1044931881915941000) (lf 123709622395033) (lf 3162411) (lf 2031695))) (node (node (lf 95118293049477) (lf 12550824083) (lf 9076870068535266394278) (lf 3441009)) (node (lf 120409073868947) (lf 35738356260897) (lf 7449976937) (lf 1245251)) (node (lf 2751766563) (lf 1925327) (lf 7449862207) (lf 105565599039546)) (node (lf 90673421184014633310388236) (lf 8389369947) (lf 3506487) (lf 90673421184014633310388236))) (node (node (lf 5435957261) (lf 1107989974220161174) (lf 136904835899593) (lf 3441021)) (node (lf 6375612447) (lf 1597507) (lf 2056439) (lf 1597596)) (node (lf 1026915284316102818) (lf 15906611405) (lf 3293443) (lf 123158187999296)) (node (lf 1433647) (lf 6510338139) (lf 3227973) (lf 1433647))))) (node (node (node (node (lf 1335429) (lf 11879702695) (lf 778331) (lf 3342663)) (node (lf 5436088337) (lf 94905178124558541550665770) (lf 1117020815994978472) (lf 3383707)) (node (lf 6375858207) (lf 1630403) (lf 2056403) (lf 15302099044)) (node (lf 30239724216359) (lf 663631) (lf 3547567) (lf 13422362691))) (node (node (lf 73735) (lf 26941055115281) (lf 9445746396616225063072) (lf 3408215)) (node (lf 3691241495) (lf 8389107757) (lf 68726792478821) (lf 12482723847)) (node (lf 106113677910169) (lf 1630279) (lf 2056315) (lf 16644374568)) (node (lf 10920688686960707141640) (lf 1008921229322191048) (lf 3326235) (lf 123158724870216))) (node (node (lf 110512261111941) (lf 864788446912512144) (lf 13134568226422340206628) (lf 3309923)) (node (lf 118757994471560) (lf 106115691405495) (lf 130307497500845) (lf 1884295)) (node (lf 6644097059) (lf 119310502109321) (lf 1711436586065559612) (lf 105565330604086)) (node (lf 10994736881380318601250) (lf 1794139) (lf 3522861) (lf 15436873824))) (node (node (lf 1302673) (lf 1499191) (lf 1908841) (lf 3359091)) (node (lf 121506572230797) (lf 11806208975238779502624) (lf 7315529777) (lf 15033630816)) (node (lf 55528357437477) (lf 5436448837) (lf 141304224751841) (lf 13893058618)) (node (lf 130304007577771) (lf 123709890977949) (lf 3522875) (lf 130304007577771)))) (node (node (node (lf 1335443) (lf 12819226795) (lf 1843297) (lf 3457353)) (node (lf 11879456905) (lf 855786745484361882) (lf 7449960491) (lf 3506559)) (node (lf 10671579287) (lf 5167980613) (lf 1126035161941164210) (lf 94569274638376)) (node (lf 100617059377319) (lf 1712335) (lf 3326217) (lf 15033172035))) (node (node (lf 1122439) (lf 4362477609) (lf 13060772240729089523746) (lf 3359067)) (node (lf 100615985504407) (lf 35738356244511) (lf 7315693613) (lf 1597447)) (node (lf 123705863938201) (lf 1646665) (lf 8389615675) (lf 105564659515436)) (node (lf 10920940892388331913224) (lf 761925) (lf 3309863) (lf 138551887888456))) (node (node (lf 110512261243017) (lf 417827) (lf 1062977070778040484) (lf 3424613)) (node (lf 155037179559963) (lf 106115691372703) (lf 1957999) (lf 16912539772)) (node (lf 15235063971) (lf 8560262142083443769480) (lf 141304224653533) (lf 12214460470)) (node (lf 102816082649251) (lf 14967087323) (lf 3473717) (lf 16644866148))) (node (node (lf 1433735) (lf 1396146124410372118) (lf 7047028777) (lf 3252619)) (node (lf 990879889489084556) (lf 141300197744801) (lf 1657385143260282928) (lf 16912679036)) (node (lf 125905424130211) (lf 7315628109) (lf 141304157634784) (lf 16644522042)) (node (lf 130304007577765) (lf 139103322218653) (lf 3375425) (lf 130304007577765)))) (node (node (node (lf 9463472261) (lf 16040583343) (lf 1585320401457348640) (lf 3244363)) (node (lf 14027202705) (lf 1126002723126591642) (lf 15906726059) (lf 1277959)) (node (lf 1318945) (lf 11953940561512800755778) (lf 141303956300009) (lf 11274838056)) (node (lf 127005875298467) (lf 1712209) (lf 3244303) (lf 1884227))) (node (node (lf 1122313) (lf 106114751783085) (lf 15772475619) (lf 3375457)) (node (lf 119307817394327) (lf 4362592311) (lf 68726792429613) (lf 13422878792)) (node (lf 106113677861009) (lf 12101532530700077023300) (lf 16980599019) (lf 11543371820)) (node (lf 8560081976655523119240) (lf 22951804950) (lf 3424553) (lf 15302516836))) (node (node (lf 86321394720901) (lf 12282388643) (lf 1062977070777794724) (lf 3178861)) (node (lf 120409073885339) (lf 864796144030826654) (lf 131407344877774) (lf 12215058486)) (node (lf 8338730055520019054755) (lf 1794253) (lf 140754468831452) (lf 15436529718)) (node (lf 1417261) (lf 9224371956933029675162) (lf 3408183) (lf 16913465468))) (node (node (lf 927837191354318982) (lf 105015642742935) (lf 136904835915977) (lf 3375485)) (node (lf 2214846491) (lf 140750441922720) (lf 1007667) (lf 12483526714)) (node (lf 125905424130181) (lf 14832738501) (lf 3195139) (lf 109964048269376)) (node (lf 1062946280693907596) (lf 1135030266232520860) (lf 3506497) (lf 1062946280693907596)))) (node (node (node (lf 13221601413) (lf 35737416622121) (lf 141302345474257) (lf 3391829)) (node (lf 14161207443) (lf 68723570860077) (lf 1941613) (lf 11543085063)) (node (lf 1297089471455674384) (lf 1026932878649893058) (lf 140754200477928) (lf 13892911144)) (node (lf 8486322024707295297670) (lf 5436416017) (lf 3326231) (lf 16912449603))) (node (node (lf 84122371432581) (lf 106114751766673) (lf 59930162520133) (lf 3490145)) (node (lf 972865490711134344) (lf 4228341807) (lf 130307900350637) (lf 15033491552)) (node (lf 1335331) (lf 110514274869385) (lf 16846119099) (lf 15436447788)) (node (lf 1400875) (lf 136904298930329) (lf 3244331) (lf 2031823))) (node (node (lf 112710479093893) (lf 837769598262853778) (lf 8781695141208057757862) (lf 3457393)) (node (lf 981871590655615122) (lf 35738356162593) (lf 7449976913) (lf 1597592)) (node (lf 55528088969251) (lf 1794243) (lf 210014909087838) (lf 12482797626)) (node (lf 90673421238057828838834188) (lf 6510321741) (lf 3522871) (lf 90673421238057828838834188))) (node (node (lf 2214731785) (lf 1107986125593821334) (lf 136904835899561) (lf 3473789)) (node (lf 2080595991) (lf 565315) (lf 2023651) (lf 13423050824)) (node (lf 1026915284316102788) (lf 14832738445) (lf 3326211) (lf 125357211287616)) (node (lf 3288719403) (lf 6510338139) (lf 3342661) (lf 3288719403))))))
set_option maxRecDepth 524288 in
private def p2376024 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x10bc30b866f0c8925ce33e854492e31a0c14485e78bf6179a4b7c2890b92178634385e090c7024c431496d89f2111a406c68710191926000842f0afe17b4324496b83960a424b4c53d052116960678579800215e42d2437f86fa0dfc0fb48fd84c623f4063496791d603024b2c04f018d258e12a89618a7a0734148495f8da605a4374495d853a1bda204c409080e20d24acc95900c9256e20a833107650476032811d12b3164c33985a892af05d422b495580d2019c16c495387260e3c21249518a52151a14ac0a5006e02fa147c2950a120a3a4a7c1690e7925361be83f2929710043b4494980b203a2192c3050649251e01b80c2928b01740b981f888a305d42188450912309f413d80af112124f6193893c928724a405145cd8a5217324a0c12d02760fda49fc2cf059a01da49ec30d069124ee0b581650e45235e125880a90b3090442c48c3809202621fcc43108b50fde1fc835707ed011e02388d68b9b17344618546927305b40e581f2926f072c0ab493581aa03b2499c04d03750ff61fe83b2926314a42b1492f80b204ac07945fd8cde17f2496c04f03751636337858c92570f04241804f06a118a619b83b30c4a18222c2c5850c5124a607680e907a20dfc1f9461b8c360d4a493c5710a4124960b4846b035d218613f827d042621820bfc53d02fd21fe14e887e8a9313dc27c854912471944223434d8782120c027834c92430eec292491d806e247248fc24b11b924760c081ac9237151441284f2923311fc229486f847e08dc03b465190de194248bc4ab0a8916562ca8064922b11dc28e4913899223b2488c19304f5243e27e890d8ad2147a2dbc6710b6d242e1bd845492130aac13e4907873a106a482c61706a523d629b850509fa116c47a84609207120c480c3c10a4523fe1898469089523f601b81ae91d7026c47548fb877e148247cc5690aad23de09680f291eb085426c48f385120784155821b05e523c6096855711df0e0407948ed80c207ea475c10f01c123a618e845291cf133c193846491c70a6c47148e5839a07e2471c24d1015203e0bb81b9089e114c1bc801b064104a6094880e913314bc15e88990a890be6034823f05b20be2470c029005609ba46fc44709ea1512420c4f7108120b612582a110591896343862482ff0954163829282fb05f4003817e91bb0a9c13248db87a6037a46cc47f11af05dc0dc48d5812601da469c0af00ed234615b82e2902320442f048cf9006231a342c6850d0e1722309c4990a1d15d62ba861306a5233620085649197093414c826491930cb423d832a918f14a42a248c590061512461c6710cf9230624984d9042e08441484081810201fc17448bf8a6a0a1a45ec4f70ac522ee27a84f708921fbc13248b982d21f3a45bc12d025e1df245ac215041606ea459c67d0c4319c431048b1857a09b2457c8a900ee22b606882d3052522a60e488a8915708e417982130375185630a835291530b4414848a783960a5a43ac25501a20b4c43a45818b3e0d4c2c0861a90d30b2443448a58802158a445c293052e043444548a3846a01da2c4c5ef0a6a10042c486850ac522860c782d104f1227e2418846913b11ec3e9489b85420a6439648998ac6207c33b48978802106244ac1bb029606f2449c2c704f922460c78076911f144c291488d85420a8c3a1488b841e01da43ec03510f92226218844c910f13142274885832606e2421c3bf1085220e42e834d069e0c641d448818a5212dc2a2487f8a5e151a43ec52310f7144419648798a221f5243bc4ff089d21d613e887389fa0a4a438c4b310b7078442d854490df198433f486d8316095c13f486b860a0c1c1a64869859601da433c6510cc2188a42fc85f059a2196281828090c70824430c10d00ed217e166827890bb0e3c1c8834e90b719fc2e2c6610b89216611c807690af13cc22588558cb6193633d864c90a70d3c1a68371064916162c2863a90a3144439245838c9a160c2f882e88b4719d42d145c38cf6170a413c47b09061f4a30fc8270c3d213e29d884d898a1542425c5cb0be1212632685830cb613ca423c3c10a4921161e083bd0f91210e2b385248c9f19c432747618ec21aa400a48418bbe0b8a41fc5130a4120f628884710a3920ee2af8839903e18da41bc2bd0ac520d603283530b2a19d430a483384f609fc08980b28bab17542c485ef05c920c628884710a3d20be3ff82ea905b0adc3fcc7f905c520ae2fb863f8c8218fa414c4170cf319e4413c67b0c7120963fe865a9027207c32c45df8ac2204c34245878b0e177a411c47f089d2086325881f8d0e1a1240ec43108b9206e34585d98ce2176240cc3b5102f1a2c40ac6710c51204e34385ee8ba7161c2e9466789f6151c33388118d0e19da407c13900ed203633384fa8b3301942c08598901705941324809854e201e0b58264900b05a413248038fca19f2400c2e50fff17c43fec67b0cf11fee1d5850e8ff309ac3fbc5ef0feb1a1c2ea47f3800201942bb86750b2915ee00085798af615e23f8c4470fdf173c3f6c6610ca117e62c385f88fd719ec30f47e9862a1f9e00083530af219bc30b47e58b0a17323f1c52f0a891f8606b82968b9719ec2e54133851607da092c133024a01da3efc7630ed61f7618983b086c30d8400a47db89f209aa201c0a708060ed23ecc22d05c5) (q (ReplayFast.packedGroup 6 0xec2518c387071a13aa0afc42d02bd28be2188473089d056e0ad8185035128b602e8022945706bc0a081ac9437286c22e4a29831206b2501c9ef140612b42fd4a278f86004c00480110ce12896158822f05320b8a4c4c5390a6e1b940048988944708a4117872e94431d2c482415f82be111a50fc57b13952876299856293131b9429b85391311286e0c08159035126be27989af0742165250cca0704a21d2250bc3db082d28561c3838d09e10c26184830b0a1d284e1cd83df0829284610f82ad05c5283e2628554941b0f6c1ff83cc941703ec07e856294130e341c5855e940f0c0c40649eb8a6a10144f549af89e613b41cd89ae940b14d415f84d30ac1280e4f7844b062a17ea4fdc71f13f52806267845c93ff18c434549fd881e0f124fdc0090026004432249f9937e13c24fbc3bb135527d61dd891493e710042af49f1883213942b249ef894210ac22349ed89a2128427649eb8582158a4f4c20303110c6618c84730899279e1cb838293cb111c0d4842903021172033c07100ce091a4f1c81309d9278629b84bd0aa9277e28a87d293bb212c13249db85f60bdc167886e93b31d8c4ebc4770ed92756289851e933f1dec4cf49838012260a4a7c165129d274e1ed883493a30c9c267845a939f17bc40f8564939b11c43b649cb85720aec2be49c98c9a182a4e3c4ad09e5271629a82b11149270e0b3844693831d440098009002219aa4dfc63f0cc526f6109819c937710c4238844e9373116c230821509b126ce14c822f136526de40b83b290af08a4257839d10ad26d61ed83df0c3526ce46585cb0be20ac4171485589e6215447f49b189a615f24d7c4d10bf526b6218860f0c6613cc278849f099e113422d830d064e0cda4d5c4770a4526a62be86030651269e00e80f2930b00244c249a588ee11724d1c5390aa525f6004897c93171efc3a0898f131526861ff84051069267e0098011001219a24cec18709a609ac4cdc81b0ac126662e585f111a1261e3b38986932f17c42e5880a932b08bc1714993895e23fa4c3c98f130d26461cd88348b83123c0e2c0010b8207124c7c5530aae14dc29c84c9001124562888914931b14d4452498b8aa6155c29b8539099225f24c4c013002219ba4c3c5530aae14dc29c84c9130b004c00887609307004c008865e930310a4406497f879616924bec013002219b24bdc5690ace1df24bcc22909e5258627985b70cb9232623884311183114c2278379064107060e088be90fb0bdc17d820910f70b64439c06704851e8638e87170fe5026e087809b01691e7602c81f28f2b0b1c3cc82f3046e21bc05787948f3308ec179479584aa09e413e84fd0a2a0a440e5819c8f23072c4b480128f1b09744b08010874b0e9404c43d78a7e0f5a3c4c28b05da07da1afc25d04b60d7a3bac1ed03d6008a3a5c24f0af51a7629f869d05251cce06882d3051d010602080988e3308dc11f86c28dfb140c43946df89561c8a361c86900ee034414746b784b60a5a359c0b501791ac637881690e0d1abe125826c8d43092c135445f88be13fc231469d81ba0d7a34cc40112611a560e481cb0c3201da343c39110f9005635f80148ce31b3c338466f8d2a19ba336c6cb0cd919ae352866a8cd31ab433446618d8e198232fc6990cbd191e36186468c8b1a7432246418d42190231ac6b70c6919ee1c888c886cb1aec1b245ed804a17b2183c035060d0bf635882fc8ceb085c4604673872221ea196c39106590cae1c8832a8c331aec30c432987120c0419443658d660d92009c01306c900260048364802300441b240158f220052338c7a1002919be36f80148cdb1e7400a466b8e960052334c775002919863cc80148cbf1bf400a46478f2a0052322c7190029190639980148c6b1e2400a46198f1a00522f6c6af00290d7e1af8014860f0c1c00a42fd85fa0052184c30900290c16182801486170c2c00a457f8bda15fa2f5c5ed0bd516c62f685b08b4f17b42d3459f8bda167a2c7c5ed0b1d0d4e31a8352800318d400046058c6a181230ac66f0c3116b633785ac8b3b19bc2ce46038cde180a2fdc6750c2915de33a857680cb19cc03245bd8ce616f22d0c6730b4116ee2fd85ba8b8f17ec2e346318ce218c2306c6710c1918be33d862e8b2719ec2c945978c82165a315c6410c55184632086108c67198432f460f8cc2183a1e6c687079913ee33684fa8c6319ac27d462f8cd213ea217c647085d1866322842e879b18bc1e645978c660f322c9c63107990d4e30c835280cb164c032457d8b2e0192000c57d000115fe2bf80009183124c26c480f8012203a17cc06705f122be12a88ae90d70e54460485390d6214a478c3f111e121f6183887c88a311d422848e589822392464c307119122a612a88a89143095445048b184a222c20c4c02b031102a601480a8885f0c0c217431785fe0c5a01ec027007900ee013803a865300b4194487b860e21ea190c30506410146017805087530e3c1d443a7871e0e9a059c031016502d601880b4833b00cc0ce419b8066066a0cfc033033d0eb618483ac863f0c1418f4323860a0c8a26bc39509ad13661ca84d889b70e5426d440d87261032205c39308150cb6183832c86570c1c195497787260e3c4bb45778aee00022f1c5e30cf61a224bbc4230f6525d627584f309a208c441a461786a6) (ReplayFast.packedGroup 6 0x131422143fd893e12944dd81750e590dae3b68769073a0cbc3af87650aea17ec32b894b0ed610c435486a70eca0dac2ca811b083218dc3fa881f07fa0cac230436b8572134c11185650d221a342fc863305c613bc15084ba80771474188851b15020f143ae87690d4e1d7c3b28a8d06d6046408d86d907821d8c1ce830f139a15f42ca858d0b4600ec44b85fa939b0ae4269822314861592187c3df061e284c30fc61f0761225e29983db082a18dc0668a0c80770e7429884d113e61a3c34686110c6613c444b822f00760ce21b5c36b11fb0e742ac460d8c1a0ca23eec5311439183630386030b32272c269856486d7106431b86430c7a1fd4312881f0b7618cc1b584cf0eda18340c083fd0e2608bc0d484f302b2127c4dd81690ed5183622f832707650ff60c081930e8a0adc45e826a86d7106432185f9087e18f4319863b0c1a18dc40f83fd0aca13c415b82bb043608bc3a2871311fa00dc1b585598fba1d8a1b5c4f1045e1c4c27586a70ebe1d9419c830d06d615643b584a1106a255e29989f291fb06ec0c9876c912f13c41178713061a0c4c3b5855989e213ac116849f12ae1cb2221c175137510fe15c822305d10c465428523062227621fec3a113990c4654083c50eba2a1429184670ed20e743b6847108f21dac389822f08020c4408d80390832190c31d863d0b76183431981af0672110c279431195021da41e2875d150a148c23388970eda11c43b584790e26100418884d1045e0e7415c82bb0d4e1d7c3b283fd0c72196c20a84f3095a274a1fec3c50eba1a9c44b876513962a043b48a850a46119c3b684710ed611e4389855908020c44268822f073a0ae415d875f0b96193447e84f3095a20d421f89f9083218dc32186250b7605a422481af06660ff24fcc3c50eba2a14291876d08f21c4c238876b112e1a9c3af82dd02d211063a58264887f16b4216843f088206240d485b30b721894308863f0672106401b8117076a1b6405280c491fb0f143ae86a7112e1d944e5859d15021da42ac84010576196431280a907690c46117839d05720aec353875f0eca29dc47e89cd0cb619344f984f50a6214cc41a84ad0621273608d823313f2106247ec68f0d1a18fc319841905be13c244bca850a462734542852314a20f143ae822f15022a1429187690eda11dc3b1839d11fa0ba42fb863f112d2876299883491fb1d941e2875d15021da408c8a850a4623f454184d30d4e046c3b684770ec60e74268822f08ce1d7c54384f3095a2872547c53311492a1e1e2875d15021da408c86a70eca046c1ce875f0cb6198c326863f080210541ec88a50a4e13d42998555106a127c188c311088923f611786910bf216ec17482e30db2045c23388fc8ab32a041e2875d150a148c23382b70eda11c423b84790e2608bc2ac86910b0e2a3c05286ae8ab308bc3b48763073a1dac15b86a70ebe1d9454384d309a215642ed87f50c6617bc27982e9095a046408d8a1d9342287441a4559873a0adc45284d109a608bc15b86a70ebe1d9427b85590a6609b40528a8f0c86199420c84f30232046c2568834951f17e417486d91517045c0604a87856e2a0e4a5856494ff10dc2874991874226421dcc327077129f61ed83df0fcd29ee01083208a3b1474389876d14f3144423c851e8fef0ba43fb86ae905720ac1744a77873a11bc2784999845e26644024985895e13b2402c24b10091bde53c876a8a3b1bdc3b1876d0a2211dc28e87dd87821b6237bca77093e0f143ae822f15021da41ce846f09e61bdc32d89850fd619343b587dd11fe0f640b38987930e1cb253bca7b0ded0f1654183c5139b2a2438943c59506273453e8a830ad22a044ec81a1065e12141e28a7694fb29f43b5856914f129f65458713150e0f043b18a830ad22a043b4839d14fa188c31087ed0c7605a453f84af0e5a261c1ec894b082929f654383c1087a15a43ef83d90dee23c453e8556951b2a044a54a8b95062a2623c876c950f15a45434a7b8ece155c2a883e907e229ea539c13104820bea4c2c9850aa6155c29c8a72930b1d9c1f483f114e6261429b8550950715a45414a878a422a16288876c95071db4288851e95032a043b6486790ce0ec2540c5670a2214841df86d894ff23fc4ec4a7d930e154c29b84ca94f714dc4c24a7990621db253bc5110a4129d60b8817906c129ce3b384bd09862612538c43108c129be21885a694db18c433e42b5856a29ae08c82e494d3045c0634a67853a1d72530c20d14c12996531867112d7096c4b54a6384ba03541494a6182a2075252fc24b056e09b2449c2551125027604e80b4947b13dc2b048d3927e09ec13e819911a512a62548a3c94bb095c12c8304905f20bc2a54a5b8a520f841ce8401107529662af8a57902613aa52ac8c714a720942764a51939a1daa527c63309e5291e52384b7149b1fb433f8544949712ac0b4854510060992524c625103e0ecc4e8855e948f12dc4e145a78a22118422d8215842a066a245c2870512122c06785a70c3529061ee8a410a8d248623e8920948b12cc114891a911f11f41dd888e9487204c278483b90761052520c67d147f18841d84a3d8856270a157c2af05ca03dc1444a3b920a10b42bd4a398d2e1bec41a421f843e0ae41714a378a2a10e40cb845c81ff03fc1444a3587c612c42a14a3385fe))) (q (ReplayFast.packedGroup 6 0x2c062d985ef034e0bac01b8a6891b3010c46c81bd040e067a57fc64b08912bf60e6829695f713042a845d58baa1a82401c8030a951a7625588ba89cf13042ab40dd81ba0974007800506c61a74273829695f3021c04284ee95ef09643364af583261454538404d84820132579c4c503f5184e309846495e30b1c12a827a94af295c2b240478902011a577c481089929c623a8a7095db0b1c17b4aeb8a6e2ba625e855090672abc419436b8862116c4dc835909260daa573c461065700d41954ae584aa063c168827a95c714ec2aa4ae18c7e156233cc529073a100433c4a4f893e293a56fc3f10aad2b7617a82f704722a6a56dc40107652b6613f811304f52b5e294855e95ab0eb42874aaf806200cc13f4245836a2abc1224ad3836a00640dd418b82e606f20bfc4b3118d043e12a82c704fa09ec0c7818b157a08ec12080770d86043c0bf81d4904b12ac1f084ed104a150a568c31707612b3e0bb81bc959b0dd41d444df87c21004294867d0c761a2c2a1841509be27ca565c5110f012b2615e898c958f14443ab49ff8a6a271412889fe958b0de41924ac3899e117a560c781045a1cfa55fc77f045a1cf255eca9b05e52aee17982191535220633e8880957325ec3e544e7841e0752272c5290802139c4f984e509c219e2273c6890d1e1ff431f854309ce105255bc5230a3e0eec2b84ab5809e06f2026c04d037907fe08d82df050e050c0ff87f2956701440624ab184ae0c1a557c1b5011e06e2556c25904f6085c13f809f11fa184e30984d8955710c40bb816f060e11821a1c3430655260e38189829553155c2aa851b11e9187e30f8414954f0a8c4ca48658a2211e4291427990ca09e246ac7bf097a130c4be410982122352513c53b0a7e289a552c20f0426055a551c07300ea0b62485c3811215097e009825e86cb1cac0b2871084bf0044004836504be0c22550c39d082928ee2158a3a8503090411c893f00ee02bc14048d38a2a234a54fc0c70216030a54ec16908952a6e0988a9a8edf00ec3b74a9b824601da544c12d05f52a16041807f08312876125826493c718941da49d78956231a4e4c56d026a0bea4cdc187030a1fca4a5c5631072105a3b1c9e30ac1068e12585f90ba6161c0d182e28d53118422d8181099e266c350403b80761d8c4eb86d900761d8c542890080771b64354803b0e251f7e4e483368ecb026c076403b80762a22198c47f0a4500ee197833100761dc41df876907c228744a587df076211fc18682a30eba0a9c4ae872d025a08ec0ba87990eca114c1098431086a067a4a5c03b0ee20efc3b483e1129614a430e8621103e19f431d855f0a86137c54d4a8995122a14291494b877e252a54dc76900761dc44a583e108291f7e01d8771077e1f7c3b441a384d6068c13244118a52175c2ec87fd0d16151c2088930950f1fac1d846a98d521b623b5c2ab022e0bca354c1a1065e0cc4354832b0eda144454c876b153a2a1c54d8520950f1db4198832f03421aa41958a990ed61da401d8a870ee12a763b5803b0ee20efc5438768953715b43ae83310e8a00ec3b8852909560a8c11785450ffe234254cc51108e210c423085a7000e052c4604a978a2211c42914a9582360baa549c3130c51274e01b811701791bde4e9841486631b6428983310a4200ec3b883c1077e1d8c3b48a870ded1f7e1f087de92db12ac0b489250b6a172c326896d04c9168e0988123127e168a548c513151b11fc28f4a87862611a419784ab087a0f843ef86230c421fb433e8445150713d42a14a818c9e19f446348bb82d2112c45d8a4c94f711ac0b481a886630cc436c4a5185720aec41a4a43894614ac2a24a4189a6134441a48299052151a4ecc5d304c923f621b84d88043006c01081b88ecb11fc0ba81b488c711e423144a7894e231a353c61106710cc63b689d90ada1d7428983bf0a4623f43b1846700761dc429482a30d4e1d7c3b2847108f21dac38984ab045e231c52a891b0cee134c268839f0732189440f840912620aec41a83b3066229024ecc51300761dc43b489d90782146c3b183e1129614a41ce84150c6e18e43f5876d0fbe10c45244a1d8ed20f844a585290a8e19dc33e86810c4a18844fcc63f12b60ec24ecc5130a461da401d87710eda11dc23887630ed60e7425589d9129627de1f086798a8619e420a49d9807614a43b849d38b0a0eca47ec51313ee1db244bc40f0ae1200623e83bb0a45195e46382b71001168e43782f48b1b0c8426183770aaa14142274575886a114c22784c3064115661ce84188a3b15944098a7689c7189440a86370d1627c21b7c5f30c76197434582e90aca229408c811b09a613442998835135e26441b784148887177431583b487fb098c0d743c584f609fc15580a5103215921b5c9bb062329ec226406580ca164402a403b878a1d745408769062200ec1fe844306d60aec2028119097623f420c44bb8c6e190c40f85f90aca138c17444439502252c1888a810ed20c3c2ac43fd8a3a0c4428d8a81078a1d74542876907fe23f422183fd0c6d1296186844c88870f6c20a43fd87fe14cc312881f076a229405282ab056e1db43a28a490a1609f21b5c3110ab200ec28e83110a362a041e2875d150a1da42a0839d08d211bc3b5876d0e260dac29884d107fa110c396822d09de196440f89f28887) (q (ReplayFast.packedGroup 6 0x1c640ca89c9058e1e441bf80f29393072c0f8800d000e229c5a28583036e1c6455b8529032a03cc1bf879110d201e45988a3113921c9a598c9c90f9d28c615587db13921d623edc24b08d603cc1ec81f302b207dc24f8543169e19f42eb865b0d12193c5188b2b16920bfc3ed826d0ac604144cd4ab7832a003400381cb03e21c6445385830a82209407949a58a2226924f3c3e10a8520961bf83f2832b003400388a703961c640db81f1168a06542c18135025a2a6c164821912d6133c29386e70da61ba423583e109ca209243cc5830a8221e40f8858302b2019c0f7849f156e279c3bb852911fe193c33e854307b20f8445b80f2956f1b6c4f3c46b03960a8c5a582ab12d6149c2a28a4b0cfa13e43278b4890f311dc55b406783e2160c03381cb029e07dc10d876316a6184a3b1c46b095614f44b1849d0556133c29487628c272d6c51b452b839607c40fb800d000e229c5988790864712ac293852d0a560a441558b4b0d561de43b987e680cf072c00681f103ee1c640b680670436001c4538b45029e05642c18b3112d61e44294853d16a6117423b832308ce184c12587470e9a1f7e189869c8c2712ac52582a30eee23fc327867d0cba150c27983d913cd160e0068007114e072c0f88b450c262ce43e887d716a224e40f9872902b2052c0a7858310f211ac24f86ef025a272417987cb0cea1f5422e846508ee0c9c3d7831311fe0e743ef4b578a262bc22c1c00d000e229c3098b390faa096c0e58b5716ba0a440068007114e184c59c81f116a207cc0a7814b02b224e45a287d7093e21ac288811705561ca43c2822f0fa2117423b87af0b0623fa5aec1cb001a001c4538613167207c45a881f3029e052c3eb8b5906fe004c24987d50a2211745adc46508ee0caa5acc1f101e52d5e0e581f116a219ec1bf8b5701e5108e1df842296af07c40068007114e184c59c81cb16a207cc33d837f01e20a3406880c912721ca43c2814b02b22d143e8849f0dde045c117846b0f3e1f0409f800d125e04bc03b87cb03fa086426784ed0cb2199432d897d0bf216ec3268a0305d206a42d582b703112d46003800d114e072c0f88b450c262ce424f825b0e3207bc5a88729047a0344147829710c619ec5aac37d01dd2d463c2821b0fa211ac0e5825b02d22d445aa81a90302055c21c87d496ab05a42d985b50fea193422387d50852055c0c081970d421d6a5a8c1cb04b60aac4b5850502ae0adc3ad81970fa9184e5a887d503e2072c0fc8b510fae003400388a703ee053c0a5825b001e14443098b3b88ee117410583ad0a1e14f426c461396a21f5c28881f1039607e40b6800d03ee1c640a7814b0c26025c123820b1675184e0f881cb001a001c4538b45064607dc30983830f22218c079461396a207c40e581f9001a001c45386ef0fae14440fb8719029e052c309896b0f2214f41f6857116a61194594852096a7082c26c461396a207c40e581f9001a001c45381f70fae053c0a5825b001e082428883ad0656184a5a8c53b0aaa072c00681f103ee1c6429d81f904b60a4410482970222053c00388a7001e0fbc2a882d70ae6144c56a4a33946615da5a7c7fd0a862d361ec80f296970a8c23589950be219343fe88de91470a8c3a341f1801a001c453806103e21e420dbc18d036d08f60068939047a228a5a4c1f703e6127c0ac8446968f1f3c25587d686970d441a5847706592d160b88b3703f12d0e151854b0d06174c132824b0a921d525a0c11110c6082403b808f018d2cfe1178720967b2cb42348722966f12fc59b4b3b865611920f8c1cb001a001c453825b00c20164009886908761adc29e8111115e0b5c552821703e2127259cc4c90982004a59bc4c700252cd64528752966308245984b338e4a11ac3e64b318e320b5a597c6b700252cb6235846f0f512cae255844a832b052c0a881950f3a1b0a4eec24b13ba2342594c3c10655212e171884b10092c9e2a8837d0aa52c9615e826a9647131429c8554914f035c29f835f114d2c8629d89e10aaa130c4e04b1f8b56062224dc18d08f6055c0da845d0472126c26c4b1d85920a3a58dc31310ad2c6603081f691031f944404b17896e059c42d42058ac608142af4b158b7606ba589c2a712b51ade29e86b6962314fc587c0d7052525a624b8968961b015c0794b0b87d2154a584c2b70ea92c1e0ae857a8b1f0ca401e858f0c0d256607c8187126f256408f41b784b610e40b68936811b02340db4b058b0e1952500c18114012ab606b80f087af035c1eb4aab809202f21b5c51106d522ee15188ba92db11ac4b6485782ce215a06ec00b01b9299e1c8839508bd256e1f085290a8e19dc40f89f30c4a10041d9867d0c420ec4340863f12b6229410283b502060e340148417082a021c4d4436f88020dba4baca3112e9215e23788568d3b0a8c34e4a418a2a2ab22c6c58d064528e61c68a4093230e1c4c8499b8056266a204c38b081126861c589a08aeb001c2ba48618e0228e23d0c69b0f411e4612d8790901f2abc4304047808e203a513c4751555037629f80dc88c714442314a0d8546299a4bec53314190c66218831886871efc4be4035806a0d0a33dc53d144d19ce01a867a884b00d4339432d806a0cb2156c2e305d60ab408d857c874b01641d2440d82a206721e7c425079e1032581c5991369) (ReplayFast.packedGroup 6 0x147a21ac22f03420d6c1ae835504ce0adc3dd824508ce11c423b87b70f4a05a442582a305321f0c3b789830a760d042a887b3093e0e7442a4247877e091a1fcc8a509ea0ebc22443a585560b8a1bcc11b0b310dd60f4829686a309445924325880222943b58416848f04ec4a94245872201d41ca851108b6299c21c819a835705a40d541d38546231a0aac04f10b9053e1c883950a220fe20a6c24b056e09aa08ac22502ca076a048c8d10ffe231a01ac03506a2024400687bb0f0215a4123409186a200d43dd808d0a26140427f82db04b60534048816f03e22a9426184bd05ae004c08a83e907ad05360ab853b04b61bf414880d7029a05440e981cf00262c9c28b82448123055c04684250a760d04003814f0aaa154c28b8519093e0b6c04883a50f990246562834910a60244566414f82aa055c046851309fe0b6c29d834104b6001c1f883e9064a004c0e986b7093a034424f82d700d22a945668159029e121c49586ea83e310d40f8408d8f7602321a0c56707de154a0aac21709b5023612d853b05b602341a0843b0a1e0d8c24d414f85b61cf455f875505422772046c1570a76096c1ab8b2707e2159c2aa849f09860e041bc83750936143c0a9814f02aa0a4414b80d105b6023424387cc811b0034241892b01e604f4431808c8937003c1d6448785b60e9639f8ac10f8e1eac0b588ff070711a41ce88488683055c29d825b0026035c1f482970aaa05440e7834109950d4601a87d4868305bc23f8244848f29cc4348adc83e305bc41141958a2210e412d853b0a1e14ec12d8194806b00d42888439031a11e4230845d14ce096c00781f10a761a1c2878b2910660656435819483e30634288843908f211840f881f90a4508f656c8ae500ed07e61dd832a83e300d42b88a7883df23fc234864f0cba0e7427540358a2211e42918439031a118422e8a6704b6003419580350936225445a814d04821b0a0cac43904b6141c2aa83d107e2004c0e986b7093a135414880d105ad055e0338109839607bc0f88195048e055c155896b09fa0a3c12d810906fa08f40fc4109855600340798109040e09ea123c1cb03e207bc0ab82ab12d613f412d81f3047b052c13d415783e2072c0f78733047a06541ac8583001a001c4538b4509ae091c1a0872502ae1e021a0c20b0e49091e163824683df06541ac800d039607c40f7871906fe135c1238869067b04c40794247839607c4006871903e6052c55d41ef832a00340e581f103de091c19e8863068205b411e81f901a22d521a0c1ef0e490cf649c8724848f07bc0e581f1051e034411e872483df003400388a7039607c45a2820b0f02160c00681f1000e229c0e58b4503422ccc0ab8b0909560d020abc15709561f320cac00d000e229c0e581f100261e4421d853d032a07dc24e820909b606540e5800d000e229c00986b701a207bc295419583e2072c0068007114e004c35b80d1047a091c19e8715032a1c9219ec247067a019c3c0433d801a001c45381f103961e441558583168a1c640ca82c710d21f3409880790eae14a43ed4247801a001c453801303e2072c35b80d1047a091c0338724848f160c0068007114e127c0f881cb0f220aac5a2806702ae082e0b487cc82af2d2c3e6406783de065421c8583001a001c45381cb03e22d1412d820b00ce05640b4877f0eaa0a8c1258b090679019e10581ef001a001c45381cb03e22d142c181570546019c3aa824b04ca1f942f98b09154d019e09f825b0396003400388a703e22d142c1819503de082c0ab824700ce127c1a2c46b06832d0c1d788ba8647173c3f287ed0cfa237a033c51103e2072c0fc814b00cd091e15187cf0eb211ac34e824b062a0c8c5254157841606540068007114e072c0f88b450efe055c10d81f306821e0a0abc00d000e229c0e581f1168a06543bf820b0b0612ac0db84390a82096c3c1834103e607e40ab8ac50302081c53d82470b6a024c04780970c9a03cc47f837d07e61ddc1dd847706a10d060a581950a2221e2105c195036e07bc0068007114e072c0f88b450b061c5438881b7027e1b7c105433d83e6055c10d81810ff1082e12582a30a520adc32b88c70cee1a0c3fa881f0bf209ac2b08a0b05c6080c11987a083df06dc21c800d000e229c12d800f032e14541a283a503de2cec39341ef874a072c0068345000e229c0f88b450872065c0ca81b70b0607bc3bf87cf134a184c1058b530f8a091c1ac83bb011e025c192834a83df160c0068007114e072c0f8825b0872065c0ab8515068a07bc03383a5043606543b1801316a628dc232833d06820e0c1f687830c261f221d2c487039600341a2825b0872065c0ab81ef000e229c0f88b4502b214540ca81b70b060e94033877f04f60cac1558465099e177e29485df154d184e151895a874b1b7c1d244878396003421c8197000e229c0f88b450a2a06dc2438ae6874b1c8c38a871b05462a0447f4345868a0e9412d84390a2a07c40068007114e003c1d6850f14620a3407843a58396003400388a706fe03945974345839607c40fb8515032e10e42c18541001a001c4538b5906fe2094009853d092622bc51b84650c260d141d24613836e003400388a7039607c45a281f716b20dfc0098493146e10e40cb84870a2a184a518c5151393065c13d419583e2072c0068007114e)))) (q (q (ReplayFast.packedGroup 6 0x95c57b471385321c4a3c8c031006609e22d1c5a30e311e36218817508a51e2e49d894f0e1d065612e8014804300840ca423d804208f20abc02102ad0426010810880cf0084033477b804221623b5c02116711d9e0108b368ec700845a045838042160a3a8c02115790a06010828084bf008412f410f8042043a39cc0211551168e01085a28e67008454d471f8042234a38cc02113b5002601080088023008400847038042263a37ec0210f191b96010886e8d87008438c40138042004a35dc0210f291ae6010893e8d6f0084431469580422242343c02111e919e6010880e8253008409446578042222a30cc021115d17ae010886880ef008403b4125804204922eac7f104c915f63ea82a30f01157e451875a8a9703a407983d301c114ae4468785054e1cba28bc70d05461be2280c553164e15441a083e51306130437943958fda11121c8c4a110690e1623c84710e450da623c84770e350d762e6826486ab0a7452542ef85de09f20aac5370a720d0a0a7c46b088d01d620b8369083101ae158806a80e7095413f406b85320b92010c7bf00421f0c03587b30ace1402035c5170ef600843e1806b072201d4039835d06aa0e5420087bb029e0e14231851108f2116c3db875105ae063421485050a161b940aa87a5063e0e74189861f13fe0f643b3870314c6155414886190996010c3ba44438802110a0aac06b09060f040aa451780421f0c2b4850180d629e43dd44eb8ad2154226dc56109c21112208c2a10fb10e962f582a883e315fc303419f825a1e62010c7bf0f7600843bd806b14f215b43d98529029e1edc25589e700d611e41ca85110722116c1c287510a5210a433b824b10190086151802080d701ac38f402180420adc0cf402180d61c7c01087bb074a1d4432b85d5095606040f887b6874b1efc1c2c06b0e3e064c23c8a66804300840cfc19f0ea107c623a8a66833f01ac38f8391072a1eec0c984630f7d008608b852900d61c7c03a835504ce0e943d987bf070a15142a3849f095612cc1ec87b70e7225dc0ba847f029e07c41dd8457033e008419043858a5219dc34187f5103e17e42e986a10ac2234450e820304660e121d2c4110d4206043df806b0e3e0e441ca84630f750e163c586b9070a0b9435786a101f205043f943938962152a035c06b0f7d0e3e02e80f086b717e41d2424589661512035c1a10f161ae41c2807500e601ac1ad838f0ea20e4c3d984db0f8615a43bd82d7045e0adc3dd814f048a1edc233851b10960a643b7853b14c602d41b786e50b6e251c49244db8f7606841c7824508ee1e940a787b709560e4c3d984b58a520e7420089f687270e3c3a8824b00d6159c2b687c30ef614a41518a4b09690e3e372851300d60e3c28d83c1077e1e943d9839d08de1e2c35c8391070a0e5420087bb061e053c22d87b7085214140b483130892187c325865307b20f6c1c986250c2218fc0f783b50672106426984d101f2121e54288348727127c25585550f850e3e289806b071e1f0c2b385690a461ecc3bd846709b6100411787b702d20e4c24382ab05621dbc12a827b04fa060405289e316010e4e03585690ef60a643b7853b0ace1ecc26d87b7045e100423382670f161ae41c287bb08ee1e941ce89cd0726106420a82dd023604641ec836f0afa15542db864f0b5a127c21dca7b02be06221c9c06b0ad21dec14c876f04aa08bc28986370c8618942dd8a7b030210ec13f438f8a260d6c035838f05460a74153877b0ede1ce42b6812d11262d5c3d980ad09b61edc25587bb032e186402e80c701e601141ec86790f490e3e2a0851306b601ac1c7839309d61dec2b8822f025e108c1ec89510d0617e42dd8995144a0aac3b7825504f6060453d84b489d701ac2b6895b0f650d6e1aa835b06ba260a26dc14f0f75091e18984ab076222cc2a1406b80d61dec1ad835d06aa091c15586e5130604b417b44b58f76053c3db424780d61dec12387b308021b9425a875109b61e94237839d0f76053c3db83130c3e0f641f087c311f2154c24f8527153a208445244db878220fa25ac06b0ef6099c26d87a5096a211a26dc40106b60d741aa839d0f76053c3db83130c3e0f641f089830f8604b417b85530a762a8a25ac4770f7510ee05283b4848f01ac3bd82470dc910d61508841132e0b8a08ac2a1096a04521e4c5290cb2196c40f87fd0abe0f242a3406b886a08bc3c586b9070a1eec0a787b708d601ac29482a3095625b4525891b09b61d2c04189ca80d71eec1ad835d06aa1f0c21d82ab05620ae415d876f0cf6260c21a875104aa053c3db846b045e1e2c35d86b9070a01cc035835d06aa0d045318293052215443d980c9093e132c34a84eb0b6616dc4be865d135d13ae0a787b7045e0d544928a7b006e06043ba8a6708ee0c7a21dc7c30f76053c3db843506b60d741aa843b0f66136c14c876f130619ec1a044db82d208bc3c586b905c617c42f984d78b9616dc1328a7b049e210424dc57709a62c7a21dc14f0f6e11ac21d8486829f11c40a74487845e0b8c2fa86330be219342e585ef103e1e2c35c838502d227b413284f9117a093c22383ff0afe12b430d443b8f8610d43a88513045e0d541ca829905421dbc39c867b0aa2127c26287b708d605a421d85b70c9e279447f84770f4910ee289822f0cba13cc1ce87a508ee) (q (ReplayFast.packedGroup 6 0x22d4184435b8a7615420ddc401103226320a3c4011252229205cc0b9028e1e0c0a3870b028e1f240c983c3009e11ec0dd814708021b2c0c9851505060c9c1d988150d16137c4e287d70ede095411e848b078a022c26780f30ce610dc407428388c2117c21b8b52828f064c28a8b2908f2216205cc35b05061be4382861316520f0442983c10dfe1c3413383c10de21f6c01d870702d22cb4424831301720aac37d86970e021004117839d0a3a0dbc18789cd0c3e13442db864f07b624140d484490b5a051c0c440b98a76145412a8aaf16520f044b5827d05220a4c05680af0172037c46d830906ae1ce418f877490931c1c58d86f285072ca41e082830e421df419a87cb0fbf1e9c42987c5165a1f7a19ac7a70a2a214c3e28169136600ec12a8335155e0a8416f873a866b05a428a8255155e0b7c39d894f13260aac424865485072ca41e082830e2a0b9c3c2852907c20cd24bac313150d24a6344868f0fd618ac4fc43358eee214c123877e85cf10043bb86ab0ee60e74237830f10a61dfc0b483130c3e0f641ed8739093e07bc47f84d30c96194c32786250c7e19741da855901f225d2141cb2907820a0c07b86130e5103de200871b0d361c5c38e839d06d62734173803b0a6a093414c82b1138a1a44344868f0bce18bc31f8287051212442ac841501ee046c58142e788020e744e6830f0d361c5c38e851504aa14ec55788ad05be1c3c4a782a1045a0aac168807700f20cd417381190b321f74452868f0d1a18fc319841509e213444da436b88ce0dac59e4335880217bc2fb881f0c7e22942b285590a6214cc269833485070a0c484c03b0fb7271434885f914490a0e14182a10546145412a8aaf078210043ed82df0e6a1cc434f8737129e08bc23782ab06de16dc40a83b5014a01cc0c0826303511f6e28a825509160f043d7874302ae24a4338805d01e603a41ec828d007e02f405283b50c4a0e7431b8414851b034428a8255155e186403b828d033209ea245c0b709150a0e28a8255155e0f044ad840112120a0c29d88ad05be1cd4398869f0e6e253c15582d100ee01e4117839d08de0c3c4ca851d139a17bc2fb84d1103e18fc45285590a660cd608c883485bf14ec12a85150c32016409581570a7624bc07483e907e203541d683090fb60022141c4010a2a095455787af0e86055c494867105be17bc31283b5014a0a0c24580bd10ea00fc03b42df82ae1454494867100ba1f04366840104aa2abc10f899505560aec13e827b014a02bc05b818103320ed407980770c5a189c31283d900f216ec3f58637082e16541d88a33082a0b7c0ae83350351242620082550a2a075c1128909129e0aac4c7c2e30bde25de2f8881f0b9622f4405490988021e7c36687c112a617bc2f88625103e172c1da880b014a242445e4953844a100417182eb0556046c13e893f014a278a4a7c53b04aa1454531829304f60a4406b894f14c124a612a80ad01aa028c245892890a711c41b5435b8e161e0c39387c90d921e6c3de835b0b1f1dbc0a2c535049a0a644e286910d1217e42e985e70c5e087c0358265055e051408d87f286b70f0c19787c90f061c9c30987d708021b2c364879b0f7a14ec1ad82a110f215cc3a0880f045e214c30c89630f9e01e4155846b06de16dc40a89250b1e0eca1adc4010c261f5c29d835b0d96254c3a08619125e203c11784370982258c0e682ab093a0b8c26789ce92a71004364879b0f7a08944a980a5076a18b431285f9152a24fa4a9c0050c261f5c29d82550d961454245892b00ae03cc40783e9129f0eb43ed435b928e1d04150835a928f1b2c0ab86190cda04ac02c88b581aa03a21adc515044a251c05280ad076a22d41ad862c928f09543658515091624ac02580bc927f08942e485ef10160b8c49dc24f143d24e629482a307c2151c34185d30cee207c132824f0aee15ec2ca89cb080a24c2495c283115a01da491c0f300460fc418f42838a2a06641688282891704ac33c40ff81fe122a3edc53714fd011e2858193008e1f6a02dc05b01e522560048013112923d621c846491bf127c2628a2309e5217e01f812b017d1f0e457819910bd1ade0c986b714e21f0c13f428183260a02469c193050206ea45dc9230a8922d63ca89c90cd922ce0bc8454915f04dc0938076914f203c385431b86360d0a0b7c17702de19b2443c175110d228e26384bf06852256008866e85670acc11182e29123002400880130c8d222e0cd820d040e084c532805d02f207ca3dbc7070e7a0fa403384c10f6d217613f885d0f2906b603f81ac90f31b2c15082990e8220943b7486f809621a20ffc11903fd21ae025807690d304ac063486394a6151235bc043032609e413f87f90d6e02f2023c475008d217602180c290b3118422f850b04f6085c47e485583020c9c561485385420a643a0884f0edd21262fc8994908f1c5455c87770efe2c6c3974825925e1862339c4650ce611720b1c1630afd208e26083428ee328343c282990ee11d8614c876090430fa41f889c0901f0fa41f88342821f043c0198af08fff12f422a47f98a16064c2308ad30f851fc624f84b3089e05d43a047db83261f0c53847d9831e01da3e1c25915611efe18688888f770044004801300291ede00880090c8d1ece008801300121982191c32304c91e9600986348f2b) (ReplayFast.packedGroup 6 0x1fa4224490981ae278a10ac46108b6052c10a48f5810e24da45ec5050a4e1aa245ac4c10022002431a48a188020f84494869890c311b43ed85d70d121a84430856491370c4c20085530aa20f6424f8929076222941cac62309ea0e523dbc4010f6a1b0407b8145007614ec2a98b270aa21edc442c2a1127d21d635187490e9e1d343aa8613028a11b43ad803b0fb614ec2f885530aa2277441084c10e550dd606a80a301d2141c1ba486d81e615541c0806290d3266c1354861899e21760c0845e908f00e458147e780ba248a3ecc73d06261cd233cc0d514c6175628380a2818b0adc1588744811b0adc3ac4073863a05e4516406d818a0234036807305ab21943c04073811a031403688650f8e1c2406282d50086012404680c500da144c01985d5014a02bc03980768bab144c43680c10cf2096433042d5811a031403685130066030c05780a505aa21a403b42d58a2601ce572803b056206ea036c7c90f0601b4385406f8326145423a8a27110901b604680c50fa61454019819310ba029420081930a2a0ed440a868b138a1dbc12a823d009221a2019c031006601b4037879100e60b5216fc0090641089646585c90fca17842f989f6818b03141128513011a249a062c0c5044a144c046852305be11dc3e342df818a1df411282df0f8d0cd627b84f50ba90b7e1958721066a1c12084c4330939031606282df044a144c0468109152e1dfc3ec89ab0eed1f663c283e10a521aac3bc89750c721a242008a608213031416f878507c214a43558779044a144c200895b141a145c295810912ee02941da8625102a18dc3458a6085bf0894289808d0a46119c06287150d561dcc3bc82df0eba1e0454b84770efe1ddc189839d0fb6182c31c8689067227ac50284010d5b00e408e855885bf03141128513011a148c2a085210d5a1e0454b8477108e0b7c37c476384aa186401f8308881b05a44d942d185ca17bc2f8881f0b9622f413240f78c261f42062c08d044a03142898926818b0894289808d0a4603143928477065603dc37840c5811a089406289090a26148c23b8a9708ce0b441e2c4010e0e1bfc18989e5045e0e74187860b0c72196c30f8339139a10644f683db150a046443042d18a26095455782df129e0aac289852308ee0cac54b8467045e0b4434886890d1e1a342fc862b0c66277445a8859142a299c39a42d188020aac2b284cf0a260954557853b115a0b4403b812b0182031c13b88f507890316289852308ce1b143cb87b9028a08bc200803b04aa14ec3848aaf115a103415582d106de01dc2db881502560ed40528073123a0312112c7c9044a1e0a2c7c3d5075908962ce870b0e4e1b243cd87bd0b1e1c9c3e9808d04aa14ec2008225128e1d04150893f0556298c518866c844b100429d82550d961d8c11285ef0c4a0ed4052885f12550896364879b0f7a099c3ec87e70e8202e4112811b0b96272c40cc74b10151f9e36582de8fb31b2c4ee82df0e811d8e29d82550d9621e4150880f0e82258c0e684c100ba0a5c3b1813289230ac4248476180f218622cfc0d11421089e1138a1e89230a6412685f90ba6179c169c81905c906761ff8a16831f18c42f240b98542276a046c0b90f8e02e43c080b90e12063c05b80af015a00c40528a710782144c0ce80b90f56254c20083b50c4a205431b868b138a1dbc5728077154202341ec8b0d0cc1063e05c878114e2067405c87610e12144c12c827d055609fc0c7800b0782099c539807701ea0b4c01d85350f2e1ee43d5824d053206ec20089c501521a4434489290b3e179c31789b509220a1a3b0c0b90e120674538851310da02e43ec803b0a6a0ac43b086c50f2e1ee41268401138a29ac348868907be0f6c2f3862f050e12440a487e68ec31d8444d8003008621d411a8173031e06ca3ecca7304aa22843ec82d3155e01da53ec2e505c6021410e8936824329cc0904875808629cc05e8121824201da3ecca7310ea1f62539c049025602f2538c0b90fa51f663c887d904f129ae3b68661008614d415880bd022e252a4dec95b0fa9067605c8781017206743e3498f8cee1a0c2f085f913ed067605c819d12a525de12a8073137a09f24a9c7d50afa256a2cec6130fad067605c872501721c2453580b9033a02e41e087d2844b100449f82bb044a17c431382eb076a046c4e5859d015124fe112898e833b0f0c48486c50786144c12a8aaf0a7622b420682d100ee01e415587970f720674200895312ee24fa206c255052209ec106840c94d70a643b782a10172067612a853b115a1f4c39f8513078204244548401155e1eac0ce807704fe029405683b5061224bc31383d907d20fc43f583ad00120ec4287831308661f32533c7db0e7929861028417082a282c529c087023928de16e8416943f2a140d74a11824203a24fcc07f126d27de29a824d053201ac50882af126e0ac404282e290d700bc4354949801603544a4807693cb1bec34b87010dfe1f6c38349e387d203b22a5c54b022203a24eec2a1044a0b8a4edc22505d5273e15d8a6a93932b6c4d4c389135125ae2648ae291b7189445ac30115b52166014802d076d21262b985529033206446547db862619340b487da903307fc171405f80be03ca3edc44912ea10ae215842d14f91dd62b985508917046420b43c585a614ec03b803f0112))) (q (ReplayFast.packedGroup 6 0xb9e1958a98804300ac036802104960adc17387b706f20b5c18043fd8d422b6c42a856485af14ec12e80d514c60a5c0e681c905ae03a4076806107d200421bcc389071a2b6c40b856486030c041fe822f04960adc1bc816908d6054417f830311b62bfa1bcc1570f26191c1bc86370c861fd431285f908060ba408d886887fb1ea43d186b50f0e05a40a84301845e092c15b862908de09c43db830106de046408d85d910d10b9e15b88850f161cc434f87370e7a054615b822f08d614341b785b7102a29ec4928403030e061454287f2804301b4015808d0a7600840ab8a0f05ba0fc41f4815107ae18d423e82e687af097406a8afd00210b9e1838a6f0cc1092619588530f550546197832b10a60ff2010c2b7110a092c3988737045e1cfc288883d0862092417387350bde0ba408b811902360f5c010800f01aa05ec076854f13750086288853b0c82096c010850f134a0eb40a887e087af011443480bf014a110a1bcc53b06f20f642aa838f0992130406b800886f30114534841686bf19343ef42dd8a76283c1f483f100ba05e44728008849308bc15b88850e6e1a7c398846f04e214741ce873f0232046c26984d108e216644d689b50c7a2a8205cc08d00da1bd420080b883d708bc4ee891d086a17c4127874b09a613442e185bf120a071c08a40b9805601b41bc875506be0f5c062853b08d608bc15c82bb0e9e1d24351816901720f641ef83db0aaa127c4d786650cb6198c2dd864d0c7e24944f78486817305a4062853b08d608bc1558a6305720aec3a787490d460b7431b86430c7218f42dd80b90fd6193431989250e5627bc01b8157076219ac186831500ba008c0f5828f05220324124897d132228ec278855b0c5d07ae29d81cd03d620842aa42dd82d2031411782b90e9e1d243518417093a046c16e872b139602e42d688190caa16d423584af08750d7e25286a50e9e1d24351888502d21244395803b02ae14ec117846b0a1a12741ec8555099213044e080d7071e19ac1af8a63052e03b410782d6893b14ec0ab8417093a045c335825d01aa0a5c07681cd1041143631b86430c72207c2fc864d0ac61594174853309a6046c50181190b29127620b8aa1022e1d34205c045018d0de6036849d06f20f5e3ad83e10a520ae415d874f0e921a8c2af8547105219f408d86210b2a24e40ae8a3286f30314155853b06f20f645908a0f13c2035c149828f0a1a096c1eb81d500e2102a1bcc0c5055614ec53182bb087a1d3c3a486a306f218dc3218625076a02a42cd8577027e057433580b90e5620ac50743798572284c20b8aa106f2181c2ff88470c4e0ca456d48478fd62b4240cc5cb1031127624e84a58eb60f8449886890ffa157c4a8449d8e9e1d2435188850e561314248803b0a7615541ec882108660734117849d099e159428e86890e9a1fac23e84a50761124629a856309221a42415c82102f20174472408d811a1e0a3efc169075e28ec224426b947a09aa046c70b011a1c9a173c4010fea189440f86a115b615940c088e680e701140394271845e20ac2ac402b85ce1c1417386f905ce1bc4173806d04e200aa1e2c6f50e1a1bfc15b88a084e32ca41e08709153209c21bcc11906f109c637f870708da0f12015c2e70e1500a6014802b04e11dd6036875885cf01b417387210efa1dd41e08b29108e1f2c3ef87c6908f0f0459487a70ea61c8415b86bd0f62092c48e87c70e762a6459f8b2d0f8a212c0b4831305321da429d815710ce146c2d384290892192c32a87f50bf216ec35786a105d22494053818713f11dd617387c886d70a8c0d142e78eea2ca41e0806d05ce1c5438887250e360adc450872910a61c8c189851106d60e74200861f07b21ce424f8a57099e0fe428d85530a0a149c23288a503021a442c386a087f3116c22f84290302111458286a085cf1dd459483c100da0fe43bc86ab0eee100417387850a520f844948a610c721e043f58a9907620c4c3bf42e78eea0f0403683f916520b9c3c043f996520f0442383f908020adc12586130f6e1e7c3e087af0faa2a6407b846d0fb6175c31385b50d121a8420188a5045e0c3c492818700721f721fcc84716520f0415b83f90a4e14ec452803b0d220a640d143f9856e092c49187b707f21e1c3d187a9165a08bc1b785b7102a29ec56d818503e10fe615b824b0f6e1004596862906020fe23dbc02908862382314c38d045e1472180c30105fe0e7431443f9856e10041fc8861056e10041fc87b70a3608bc1b7851d0bb2133c42e86a087f310043e6820b0fb60c4c117839d06de1a2430f864f07f12186430851b1135248e42987ab07fb0adc125891d08021b143cb87b90e7e283c1ec846f045e0e741b78aa10dee187c2db864306660ff40d148498c261d6a423c40107821d34594884905760ae443a8b0908da1d3c3a486a30fb616d431c865b045e24944f68847154121d6429875681730a842fc85d30172099408d893a90932ca41e084010e9a1d3c3a486a308de08bc3ab836f0a3a214c2db84cf0eaa21d453d851b10b91dd6393808d0f05051620b8a5308290236036808d0f061ef43cd86c90802184c0a288850fae1dbc3ba874083e307c419447758a76212440784c10ee92476150899713b90b5e08682d690cf15442a9849f07b2219c54e47e98aca158420384f50a62) (q (ReplayFast.packedGroup 6 0x1d1c015872b028a1bd40c6875502d603143a68483158e148a0c6c33108fe109443a804f10de220a0a2c3c116521d3443a875501bf05ac062c4af045a0e0c4c9402b80da1bd403680210eea00ac3a3854101be02d433580350076031429a824d166a1a24347862f0c5610a456d8757064e11e4288812b831a118205ac043153e02d406140df80da00843a382d70076031429a8b35080206ec34780a50c7e030c060804f022e15643a6408382ea21da015c7470e9e1d2435183c116521d3420086f5010621d43aa802b07822ca443a85410b060b5c335804300ba2394011875710420c7c264873881071d1c20086f507821d343a787490d4605d40b9816d0eaa19ac16b802b807614d412689c50d1224a4215862e8043008401580df010603d628e87c681cb0a8440540838042037c2a0877d0e4201b43a982b70d7e1af43c787b10056092c48e873b01ea1f140b487c7167e11ac4d987690e0a160c16b8015028a045c09582e90fee17bc2f885f3014e1fd440f864d0b6e053443489250302061401c80830fd21e9c07284cf0a1626920a2c05d01d203cc04d80d707e202fc3dd801911c903d6010877d0e4201b43a982b70496247439d80df098a1f1c288843105ce26ec18c815902e205e44d980150ed20b5c12e853b15c6143c1e883f481bf00843e44095895611ac2a18651153902362008aa080eb0a4406f829680430084046878500da01d41f085290e8e0b0c16287150d561de4200895b09be139407a81450b6e205440f8639076a2b5c3fe826304d2150c26e81a8811b0084200808d00ea0aac0368747057a1d7438a82c3058a00ac3c080950efe0854197846b02d20b1416182bd0eba14ec35587730ef20c041ec83df07b6155424f835f0c4e196c56d89af046226a2180c40105860b1407a81450c4a190c1da8adb0b7609a44d482310351085638a846b0d561dcc3bc8777073a0c4c3ed860b0c721ab419c40958a2201b429d86ab0ef210c41738215064e0ecc37c862514c603d404a83d9060e27842aa825b0986143c14983d5133d085623884310a2208544dc84bd137503d631b814480eb008403a878507c214a4046802b08021a6445084df0d121a3c3bb8621102a1ff431f83b115b6150c20a830d064e12ac1cb877f08fa0d2203ac08d004201b4015840100ea1d1c1fe80a70e2a1aac3b987810a2203d43bb8477042218dc3258301085210c43bf816908d611241d784150742100a180c4770a220c040c086a10bba1764315868b15b627442b2430188ee14444d28461099e0c9c4db856481eb0cbc38a87470d561dcc3bc839d0f020c043bf847108622a6419380f50bb61a343508a010ac90c061ce846f0fb60c4c2eb860b0c721a2419c86af1542284c2b2803901f20c0207ac46f0c1e18cc19b88df0f7d01d6036808d00421c543a380f507fa029c3bb86ab0ee61e0423b82110c6e106403a83a107221a4434785870c561a8456d818713510ff622186ae84231fd4312881f07f903d656586ab0ee61de423785590f0218dc31c87f5103e1f6c35085650efe0604267847110390086036802101ea1ca41f085290e220adc15185470cee1a0c3fa881f0bf2174c0a6856105ca273c50e8203023605043d040f5880203d20feca390fba158207ac08d00421bc4036871101ea046408d8725056e1a6c38b821103fa17742ec863f0d16284c1c841fd8e4a0da428882b70d361c5c38e814d030210fc31b8a1307221a3c3158adb064e26a422f846103fa23f221fc625103e183456d4403942610541cb83910d121a3c3f5862b076224f456d43918aca158c2998a3884230adc34d87170e3a0e7413886910d1e17e431f841114262a8438783d907b60dbc2c38211070b06040a6436f947211a44e6839114ad08462888723070a10c426289e11646117422689fb16a613641bd821084e315942b184d3061e1f7207ac0210056023403687250e220adc07a836904e20f7c1ed836f0bba1fd42ec863f0bde1a2c4f882e886df0adc34d871714be029c1b785ef0bee207c31f856508320e8451c436f85d210fc2718233139109c638882b71296105c27a85350c6e190c31c84bb00761fd440f85f90c9a05342b2841105ca0ba40c084cf0e1e1384131845f05ae111c243872281eb1c4415b869b0e2e156431b86430c7212ec3fa881f0bf2193452f85650ac6104417282e9014a13d4299870f0e26086c119830f02ae0b5c51c864501ea000c16e805d10be01dc39181c9169103de34885870d5d037e08880de81730c4c30f40218802008405c808d00561bec3808697056e1c242888a970a461c1c117846708ee0dbc37f8815080609c2010c401004202e407b808c8a3b144449344a58a6a0d4440d856282a309743fd40f7805615c411782b712a620f407b816910960a8c3cf86cd0f82054224ec7d50afa1f34248c529149500862008020842308440fb4029853214d415b824b123a28944d9899d09a217bc0ae87f50bc2281c01481c5050d039629d81170cae0ba407285f5149e1552243c15705ba0c1a1a5c73f02ae0b743304021811a02e40158021069600ea21dc47712010d2e15b85350ac61a442c388b1014a17e41178a8b05d1008601080b884e30adc138839d06261474187811b0c3e0c061ed8a38812b11c4218883d063a0114444834b08a6153c5668095134d) (ReplayFast.packedGroup 6 0x1b5414c803b0da2058c1ec80f482c714ec2a086d105421b542c186930dba1b8c07a83f107d2037c1eb86d30cde0534001876081eb14ec4548255115a15042c1855501ea1324260813d112a0164556414d845e0ba42f785f10be617dc40f87eb0b6e18fc06182ad0836241c1cd8a390ac214c41d885fb120a162c2fe803d124a0c5a0a2c0210dd904ae583844081eb2524079805d0cdd037e2a085830a760fc41f483d7112a19bc26081cd1289030e29983ff146e158a05dc809096e200a036c479087204aa015c5f90b0e0ba435081190236266a003c00702890086010802b00da1d4c3be80bb0f921f2c07a82a3049614a415b86bd0f1e1ec459487c708f2144435484290862199c27d86310f8a0f741f185d30cfa129c30d8163143902ee01080bb01be219401587c6817701b4015877d01be008406180bb0ed1030e38282990a6a1d4c12583c10f4e2ca415b80c30e7605340c687c5062611a43e384790a221aa4214862f101a17c4344864b09b60b8a0c6c47f098a05d40dd414d96520f04003818f02e6214c0a240c3853214d43a9824b056e1af43d880c3143a05ac3e288530f8d051623f88d8818717243f285e10be60abc53e40bb80561c1403680210056037c1e080c30a761df43a980bb05ae055c101818f002902ee15b873b028a154c28d8411045a17bc2f8882d0fea172c0c086af143a02940ac8a73037202ec021886c828b0f641f483f10f7610442f885cb0fd628741d8815902d60c343e2812188661ffa061c77d0542030c38282d70e75037e01587c88187150415082990e0a1cec3b48583002a0b740c740b991022022051c3d9011900ae010802b0172028c036874704961e141f08529018615c444f40c388021aac3bc8777065624a44f98a61099e18dc40684290f0211e4288845a8147184c01587c10d9a1e7c05c806d0042028c06f82b70e1a051401d83fd014a030c3a1888d056a1fd4312881f029a2b6c4668181064e133c231895281871b3c2c180c30182010c09086710392097406a85d5052d037e036884881470f041e288490c260adc59483c10d9e05141fe80df007602942c18a730146063405e8121046a06f423c8952831b02ec021867104ba03544a140a38b061b3c0b9867104ba03541ba80a30a0e195a06fc74308021f04366879f056e14ac15a80df08fe08444a940b9805616743c140b58c4218ec046402b805602d401082d5017100ae05a8021017200ac125806d07822ca43bb84010f020e7423c851110a61a1c3bf83130c3e0f642aa849f031a0af43ae81ff0e5e1be416b81b7031e19a20ffc16b03de264c267855b0c96260422d418f843a02dc0ff418d88020e74189846914ae133c1fc4145856e092c3db8248816b00ac01080b900da063c01080b910ca00ac15b824b0f6e1c24138802101722194196802b00da02d40278483069a0d3c1b8886f075102d605a832b028902d6195853b056e150416985dd0c7e10041fe818d014a160c16b82fd01690b4e195853b056e150452f814d014a06040c6858305ae0b4c05ac0b50c690b4e20082d30c6e0bf606081170ab10b4e200881f0aca133c23180b50cc1063e15b824b0f6e063c138c03b049310044e2837913fe1a44181822b8bf2174c2f3822a831f2ca41e082b708020ff40528145031e1bfc384839d08f2214c10887070c1218dc18984690832274c19c4145856e0ff4053840106f2092c3db82a10492037c2e48145143a05ac3c940df856e10043fa881f029a15940c084cf08c61eac06f87cc84930adc12485ef0821092615b83fd014e10041bc824b0f6e207c46d8249082209c42fb811b15c1063e15b83fd014e029420083790a76092c3db8b29078215040c6858305ae063c31b820303fe0bf431a8647073a0c3c046855907b6046c1b7420388fe13140ba82dd0377163422b418f8a82160c15b83fd014a100459483c10fea207c0a685650302133c231834b03fe19820c6c2b708020de412587b70e6a063c39e87d903761fd41c2818c83771cc430e864b07620f641ef83db0aaa28ec24f84690889063e429873e831b100440f8565099e118c39f40b981721e0a062c433097a113a05cc02b056e0634010806d04961ef43cd86c90e1610041fe80a7014a03143a081bb0f9e02e42e485ef0c3a18dc10183d907be0f6c169818f0edd080e1d884170626045c3d6804f017d02e601081bb0f9e1004364879b00560adc03687f5103e05342b18565131a14c429982030ede264418082d30f5a0f6405c40c58d921e6c3de82b7028a03143e9847508f61f3c06f87ac856b17bc15a8144831f14d451d818f04550b4e0dd85410602160c16b866d008605cc02e802312d60c7a156c405091508ae29a829905a5087602181730fcd07fe0b9804300ba008c001821d0fcd06363c1818d0056092c010806d056e0f0c3db87bd0f360ff4053870b03761f3c180876f0a6a0a644ff89c5045610b4348857b0bf2179c15681ff00d50c0602785410b060b5c336817300ba2394407838f01ae0c6c011422b91961a144e241bb898a06ec40785370ae6213210ec121063e08d44894215871a0e2c2b241bb8ae6155a0c6c02b00421d043c1824b056e0f0c3db87bd0f360ff40538145113a03120a2c2a10b9217bc50e82e302c208ac10e87f2818b100415b82110fa500ae3ba802100da))))) (q (q (q (ReplayFast.packedGroup 6 0x7e442940018a52005c08c80010e3a1b8c11781ff08d606d43da4001802e046420780010d361b4c01282a30066231c0da86de806714a433b8683103e17e42b0893105c60b9426980fd046624da012c3bf0a220b6c15582b1056e00ec3888255006609f413d80af015a06640cb807f0c89000600b800101520a8c117852905c617bc2f885f3103e172c3fe85b70ac224c40bf8a35118e151c52184cf09a6127c25584dd07b20f7401286c10e0e1e4c39e8905019a00ec0588755160e2872058c51105b600cc05840cd960e26ca058c119025e02c403c8619051a14fc29e80ef00c22242058c7930d821022012c511004902a6151822f0a52144417185ef0be217cc40f87fd0b6e158446384cf093e12ac26e86e9004b11c42188a1b1375000600b851102320aac15882b70076000401286930d460efc12a827d04f602bc0568199032e17b403fc0770252019e01f80c680030a8c158803b05760ae415b82ab045e005c2888119081e02c436b87490dea049423880cd08de1d34033807f07c612c44178001126d01fe21882bb056e08bc08c840f040600041ee80df0be2189c2da865b05d601fc0d3818108ba1184267832715f20edc25185810151037e2e587fd04ca290c510400185720adc294854706ba1a0c12785f90b76000417585af00fe037a033c15906ca26ec03384bf00e6131c4e080eb0cd5033615d82b9045e14a408c840f019a0f8c258882f11ea246a092c755095605a41a240b1802e02c408c40eb8a7e298a066c0cd07ba03ac2e587fd148604ac48240cd8232103c10182bb056208bc29485470cee1a0c3fe85f90b7603ac0d782eb0aba01fc1e68a2b0af20332075c119081e080c15c82b7045e17c42da81ad035e0bac268807f0bf628ac58f40b1856200ec12a82bb05720aac1178511081e0b6c019827d04f606640cb80b1036a02bc03b807901d6080c49b83e3096220ba075c2ff0f2611ac34e40b185560ac401d825504f6060415d82b9045e14a420780b107c612c451a882f0ffa24dc03f81ad12da082a058c2db00661b74368812505560ac401d825504f6060413e822f081e080c03c80770162034433780eb0b6a06b453d820b88de1ba440086e081d714a43fe817f0a8e1b541ec805d01d506b62f885b5035a0baa101c529037617c43fe854714860f7452841ff9412204c50a41d987ce0fb4048c3d70a7a004200bc7d50e4a005c29482db045e1d5c36287b90f2e0adc2be836b154e177c04886830be2134425885470b960f7450e8b07120906be1178a550962128c08c840f05d606ec043807f09e219941e485bb120a2c1c0d740178e4a005c3ea41bb845e087c4ca82eb057624da00bc1bb087a0b6c28980330232103c29486eb0d8a1ee43cb83bf0afa148c3848467025e030406380ad006e076439f801700760934512898f136617bc2a38a351486057440683dd0c2d005e09781570ec6198429f853d002e00241f680f283b308bc0bf8165162a1a0a0ddc7250faa2ccc16d87cd041615f434e849d09560ebc2a4418988d206220dcc3bf10c906de497828d01d906d61df8a96831f0ef409480c1018e02bc435418d8a260efc1984189862612ac5268b2a82ff0a940bf4183832611e4289886503f2118c1418a410ff220ca0b1c3dd0a8d053642184790ead05163c88695009204e4063413d8a2a244208dc7f5103e0d44500856082330b6c0154117803e0c8208ac1bf03b503c61f880f0821b154c29d898681eb14ec01d40f189861552072c53b0aa500ae01580210db500ae010802b0dce184c37740df8312069a015c02100561b9a062c479032606d2015c145004200ac36882ab056e1b5c158803b04aa14ec28988ad14c602cc13e40c382ca08b415c82bb13961d2c07285cf0b8a076408a80648057008401586d90d261b7437180c30d222632061c24d045500d61f883e9112900ae01086d1004200d401580f50186037c08640c38dd21a4c36e86d312be265411785f10be6212c26b403580421b5401a86d90b12104201ac0210056051436886d50a82030c0ac816502d61b4c374847f006a03c41f883e9018a2252078c53b0aaa2784261889501ae037448480f10cde007c02b800308a6142c32b40c38d261b7437180c30232046c11684110be2172c132874b13622102061c53b050a1a4c36e82e505a217bc2f885f707fe207c2e185cb0fd618fc13284f7049e1d2c2b085bf0186155424f822d09a2134c0e381da81871b7437183d907e20fa420d83b1112a0d9c2448904805705142a0802105420a6436886d50076160c29d80c300560aac15b8a630dae19bc12a8963161e0022015c2630055030e1f884c90aa900ae0108145053200ec061802a81eb14ec2a08583141e0b741f883e907ae19ba061c2e10236046408b853b0a821b4415086d50b061a4c36e86e3021a24241ec83f101be22541eb86d3091219bc16e805d0dd203a423580c9018618dc31e850d12fa18cc20989c701e9030e23586930dba1b8c09e80f50a660ffc06185970d1d03d641a861b01ea15fc34881830b7629ea09ec315073612b42798a3f0cb903d620083908057008414c803b01ea1b5c15086d50da21a4c36e86e3021a0f6406f802b0da5043629d85550992130444a80d7121203c402c81ed027a0434147402b845e053401583a10c86106a07ac0210542) (q (ReplayFast.packedGroup 6 0x10442f885cb054214ec50e816b0f9e242401940f181f2282c27b826c819f0b5c0ab802480e7207c3fa84d3030e09aa014c027005201cc03dc5ef0be2178440f85cb00f600043b786c90f3614d412688cb0ac60a1c144814301e101ce014807300f70a643b7405f88ea017a039c02700520464207800105c608cc111803f85ca1dbc36487bd007d00a60148073004e005c00081190a761c2c09783ef00f61d0420885f101e603b432680d50fa61b2c28a819315ca033c0c7804901161eb403781b30f9e05644c9403f926e00fc29a824d0ac6178c157407380e60464207802700021dbc39386c90f361ef429a8299144a089412685ef02ba178440f82890ac603c6080897e80e700a4013801700020464039853b050a1c9c364879b0f7a1c2c23583ef0f9e278403d80f10e820d0c1e381ea807f0b941718085007d049628a88d2800f05dc00340df8a2a037a067c255019d047e10a81fc81fb11b43ed40f78586267207ac2bd094902ee15380ba81d70c0c51d40df88ea1ada067caaf0479033612e86788187145414040bf8a061fe2016c02d1351011e2818046816311d43c640ab84ae28c2041c137155501b6288806c80ff14ec2754073802e009c0008119005214ec133879b0d921c9c38583ef00f61d04150807280f71b2c4124073845e0b8c2f985b702ca247421a81a9049e126a02fc431110d00a600086ec804f0adc15882ab002e00043b7875904aa00a40138726806723542aa402980021bb4158876f056e1d6412a853b0f7a1b243cd86cb0556046438583ef052604bc06a80d101ae0a440df802900ee01e443c892f01861d02014c1cf03a219b402f8342802f00043eb802900021ef436482a3002e0464207803303a62d1c03987d2805300a400b407388ea10c43f8402985621dbc00082b70eb209541558027827a1f4a00bc0010fae00040398727054614a40008119081e26542ef822f0bde17c42f985f9071a1344269881f0ffa16dc0e98951146a12ac26e83dd0f361b2430d8353005216c450580271456005c217824b09f501ce0008727045e0aec15c82b705620aac151852900020464207879b0d921ef4376876f0eb21c2c014893700f601e4039874102ca21c2039c12f0d9618644b1853f06860fb403080f2805308bc151852905d617c43fe8a4312a228d41ee8905160e037a013c02713f10096079805d0cd90006000802908fe046403988430ace02ac375832f004901ce014811900e601fc3ea4073823200040148073056e01fc151847f081e1ee436286eb00660efc0bf81d306621cfc24f808280e701cc03f875680e7063403f86ea805300a40398119000202ac2b383bf113e21943d540ab8ace1bac4fa86e080e70464000807301560cbc08c856700020cac05880bf077e148427e8340817f0adc375851108f222f41a040b18da20efc43287088157053436b40738ace019c0c186ea8053000408c82db00e61dc401d80290002046405582b10a6a046420784ab0a8a19dc34185e1103e17e449882e305ca03f4119824d0512047c1e580cf0b4216a2039c073000200a408c40738002046403980ab8dde0efc43287d480e70a8c25585290002046420788c70cee189440f8a0900e621941df885903061b5c15b803280e714a425588c70cee207c50480010232103c37586c5077e00cc15582b70eae144c12a814480531ba40dc87cc800300a43698029023200042b383bf10a21482014c0010232159c0148921000204642b3802907762454039803b081a1f32039c56700e61c22054c01100121e92040c7350ed622d2014c1190002159c04080250156019c08c80a90ace1d5c15b824b03462474348873f109e00ec29a80290ac102ae08c85670dd60096012883c810302a42b380ab00ce02043a689990f5102a614c80f5016102060558b2d0ace019c1df840f045e020415b824b11a2212c48e85ef0be21cf43fa85cb14be287405286b107de04bc4978703156502063a786a30eaa05a4189808113661954054803a8163159c15085008157159c4af89b3007601cc36840a9953a127c1ad4081845e17e42dd81bb00722492039c3ef01c9019e28988fa807f03f449b4017945628a2000c0010e5208bc3e0879f0d9a005c288811905b61bbc1df80670152223428b8771025e160c01f875b01021f4423884310b4e02c422e84cf017e029435785d900e61a2c24f85611376149c0bc867114ca02ac10b8948817f160c05f80cd02f219c412e8374819b10c423889bb08a6131c00d833f064101ce2c1812f0bb61764319868b09da13bc2b2846f072e0fec3d7842300e6076433840b19116066c33d820d040e131c58c4081845e046420780eb016212b425080810a66186c07b80cd14f503de2d987f50d4203360c2857e8103046420780b1095a08bc174824b019a020449285b3103e158c4068407147503ae2f785f30fea16dc3578295124902c60b4846b045e0ba405880cd09ea111c32587f50d42256435740cd8496267449b8a0b01f203da058c22f05d211ac040808712c2249201fc583025e0efc36781b7018e07641f686710cf600fc30c40a98232019c05481b50fa102a64ca85f30b6e0efc1178925006e031c097870c80cf0efc367851105560ac415b803b0eb6095413d827d0332065c05780ad025219c4033807680ff144454b8801004b) (ReplayFast.packedGroup 6 0x1d20f5c2e7118607cc3cc4003800607aa042c003010902d600180b4842f000c10b42e98006168a0dac0030369065e00181968187000c06142e7800622ba156c00305590496001812481bf000c06f42e580061dea171c0030ea10b86001873285bb000c52e42d7800629d2135c00304d50b56001830885a7000c38c42d180061b92161c00306090b06001830a857f000c1b042bb80061b0a15cc0030d750ade00186b883e7000c2f54077800601da017c21d0462114a010c4051416105a006c51b050d002e23484ab03e5000e010800d0006002c337800d0016000c017865e829708bc29040078296001a0e7c1cf000d046e08d8006856b2454003413d827a001a159caf5000d017e02f8006818b0314003406d80da001a037c06f000d0ac61738006855f214c00340c38186001a023c047000d02fe05f8006855b1f0c00340b18162001a092c125000d037e06f8006854b19cc00342a386d2001a150c9a5000d0a66432800685232324003428d8e72001a143c9b9000d0a0e444800685032a5c00342719492001a136c5a7000d09ae38f800684a70c64003424f945e001a124c9bb000d091e2288006848b20f400341998332001a0c8c191000d08f622c8006846b135400342338872001a0c9c193000d08c62388006845f1444003422b88ea001a112c473000d088e22d8006844310dc003421d8862001a10ac831000d07fe23b800683fb2a6400341f386260f841238395076106de23c80068063117c003402f825a00bc01880bc828715a4053ca79000d0086006800b0006008204bc465000d008600b8668800f1f4c37580170f02008405380070f8e04ec36382fb05ee08240a18077012e0f3c213414382760bdc08980c0814f1bac00387c7077e1f4a042c19705ee09042f540678a5e07fa010c0070f8e15b40534007800e08843ea40078dd61f4c00387570066050c20782150a4200843c08893058e02dc17b4021881e1bac16d8020800f1bac20780210dd6092c00387d3028601fc10e837d081e085411285030d8e065c133870907d204b43d981b7045e0212003c1f3043a0f643ea85cd000e07cc392880b04ca1cfc0ac806683f31a0431f808c80cf050c375821d081e1b1c1fb894100ce03a42cf83d30dca25340fd414383e626f43e980070dd60874207821502861d5c4ea883f0782121438483e907e207f20a1c7d30dd6103c10a80170f02001c10e82670e1204b41f483f105ee0bec0fc87b304122bec43d40b58a761aec45488ae800f001c3e940ab84ca14d40a14007800e1f3411087d50dd608741ec840f042a227c3d58313016a0ec2003c7d304421f540f986eb043a0f64207821508fe227c5468a910f5613fc3ab8007011a092c46080ab0c8508864ad81f38dd608842be87d5043a1c24096829d0eda0a9c39f806701d20f4c2cf815701aa198411186c70d761b941be87b3039a07cc00c86b284471b1c3728067043a103c0fb81fb07e6072400c8373013201da110c6eb0fa60874118840f042a1544593822b0442088a118c1f907e21c22115c40f042a08743638551164e0894281803304561ecc57d873f05361db43848197010a06dc096822f813608b604780bc84570fa43844225881e0854200821d07b214841e087ab073a187c18987cd097a088e38483e90f6508863c0857d0542130439f421f858e0954148406782ae1b1c033421d8dd61f4c10f87d5043a103c10a870911e207e42a9421f843a256c363829d054e1c243b6873f025a24bc07685eb01a21b94179421d881e008210bc2fb05ee08fc2f542158ad20082108c53b0ad2154a106c24d053a0992105c043159d019e02c805d00c217ac330806714c506d639981b50392038c0fb4203896625e2039c2c300e5080629a883683ff0a7c12241fd83f22ba43d941f98a7214dc3d941eb85f60bdc167877a83530a244088544814f005c3c040678a7e14f43d9402b8f0a12cc29482a70a8a1a0c2dd85d302ca08a40eb86ab0ee6237448f824f00ce1d1c2bb877f0b5600ac447877708de218c4f481a880cf12bc23584f90496270c3a3864f0cfa1e0c0f581d70efa029c03386da83d7103c01541c58ee214ac0ab80f301da017406a8668832f0bec17a81370bd5050e0cb88bf0ac2123c0a181c48283065c15e8351117e15840a085c0829705f40a5867283b312e40f0836d0895074e191833509f222ea0d4c72f144605940d440b984960a9c05c41d18462088441a41cf8a2210ea0e0cb110df906ee16082890202158a0dcc24d02d60a6c13241b78bd625a20dac73303922c720d7c567005506b623e8900834719f44eb4197857e0a1c1008560814f25ec3c2852b13ad00b61da83b3014e00b20c7c0170e8215a4397418d858e005c3c24105820a1aba0c3c4c9104504a61ef83db075e04a20c1ca83088d020639a84c9010105fe0b588fe82c7092c126874482a7054c0078ad482bb228c3a0414d87c60e4a0a2c52d02c504a607584488233094c0e040858a7a021208bc53d15f903e61bd8116819f0c4422740ab82b22762042c497052d01ee33680ab0fa501ae1df8020807f006c06340338a26277a014c75f0a6a2862013c0a10b1d005e013801700f6005c0148119081e009c00087590ede0a6403582e30566021401f40178052009c00b800102320b6c3ac86ed0e1604bc1f780cf0e82))) (q (ReplayFast.packedGroup 6 0x1cd410a87d9073a005c200872f0c3e0f643798553051a142429b805b0995039610780e485831b543a081e5054a005c39782b5845e01ba152c6d50e820a940f2814a854b1d0415282150e790a963a186d50e82002c150c2070e69063e0c7874284f31d0413c828b85161cf213cc74104f21cd41e0829884e3100413842798e8206dc150827900161d0a150c74103ca149414fc1e3066909e60c780a70e8109d60d182b484af081c3ec4233853e275c33b86830cfa171c327835283671dbc0d8c29d12b5062e16782b705ca24ca0b6c6ed0e4e000c0e84137898612f400841258086062a062c95b0e19030e1678278817f1a244c6406f8ad21482024c1e30a4101064ad87d08007064c0618003018a06cc0218049000f1e5413540038186000c02481b1017e09aa001c34500d201bc0c9803304ea09fc056800302da08cc00384d906c612641d682568007064c13a803304fe02b41a2813700d2030c152801d008204dc0638125036e0a84160813905d6000a160c32d05d90a9615f82c109b20a9213ac345026e0d2413a80bc86930d1409b80c305e50d1606182b705e604940db812d0e150c5e14e86ee85fb0e941a24295908a259206dc0db051d09be043811d082d09a640f8269065227cc3008531069109a62ad880d091a0ca430182de847308e4173417782ee0c5a043c087082d00c60c08269077200c20e9c11d0ab1021e0438414835712dc0d540d984ba0bf406c8076835705ac0e940df849606ac14a826e80df037c056806e83fb0d440d181fc86a7207c2f0829f0a52059c114846b148a291c58b81d909f201f450280fb00c90c8e26583630645044610e811086a3068c195434f8ad213f415d898903ca14820bdc17b035e08520bdc17b03a3005c3c1413382660742094c133025103ae09980ea823b04cc08e434d826626d2032c13300c903fe09980fe869304cc2fd43458266186a1a0c1330b310b7e099890480b709ac096805a82f705540bd85370a121bb4385826b025a203c02d417b82aa0b7c29b853b0a4e058c3b78759057a1c2c40786ed025a0d04076806101921d0414d896f1015003e002800f02f50b7e16f815485670cac15942df8e4e08ac16f8505089a0dec1bb834485bf0b7c27e85390a6e130c0048013098a15340bd8a8d11a90b7e29c853706920b7c261801100260024161802e85bf0d240d785390a6e141422a844f0aae11f41bb82de835f15a40d7434b84fa02b403d434982aa141429c88d508aa0ddc48580170f060d16376834191ee1c2a19fc56915190cf60388872866f172440f8ac8866b005c39741bb8ad208c428f41a98a5e06a207dc535037503c607d80f081fb04cc07e417f895e05fa120c13704810cc6207856e865b103c1e14323881e0fd209cc40f074d005609c8014863f0f9c00a431b87ca005209dc13b00290bc620f801485db0e8c00a42eb88420052170c3ed00290aee1f58014825f04bc00a420f87de00520f3c41d002907961df801483c715b400a4135826a00520e0c56b002906d62618252826704cc3de41a387760052099c6e3045e0e2c1c4838702661f040ca846703fe08c43d18a930f6904ce099871d05161ed4255846b07160e341c3852914b104ce11781b702661f040cac90d035e147a099c0a7026600541c5838d070e0f84294883a82671ef42b680170ef1046e15388c482230af408d4019895611ac0b481d2802b04443b48133002e1df40ca87050346006400a81c1036a0bca0e0c1e3057500560888769002e1df409987050346065400a82d105760bc406881e501d1065638280170efa04443b48133032a079c15d419582221da409980170efa068c00c82f3116e1b9a00cc13305da006200ac13303f623b402e81950029068e10b812305c20b4416482f482231f2437382eb0a5e0444390824d06aa1f1418482eb0a5e0934088872106aa1f141e08280802b04cc0ab805d00b200540f981c0833f0b1c12a813c8223044438241598fca068a088c6e70266005c3be823b116e067c54480190ed20934175829d0a5e0aac09981d70f1e1af418d8059056e1d4c0a083d901da032408881a9051201dc24f85e5041e1f940fa815904190506126829d0a5e21fc1ae86770fea178440f81408637093414e852f01e603a41ec80c912e221fa18cc00500ba152a18bc48111d10c4609b826a826704cc3e442a1904e013c09241338dce04cc3a9851305421f140d6c1ad06130a0459482ae85431cec09987530dce0a843d3816b05d60a9c294818885430f0428981ff0a4504ce37387c905d61cec25982a702661c8446788d682671cec09987c505170a040b9cb2907820aba099c16b05d60a9c1758299078214a40c487a680330bac38281f302620b1c16582c90a82055c02c830901d22524145813307a600543ce837f0cea00640b980090132066c24a83a7054215ba185c21d0a1d0c2638281f300b20cf2057c0af01810c1614e87e28603059c4c942eb85d61f2212bc2330066095c28742fd83e60a4a13cc0af04f1065612d819485d71f2c1758001800225ea175c0010f9608543be86e705d6154c29c85370f7623c438242eb85d6081c3d342eb8f8a0cbc18980a70e422cb443385390a6e1eec1f88704840f0f0415a409385ee081c085809300ed049e10b8197024e0b42120c241118501d600781cb02ae) (q (ReplayFast.packedGroup 6 0x1e12024c1cf0f5e2c6c020c06d0e5100c608981a1009201ac0f283c1006215a40b987a9165a0e7420080410ede022c06282cf0eaa0804494805b07b20a1c2ab82cb1121022e29a840100b604b417d82f7067a0aac104856300ee24a40458b4c808315a403f8211024e127c1ec822909e626fc20a403180920f04184804903ca044c03583c10f521f441aa839d0802010429483e109ca137c15a876f14b60a9c49486f70c3e16dc40a84cf042e0ae445283330a361d540188263034d044e024806b03ca0f040b987a90e4610040db822f032a1f44020852907c20ad4153892905d60c92034c5c90cee04aa024c1cf059a08bc02481130a8201a40f88897048901a60a5811307c20c2414c87a9096a127c25982b503f221fc3b7805b02ae01a402c823f05c60c8c074415782ae07cc1a482f30c8e085416842b5825a016a089c113056a0b3618481f082270c243e8409d81360a5c147811301390a96046883915910a0611d82fa84eb0a9c0b2835c84931c6c402874c842b01742cf41ad82f60a920a6c2e7018d05160f2829882370934297811a826b04d402dc05b0e1504ae0a2814d148604ac16f418f82760ae2062c29105ce0b3411b82f480b7005c37c818f0e1a08bc0d6851f03fe1bfc10a87070626119c290805b0de21b440f2839d0802215c30f83d9018a219a0d6c18f0e1a15a41b04093812608cc01d418f8da2073c2a081ad0e0e063c368805b0de200641a781e300161bfa0d6c22f035a1b420c7c05b0de21c3428b80188287078c13a40c58a7223e417682cb1305016e1b0818f0286031437f805b00161c1a062c22f12061b4202dc361031e016c386822f067d016e1b080c5054e006c1b080c5054e08ec02d86d0816308bc10e8281042a00340588248818b15040624361802e1be21afc529023500960ab893500490d560d887d086a711a438d431185720954188435196ae0ae40cc82e6869f0a9c093895c8693001402880c6868b1ddc2b487ae866b04a41d842cf8a6e0d120bac335089d016e0ba805a803f007c02d40918122016a00dc01b00b50496092805a83af075c167422183ae088219ec1d70679049e093805a80eb01d402d41eb83d6016a18cc31900b5003e0eb800e848f091c02d434595f6016a05ac0b500b5085e10b805a830f061c02d4117822e016a012c02500b5017e02f805a82af055c02d43358ece016a193c4e700b503760eb80dc85af0b5c02d43258f32016a168c2d100b50c8e3c4805a85730ae402d430b92c6016a17cc2f900b5016602c805a83db07b402d41e983d2016a11bc23700b507360e6805a8603075c26642ed8982016a174c1d70995017602e805a8397072c02d423b8476016a031c1d700c5090e0eb824283ab075c0ea41f783ee016a030c06100b50b6e263805a8597132402d417d83ae05f20fac1f500b507ee0fd805a855f131402d417982f2016a11fc23f00b50a1e29c8b0a839307cc179413d827a016a083c1c900b502160428196820b041c08240a389fa05ec37480a300b6062c37682cb014e1b4c58d86e103fe243a051c28701461b82143c18b0a761b6429b850500de1b5c56486ed0d1e18ac0ff8adb064e0a1a051c06f0dae062c4c484c90a761b6456486ed0d1e23e431f80a280df062c37682cb055e01bc4ea81ff13f90b2e2b482ae857708a44c241a3856e0bd20c5c1a30dd9011e0c580468347068c157c0170db506e60bf87ef0371068e00081a305761ba20d1c1a30002154c4c486d115be04d447741a3856a068c370831300020f64157834f07622bec311805b0fda0c0405386d2857709e457582af86360aec44a42a5941e016a0bac48102ea2ad2009c0130769036e16580da803f05e422a801f15e507f60fe824483e3005c3bf4091825e1dc40e28157063e0b840488668806b00d4368417183e22b6a08dc4b302362372066c17100b5004e54386268013004c0048011060d01b63d7839d065601b420082db0eb6068415787d108d20c4c30f83d90e1a0a94096876501990a964fe82a4819b04b453980bd006e010c19c86710c12207c564876f03e6033216dc0030ddd0986174805a827b05ec426410f82ea016a05dc2db07c214a436d86d10176256c153805b02ea137c31083b104c20c343188429123102ee2a080bb0a26043c01d831712b502ee374852907c21b5c12584ab0a8619dc340881f0c7e02ec02d823b064903060f280c0808f011c09e42698802207c31289f312ae159427b82690765094612882bd117d0bae15588a485a722cc02d429185a6016a049c2c71126024c57840b18926088a00dc47f047602c40ba81bd00360a42160c2f705f62554089820900ed050e0a1870c854b1f5c14c8728854306dc0ca423982da1d62110c5050442154459384ca810b08e4042429f832224b2146c13b018d0a2e4d0802c84f305ec2a9419382f60c2a049c09305e9042e08580768317064c413818a833b0ffc299819d040a021c010811c84af078c0a5418f83c6029a02dc74100b60a7c36a87410516016c0c787410daa002c0e7873480b7016c1608741054a1b5413c80170e5e0854146872b04ae1004167872d159224a415042cf842201fc1be832284af1cf438782cf08d6095c43342cf825a0bdc17d82090a7621ea146c3d904221bcc096887c80b70b043a082a50daa144c2908b290782) (ReplayFast.packedGroup 6 0xd14053871a80f703b423481bb045e0a843d74057846a0862015c02b01da000c3d680498a5205ac1538188805701243eb80ed00061eb458d8017038a070401540498fae012400b81c5038208e439380030f5a03b40bf824b0c961784376813b010a1dbc0cc8535057a0a240648151012d012600187ad073a03b418981a7002e07140bf86ed0ca60ad43088339006e012202ac13b0529000e00b81c500ae050c36480030a5203b4257816b054e245c341867d0cfe174c2e3864f0c6601ec114846b02be12a4101812f0466216c0ed81d909a601f402a81c70b7a164203dc16b0a8207ba037c0b901d9015e5898003802e07140018143002e071400181350fae07040a881af0aa60554011c38103a500660ca872880070cbc0768003013a006401186ed0d261b74377822f00de00f436b4023802e0714001832f01da027400c822902fa05ac2578001056a1e6c36487d7080200f43ac8045017a029405683b50c4e193408a844b03320c34163825500f609ac02b8022822b0ad405e80a5076a18b42e380510a76045410f4045800201140f24051856a02f40d580a500a60ed402881e0807b100411480ed02d6075c492815b0aee18042c58329007a2b6c2c2822683af100407685b30b6a16e431280730c9a18fc0168129010d0276235801980321c9a001c1dd002e071404e800300020ad402786c9080203b40b584af017a029404d83b5012e189c312881507b219340eb86370d1606740f8409d813a077637681bf8dde08bc150409d81da068400b81c50006000415a804f0fae08e41258401041205ac2578807033214ec05e80a5013602741da809700b606fc316862507b2014c2e38637082a13a40ee42098802005c0e282b50b9218941da8205814a02f20fcc2f505f604c415b41d787be075a061c18101850796025800683ab078c0f28524832f02740cb40e381c60a3a0c1c7fd0c9a060a06cc23f05a208dc06880d903aa016a0c2c23b030907c6075844683df08e448f87d683db0afc0f5c25d022d075e18a8a8683ab0174336409980ee21ac04c41d382a203020e7c35b164e0ba20e5cb2704bd062e0c586ee838b03a43c141bb81da2cb41a941b9826a085a0b8c25b02e105ce06b817301de07cc0f6828e81db03b437440b7816e0ab20cbc2b5032e0bdc104822d048506be0a8855683570ad406080bd00b60244475408982760adc163808900b603040a581e712cd068e148812302620b440d141a78f9e11a43d641a580ba03020cdc29f05cd066614d876e81b70b74135407186c601c40ea80da8323024404b4185856a0bea0bac1450aad05ce02c80ee82e3072c03a80d7052d045e06a811682af143c013829282a719dc34185d3015503a600086da80b703a402d40ef81de016a0a8c20f00b50536170805a82970c7c02d41238246016a02cc05900b5017602e805a80af015c02d41318262016a030c06100b505161f8805a81af035c02d40e781ce016a069c0d300b50346068805a81c7038c02d40d581aa016a088c535022104e611d81ea82670c0c324401f855e007a006c519001901ae019806a816308c4058412f88d60aea066c0cd02e904b615381aa825708bc0dd41138a7e054203ac25b00e9042629b8108820b0c6c0824109897a0422085c10f123104160e089a28157207c2f0824d053a02aa07ac373027103ce536854481db00043e740e59622016a012c3e107b2009402d4015908a0052060c0f300b500560258015018d025e076805a8127092c018409187d2016a045c31d05a50096097802480d709ec13e8199021501462e3862c80930cb4063403182ca0d7a00cc6d3000300640d78019040e00c4000822f087a0124053832b00d601443c3808b0122133c049853b03ae0884143812d012e0bdc10982c70336096c0a9409380620064000820700920144035878701160244267832b014e08bc21e805b025a0bdc17d822104120cf404b824305b2023c13b80bc8117100435a8787018a049c3a6876f159203d434781850c5605c2028c05b009200c400c806b00022c6c09380c5040e029c09682f905ee0b0418c8051017901ae000822f121a029c151839d0626100430f83d90422016c3b7808b064e0a1c47c82cb13f50126117806b0a41000611781e500021482015c1b90ede039402d4019803200c401584ab0a52279c340863f0cee207c31283e1002e21640108401040a09ba015c019006201240154091880211ac58d82bb0cb2198c134863f1425012600b80490f0900ae00c802b002e1e14036823b036e0f04027892d03220532015c1cf0e521e7c366801900621ebc01580430eb500ae00c80310d9a1e7c39487af01fa182c23583130d1218e400b8785073a0ce401c801706a21dbc50289eb0055010e07e860b08d60c4c1ce833900721a2431c85d70086134c268809106820d340464091820a03c42ac404381fa182c2358313073a0ce4344865b0bae05a40f78a7712ae128425681a502660b14350402b8802074a00cc01703ca044c015801903c6049c09d805b04c20b040604019806200ac29481e5002e010c0a280190e29010e28b812f0122071420583d9018e1ddc0218313012a1c52015c0310256079400b80930056051438a409382d60a9c4eb86830ba608bc294818903c614940ff81b705461ad404982488257079400b811384ae)))) (q (q (ReplayFast.packedGroup 6 0x1d643eb83e10f361b240a0803c80ef025c06080c900a623ca03ac7d716260cc40c286ec805300a403a406380c601dc06980ee81f707a407d404380860b7a06ac0d5057d033e076823b019e03e40fd40e9854a1dba045c7950695005e00b80e88007022c00140fb8212000a07bc10b0005005600a8132816302c400140f58222000a078c179000503b608780028037006c00140eb85ae000a073c2af0005017e02f800281c704f400140df82ba000a067c2470005007e00f8002819b033400140cb835a000a062c1fd0005030e09b8002817f09e400140b982de000a05bc193000502b65758002815305ec00140a382ee000a04ec20b000502660da8002812b04ac001408f8456000a043c21d00050206141800280ff093c001407d844a000a03dc2b1000501e61188002805f00bc001407584a6000a037c0cf000501b6460800280d70484001406195de000a02ec8d50005015e2ba8002808f27840014043802a185201cc015085d00de25e8002806b114c001402b863a000a014c2db0005009626180028047115400140218006011c1594015887a000a005c18d04aa0bcc098806a800f048c09882d103e601dc08380e303ed000e0018017038a001c00581a30ad20082005c015001600dc076846b0006001c0b48017038a00840118285004a0bfc181802915fd00960128003002e07140038021004615a400a800b006e03b436b86a3056a081c17b874d055603f405f40258006001c00b81c50042008c12682850ad20b3c00a800b006e03b411780250a72028c103802b0f6e010a015c0a9010205d2012c5530122072a011c569059e1dbc086812700690086003800b00021bba003c6ed002e071415a8015001600dc00188b90fae1b243cd80ed00461d6405a876f08d6001c1ed83df005600542da8689140a27ac01082f305560adc03c811e8043000c076821b05a2030c53d4007802a002c01b80ed0dda005c0e287d700461d642358003016a1dbc29a86c90f36001c189839d01fa182c31c86890672008420d8a0500720472003c00b0dda005c0e287d700461d6400180b50f5a01140d5805d00b2001a011c0030dda005c0e282b5002a002c01b88b90d9203b4235802507b201443b780230057193409440238d12008c100402584960054005803711721b2400b802504ca17242e887f5103e01cc31f8023082e03c41374025849603b400a800b006e11ac45c86c90f36005c01287eb0c9a0cd418a80570a6600aa02bc00b002e03b400a800301ee18bc21680eb0af60ffc2f4859305520804065868f0c7e09ba012c24b002a002c01b86c90f36005c2eb86390d1206740118a13082e021c01580f101ee0472011c4010029002e0768023004a05a400a852900ae002c25586e113ce19dc33e864f029e08bc0ff842904e1015e00080258dda005c01287828047008c00a4025802a15040018025053a00f615a8331042e1dba012c95b002b00540008060802b000c0308017038a04ec076803d031e1d6403688b900de1f5c294802500ea02545a3846b0626060c3d685d70b6a0144422814d02960bc406f8343030214f40e6804101b2005414780d101ce015c04c4015802a07ca03ac003002e07140308127007901be0e08151035e05cc0c3406d8006018400b81c5007a04ec3938217064a07cc02c824105e2014201ec76f007a22e4076806d0fae0a740ac820c80db000c024c0170092071201ec6c90f36000c0308017038a04ec11c8727057a00f43eb8b4702a60c12030c0170dda07140f180030372000c00b81c5026a1bb40f182810346062c076876f02c60a7424886d280a3030404b806100ba035406b8343008219b2024c1c102a2262a020c53d00e900f60e082808057000c298853505f9008e01186d3006e008c00b81c5017600aa01bc0230da600ac01181be80571bb4011c02b0002008c00b81c50006150419881848047000c00b81c501da008c01b87270d361ca42b48127018a1dbc0b187110a6a0af42008ac9028e0c3c34483db01d618ba01bc017038a008c1978037045e0a84036403780460e741978017038a069c00180ed062608ec15a82f3055601043b78535065a229401e868f006e1a9a020c2b503e60b2402c813901ea030201ec2b5018d008e011802b80021c9a011c017004601043d640238006005c0e2823b009e209c000892d033608e40c0824b05e60aac102844304e5000e076802308d604b401580030002062a001c02301da2c6c01e802b0006005c3d783450e9a1b840158017038a20fc05b804915da1dba024c401002e0714015883f004608a407680b702ce12bc142829b05ee0bec15b808f00a100f601180ed1636008c076846b00061ad43c3803c80830d14053402381da008c0b5800300de012400b81c50e361d340cf811b0edd008e00b81c50056008c020802b002e07142b4807f000601ec07684af00fa0e74053871102fe193c32e84f3043607e203fc02b002e071403f802380461ca40db81d50315008e0158017038a078c09a8151035e154c29b802305d101fe015822f00820a8403f869b0139010600b81c500060104015407f802e0714015822f04ce15a429d807f0542073c24b81970da50276015822f013a1e7c1508716813b066403e876f057a14d412580ed02fe192c2f0881f01f604641448a8f0b4901f60158003002e) (q (ReplayFast.packedGroup 5 0x74437687d700722c4c01b40398dda00d40e88037800e2114022828c806b1bb43eb81d1000e0c440d9402b805603c401a4031815200cc0438255058e055a016c0e7010e008c196803f0641009e15a8033016e0eb40138190800701f404380e7016a020400180db00b2012c0d5401f8196051404880e7003e038c019800504b2004419080b700d6027c050827f05de016c11e80fa804b00cc12c800f016e01fc1d580c2802b095416380e4800f001c0e88015038202a4082805d0aa100563eb85290eb21e6c364824b002a1c9c012876f053a0af4018806902821fd42f080ab07ba00b2012c0250eb21c9c12581d1000e00c406f813500a205341a181cd0a7a010406c803903e900963ac8727049614a43cd86c9078e00943b7829d057a00c403481410fea1784055802d87c622c43f280ff12e500960e88007026a052c01640158fae07443ac879b0d92011c02180150ede1bb415e829d049600dc2598067113206a433b83cb0202178408c85a4802b023c3ac824b0a52074436480070dda04ec02684b3054e151434185c7004a05341a1848901e6005409f81610292077c0ed80530436016c04e80d4804b001c0e8813b0049013606f80ce808f023c043835706c6010c3768047006e0742023c30100dd010e0e8800700aa1bb201ec1c1015205442a9403983d603aa01bc08f010e08ec076812500d9009604b80d101360b9404181c8802702b445340078eb2001c012876f00261c9c19b88e28027023c012876f0a6a1d6415e80070332004c3d6824b007a1e6c00f805d078e1004564830f0d221a242f3862f04a204640e18042804b004c003803d0dda1eb40e880370e4e11bc1148165073a02a415a80250aaa0f64200808d0dee187c321833316290096012805d0122011a00fc0a9003e155201bc0a9010e023c04280370aaa017406e80b900da015c04e807105c900de2a7801e8027001c3ac824b065e004c3b781990a6a0af456486910d121a3c2f3862f0c56094408c8adb03860ca43028038802700f404c807d065e1d640e8879b0d92004c39384010dda0ad402383d9114e122401b8081061a0ec430f861d07360e8431280730515011e0238343005b035c04b4013800e074401e84010dda013c04280870146026403e82b5115600b41ec854f00c20c3405e80a5002500b6023834301ba018c05c804c800f00f43ac80cb07b200b43d6800701d1007e043808106ee01ba003c03d03a2032c07380a9010e229c0b8800701b2007c0f6402d807a032c1ec805f0e4e039c3ac832f00fa020418684010762187c30e83a10c4a01cc016403d83a201d4393875904961f5c1f086ed04ea) (ReplayFast.packedGroup 4 0x312008c001000500160028b130ddd00160028003002e006c03d4005800a004437786d701261b4a008c003002e02ec3774007805e02c419d8522800b000c00b8079010e00a401580050076001c37786d70dba1a4c3698317000608bc03c80f500d1001e001822f00f2021c07b823b01da148c1a381bc800b000c03c8087000a097412d82c3060e001a002c003045e021c002811702260042002c00300f2021c002853d0a7e033400482c3000f03dc1364005800608bc0b882d4800700d4001803d03a1000e0e880350006001c0b6816504521bb4018876f03320ad40098535003e1eb4237839d004a02442a783d9000a0aac0a34005856a00d40038031000605b40d08033010e022c1798005067a038402d80f9003a008a012c24d0152155424f84f30cb219942f085c700ed007e00380350dda00c4001819902da08a40b281a1008a009420081ab004e04543ca849f003a01fa009c013017d000e01a804903a200d437680cb000e000c15a88a7028a007c075802c806b1f5c01b8035000e0a9c0b681650f5a1e6c364822908de12cc29488c710b6291452a867707320e7c26984d10c4a207c03284091262040c1da403583a200d43768007034600e415b80590276022406081e7018d00e600381a3027600cc04582f3034a0b440f380ae806f))) (q (ReplayFast.packedGroup 2 0x1e44ea81e3004208bc0438001000e00240078b130032002c01d853511c609c42e4400b80060014010822f1126002c19e80b28013000c00b8005000201e44ea81e30052002401d81b10ddd00260018079045e148c4ea8087058e005418580090019001e0018079045e001a002c003002e004400281e3014e) (q (ReplayFast.packedGroup 1 0xc04a8005000608bc03c808713aa148c00080071652088c0068359092601ba003c0010006005c002807913aa078c11789fd0a4500060018017000a) (ReplayFast.packedGroup 0 0x3002e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2376024 : (runProg 6 (evenMask 217) (s2376024,get4 s2376024 0) p2376024).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1.H4 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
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
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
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
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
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
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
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
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h10 h26 h28 h42 h43 h44 h51 h56 h58 h60 h63 h64 h92 h94 h106 h122
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u74 := (R u10 Z440 10)
  have u9 := (R u42 (R u26 (R u10 Z450 10) 26) 42)
  have u12 := (R u42 (R u26 (R u10 Z456 10) 26) 42)
  have u14 := (R u42 (R u26 (R u10 Z459 10) 26) 42)
  have u2 := (R u42 (R u26 (R u10 Z460 10) 26) 42)
  have u90 := (R u26 Z1288 26)
  have u37 := Z1871
  have u101 := Z1872
  have u107 := (R u43 Z2170 43)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u63 (R u57 (R u43 Z3011 43) 57) 63)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u41 := (R u57 (R u43 (R u42 Z2067 42) 43) 57)
  have good : Claims4 f s2376024 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9),(R u7 Z1145 7),(R u63 (R u43 Z2388 43) 63),Z3644⟩,⟨(R u7 Z340 7),(R Z1392 u92 92),Z2689,Z3878⟩,⟨(R u7 Z720 7),(R u37 (R u1 Z1672 1) 37),(R u121 Z2937 121),(R Z3969 u14 14)⟩,⟨Z917,(R u101 Z1941 101),Z3328,(R Z4074 u51 51)⟩⟩,⟨⟨(R u65 Z71 65),(R u56 Z1189 56),Z2478,Z3710⟩,⟨(R u65 Z431 65),(R u26 Z1511 26),(R u56 Z2754 56),Z3902⟩,⟨Z785,(R Z1760 u106 106),(R (R Z3101 u92 92) u122 122),Z3992⟩,⟨Z970,(R u56 Z2031 56),Z3441,Z4100⟩⟩,⟨⟨Z179,Z1225,Z2548,Z3763⟩,⟨(R (R Z595 u74 74) u92 92),(R u63 Z1569 63),Z2788,Z3927⟩,⟨(R u1 Z814 1),Z1850,Z3158,(R Z4014 u60 60)⟩,⟨Z1028,Z2269,Z3524,Z4128⟩⟩,⟨⟨Z293,(R u26 (R u10 Z1294 10) 26),Z2644,Z3830⟩,⟨(R Z651 u69 69),Z1620,(R u56 Z2863 56),(R Z3948 u12 12)⟩,⟨(R u26 Z869 26),(R u101 Z1899 101),(R (R u63 (R Z3233 u59 59) 63) u64 64),Z4052⟩,⟨Z1102,(R u42 Z2341 42),Z3589,Z1102⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u71 Z1163 71),(R u63 (R u43 Z2401 43) 63),Z3652⟩,⟨(R u71 Z361 71),Z1470,Z2700,Z3882⟩,⟨(R u71 Z733 71),(R u101 (R u65 Z1703 65) 101),(R u121 Z2941 121),(R (R Z3975 u14 14) u51 51)⟩,⟨(R Z943 u51 51),(R u37 (R u7 Z1971 7) 37),Z3341,Z4080⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u56 Z1195 56),Z2488,Z3719⟩,⟨(R (R Z514 u9 9) u12 12),(R Z1524 u14 14),Z2760,Z3908⟩,⟨Z791,(R Z1788 u51 51),(R u63 (R u57 Z3106 57) 63),Z3997⟩,⟨(R Z992 u28 28),(R Z2061 u120 120),Z3469,Z4108⟩⟩,⟨⟨Z184,Z1235,(R Z2565 u58 58),Z3774⟩,⟨Z599,Z1581,Z2799,(R Z3933 u60 60)⟩,⟨(R u1 Z830 1),Z1865,(R Z3183 u58 58),Z4036⟩,⟨Z1051,(R u37 Z2278 37),Z3563,(R Z4150 u60 60)⟩⟩,⟨⟨(R u71 Z321 71),Z1358,(R u56 Z2659 56),Z3835⟩,⟨(R (R Z699 u74 74) u94 94),(R (R Z1631 u28 28) u64 64),(R u56 Z2878 56),(R Z3954 u12 12)⟩,⟨(R u26 Z879 26),(R u37 Z1907 37),Z3303,Z4058⟩,⟨Z1108,Z2365,Z3601,Z1108⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u71 Z1171 71),Z2439,Z3658⟩,⟨(R u71 Z367 71),(R Z1495 u94 94),(R u37 Z2719 37),Z3886⟩,⟨(R u71 Z745 71),Z1724,(R u121 Z3027 121),Z3982⟩,⟨Z950,(R u101 (R u71 Z1997 71) 101),Z3372,Z4090⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u56 Z1201 56),(R u121 Z2516 121),Z3735⟩,⟨Z531,(R u63 Z1557 63),(R u56 Z2767 56),Z3913⟩,⟨Z798,Z1819,(R u63 (R u57 Z3116 57) 63),Z4003⟩,⟨Z1012,(R (R (R u42 (R Z2138 u41 41) 42) u44 44) u58 58),Z3506,Z4118⟩⟩,⟨⟨Z190,(R u57 Z1248 57),Z2590,Z3780⟩,⟨Z628,Z1590,(R u63 (R u56 Z2808 56) 63),(R (R Z3939 u12 12) u14 14)⟩,⟨(R u65 Z849 65),Z1870,(R (R Z3206 u94 94) u122 122),Z4040⟩,⟨Z1064,(R u101 Z2307 101),Z3569,Z4156⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z1366 u28 28) u59 59),Z2675,Z3861⟩,⟨(R (R Z703 u74 74) u94 94),Z1652,(R (R u56 Z2884 56) u64 64),(R Z3960 u14 14)⟩,⟨Z897,(R u101 Z1932 101),(R (R Z3314 u120 120) u127 127),Z4063⟩,⟨Z1121,Z2375,Z3615,Z1121⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1177,(R (R Z2460 u44 44) u64 64),Z3668⟩,⟨Z386,(R u26 Z1501 26),(R u101 Z2740 101),(R Z3898 u14 14)⟩,⟨Z768,Z1750,Z3084,Z3986⟩,⟨Z961,(R u56 Z2023 56),Z3390,(R Z4094 u51 51)⟩⟩,⟨⟨Z160,Z1213,(R u121 Z2529 121),Z3759⟩,⟨Z581,(R u63 Z1562 63),Z2772,Z3918⟩,⟨Z802,(R Z1844 u44 44),(R u121 Z3137 121),Z4007⟩,⟨(R Z1020 u92 92),(R (R (R u43 Z2195 43) u44 44) u59 59),Z3514,(R Z4122 u51 51)⟩⟩,⟨⟨Z287,(R u121 Z1277 121),Z2627,Z3826⟩,⟨Z637,(R Z1605 u127 127),(R (R Z2856 u120 120) u127 127),(R Z3944 u12 12)⟩,⟨Z864,(R u101 Z1892 101),(R u63 Z3225 63),(R Z4047 u60 60)⟩,⟨Z1097,Z2329,Z3575,Z1097⟩⟩,⟨⟨Z334,(R Z1388 u92 92),Z2682,Z3874⟩,⟨(R u7 Z710 7),(R Z1657 u92 92),(R u57 Z2927 57),(R Z3965 u14 14)⟩,⟨Z909,(R u101 Z1937 101),Z3321,Z4068⟩,⟨(R Z1127 u94 94),(R Z2381 u106 106),Z3619,(R Z1127 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u7 Z1148 7),(R u43 Z2389 43),Z3645⟩,⟨(R u7 Z341 7),Z1393,Z2693,Z3879⟩,⟨(R u7 Z722 7),(R u37 (R u1 Z1678 1) 37),(R u121 Z2938 121),(R Z3970 u14 14)⟩,⟨Z918,Z1957,Z3331,(R Z4076 u60 60)⟩⟩,⟨⟨(R Z87 u74 74),(R u56 Z1191 56),Z2483,Z3712⟩,⟨(R Z436 u74 74),(R u26 Z1513 26),(R u56 Z2755 56),Z3905⟩,⟨Z787,(R Z1762 u106 106),(R (R Z3102 u92 92) u122 122),Z3993⟩,⟨Z971,Z2052,Z3443,Z4103⟩⟩,⟨⟨Z181,(R Z1231 u120 120),Z2560,Z3764⟩,⟨(R (R Z596 u74 74) u92 92),(R u63 Z1571 63),Z2796,Z3928⟩,⟨(R u1 Z817 1),Z1853,(R (R Z3179 u58 58) u64 64),Z4015⟩,⟨Z1032,(R (R Z2270 u106 106) u107 107),Z3528,Z4129⟩⟩,⟨⟨(R Z296 u69 69),(R u26 (R u10 Z1305 10) 26),Z2645,Z3831⟩,⟨Z680,(R (R Z1628 u28 28) u64 64),(R u56 Z2866 56),(R Z3949 u12 12)⟩,⟨(R u26 Z873 26),(R u101 Z1901 101),(R (R u63 (R Z3234 u59 59) 63) u64 64),Z4053⟩,⟨Z1103,(R u42 Z2346 42),Z3591,Z1103⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u71 Z1165 71),(R (R Z2433 u107 107) u127 127),Z3653⟩,⟨(R u71 Z363 71),Z1487,(R u37 Z2710 37),Z3883⟩,⟨(R u71 Z736 71),(R u101 (R u65 Z1704 65) 101),(R u121 Z2943 121),(R (R Z3977 u14 14) u60 60)⟩,⟨Z945,(R u37 (R u7 Z1973 7) 37),Z3352,Z4082⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1196,(R u57 Z2493 57),Z3722⟩,⟨Z520,Z1553,(R u56 Z2764 56),Z3909⟩,⟨Z795,(R Z1813 u107 107),(R u57 Z3110 57),Z4000⟩,⟨(R Z994 u28 28),(R u121 Z2109 121),Z3500,(R Z4109 u51 51)⟩⟩,⟨⟨Z185,(R u57 (R u26 Z1239 26) 57),(R Z2567 u58 58),Z3775⟩,⟨Z615,Z1582,(R Z2802 u120 120),(R Z3934 u60 60)⟩,⟨(R u65 Z840 65),Z1866,(R (R Z3184 u58 58) u64 64),Z4037⟩,⟨Z1054,(R u37 Z2291 37),Z3564,Z4151⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z1363 u28 28) u59 59),(R u56 Z2660 56),Z3837⟩,⟨(R Z700 u74 74),(R (R Z1632 u28 28) u64 64),(R (R u56 Z2880 56) u64 64),(R (R Z3955 u12 12) u51 51)⟩,⟨(R u26 Z882 26),(R u37 Z1911 37),Z3306,Z4059⟩,⟨Z1109,Z2369,Z3604,Z1109⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u71 Z1172 71),Z2444,Z3661⟩,⟨(R u71 Z368 71),(R Z1496 u94 94),(R u101 Z2729 101),(R Z3895 u12 12)⟩,⟨(R u71 Z748 71),(R u42 Z1726 42),(R u121 Z3029 121),Z3983⟩,⟨Z952,(R u101 (R u71 Z1999 71) 101),Z3382,Z4091⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u56 Z1202 56),(R u121 Z2519 121),Z3739⟩,⟨(R Z541 u107 107),Z1558,(R u56 Z2768 56),Z3914⟩,⟨Z799,Z1822,(R u63 (R u57 Z3117 57) 63),Z4004⟩,⟨(R Z1017 u92 92),(R (R (R u43 (R Z2191 u41 41) 43) u44 44) u59 59),Z3508,Z4119⟩⟩,⟨⟨Z247,(R u57 Z1253 57),(R Z2591 u122 122),Z3782⟩,⟨Z629,Z1591,(R u63 (R u56 Z2815 56) 63),(R Z3940 u12 12)⟩,⟨(R u65 Z853 65),(R u37 (R Z1888 u5 5) 37),(R (R Z3207 u94 94) u122 122),Z4043⟩,⟨Z1067,(R u101 Z2311 101),Z3570,(R (R Z4159 u51 51) u60 60)⟩⟩,⟨⟨(R u71 Z331 71),(R Z1367 u59 59),Z2676,Z3866⟩,⟨(R (R Z704 u74 74) u94 94),(R (R Z1653 u92 92) u94 94),(R (R u56 Z2885 56) u64 64),(R Z3961 u14 14)⟩,⟨Z902,(R u101 Z1933 101),(R (R Z3315 u120 120) u127 127),Z4065⟩,⟨(R Z1123 u94 94),(R Z2376 u106 106),Z3616,(R Z1123 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1182,(R (R Z2461 u44 44) u64 64),Z3670⟩,⟨(R u65 Z424 65),(R u26 Z1505 26),(R u101 Z2742 101),Z3899⟩,⟨Z778,Z1751,Z3095,Z3987⟩,⟨Z964,(R u56 Z2025 56),Z3424,(R Z4097 u60 60)⟩⟩,⟨⟨(R (R Z162 u2 2) u12 12),Z1219,(R u121 Z2532 121),Z3760⟩,⟨Z590,(R u63 Z1563 63),Z2778,Z3920⟩,⟨Z803,Z1846,(R u121 Z3138 121),Z4010⟩,⟨(R Z1021 u92 92),Z2266,Z3515,(R Z4123 u51 51)⟩⟩,⟨⟨Z288,(R u121 Z1279 121),Z2641,Z3827⟩,⟨Z641,Z1606,(R (R Z2857 u120 120) u127 127),(R Z3945 u12 12)⟩,⟨Z865,(R u101 Z1895 101),(R u63 Z3226 63),Z4048⟩,⟨Z1098,(R u42 Z2330 42),Z3577,Z1098⟩⟩,⟨⟨(R u7 Z336 7),(R Z1389 u92 92),Z2683,Z3875⟩,⟨(R u7 Z713 7),(R (R Z1658 u92 92) u94 94),(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59),(R Z3966 u14 14)⟩,⟨(R Z911 u90 90),(R u101 Z1938 101),Z3322,Z4069⟩,⟨(R Z1128 u94 94),Z2382,Z3620,(R Z1128 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u7 Z1149 7),(R u63 Z2392 63),Z3649⟩,⟨(R u7 Z342 7),Z1447,(R Z2696 u120 120),Z3880⟩,⟨(R u7 Z723 7),(R u101 (R u65 Z1692 65) 101),(R u121 Z2939 121),(R Z3973 u14 14)⟩,⟨Z919,Z1958,Z3333,Z4077⟩⟩,⟨⟨Z88,Z1193,Z2486,Z3716⟩,⟨Z493,Z1515,(R u56 Z2757 56),Z3906⟩,⟨Z788,(R Z1763 u106 106),(R (R Z3104 u92 92) u122 122),(R Z3994 u51 51)⟩,⟨Z976,Z2055,Z3445,Z4104⟩⟩,⟨⟨Z182,(R Z1232 u120 120),(R Z2562 u58 58),Z3769⟩,⟨(R Z597 u92 92),(R u63 Z1572 63),Z2797,(R Z3929 u51 51)⟩,⟨(R u1 Z821 1),Z1854,(R (R Z3180 u58 58) u64 64),Z4034⟩,⟨(R Z1046 u5 5),(R (R Z2271 u106 106) u107 107),Z3531,Z4147⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R (R (R u26 Z1310 26) u28 28) u58 58),Z2646,Z3832⟩,⟨Z682,(R (R Z1629 u28 28) u64 64),(R u56 Z2869 56),(R Z3950 u12 12)⟩,⟨(R u26 Z875 26),(R u101 (R Z1904 u69 69) 101),(R (R u63 (R Z3236 u59 59) 63) u64 64),Z4054⟩,⟨Z1105,Z2358,Z3593,Z1105⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u71 Z1167 71),(R (R Z2434 u107 107) u127 127),Z3654⟩,⟨(R u71 Z365 71),Z1489,(R u37 Z2712 37),Z3884⟩,⟨(R u71 Z739 71),Z1712,(R u121 Z2944 121),(R Z3978 u14 14)⟩,⟨Z947,(R u37 (R u7 Z1974 7) 37),Z3353,Z4084⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u56 Z1197 56),(R u57 Z2497 57),Z3724⟩,⟨Z522,Z1555,(R u56 Z2765 56),Z3910⟩,⟨Z796,(R Z1817 u107 107),(R u57 Z3111 57),Z4001⟩,⟨(R Z995 u28 28),(R (R Z2112 u106 106) u107 107),Z3501,(R Z4111 u60 60)⟩⟩,⟨⟨Z186,(R u57 (R u26 Z1242 26) 57),(R Z2588 u122 122),Z3776⟩,⟨(R (R (R Z620 u5 5) u9 9) u14 14),Z1584,(R Z2803 u120 120),Z3935⟩,⟨(R u65 Z843 65),Z1868,Z3186,Z4038⟩,⟨Z1058,(R Z2299 u41 41),Z3566,(R Z4153 u51 51)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z1364 u28 28) u59 59),Z2663,Z3841⟩,⟨(R (R Z701 u74 74) u94 94),Z1641,(R (R u56 Z2881 56) u64 64),(R (R Z3957 u12 12) u60 60)⟩,⟨Z891,(R u37 Z1912 37),Z3309,(R Z4060 u51 51)⟩,⟨Z1112,Z2370,Z3613,Z1112⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u71 Z1174 71),(R (R Z2456 u44 44) u64 64),Z3663⟩,⟨(R u71 Z369 71),(R Z1497 u94 94),(R u101 Z2732 101),(R Z3896 u12 12)⟩,⟨(R u71 Z751 71),(R u42 Z1729 42),(R u121 Z3040 121),Z3984⟩,⟨Z956,(R u101 (R u71 Z2000 71) 101),Z3384,Z4092⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1209,(R u121 Z2523 121),Z3756⟩,⟨(R Z545 u107 107),Z1559,(R u56 Z2769 56),Z3915⟩,⟨Z800,Z1830,(R u63 (R u57 Z3118 57) 63),Z4005⟩,⟨(R Z1018 u92 92),(R (R (R u43 (R Z2193 u41 41) 43) u44 44) u59 59),Z3509,Z4120⟩⟩,⟨⟨(R (R (R Z269 u2 2) u5 5) u14 14),(R u121 Z1274 121),(R Z2592 u122 122),Z3783⟩,⟨Z631,(R Z1603 u127 127),Z2845,(R Z3941 u12 12)⟩,⟨(R u65 Z856 65),(R u101 Z1889 101),(R (R Z3209 u94 94) u122 122),Z4044⟩,⟨(R Z1072 u69 69),(R u101 Z2320 101),Z3572,(R Z4160 u51 51)⟩⟩,⟨⟨(R u71 Z332 71),Z1379,Z2677,Z3868⟩,⟨Z705,(R (R Z1654 u92 92) u94 94),(R u57 Z2923 57),(R Z3963 u14 14)⟩,⟨Z903,(R u101 Z1934 101),Z3318,Z4066⟩,⟨(R Z1124 u94 94),(R Z2377 u106 106),Z3617,(R Z1124 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1184,Z2473,Z3707⟩,⟨(R u65 Z427 65),(R u26 Z1507 26),Z2748,Z3900⟩,⟨(R (R Z779 u12 12) u14 14),Z1754,(R Z3099 u122 122),Z3988⟩,⟨Z966,(R u56 Z2028 56),Z3425,(R Z4098 u60 60)⟩⟩,⟨⟨(R (R Z163 u2 2) u12 12),Z1220,Z2541,Z3761⟩,⟨(R (R Z593 u74 74) u92 92),(R u63 Z1566 63),Z2784,Z3925⟩,⟨Z809,Z1847,(R u121 Z3149 121),Z4011⟩,⟨(R Z1022 u92 92),Z2267,Z3517,(R Z4126 u60 60)⟩⟩,⟨⟨Z290,(R u121 Z1280 121),Z2642,Z3828⟩,⟨Z644,Z1609,(R u56 Z2860 56),(R Z3946 u12 12)⟩,⟨(R u26 Z866 26),(R u101 Z1896 101),(R u63 Z3231 63),Z4050⟩,⟨Z1099,(R u42 Z2335 42),Z3578,Z1099⟩⟩,⟨⟨(R u7 Z338 7),(R Z1390 u92 92),Z2687,Z3876⟩,⟨(R u7 Z714 7),Z1659,(R u121 Z2935 121),(R Z3967 u14 14)⟩,⟨(R Z912 u90 90),(R u101 Z1939 101),Z3325,Z4072⟩,⟨Z1129,(R u43 Z2383 43),Z3635,Z1129⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u71 Z1161 71),(R u63 (R u43 Z2394 43) 63),Z3651⟩,⟨(R u7 Z343 7),Z1469,(R Z2699 u120 120),Z3881⟩,⟨(R u7 Z725 7),(R u101 (R u65 Z1698 65) 101),(R u121 Z2940 121),(R Z3974 u14 14)⟩,⟨Z922,(R u37 (R u7 Z1962 7) 37),Z3339,Z4079⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1194,Z2487,Z3718⟩,⟨(R u43 Z512 43),(R u26 Z1518 26),Z2758,Z3907⟩,⟨Z790,Z1765,Z3105,(R Z3996 u60 60)⟩,⟨(R Z991 u28 28),(R Z2058 u120 120),Z3449,Z4107⟩⟩,⟨⟨Z183,(R Z1233 u120 120),(R Z2563 u58 58),Z3773⟩,⟨(R (R Z598 u74 74) u92 92),Z1580,Z2798,(R Z3930 u51 51)⟩,⟨(R u1 Z827 1),Z1859,(R (R Z3181 u58 58) u64 64),Z4035⟩,⟨(R Z1049 u5 5),Z2276,Z3534,(R Z4148 u51 51)⟩⟩,⟨⟨(R u71 Z320 71),Z1341,Z2647,Z3833⟩,⟨Z687,(R Z1630 u64 64),(R u56 Z2875 56),(R Z3953 u12 12)⟩,⟨Z877,(R u37 Z1906 37),Z3302,Z4055⟩,⟨Z1106,Z2359,Z3596,Z1106⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u71 Z1169 71),Z2435,Z3656⟩,⟨(R u71 Z366 71),(R Z1494 u94 94),(R u37 Z2716 37),Z3885⟩,⟨(R u71 Z742 71),(R u42 Z1723 42),(R (R u121 Z2945 121) u122 122),Z3980⟩,⟨Z948,(R u101 (R u71 Z1988 71) 101),Z3359,Z4089⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u56 Z1200 56),(R Z2511 u51 51),Z3733⟩,⟨Z525,Z1556,(R u56 Z2766 56),Z3912⟩,⟨Z797,Z1818,(R u57 Z3112 57),Z4002⟩,⟨(R Z996 u28 28),(R u42 (R u10 Z2135 10) 42),Z3505,Z4112⟩⟩,⟨⟨Z187,(R u57 (R u26 Z1244 26) 57),(R Z2589 u122 122),Z3778⟩,⟨(R (R (R Z621 u5 5) u9 9) u14 14),Z1585,Z2806,Z3936⟩,⟨(R u65 Z847 65),Z1869,Z3198,Z4039⟩,⟨Z1060,(R u101 Z2304 101),Z3568,(R Z4155 u60 60)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z1365 u28 28) u59 59),(R u56 Z2666 56),Z3854⟩,⟨(R Z702 u94 94),Z1642,(R (R u56 Z2883 56) u64 64),(R Z3958 u12 12)⟩,⟨Z894,(R u37 Z1913 37),(R (R Z3311 u120 120) u127 127),(R Z4062 u60 60)⟩,⟨Z1115,Z2371,Z3614,Z1115⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u71 Z1175 71),(R (R Z2458 u44 44) u64 64),Z3665⟩,⟨(R u71 Z370 71),(R Z1498 u94 94),(R u101 Z2736 101),(R Z3897 u14 14)⟩,⟨Z758,(R Z1735 u2 2),Z3083,Z3985⟩,⟨Z958,Z2011,Z3385,(R Z4093 u51 51)⟩⟩,⟨⟨Z141,Z1210,(R u121 Z2525 121),Z3758⟩,⟨Z579,(R u63 Z1560 63),Z2771,Z3916⟩,⟨Z801,(R Z1839 u44 44),(R u121 Z3136 121),Z4006⟩,⟨Z1019,(R (R (R u43 (R Z2194 u41 41) 43) u44 44) u59 59),Z3510,Z4121⟩⟩,⟨⟨Z284,(R u121 Z1276 121),(R Z2593 u122 122),Z3810⟩,⟨Z635,(R Z1604 u127 127),(R (R Z2853 u120 120) u127 127),(R Z3943 u12 12)⟩,⟨Z859,(R u101 Z1891 101),(R (R Z3210 u94 94) u122 122),(R Z4045 u51 51)⟩,⟨Z1076,Z2325,Z3574,(R Z4165 u60 60)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1384,Z2681,Z3873⟩,⟨(R u7 Z707 7),(R (R Z1655 u92 92) u94 94),(R u57 Z2925 57),(R Z3964 u14 14)⟩,⟨Z906,(R u101 Z1936 101),Z3319,Z4067⟩,⟨(R Z1126 u94 94),(R Z2378 u106 106),Z3618,(R Z1126 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1187,Z2475,Z3708⟩,⟨(R u65 Z428 65),Z1509,Z2753,Z3901⟩,⟨(R (R Z780 u12 12) u14 14),(R Z1759 u106 106),(R (R Z3100 u92 92) u122 122),Z3989⟩,⟨Z969,(R u56 Z2030 56),Z3430,Z4099⟩⟩,⟨⟨Z178,Z1222,Z2547,Z3762⟩,⟨(R Z594 u74 74),(R u63 Z1568 63),Z2786,Z3926⟩,⟨Z811,Z1848,(R u121 Z3150 121),(R Z4012 u51 51)⟩,⟨Z1023,Z2268,Z3521,(R Z4127 u60 60)⟩⟩,⟨⟨Z291,(R Z1282 u90 90),Z2643,Z3829⟩,⟨(R Z647 u69 69),Z1614,(R u56 Z2862 56),(R Z3947 u12 12)⟩,⟨Z868,(R u101 Z1898 101),(R (R u63 (R Z3232 u59 59) 63) u64 64),Z4051⟩,⟨Z1101,(R u42 Z2340 42),Z3579,Z1101⟩⟩,⟨⟨(R u7 Z339 7),(R Z1391 u92 92),Z2688,Z3877⟩,⟨(R u7 Z716 7),(R u37 (R u1 Z1666 1) 37),(R u121 Z2936 121),(R Z3968 u14 14)⟩,⟨(R Z916 u90 90),(R u101 Z1940 101),Z3327,Z4073⟩,⟨(R u7 Z1132 7),(R u63 Z2385 63),Z3641,(R u7 Z1132 7)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2376024 ok2376024)
