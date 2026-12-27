import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2305422 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 13893025846) (lf 286739) (lf 286739)) (lf 12819243183) (lf 188022797254726) (lf 3514795)) (node (node (lf 11879587985) (lf 126458870415456) (lf 11879587985) (lf 11879587985)) (lf 16711688375) (lf 140202699612319) (lf 3473729)) (node (lf 2214846491) (lf 175926222913568) (lf 132506789159081) (lf 3342703)) (node (lf 125906229502117) (lf 7315497029) (lf 111225344864161882050265136) (lf 105563317338136))) (node (node (node (lf 581639) (lf 109964048269376) (lf 581639) (lf 581639)) (lf 35737416605713) (lf 1794139) (lf 3408153)) (node (node (lf 10182981044251920580612) (lf 139654889193596) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 1414162721943142426) (lf 1013431976714764496) (lf 3162443)) (node (lf 35736342700049) (lf 46734143692805) (lf 68727060930637) (lf 3391869)) (node (lf 1384489) (lf 778319) (lf 203417839091762) (lf 102265856147496))) (node (node (node (lf 756688309946753158) (lf 2031683) (lf 756688309946753158) (lf 756688309946753158)) (lf 132504104607917) (lf 68725987057741) (lf 3408169)) (node (lf 1253401) (lf 12685107381) (lf 130307766132933) (lf 3473751)) (node (lf 123705863905425) (lf 126457663250566) (lf 132507057627309) (lf 11543830572)) (node (lf 1400875) (lf 132505178579145) (lf 1711436586065690716) (lf 102266124582956))) (node (node (node (lf 1695919) (lf 15435874383) (lf 1695919) (lf 1695919)) (lf 169328347856916) (lf 16980386013) (lf 3506485)) (node (lf 1270064574955216914) (lf 140200686117051) (lf 62129454243881) (lf 3490145)) (node (lf 24741763391523) (lf 7969930299079227113608) (lf 69826438291503) (lf 1867783)) (node (lf 11068532859376786292772) (lf 1744981) (lf 17114710206) (lf 109963242962996)))) (node (node (node (node (lf 1327238) (lf 126456051843126) (lf 1327238) (lf 1327238)) (lf 16040452267) (lf 1540282755110715414) (lf 3244301)) (node (node (lf 1543675923) (lf 15436906598) (lf 1543675923) (lf 1543675923)) (lf 16711688373) (lf 53332690051153) (lf 3178821)) (node (lf 6375596059) (lf 175926222913568) (lf 1925227) (lf 3457393)) (node (lf 56627600613411) (lf 14027432133) (lf 132507192107217) (lf 13892780056))) (node (node (node (lf 1630343) (lf 15302393920) (lf 1630343) (lf 1630343)) (lf 62125695639569) (lf 6376087579) (lf 3522841)) (node (lf 14295670933) (lf 11585104749883086422042) (lf 1013431976446263456) (lf 3293515)) (node (lf 10625756950164884619280) (lf 117111747322053) (lf 13429734148749316948012) (lf 3539325)) (node (lf 26940786647049) (lf 1827023) (lf 8389615723) (lf 11274936360))) (node (node (node (lf 1207006484530044932) (lf 123158724870216) (lf 1207006484530044932) (lf 1207006484530044932)) (lf 132504104607889) (lf 12839492372788973043788) (lf 3522857)) (node (lf 18143619751945) (lf 16980091067) (lf 61029942616103) (lf 3195229)) (node (lf 2617548835) (lf 44535120437257) (lf 139104127393965) (lf 12214919222)) (node (lf 10994520702001000833058) (lf 132506252353737) (lf 16980345020) (lf 116559775957036))) (node (node (node (lf 3288473609) (lf 2031823) (lf 3288473609) (lf 3288473609)) (lf 103366241058964) (lf 16980353229) (lf 3424567)) (node (lf 119859250970779) (lf 105015911309487) (lf 136904835916005) (lf 3408231)) (node (lf 24741763391493) (lf 876611) (lf 140203907735783) (lf 16107044871)) (node (lf 6936768500368374268044) (lf 1531274456545771588) (lf 3162371) (lf 123157382692916)))) (node (node (node (node (lf 2483134469) (lf 139650191573046) (lf 2483134469) (lf 2483134469)) (lf 8781505959783715651750) (lf 119311307448473) (lf 3244303)) (node (node (lf 1220629) (lf 17047519358) (lf 1220629) (lf 1220629)) (lf 16711688361) (lf 1585320401457348640) (lf 3211591)) (node (lf 10671579287) (lf 12953559217) (lf 8255266859) (lf 3391859)) (node (lf 56628540137507) (lf 14832738501) (lf 1085498367919587536) (lf 126454038577176))) (node (node (node (lf 40134925950981) (lf 138551351017536) (lf 40134925950981) (lf 40134925950981)) (lf 106114751783085) (lf 14967070875) (lf 3326235)) (node (lf 1677910035) (lf 104466222637210) (lf 1876131) (lf 3375445)) (node (lf 123705863954585) (lf 116561924391109) (lf 139104127639781) (lf 3441023)) (node (lf 10920940892388331929636) (lf 44535388905489) (lf 8523833435) (lf 15302197288))) (node (node (node (lf 139271) (lf 16644636744) (lf 139271) (lf 139271)) (lf 3557187619) (lf 139103053766869) (lf 3391789)) (node (lf 1261025489527668744) (lf 16980123837) (lf 1612349146718330918) (lf 3244383)) (node (lf 10699336765825203077155) (lf 12101532526851584983048) (lf 62129856929895) (lf 13422362631)) (node (lf 102815948431523) (lf 8265082710607389065360) (lf 2089087) (lf 131952938975276))) (node (node (node (lf 5436219409) (lf 123159530176596) (lf 5436219409) (lf 5436219409)) (lf 1396146124410372118) (lf 8523620447) (lf 3359035)) (node (lf 14832328853) (lf 140200551866527) (lf 136904835915977) (lf 3539303)) (node (lf 95119098552483) (lf 1925325) (lf 140203773452463) (lf 16912449543)) (node (lf 8707709976289488437388) (lf 121510599237829) (lf 3252619) (lf 16644472884)))) (node (node (node (node (lf 1105927) (lf 123157785346106) (lf 1105927) (lf 1105927)) (lf 62125695688745) (lf 136903761928345) (lf 3490065)) (node (node (lf 29138736029701) (lf 16644964464) (lf 29138736029701) (lf 29138736029701)) (lf 1116998272919437480) (lf 123710025212113) (lf 3424585)) (node (lf 14966841503) (lf 581699) (lf 16040943787) (lf 3449251)) (node (lf 127005875298467) (lf 14832738445) (lf 1085497268139327664) (lf 139648178307096))) (node (node (node (lf 40134926082057) (lf 15033172035) (lf 40134926082057) (lf 40134926082057)) (lf 106114751766697) (lf 68725987057755) (lf 3211559)) (node (lf 3691175955) (lf 106115557187757) (lf 15906709733) (lf 3490133)) (node (lf 15100813465) (lf 6912811079) (lf 132507057823949) (lf 10200743943)) (node (lf 15637749925) (lf 62128917192721) (lf 2072701) (lf 138549740404776))) (node (node (node (lf 1433745) (lf 14228774996) (lf 1433745) (lf 1433745)) (lf 3691405331) (lf 139103322218709) (lf 3375413)) (node (lf 10805780617) (lf 16980091053) (lf 131407277777063) (lf 3375457)) (node (lf 11476983971) (lf 119311039013061) (lf 69826572574767) (lf 14227767303)) (node (lf 1417261) (lf 6107603027) (lf 210015244730462) (lf 100067638165556))) (node (node (node (lf 14026940557) (lf 16644735060) (lf 14026940557) (lf 14026940557)) (lf 104465886920854) (lf 8523603999) (lf 3350935)) (node (lf 990895282853200012) (lf 9371810785588751483038) (lf 136904835899593) (lf 3309933)) (node (lf 125905692565667) (lf 5436448837) (lf 9372022478413690945710) (lf 94568200896536)) (node (lf 7449485359) (lf 118761551593620) (lf 3350935) (lf 105565330604086))))) (node (node (node (node (node (lf 548899) (lf 116560447045686) (lf 548899) (lf 548899)) (lf 16040468655) (lf 188022797254678) (lf 3547567)) (node (node (lf 14027071633) (lf 131956428636256) (lf 14027071633) (lf 14027071633)) (lf 12282306713) (lf 1008928926708908190) (lf 3506497)) (node (lf 2214846487) (lf 21475369008) (lf 136904835670185) (lf 3375473)) (node (lf 1026919682362613922) (lf 5167947789) (lf 13577312605488510795824) (lf 10201096216))) (node (node (node (lf 1122439) (lf 13893107776) (lf 1122439) (lf 1122439)) (lf 62126769446957) (lf 6376104027) (lf 3424537)) (node (lf 12147957909) (lf 1414197357163462698) (lf 8302034753247350751392) (lf 3195211)) (node (lf 53328528744465) (lf 46734412128261) (lf 68727060930605) (lf 3416479)) (node (lf 26940786663461) (lf 909391) (lf 16712016089) (lf 105564391079976))) (node (node (node (lf 900812294115631238) (lf 16912449603) (lf 900812294115631238) (lf 900812294115631238)) (lf 132503030833297) (lf 68725718556749) (lf 3424553)) (node (lf 18143619768341) (lf 139100906021045) (lf 1062977070777794724) (lf 3490135)) (node (lf 123708011454609) (lf 1646665) (lf 139104127590605) (lf 12080021511)) (node (lf 32438747504683) (lf 132506252353741) (lf 208915598770268) (lf 105564659515436))) (node (node (node (lf 927837191354318982) (lf 16107044943) (lf 927837191354318982) (lf 927837191354318982)) (lf 1387137825643986964) (lf 139103053717709) (lf 3522869)) (node (lf 12550660251) (lf 140200686117047) (lf 57731273269289) (lf 3514795)) (node (lf 29139809902627) (lf 8560226109437932765320) (lf 110620845065368920025317422) (lf 1867911)) (node (lf 11068532859376786243596) (lf 51132995625029) (lf 17114579134) (lf 12080242740)))) (node (node (node (node (lf 1409359877) (lf 131953610063926) (lf 1409359877) (lf 1409359877)) (lf 12819226791) (lf 136904298930389) (lf 3326221)) (node (node (lf 1812111379) (lf 16107995248) (lf 1812111379) (lf 1812111379)) (lf 12148088985) (lf 53332690051105) (lf 3195205)) (node (lf 6375596055) (lf 175926222913568) (lf 7449976939) (lf 3482023)) (node (lf 30239724216359) (lf 14832771277) (lf 132507192074449) (lf 116558433779736))) (node (node (node (lf 1122313) (lf 126456722931776) (lf 1122313) (lf 1122313)) (lf 62126769446929) (lf 6107586587) (lf 3195163)) (node (lf 116560313385109) (lf 105015911211163) (lf 1013430876934635680) (lf 3342667)) (node (lf 10625756967207516225552) (lf 125907840344261) (lf 132507057873125) (lf 3359103)) (node (lf 57727649128485) (lf 1958095) (lf 8389615707) (lf 13892911144))) (node (node (node (lf 11611021453) (lf 15302459464) (lf 11611021453) (lf 11611021453)) (lf 7084346957107568115856) (lf 123709890978005) (lf 3195179)) (node (lf 1261025489527685140) (lf 139101174472885) (lf 57731273252903) (lf 3277149)) (node (lf 2885984291) (lf 57729259970569) (lf 8855504637150434525356) (lf 12483354682)) (node (lf 10994736874783114616866) (lf 123709085524113) (lf 139104060407996) (lf 123156845821996))) (node (node (node (lf 5435957257) (lf 16912449615) (lf 5435957257) (lf 5435957257)) (lf 1499191) (lf 1826911) (lf 3473719)) (node (lf 10805797013) (lf 105015911309471) (lf 128108608659625) (lf 3424615)) (node (lf 29139809902597) (lf 876635) (lf 140203907735727) (lf 16107233392)) (node (lf 8707655931444491223180) (lf 1531274456545771540) (lf 3187075) (lf 15302295604)))) (node (node (node (node (lf 4630618117) (lf 109963645616186) (lf 4630618117) (lf 4630618117)) (lf 1450033) (lf 136903762026649) (lf 3260687)) (node (node (lf 29138736029715) (lf 131956831289446) (lf 29138736029715) (lf 29138736029715)) (lf 16711688345) (lf 1585320401457250336) (lf 3227975)) (node (lf 12819095707) (lf 12953559201) (lf 13355992209000642732074) (lf 3424627)) (node (lf 56628540203047) (lf 15906480325) (lf 1085498367919587504) (lf 131951596797976))) (node (node (node (lf 22541666230281) (lf 139650862661696) (lf 22541666230281) (lf 22541666230281)) (lf 132503030849709) (lf 122060556427418) (lf 3178785)) (node (lf 30238650343447) (lf 855787295844155546) (lf 1925351) (lf 3391829)) (node (lf 123708011454623) (lf 125358017413317) (lf 130307900350637) (lf 3473791)) (node (lf 10920940888539839889416) (lf 62128917192781) (lf 8523833403) (lf 126455112319016))) (node (node (node (lf 9961593105864873607174) (lf 138551887888456) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3557187603) (lf 14832853205) (lf 3457325)) (node (lf 10805780631) (lf 12685058221) (lf 1612345848116068390) (lf 3277151)) (node (lf 11208532131) (lf 12101532530700077023240) (lf 69826572574827) (lf 13422878792)) (node (lf 129205167038635) (lf 8855378520966094717072) (lf 69827243663455) (lf 16644407340))) (node (node (node (lf 82209907429036952849055752) (lf 15302557780) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 170427993604118) (lf 6510338079) (lf 3391803)) (node (lf 846764701211852940) (lf 140200551833775) (lf 136904835915945) (lf 3211625)) (node (lf 99517145063587) (lf 1925339) (lf 9372026984762366017742) (lf 16912539772)) (node (lf 1433647) (lf 120960776315076) (lf 3285391) (lf 138550545711156)))) (node (node (node (node (lf 73735) (lf 15302344762) (lf 73735) (lf 73735)) (lf 62126769446959) (lf 1117015867454554312) (lf 3178773)) (node (node (lf 46730922074117) (lf 138554572243056) (lf 46730922074117) (lf 46730922074117)) (lf 1116998272919339160) (lf 123710025179345) (lf 3457353)) (node (lf 1318945) (lf 680003) (lf 1941613) (lf 3187075)) (node (lf 6715398561535624495238) (lf 8707854109071898083468) (lf 1007699) (lf 94569274638376))) (node (node (node (lf 79791760605864921497911300) (lf 1867843) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 97318390276241) (lf 68725718605909) (lf 3260711)) (node (lf 3691241495) (lf 12953559227) (lf 15638241477) (lf 3359063)) (node (lf 12953329809) (lf 98531217785703672605851654) (lf 132507057823917) (lf 10201653272)) (node (lf 11879653513) (lf 101553901283135817486237712) (lf 1711436586065690716) (lf 139649252048936))) (node (node (node (lf 1302663) (lf 15033172047) (lf 1302663) (lf 1302663)) (lf 3959840803) (lf 15101305045) (lf 3391797)) (node (lf 14563942553) (lf 106115691405495) (lf 1071984270166769830) (lf 3408225)) (node (lf 1368227) (lf 128107132035269) (lf 69826438324327) (lf 14228185172)) (node (lf 59926672416811) (lf 5704933395) (lf 210015244632158) (lf 102266661453876))) (node (node (node (lf 10805715081) (lf 138552693194836) (lf 10805715081) (lf 10805715081)) (lf 12282405033) (lf 105785658228184424664121374) (lf 3375425)) (node (lf 990895282450497676) (lf 9371810785588483047582) (lf 136904835899561) (lf 3211631)) (node (lf 125906229436579) (lf 6241787981) (lf 1974385) (lf 98966247473176)) (node (lf 7449468971) (lf 120960574849172) (lf 3416479) (lf 12214362166))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 123157516910646) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11745452199) (lf 188021991850006) (lf 3383707)) (node (node (lf 14027202705) (lf 16644833376) (lf 14027202705) (lf 14027202705)) (lf 16711606441) (lf 1144037465621381278) (lf 3522881)) (node (lf 6375612447) (lf 21475368992) (lf 8855486620552901755048) (lf 3408241)) (node (lf 1368103) (lf 7315628109) (lf 13577312605488242360368) (lf 109961363914776))) (node (node (node (lf 1237127) (lf 116561118134336) (lf 1237127) (lf 1237127)) (lf 35737416572945) (lf 6241869907) (lf 3473689)) (node (lf 14295441557) (lf 1414197357163462682) (lf 1013431976714764448) (lf 3244363)) (node (lf 53330676293657) (lf 11953832472922519257092) (lf 62129722466349) (lf 3441021)) (node (lf 57727112241189) (lf 1712335) (lf 16712007896) (lf 11274838056))) (node (node (node (lf 1155085) (lf 13422420040) (lf 1155085) (lf 1155085)) (lf 132504104607913) (lf 12839366271999406669900) (lf 3457321)) (node (lf 13745439023113) (lf 12685107373) (lf 1892455) (lf 3539287)) (node (lf 8265006124671624741008) (lf 44535120453641) (lf 139104127590573) (lf 12080701492)) (node (lf 58827026571307) (lf 123709085556881) (lf 16980476124) (lf 11543273516))) (node (node (node (lf 1187857) (lf 16107823216) (lf 1187857) (lf 1187857)) (lf 1387137825643986964) (lf 14832804045) (lf 3359031)) (node (lf 14698143899) (lf 140200686117039) (lf 62129453998121) (lf 3539297)) (node (lf 29140078338083) (lf 8560262138234951729288) (lf 110621361578709332567638062) (lf 15435874311)) (node (lf 95119232770189) (lf 51132995624981) (lf 140203706269886) (lf 13893009460)))) (node (node (node (node (lf 2483101701) (lf 16644489270) (lf 2483101701) (lf 2483101701)) (lf 16040452263) (lf 123709622493337) (lf 3162383)) (node (node (lf 3422724115) (lf 2031844) (lf 3422724115) (lf 3422724115)) (lf 16711590057) (lf 1585320401457348688) (lf 3227973)) (node (lf 12819112095) (lf 12953575613) (lf 7315742763) (lf 3539313)) (node (lf 56628003282983) (lf 15906513101) (lf 132507192074417) (lf 123155503644696))) (node (node (node (lf 22541666164741) (lf 131954281152576) (lf 22541666164741) (lf 22541666164741)) (lf 91882494582086001678942224) (lf 104576584825608357357961242) (lf 3244315)) (node (lf 1237015) (lf 855787295844155546) (lf 1892581) (lf 3178833)) (node (lf 12953329823) (lf 125908377215173) (lf 139104396091627) (lf 3383707)) (node (lf 57727112224777) (lf 1712209) (lf 8389615675) (lf 116559507521576))) (node (node (node (lf 13758505101) (lf 126457259802696) (lf 13758505101) (lf 13758505101)) (lf 3691421747) (lf 139103322218715) (lf 3244331)) (node (lf 1261021641035644936) (lf 12953559213) (lf 61029808136231) (lf 3342685)) (node (lf 3422855203) (lf 12101532530700077023300) (lf 9298226494919463764140) (lf 12886007872)) (node (lf 10994736881380318601250) (lf 132505178546321) (lf 139104060407996) (lf 15302230060))) (node (node (node (lf 3288604689) (lf 16913129596) (lf 3288604689) (lf 3288604689)) (lf 170427993702438) (lf 6510338139) (lf 3506487)) (node (lf 10805797005) (lf 140200551866551) (lf 136905372803303) (lf 3457383)) (node (lf 29140078338053) (lf 12175328519692063703106) (lf 140203773485287) (lf 2031623)) (node (lf 8707709976289488486540) (lf 1531270608053633044) (lf 3195139) (lf 126455917625396)))) (node (node (node (node (lf 2483200005) (lf 13893058618) (lf 2483200005) (lf 2483200005)) (lf 35737416622125) (lf 136904298930377) (lf 3293455)) (node (node (lf 46730922074131) (lf 16644882534) (lf 46730922074131) (lf 46730922074131)) (lf 16711491737) (lf 1585320401323032608) (lf 3375433)) (node (lf 14966579355) (lf 869299194305052832) (lf 16040960235) (lf 3539315)) (node (lf 88859811084653856798556166) (lf 13758931085) (lf 1085498367919390896) (lf 16644243480))) (node (node (node (lf 40133852274697) (lf 13422362691) (lf 40133852274697) (lf 40133852274697)) (lf 132503030849705) (lf 1810525) (lf 3359011)) (node (lf 2080579607) (lf 103366643761306) (lf 1892515) (lf 3424597)) (node (lf 10805780625) (lf 125358554316997) (lf 139104127639725) (lf 3506559)) (node (lf 10920940892388331929608) (lf 62128917192777) (lf 8255266875) (lf 131952670539816))) (node (node (node (lf 1187975) (lf 139651399532616) (lf 1187975) (lf 1187975)) (lf 3959873587) (lf 16980353243) (lf 3359023)) (node (lf 10268876937) (lf 139100905971885) (lf 13208364209916567142438) (lf 3318163)) (node (lf 11476967587) (lf 12101532530700077006856) (lf 69826572574823) (lf 1105999)) (node (lf 1053937981860438178) (lf 8855446076609906966672) (lf 1720444884832075870) (lf 138550008840236))) (node (node (node (lf 9731940489) (lf 126458065109076) (lf 9731940489) (lf 9731940489)) (lf 12819292327) (lf 69825498701855) (lf 3440955)) (node (lf 990879889287708812) (lf 140200551833759) (lf 136905372803301) (lf 3359083)) (node (lf 125905424130211) (lf 128657491869900) (lf 8855513644349823500462) (lf 17046757502)) (node (lf 3288719403) (lf 990910679573102740) (lf 3293443) (lf 139650057355316)))) (node (node (node (node (lf 188423) (lf 131953878499386) (lf 188423) (lf 188423)) (lf 35737416605737) (lf 1008925627771322520) (lf 3227927)) (node (node (lf 46732801155093) (lf 16913465468) (lf 46732801155093) (lf 46732801155093)) (lf 1116998272785121432) (lf 123709890961617) (lf 3490121)) (node (lf 35736342749209) (lf 1613893) (lf 68727060930667) (lf 3219847)) (node (lf 8486285992611741450374) (lf 663631) (lf 1007667) (lf 98967321215016))) (node (node (node (lf 110511187435657) (lf 15435874371) (lf 110511187435657) (lf 110511187435657)) (lf 132503030833321) (lf 53332555767885) (lf 3326247)) (node (lf 84022336846697872777953286) (lf 139101174472891) (lf 15906676933) (lf 3408215)) (node (lf 15100813457) (lf 113263121064070) (lf 139104396091597) (lf 11274616839)) (node (lf 15637815465) (lf 101553901350691461298487312) (lf 208915598884972) (lf 98967589650476))) (node (node (node (lf 1433735) (lf 1867855) (lf 1433735) (lf 1433735)) (lf 1482805) (lf 139103322218701) (lf 3424565)) (node (lf 7969714099905612644488) (lf 106115691405487) (lf 1908841) (lf 3440993)) (node (lf 1400995) (lf 128107668906181) (lf 61030076833839) (lf 15033171975)) (node (lf 59926672416805) (lf 745555) (lf 140203773386943) (lf 105565196386356))) (node (node (node (lf 11879456905) (lf 139652204838996) (lf 11879456905) (lf 11879456905)) (lf 12282405017) (lf 140202833862875) (lf 3408193)) (node (lf 990895282853150860) (lf 9371806279240076607646) (lf 136905372803273) (lf 3285391)) (node (lf 125905692598437) (lf 7315529805) (lf 62129856946225) (lf 100065759117336)) (node (lf 7449468967) (lf 990910679573102740) (lf 3449251) (lf 109963377180726))))) (node (node (node (node (node (lf 1335431) (lf 15302311990) (lf 1335431) (lf 1335431)) (lf 12819226795) (lf 188022797156374) (lf 3178761)) (node (node (lf 7674638256168252833928) (lf 138553498501216) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16711606425) (lf 1843297) (lf 3547567)) (node (lf 2080595991) (lf 175926222913568) (lf 9150634525732254580904) (lf 3441009)) (node (lf 30239321546787) (lf 7315496973) (lf 13577312604388730732592) (lf 10201194520))) (node (node (node (lf 1368199) (lf 123158187999296) (lf 1368199) (lf 1368199)) (lf 62126769446953) (lf 6241869851) (lf 3490073)) (node (lf 117110136316053) (lf 11585104749883086422042) (lf 1013431976714698912) (lf 3260747)) (node (lf 53330676293649) (lf 11953868503918561476612) (lf 68726792233005) (lf 3506557)) (node (lf 26940786663433) (lf 1695943) (lf 8523849851) (lf 109962437656616))) (node (node (node (lf 1207006482650996740) (lf 116561655005256) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 132503030800529) (lf 12839492374438441861196) (lf 3506473)) (node (lf 18143619768329) (lf 139100906021037) (lf 61029942616135) (lf 3391835)) (node (lf 1335331) (lf 57729259986953) (lf 130307497500845) (lf 12214255623)) (node (lf 32438613270563) (lf 132505178579089) (lf 16980476092) (lf 109962706092076))) (node (node (node (lf 2214731785) (lf 2031695) (lf 2214731785) (lf 2214731785)) (lf 169328347742228) (lf 16980353237) (lf 3408183)) (node (lf 14698373275) (lf 140200686117023) (lf 1621357445551800392) (lf 3359079)) (node (lf 29140078370853) (lf 8560262142083443769480) (lf 140203907735787) (lf 15436144742)) (node (lf 130303739125925) (lf 51132995510293) (lf 140203706269886) (lf 116560312827956)))) (node (node (node (node (lf 4630585349) (lf 138550679928886) (lf 4630585349) (lf 4630585349)) (lf 16040583343) (lf 136903762026697) (lf 3211535)) (node (node (lf 1812127763) (lf 16913301628) (lf 1812127763) (lf 1812127763)) (lf 16711590041) (lf 12986944728738600452128) (lf 3342661)) (node (lf 14966595743) (lf 106115691421873) (lf 7449960491) (lf 3359091)) (node (lf 56628540153895) (lf 14027432077) (lf 132507191877809) (lf 15302066200))) (node (node (node (lf 40133852209157) (lf 16644571200) (lf 40133852209157) (lf 40133852209157)) (lf 97318524526761) (lf 14967087323) (lf 3277083)) (node (lf 30238247673875) (lf 104466222637226) (lf 1925349) (lf 3211601)) (node (lf 15100813471) (lf 125908377247941) (lf 132507057873069) (lf 3408255)) (node (lf 10920688686960707141640) (lf 53331750395977) (lf 8523833451) (lf 123156577386536))) (node (node (node (lf 13758734477) (lf 131954818023496) (lf 13758734477) (lf 13758734477)) (lf 3959857203) (lf 15101305051) (lf 3309867)) (node (lf 1261025489527685128) (lf 139101174472877) (lf 1612349146718330950) (lf 3211615)) (node (lf 2886000675) (lf 12101424440460528091144) (lf 1957999) (lf 1105987)) (node (lf 102816082665643) (lf 132506252353681) (lf 139104060407996) (lf 126455380754476))) (node (node (node (lf 5436088337) (lf 17047347326) (lf 5436088337) (lf 5436088337)) (lf 170427993702422) (lf 69825498701915) (lf 3522871)) (node (lf 12684845205) (lf 140200551866543) (lf 132506789404873) (lf 3506535)) (node (lf 10773096719422698307588) (lf 1794253) (lf 140203773485231) (lf 2031751)) (node (lf 8707709974640019669132) (lf 1531274456545656852) (lf 3227907) (lf 131953475846196)))) (node (node (node (node (lf 4630814725) (lf 116560715481146) (lf 4630814725) (lf 4630814725)) (lf 35737416622121) (lf 136904298930329) (lf 3326223)) (node (node (lf 46732801122323) (lf 138553901154406) (lf 46732801122323) (lf 46732801122323)) (lf 864791196094234776) (lf 123710025212121) (lf 3408201)) (node (lf 14966579351) (lf 565315) (lf 1958123) (lf 3252619)) (node (lf 127005338443943) (lf 15906611405) (lf 1085498367650955440) (lf 138548666662936))) (node (node (node (lf 40134926016521) (lf 14227767363) (lf 40134926016521) (lf 40134926016521)) (lf 132504104607919) (lf 53332555817045) (lf 3178789)) (node (lf 3691192343) (lf 104466155389082) (lf 1925283) (lf 3473749)) (node (lf 12953329817) (lf 1630279) (lf 139104396091621) (lf 3539327)) (node (lf 10920940892388331913224) (lf 53331750363153) (lf 8255135803) (lf 16644374568))) (node (node (node (lf 1302673) (lf 14227767375) (lf 1302673) (lf 1302673)) (lf 3691405347) (lf 123709890928845) (lf 3178801)) (node (lf 14563877013) (lf 16980091061) (lf 1612349146650951718) (lf 3342687)) (node (lf 1351843) (lf 119311039013063) (lf 62129856897071) (lf 1695879)) (node (lf 1053944579064422562) (lf 696403) (lf 210015244730478) (lf 139649520484396))) (node (node (node (lf 11879456909) (lf 131955623329876) (lf 11879456909) (lf 11879456909)) (lf 12819292311) (lf 8523604059) (lf 3522875)) (node (lf 990895282853200020) (lf 7084410014100092207262) (lf 132506789388457) (lf 3441003)) (node (lf 99517413499043) (lf 1679437) (lf 9372026984762365821102) (lf 92369177608216)) (node (lf 3288719399) (lf 120960776315028) (lf 3326211) (lf 102266795671606)))) (node (node (node (node (lf 319495) (lf 138550948364346) (lf 319495) (lf 319495)) (lf 62125695672361) (lf 1117012018828214424) (lf 3375385)) (node (node (lf 46732801122309) (lf 17047683198) (lf 46732801122309) (lf 46732801122309)) (lf 1531963) (lf 123709622460577) (lf 3539273)) (node (lf 53330676293663) (lf 46734412161093) (lf 68726792478765) (lf 3375485)) (node (lf 8486322024707295297670) (lf 647239) (lf 679987) (lf 100066832859176))) (node (node (node (lf 110512261177481) (lf 16107044931) (lf 110512261177481) (lf 110512261177481)) (lf 106114751766673) (lf 68725987057749) (lf 3375401)) (node (lf 86871620378758) (lf 103916399665325) (lf 15369543845) (lf 3424599)) (node (lf 15101075617) (lf 1035941177416278150) (lf 139104396091565) (lf 11275395112)) (node (lf 8560081976655523119240) (lf 123709085556937) (lf 208915598884956) (lf 100067101294636))) (node (node (node (lf 1695903) (lf 1867983) (lf 1695903) (lf 1695903)) (lf 169328347856932) (lf 15101305037) (lf 3473717)) (node (lf 1269787) (lf 106115691405471) (lf 62129454243913) (lf 3473761)) (node (lf 1351717) (lf 8560262142083443769540) (lf 69826438324271) (lf 15033491552)) (node (lf 11068262641749675245580) (lf 679955) (lf 17114710238) (lf 12080144436))) (node (node (node (lf 14026940553) (lf 15302656096) (lf 14026940553) (lf 14026940553)) (lf 16711606453) (lf 140202833862815) (lf 3440961)) (node (lf 1302559) (lf 1581121) (lf 136905372803241) (lf 3309935)) (node (lf 125906229469349) (lf 6241755205) (lf 13577312605488510992432) (lf 102264782405656)) (node (lf 11142328842871013457958) (lf 6376022039) (lf 3482023) (lf 12214460470))))))
set_option maxRecDepth 524288 in
private def p2305422 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19744f485be94eb12b4257857883ab14640ea4a7382e207440f44a7187ba11b42004a6f8e4a16ea536c5a70bb129ae025813501f929a638d85e900091a3638b868c8d7f186c34a45fd8bfa1afa533c4d311be18fa532c26111fb23f41f546ab8d560db2531ca4114c3236c1824a5f813a189a52ec2bf04d1296e27e899494b3284c06746278c4e034252bc24d04e1189e31386e30cc2098252ac77511ae2242529c3b706a5294636e8494949f10fc1f54a4d84aa0c04525c8db148129262cd83ea948f02cc05788d28d671acc1a887230d2d29161318a438b3e0faa4bdc6bb0c8b25ec32249d993b20faa520c0b704dd0ab607182ac947f0ce42694629847e08c403146238e32188a301c6030c51183e3078052947b0ce42674a3b822a03a2302c605016e22da51cc67f0cd2283251bc4f10b4928d602781ee8bff17fc32246438e32190a519c18104d128c64928494945f06dc516c30911ab23543214a2b876a04941aa830911aa1a62352c6a506d928a624580ca944f04940654a25844e0c2a511c4f90b49288601c80d0943f02741f645018a02166250ec169036d1a9e36585f386da17cc3534a1b809e07c250cc18b04d9285e102815903ad2856371862694270c04508c8d50c45283e12788f4941b063c1364a0b8446148c50449ad8b5a26b42de4a098b5a16f44728302940f007400f8270928316744a04a05831e138c0d94a03824a249c2de4a0188a20fea1fec45908160ff235dc09d04cd186e39686ba8143001405085e90e36186a4ffc5670a5a16424fec47d0bbd23fe47f86708e571cac396865893f7236438f4235846a018a4fcc4b5001127de2b485de846f092411b806293eb0b942f049f38a5a1a824f8c3cd00c51a8629e83748bd717ac350836c93df155423885da93db08ac1dc858693d7169c2de49e98e321c924f3c55509c222aa4f2c06900ce0c224f1c3d70805278604e82610b3e0fb24efc5b3054527762ce85d893b715ac11a859693b31c9435ac7190d69274e0e882ae939b16742df498b9316018c07182eb0561262e0e789d29307262c4c147898f1227343c749d78d460db24eac2550549274e17482ae93a3146c2e249cf85de0bc403149cd8a8a12bc45485cc9397181433882a49393074415a49a9814a26a216fc2dd05bd271e23885d8938b08bc03149c388ce270616485c8937f029406e49bd89fa16924ddc4610b9126e619683fc936f11844dac2d70b9126ce1df84aa9363119c4d7c2d10b9126b62ec891d0e3d26ae17282e700c526a623383f6934f12dc1ba49a58f62268e25687b293430e4419a499f85aa26760bb82688b9f14fc2e7499b92da1e3a4ccc537118f171425788c6932f0e4c1c885c4932b10542d249938fa2264629b85c4931f15142e2498d8ad2178232dc2670bf717ec32d498b92f20d941b3832b07a926262d685be930f166c2df4983930625ca4c2c74d11ae20a24c1c36706ca0ca41ea4981849a098a4bfc2e30bc10b7e16f806292fb0804086806292f717fc32f4979874a0e9c1b346538e16194a3a0c74111ae1f324bbc7eb0e8a235a4bac25504d925ce1b3836507120cd22fec5fd0db925c61eb83ec92df14fc2e3496d895a1e424b5c4ad0fd925a60be81be92cf1c7431546518e4619424b2c76b0011258e3b7800892c310d41fb495f8e8a00224aec7b10e7e235a4adc5450b8d256645a867c92af05f40ba89558e8200224a9c71d0c9525463c7873b11ad253e2a285cc929b0a5414587f092971064208887892931d6c42c8062928f1d3400449458e960022165c2cb0b91250e147828b0f6d18ee37e863a9283247c181490f8a62243a49fc4e90b4924f648e86d89277236431f493987220cca49bc0cb0ccb1994396861e926b155c2a8893380a60db4307871d0d4524c622d83f6925f13d42d2492d88ce1722495c5370b8d24a623585e2924f239418549258d061b8637186e08e43124439087230db5248e471870492432474381491f8bae242e485872a8dd71c64375466f8c0619ba48ec72d0e55246e37587190e6124660738432922f11c424849158e6219a638c866892271cc4488c7190d7d243e2a18374921b12b4426490b8e5a19ea484c53b048607c403c8598920f180c33149058b12129a481c0cd1203196c39186208e1f16842df870f11ff1cb438f48fd8c02198247dc70f0b4123e6054826891ef0b041344617809607c22fcc0530bf2185a47ac16704bd076e15185bd03b60c0a479c2910f4d23c618e83ec91df049418246b9917a1c92300c6010d7123b6127826091d707c40f6815503ad23a6472830491cf049418285bf11cb19f4471c7230e4123861e784a691bf1cb437348dd843a063c180826d11b719ec46cc72d0cc9235e258800891ab1c6433f48d3800a014c2f6871d0c1d17ee2fd867d06012346127824d10260bb43fe45f1800a17be2f885ee919f093c12f48cd849a097a465c24d04c11a16301868491931c8c35948c7889a11741ba48c580ae016417b48c3812209a2460c00506da17bc38b86a4917f11642e248bd8bfa197245dc5ad0b7922e61e782470b2d17de00285f90bed22de332826e916b1c8c32d48b380a608b4306871b0cad22c616282ab03d922be09e812f00c522b62b585e09157063c26848a988aa11a41ba48a78806167c13748a5865a0fca451c2230605) (q (ReplayFast.packedGroup 6 0x2d062568896945302dc1eb86590cc2186c50a860115ce28a41f5483190620a243f94b3f916a283a59ec6990e61173e16785ce9677225459cc4ad11192cde3968262854f014c309864f0c5e072c1534b358066048c0684b33807213940db4b2d895a2252594c2a9165a2ca20e3c1c702a12cb64d78b2c966309545204b2f84aa2c3e5878b10965b0974135829696570f6c1f54b29935e26d43ee4b218316156413689150bad0aa6154826b05fe0a6a154c2a9049a2c8443d8797103e2c9e04e8b0f11d92c9610e8b23916a19f41814b21849a2c5c58f8b0f162223d43e44b1f8ef22c765848b198cfa22d447a4b11813a0982587c6050cb10aa6587881f0fe60aa43ea879704aa2c42154c87b04aa2c741548a0d1457228444b49f78072089c2728a2a914312b444742a985a609543cb886b0ee221ec333866d0cd219cc50a86a90e622c64443841510a60f5c05b8ae700721014066846b019e0ce404884a7023a048444b80f701fa037c025804f074a15ec15489f711410aa62d985d7055207ec28780530dfe158a58cc8d90cf619b43548a150f2e21ac421877110f604941848225042e02dc5738a2708e6025404d85f5163217c258ec255163a283444b893f111d2c763cb866d11b21aa433d85a5163a221c252846b15cd2c760928309044e226c58dc4f5111d2c660a3870a961f2c3c58bc2d90b912c562878005800a193c0e54b0f961e2c4e4da87da961f2c3c12a85c905ae1ef4588ca4b16112c360928b0c961f26d43bd4b0d807213941da8a2106aa0f9c24a4a25824a2892585c6730cf9230e0af88c2961308741814b0784aa29d457e826c960b09545314afd83162bf2581c12514992c0621485ee8c5b18b40704aff85961fe257ec187148d2bee066866514e929463118a508e0f161c321870695f316cc2ec4af780720c2c57aca1101a12bce27685a49433095450c4af18f521e944694aef9072216c3ae88d295db0f3c2554aeb843614744994ae9879e1662552c2c50c2d275e2fc86d68eb7093438b82610e5b22d433342b785da0ada391c25104a617c238ec39707260fea38dc0e305d60aca38cc2ed055d08c615c8231047e0ab616f82ad00c51c5e126826e8e2b0934136471383da14bc1ba47118ebe0022385c77300111c2639d80088def1d2400446f58eb60022376c76300111b8e3ba80088dab1cfc00446c98ea60022363c75706e919e63aa8008874f00a40044341874e0d0219ec3a706790cfe1d3833e86770e7c18c833a8c7b19e431e46318cf218c2305c6790c150db636a836c80a71b5402940058daa001230ec7170c391a4e38b86928d871c744eb45ed8e3a17b2345c71d0d911a1e38e868a8c1b1c6c30646498d0e192230cc7190c311a6638c86988c2b1c8c30a442d8e4610b2339c7230ce501ce37180728d531b8c361469d8dc61a7234dc70b0e11195638586ec8c6b1c2c34d46118e5a18420ffc72d03fd054639681508b431c542d046198e26168230ac7110b41144e37b85128c231bd4289442d8d8e10b21b6c6a906d907fe32a81fe82a318d40a840738c3201ca029c61500a5183630680528beb184402940058bea0012546ca8d1549291e00e8a468c570e8c3154a7584aa09ba05ec01d0179065600f81948acb0e8c2b243bb873a0eea192c3170649158e1d1856288f70e8423d4327862e0c9a01dc01b00750cee010833a877b0e741de43d3875629d2021c023008501060118040874b0e941e943d1874a0f421eac3a507a902fe01280be833b009c0ce4575875615d20cdc0270335067e013819e8ae70eac2b94577875615da241c3a9090512161d484848af30eac2bc41d584120752573c3d7016e100a309c61300a52b9621f85be95c7094c128816b0be12b8604e88ec8bdb17b40024adf8ce61c8c397497d831e06ca33bc6870ced19c63968670810302044be4add88fa178a2f4c00502de17a438d863695b7090c1198062854f038415348fb91da1bee32c86a38e5a23ea325c09711a514ce2a3853306e917be07080050bde18b2315c36d0ac61a8c38e86fa80031c74315864b01c200040e54ad9885e178a521ca4304c10e661cb839903d927a6012802704f127664ec85be8dcf1cb437384ce8e9720543a5465d93d2197256bc5670bc1262e162898a95ab14ec2614ad385c20aba568c47908ee24ca319c63300a52b3e04e83d7149d286e50d833109852b3625687668c67183438d8632916322c40794acb8bae2b262a7859285fb016402b82fc958f15b42f04ac58a9e1612561c5a70b7d2b0601580dc8dfb12b43e746138dfa184a55fc185157b153c26d4abb84820b3418a4ab9849a28324f4c9e913112ade15c82e106292ad627785690b2d2ace2b3852f0b2922de39688b695630b140e982ae955f098c32281b0955b191413146638d0e198c4654aab895a1ec2554c4ad10112a9e3b3800894ef169c53b4aa58b2e16641cb851506e92a8e4498aa1895a222a54fc4ad0f1d2a76056840295370e441c5835e9533059c3d84a97804e00a426d4a9585c20aec158831501c608da549c24d11e92a4617982f500c529e653c8828951f0f5c1f54a8d87560e942cb4a8b8b7e166c1f44a8987ae1012543c52311152a16256880695070ed42c34a81895a220253fc88114fb12b443f4a7b895a224a3a5c74b00c529e6256882a94ef) (ReplayFast.packedGroup 6 0x49411389270b7d301e30d8ae6980b1c9435a83e897db216c5f64c03895a185e2588aa6847f08fc30b4bfd97fa0c12600c50d05452ffe40384b10ded19e633c885c97fb04041524bfb84aa02cc1374bf98ace177a33cc4b10cf12fde10e8bce928b206c25889448df3093c342890717222e4c5c788ed04be183c04980990df12fd630786f982c617b2294c25514190db6294836d0df12fa65f4887e97e7259c0704bf187b20fa25f7c55f0bad2fb63ae883912652fae25886e297d312c43884be780720d42353c6a70889041e08382a497cb110c29085ba97c705ec4aa4be186360c5c1f44b9b97360c925efca070e8d2f765b88b9512652f6e42e883b0ec224ca5ecc5450f352f5e111879a943b2f5c2f8802d14392f5e0b0818703612bf61368afd04dd2f5609085f497a7166c2da85b706fe1aaa5e8c1b7029206d25e7c12506112f36027839a90db21b41ba4bcb895a21d242cc85906e92f265848778978b25ac3f546a1978a1a825e3c3c3094d219629f854910c92f1629b854310cb21941ba46a19116217c3504ba18a7e2e825e1c7ef0a6e1faa5e0c3c9094d2efe3e885370f992ef62488bbb88d6177a5dcc7230d492ede019812101a12ed6342830297672e241f58b9786fe2e5a5d8c1b1001a06d25d7c43709212eb634288ee9757007400d80ce9753057c1344ba7873a0e8c2c24ba586f60de41f74ba38d0a2d7a5d0c54511152e7e1ce83a109252e760fe8584973700b400b81b697330ecc21e848c86ff0fac1bf83ec972f17cc3658446972b0c6c18b83ec972704741824b91842e0c0a5c7c225171b04841844b8b823a042c0654b8987b2108c1f54073824601ca5c3c1050bb104ae319812a970b0e8c1d085d497070c6c3514073806608a41dc8072961f16cc4ccc4750bb10b2e2d985590bad004e00987b90f6e266416585c905ae0bfc14b47ab8f560dd2165c7a10f5a26643cf82550eee1e8c1658b0f0f392e0604e8b7f816e1d6a4cfc99f0da92df63998655099d2dee1b2835f00fe01025adc0b708e22d6a31dc5b304aa0c1433d88d90ce2247453a826d13be0a945a285d90bae02bc05981fd029e10a407081950c7618ba5bbc09d132526663d08999135f09fc3ce49998f5a1ddc4d787a316ee26643da4b798b4a2dbe27a87b093331eac5b787af13321ec25b7c77716de1eb25bbc09d135e1e8c47688b50cfa1ec42e2854511461e6a5b7c09d16dd2dd633e88ee8027004c58f4b7396aa2cfe4858304963f223c258870a962f1054511401380261fd2490c5550ba920561ec843707d5204e18e839a8feb182444647c3924215fa3e0c5310b99182625889628027004c4da8609135e2092304c8170f16182443b899110e5194e4ac825e8c131f9c4398227162e1f240b386091446211c59985ff0d020c0a304c227162e1f240b383831666211c20a8871024a0c2c59f867c87072cfc32042a990ea12b443941e389ea21ca009c2a9163e1fd43e0801303c60e0c140899110150e0e4c8882c80272c7c3e08013135e20a2009c8150026087c3e140138026059c3e14013802613e404e838310262ccc32088b504cd0e0e1278b110cbe17fc59989af1041078e41480478502201a009c5c50f86087c0b3851b0b921aec32f85ff0ca6078c59982d116e61f0c0b386bb0cc2180450a809d0b4a105441383d7166a287c023801307060c9434686088f871f0c14087be96e7208414087fc931f208c1ba4815931e172416788288f831f0440a4b658d762404510499396da23b240ac81513260874589cb170f99264e40a8b13103520760b387cc902b205410e898f1325205604e8b65024a2c4c40a881d133220623e0cb730f822dd25b8c01d003603323e0c4dd044e13e45b8881300721f025b9cb7316eb2dc440d4b73844e02745b2812516e220642d28415102600e427287c1962e1f040b386bb0c8a06da5b8c227162702745894047943e004c1c1804696cb17ec4c78b648bf717ec4764b6f91da04945b6c95906092dae16c85cc96d319ec48e85da96cf195432f4b658f822c8e0b3865a96272c8c47647f58fea26d44f6c9ed0fdd2bfe27a87ea93db26443f549d189ea20a23fac2a90fea27444f682810fb927b63fa827f13a1278e37884ce93a32bfc3ec47f596262c7c11389b50e8a2d7c33d867f0d022474321869b13c61fa44e884150fc20cf401c84e5036a27b43fa85c50a3615fc2a785df08fa2d8e3f58b618a8614c43f249ed830a16cc5a487ed0bae153c26d84e90fd527462d284ab09ba0eb44e8858693c72d7c340869b0cf6247430d8b550fea17143f5851b0fc61f7c3a182270a8614c43f28421095a1fb4270857f0b0e27b42a785570aa20ecc2ef86ab08d617e405a89e296bf089c18147e58fca0dd25aec5150ae920064008374961b089c0928b0c96b70f5c513840316b3186c30f4b5791920fba586cb0d06112d562d989c696a716cc4e3887e968b16cc4184b0d8d061b8433f86990c462c3258fc77f0efa2d1458f878e96a3027c4604b4f93221e4a58fcb1f05021e025a6c5d5122610025a5c437087a1aaa58fc24f0b8a151458f4b498b662d1e181890b1061192e093816302d6192a5a2c77d168709fc3bd44b98f1e12e42e24b29875a129a593c5590be928c65188306906315542eb42a985522ca443d8797103e227412a8b271061))) (q (ReplayFast.packedGroup 6 0xa41a04d5982b206726abc4e1044e06c259bc24d013a2cdc1384d55948219bc2d04d5383621916322825e9aa3002c0504d4f94c21c52686c5ad1a1933060c784e31981353669d87e09a9734ec4254d4988e230ca6a3c3390dcd351625d83f2867b00a419e4d4388e232526a0c2d11a7f11a42e54d3d895a1faa69dc4df0aaa319269cc2151a2534de1db8127092934d623889c70b361002699c5a70ba934562cc8d150b2d34c617685e09a5f0ccc5004307824a0ed41834d2d8c36237c26784071777153c5dd4433889e10ca695c5e10bbe34a608c84829a4f100462584ce951723244718a8a927324e41fc4d2582220ada691c52313d5348601583629a3f15842eb4d1d866a0e4c2cc4d1b904a088c3e44d199056088c3e74d1785ca22b254ec46b153926664cc860e9a2b14542bc41f5824e0a8c0a581f511a5344e309862f126603842da82a49a2304945104111822202fa687c099005e0342686c255141a27ec2df4c97916a238c64b825e9a171bac39886ef0d5210042cd85d498cb0ce42388c64921f21a448749f390d227ca684c7bf02ce1e7a683c6c70011341652485ba91f30b4c47c49f58ae227d229fc53f117d340e0fc81f709a13406234853d0b9933fe09d812d00c527c655a8cfb13e133f629685c6801f003c1934cfb8ad2177c08c85e081cb03942194cf98cf623ba527c5a90a3e16f24c3c8e3119210fc4c38a4e920702dc126809d12062c4267bc24d0b4e2904333866911c61cc467ac9eb0b7e29b4679c5d708460e1428586a699e329b448588ee95d708ac2908aea99df1b3c23d4ced8316061c4694ceb8c36101a4b0c26112c216fa674c31d00560d92673c32107d9330605b8339198210142cf8271185730ac2694cc199821b02672c4ed0415279e418891b9236279a671cc410cf53386092843f092101ee20a83c906ce010403d807d183212a42178a8c99bf04944e380cf0c061cda105c569131a136c25a820b033533762cf840499b7176449e849099b302dc19c8a8899af025404d85ec99ab10ec4994cd388160a5c498c0a9126133462ce85bc8f8720c42aa87c2989f063c2d3824d0e2a313c66386670e521cdc45a85bd0b7e175c53688f5070a156c211836c998f093434289070cde331c1814c058b860c7460245fd8b5629c42fe85be999f10e42d585be999b1104665c5210b8533262df85bd070a10e43524cc784da068c12f448b8b4e0934663826d0346097c32c88bd123a1c942454cc78b4e199c33488e30e62122e2df848b14d92ed65da870c998b049c4994c89844a3222661cc4f0aaa089c4a04cc18caa134a2fec8e30d7912362fe848c88db11cc23689328d6f134c32a86b6997f02444984cbd916a32e42fa49618122258265dc8b51973099c12f80990e4532de20789bc996b116c2524cb38c1e17d42f6872301260982528ca5101a132c621f88fd813a23f43948725120e1ad452148fd813a27342df8b110b3623f2657c3dd08ee155419c8b4c995b13842ab8584995702d42014ca78a3a329a654c21b15d624cc653c5a90b7932962ac85531265328e1338ae304c11c8639085be9943241c12f4a11860a28440674c9f89e6136a4bdc97b1889327648d84d4817b022405e4c9b89be0ce41a945fd8bfa100264cc8e307ee10d42df4c978b3a16ea0ccc19904f132561da8492926f24dc38b4c6f98de23ba63cc66d0cd21aa43988c78924b24942494c93814e0fda648c67b0611323e1848c390b05321e2d78c86991b0f5c2004c8b899e237c34a4c89824e0c2a643c5b1126532165da8736990711441fb4c81816e29042cf840298ff08741804b65813a2d92101c5990b22080c2bc4c7d8b32164410183d298f723bc33d861b123a31e6201859b138d31de4858bce98bf093462f4c758bbe11ac2498c73924a0c22638c3b509ca1612637c95904c131b62078a3698d70e5c2e44c69886a1722633c54f0bbd319626786ef0dd61aa439884010b36306a62fc09d18bd318e20785a498c309c433280cc98bb31742004c5f94522c4262ec8c90d792abe0c78aae98b7102c2d24c5992b22c4262bc20f0ae9315604e875a98a719145994c518a6a0dd2627c22714720c0a57bc125044e2bda610c339184131361c884c298971aa43774c49922a20c2623c4590b911b7e31a86de988b089c599493992720fda621c9970665310646f84d2987f10441fc4c3d8fee16b44074c3b823e0c1252fc12514bd0c1e183858718731a6c3404af591ca16f2106c20b041a178232dc0990cb60c2c0068af4986f005c50f4c3593a61c2a619ca4118222b9a11ac24704690cfe2d284ed09fa0cfa618c4fb111d278645a88c913c12fd60b58bf4822f045c05f46938d261a92617c0a507ed30b60c78a0d09aa30ae32a866a98530ccc1f94c278b3a175a612c0b50162234a611c25704b217b2610c4e3031e134c37886ef0cde1aa4506859f0801249e49385c28adf15bc2f0492393d6248c2bf46bf8d7e0d4a36ec6230db9307e271833906a60eb42c8854f099d307647a81670cbe17fc5024c1b88e2175260cc3c9182f10542554c15854a023c318c2a3054a143407086310d55304e235840098231aa433646b386320c6c18b87df0d66287a49ac5870afe0ee41d98934981310fc6044c0f84aa2d5448a8a40981b1f8427887ec981710fc4734c098b5a) (q (ReplayFast.packedGroup 6 0x362e2b980eb12c5360e45e867f16bd352e58d889a9a8f2e843ea853b113531e65d085c698e7203c23388029373103c4dc4c6b90f2119c44e437b89220dec2494c5190f61194229886c9893058c6594c1788e231e259fc125167e27ba2c2c58506112c66126809d18dd2b8e26f8d4695a708ac5c648238446208a200c339080129ce21f83d70e1d29764f0872e948b052446949c9920e283a4d3c14b000923de3198723012e0982472c2d7125921be6248ab890bf089c6398c94906718cc35248238a46248a3c0c3b514611d5e5e7867b11b2186c640471b92822c6418145258a4a05e238cc2c712b5161661c85848c8b156c1b645738eae235c42f43ab95c61aea1d4c16704cd0e660c681b4855b060452e423b815223da0f2c1e501e508c60c7827283df056c0ce41e1844224ca0e8c6c3042a08843074179843a059c0f04177860623944f5405f82ee017c0bc8291104505e614882c903de11a42e685431051017e0bb805f02f1018622a891880bf174417f82c903a2017c0308231050a0bea118c15d055d07be25b81ee842322246a5887e83df0b241ba80e702ba0ad20bcc17702f2074616486ff0b9211544d3417987560ea42ef886e82ef12c44474171882a0cf2075c4b501550356439809d0f1d02ae162800703a220cc6ca80d50e3603ac055415390ee1fbc3c98cb1110503ae56d854103d902ae162883303a2035438d823b0e3236541b889c5139205e42b980ab0f6220a4635888a81570b6c05540d59b2a0dc44e282c5000e27240e8883302f203ac1188ad314e607b40f483990a82057c0bb857301560b7c09d80fd0122201c3d887eb1116222412682631b1a1962055c1d1058a20cc003823103d205dc0a98d9503da0e341cc80f104220ab467f808701fa035405540eb9b2a0b1400381d11066360c322808101d605c411d81ef01c63142075c2c5106627240e8817901d61ec2322c1d11b1503ae07582c51392074441981790f02222a075c1a11b2a271407882c51392074441981790c8a05dc0f481ef0426146c1cb838d14ba0ad404880eb01460a6c414878f10e6201c4448a4510fe305c6c7ccc11095291621f8a448c8b0b1400389c903a220cc0bc86451b1e22243f588071aaf2d7c46d8ab88c8b0b144e481d1106605e441487eb100e22240c7824d0c8a355a6cac9c9134d363e162815f03d208c44144d8d923a236455c8d8d102131ae6c78888948b2f3c682867c923f169c48f8b5e8b77027421f85bb0e521c9448386b51489240648080ca98a30e5c07c49c582ae0b144e481d1106605e40f78c51111d08ee0038a7304762712078c2c5139207444198179111a03c42078c6a8947116c251471d923a364a299cc4f101503c638e840b01e105e60bc853303dd363e5af867b123a22446c6c5a710611c7638e841301e120ae3f782270f391e060e882c5055e0ad40898833000e272456d87128e3b0b144e982c51066074438e815703dd1c766c780071b2a044c56d820100c608ec0e88231042636344e482c50a3614cc3c08719096a20ac6cc84b701221c741ba4d9990fe0c0c33e867f11c6188c6cc89eb0f72214c68887969b3321543dd8d110f31364e2d389c68f03001c4e485330a36363c6ca811315b60804031823b03a208c410988f91b2602443c08d9910fd1e063c088269b330c0c33f86810c461a6c6cc884b076a365c2c34d998f6a1e4c688884e8f031e043c987ef101620b405b8125126d1e063c08d978af636043d84d9583a20b1415a4d93800e363c040883313920b1407e8465134d1e0642583b50b0e1c0c38688d90d0a0c0c3c087dd0ff236461268a409b1f20cc0e882c51b17055c0f448339392362a415c827105a20844198d3b105536364e482c508ce1734628c54918a1362e02789a68e2707b42a0871291f305dc47c4d7d8f5e1e9c6be87b298d727240788c6b134d36263f788310fd9361e4e388049b0b1fac42e883b100e22246278828946b1ec444484e1111503c625881d1058a24e451a83f301e20ad251ac1d1058a0ccc1c981571469360e16289d29b03222c272884a98d70ca423283f29763106419e46ff98d6171a2b2c3a30c1e014c2f686ff1762089c2b24d7f806e294a6bec7b51a761eea6bdc8b511c627341304043808603724e4c2c501ce2722452c40f114935e604e83ea85bb025459542b385ba0aca6bbc38907e935d627a84c30b3216941c4835907a135ce2cb838d0b2535c60b687229adf039c07c4d6d900e05ec37b4123824600cc0674d6b80721ff24e5c0df1395341646488e31a0935a60e781e89acf039c1584d6588aa17224fac91f060918ce0b581630be1066e26d84b512fe27d40cd41298c6604a26b1c553172935864298d5f998228aa6aecb17111d33b64ee8a0c8ccb033c3328272945b28b40da4b1b96361692657c56b0b252d9e5b384d2987f0cb461f4bb388a217125cacb95176532b621f85a70b7e1c7c654c91d138d2e9e1158ca8926b2e9c49a4bb387422eca63dc47118f530761268c1c994b0e8c652446d874211b2612c01f19d92b4600e8c2493070e84568497992f2260a61ac5b1195d2bc61628c34855b0aec156433f8e7a2bc210cc219195901ee27e807a84b700a419f41c784b6071a11fc2cd047d356e05486f4977f028c38448658a6a21925d0cba1177d21a643483748683) (ReplayFast.packedGroup 6 0x19f433f8e3d0c3622d432181350fa5102639788e31bce2b0a0fac7f10b4e11c43db876d1082219c2628d331242156c71e87d30c961c7c394861b120e192409ac8f503ea167c2638408801700f40bc82eb113a11c4005867b123a29b2005c87904fa11c409a872f11c62b0c21a83f510f21edc446832d10a2138c69d800b18c904d62d3827d1a662484005c55b0fe21edc3b6884110ce1314060864b0e52241c3248e3d0fa608740b388f5026a099c12882530992028400581ae8c9730ec5c885a7158616f42208439198a0db2175c03d138621e213bc545058e119c2e641f5843a059c47a81b704ce0944129801b1aa107061098ac8826b08740b38c7f036e046c560403d930a09f443388410eda1edc3f8803d00ea251201ec27d0fe21edc01e84c50122258c05587d301bf059c592826681bb2d543ed403d807a20ba069c5a7087e16fc394868502ce31fc093808c808b093c34289070cee07d201ec27d08e20f5c01e80ad01a609dc20186c50d7a244434289070e6232b45aa889d10ce21043b687b70fe225146f282af0562070406f8d590fa6059c70d8044807b09f41f084c502f2219c420876d0f6e381c3f88075128a00f46568e35113901d65aa87370d0a241c1828b911876192c467403d87c21edc703876f05d60ba4031813501ba00f403a807d10a203cc69d833901ce0aac44c8e290e26186c70587d29c8312bc1ba4baf88de2eba709ce13060938fe2aa86e69a9b35343f742118422222a0bcc28302f138c6182830300da08540944e21802a0282700c91d0c3629b470088529c1f07dc26b4e01867234d22e9c5d309a105e613e81788f430b043d0417982f20a1c417417982f20a1c442489f85b225ba0efc52d1b6105e60bc82870fe105e66f981df113e38840bc84130f5a383c3e48e1f128a2d5439b8685120e19dc70041799296219c420876d112a1edc44e88510b4e138c63284710672156c0bc894516aa1cdc3978735120e238c35488cf11da3324718840682f31edc23881791c7b02ac4b14e21850e290a60dccad112d290e656889c83bf077c44fc287113d077e0ef82870f6d10b65b98944870f22d44648a4283bf37cc0ef8387128a16cc1278b550e6e1a144838677060a0a9408d80df085a104c710442d929616e420d8c6b1bca029407b438788e2252c1c38e0d1c7d0e1e164892d0835077e1f08e3d0832381c23884191ab205e670687d2808b059c10e84710ca222d40ef817911ea01141c3859d04a2094c07e8c1b0bee10d42ad842d0d5535664ad888c840b08146ac4e3f88261f2405586f49c7b0f84143841a9c770c0c1828225025133166628c7e9c73019c0944e2f8b66093c1828b9117fa38ba71ace391c6905660ac8e348043007401084069c730b240ac4deb804637aa0acc27902b20aba71bc45501ed38d613c82af040a0672719c089014138c604486329c5f0c0c0368128929f0b1c4a74b5184a2094c5a84e2d8f9638ae07587109c5311c46464e27923a186c18c8d349c4b00740108a889c472d5440f4e219c021eb270fc0eb0de938762bd8ba09c03215c41b8759102e093c2d98305119e23b4152830302d638020fac305119e23b4181816b03e9386e04f82668c97192c4764e19823e124270bcd9f0f9538565af8e1392b2233a5a5c553169538466cd87d49c1f11c4706ce0d1611381e3f88879195a381a485c90b16a9383633d867d123a22d44ee88f49c170874704c67b06052c8e10e8b229c0f227416c82c90fa638164a28e0382ce380a046c5a7087e16fc39489070e3e247412f8267011a094404f85ed0c1e11d453641f5812e07d2701cb25119d30564f985cc82e705cc4b14107820e3052700c08b03e937fe6ed85cc830b06146e84dfd879a2ad26fdc9451bf3362c3e94df795e6222a6fac2c70b8d219622a88649bdf37bc3e54df3895a372a6f8c2d90b9a37662578dd8810b164404285929bdf14d41ba4ded88d617920fac11f03e937ae01e80629bd3089c6384de7886a30ba55ec185066e2af26f2c2d916121f4a6f1c0970c6534fe2a48d3e9bc314244994ddf823a32ca6eec9191001376e22a8469100127164e289629bb3115423488689baf14e44344dd58c2e22226e9c4af065d374617682789b9f0ca41ba4dcd98d60fda6bbcd770955371e22e8dc69b9712d4376432f865e0dd26e4c4631b8f150c2e24dc5865e151c2614dc3875a0d4a277c56909de16426e0c537118d36fe16489449b7b03c43854dbb92321eaa6dcc56b00c536de23088709b6b172429a845510b136ce29a87aa9b6311541ba4daf8b920c342f14dad84462f3a683c12510fd0fc61f884c302ae12bc6834dab88b2310a492c125124a0c126d4c4c107e509d64c6856904ea136a5eccbd9117d369e16c892c9b4b2a6440e879a9b4703ac37b4da181d61b52454c0eb0dc515ce2b988a881d715cc07540ab8ae602aa389c5730e2527162b989c481e315cc07849f18ae627c267fc57319fd08d62b982348c5315cc31443758ae60dd2040c57301012a462b98a90939f15cc4e749ab8ae626aa54ac57315292b6e2b98ada846f15cc11b48c78ae6231a4c5c57313150b7e2b982de80c715cc03148af8ae622ba6cfc57301d600226cec21b0605366e2b980eb0e15366604e8a269887310c1f94a7794ee097a6cac90711c625826c6c92b100d)))) (q (q (ReplayFast.packedGroup 6 0x174e2e988f683cf1ebc40281e71501122e497888286d701144424299939a2832029c4e3147d01164c2800b00a61e7c41687b9053201141f080c11b261cdc483866f051e1cf43d2879d049a03c612f87170e2a232c0a480b91c41014e029882d0532381c07881cb8e3a19ea078c299105a014c005804501a6381c2d38b0901e225145c883031876089414782550e861f8c06e84710c1e1cdc6e6896712a619bc33b818714ea0a8c15280b9039503c614780f10f79014e02280a5105a0f8403a800b01822e6412680530cf619f446c88b508221c5c38a818706d6093412f88cb02d638ca1b5c8430b4e2e0a029c24d1612122c3b8886b14f211c44a28e230b6637345c88305060630ec39b81870346049c483866f0cee099c30980530e2e0a8c15280890c5e193c0e5c0e106d6072a245c30309160c1253ccdbd14f12e6640785a71b2632643974a7996120c0c182848b0fa92746256883a91f319ec48e8d868533011414c882d0f6e22743f88d930e6e1a1458487d311f2258a416c04500ea26a2078c0f112bd0a6600582990f6e331440642998f6e0114005880d049a2c746d387d283cf174c0f3404585320114416828f0fb920b60058075053201144e8882d0f461fe42e98a7896d3305c38b46fd91b2186c48e86fc93a3002c14c80450f461fe403a8b69105b20b44e885a496d3079c53c404588e2011230acca5190e175a022c299008a1854147879c8c2b011430a89a49657176c2ec85b11949185602287ad00161e7c12682990e7a1e943d4807516f21ed42aa85db0e6e1cbc39a86850cde1b8438a8193060a047c09383d71732321c30a49e7812e2caa326c2270aaa2da418445d38ba6279c2ce8a0c808b011414c864d1b3621ec6c98737198e0a3c3f34d9b88e201143268d9b05323764703c28f0fe537362d98975122a17626cdcdff049a2c743ea886b0ee2210c6e68d9b128937fe663873714d92c8649f8b209beb172437f85c708aa14b442c4df39bce1ef44b787ee96430a3c3f645d38cd21cc43358655031e13842e988308c9b11c432640058b66093458e8b5f1c2a2c842a9867b02c605ac46c86711706104453a82a50546023c002491b8fa203ac4b2464d8532011403a864d128a09542d985d90e6e19bc506891b198e0a3c3f68af30fdd379e16b82d90f79246e2d985d917461cda326c04505320b24326828f157a246c3f74de58f7a2fd6075895e957b34042e485c708aa14b43f2491b978a23de2aa891b0bb519363268aa711ed1bf638a8e29157a176a326c2c912561934164892b1c1a1f440f386fc954f03ac37648f79c1a1f32326c0eb12ca12b455381e79572155433487310bb5011614c800b1006079c005864d008a034e14787d8808b203c21f85a70ffe1fec3a385bf0e521a140228b9101a520862d3843f0b7e1ca43428b91120e17d447b808c8c9b0a3c3ec846f0ffe1fec3a3864d128a16cc70180450f7e1cdc16c8821100d2aa64b7880a904324ac4058b45155119363ff87fb0e8e0a7c1648d8d10162fd4292c2271612037c58e871b0cfa027c12887230ab2154c32881cd8c9a1a940e6852481a725140698bf483cf002c410880683a70b240e981e71bfd208600588209bb70f6c53248219042203c6ecc43f14da1cbc4718ac290430a3c3ec8e0d0f7e0b642a288210b9937362d985d9008a1cda14cc299148621e214cc299111a0b5c412429980160a626d1c4af0f55368603584948823007400f827280eb01d4209888500ea104c00587b7082610446d0847110a2308459d4da188262032662ccc51139281e00e8c17140d35666e588889aa336843cd4d4d821a0bea413c89509c62142412cdd90b9120862578dda80eb002c03a88271042106414787e9109220143d7882514fd34ce12685a71837331c2d04825849a20e442d833909c62ae46278c2d11b2221c2aa867b11062c2444f87ca904301d4442441b81ce38da03ac00b0836106414780750fba209441087a30ff229e419c8ab9182238a203ac0750f5a32b43dc8aab0f4e35f43d983391c5224443988b55128a0b242a4c5c90dfe171c22a852d0f5501d603a88030fce11c470687c9183634cc16285489a6721ec662ccc70e6e364a60dc94516aa331c39b45499bea15246da40759be601d24a5c94b0f8d01d66998075109611c4610888880eb11c460d8c21198a1f843a88835108a19ec6568b0900ea214c3e387191289306e2388765107a21843f68c1b00ea2514164892b12b638342044d338fb220243a387fb0ffe1ff46568d3b00ea203c405894505923632676c2c104d205ec37a4bf59b461efa20dcb390835252e07586c888372254417888d00161edc14c841b001611c406b894b101a32b444e82d717ea0c0c33d8cc591b224746764c6582f61b525fac21d14661f4a592cb9117e9002e52a828300152b266a687ec881310243e74ac1919e196445e86710cfe38ba389c4f510fd192e182867b0cfa247445a89dd04bd13265d1870c80170a1c00544c7844e2d22204c7c71a761f42175c09104cd002e0058b3a83eb1f3c0bcc0ab154d002e442800b130904d62338b6a807b0ce41dd400b807a21e400580a5128a21e40bc8135113a10245aa413590f216e46e6400b807a21e4052803d10f209f40bc80c1001602b4175889d081211c469987f10f6e210426281f50cf6) (q (ReplayFast.packedGroup 6 0x2fba5d6cbad0dc92fb602f89768afb002c02f877b0afa1e4c5e4c2d716952ee616a8bc896eb174c3c8457d80be15f4005877b16ea0a343bb4b758afa002c552c78f0016017c3bd827f13cf1df42e9896c8afb002c3ca405f80be2612266c5430b9902362eb84cd0bb1017e005805f011a1e2c438857d10f5078652781e08afb169c42b88370eb223bc678867b0cfa11bc48e88b511c6175c4f58ac30a160e1435586a5197215f41b6816502da17dc391809318dd195e0b3836c8afb169c41882a8811b017c5ba857d011a195c4438883013a279c3d78aa511960a1440246458b4e19ec33e891d11c635ec2eb89eb0876110c3224aa58b4e196445e891d0cfe1c942eb8305060627ac56181f9024204741c2850b08762fb24f3c75f0eba20e442d809d01be1e243e58ae10d76232c4a2815f100a21fc410c53b1316090c55247898b4e196445e891d0cfe1c942eb830517222e3c4f58ac3023a183c1c2850b08761b0a32bc05f0afa1e2404645db8abe1a92116c02d01a10236005878d0f2e10fc56187270dc21c9435a87290d0a1c7c48e85a70e721e0c3c38a6d0bae11d441081a10606279c46981f9011a183c30686570bb608b2410c43f15861c7c48e8a6d08ea1c9c37087290d0a1ce43c187870eee2e444698820973322d46bd826108762ee2410c08d02d620822bec05f16ea002c5cc878900162e6404e88870b4e321c3d78285100a232c32c88bd123a19fc39285d7060615f44f54c87923e21fc2aa8a8097331e34485ccad0f2d0286465882d1199017e5ba800b00be1e2c4388125014221dc21689450b660c1433d8683123a1b842eb854f10e613d429b8591075a125438dc435132110b61648df48143017c438800b0f160494050842c8ca302dc5b440a18142017c70f44498d061b8433d891d06f6112424840a18016017c3c587c901422514438890b1b590286005805f0f9221c405088030f1636b433d83eb91b23642050c29f0016017c3c58b750142073614287ac81431f244388dad0cfa22d43288d1b10ae20dc3ac81670e36154c2ac8b1d1c1a32e4128846f0399017e5ba800b00be1e340508b991106227c3e5878d013a0b2440c8ae10b66093c32c8661117a19c450a86010cfe277c15281c307d61b365c0880487d716e43ae885b050a1ebc10e8bb7060204742fc86130d9a18bc1ed844707d50f6e1ec83db01c12e6616c87cb1b7e2e1e5708b27917a19fc45140a180be2c9c050444786fe109c2234b2b962235c435d4b278016017c3c68b2710322b8432c891d168a29fa593c5b91c5a027411188a30cf619f448e88b511922c442cf89dd1ac6250202fc05f0f13049404e830518de19ec2ce8ca8876710f41d984948913329430a8b2b0436122464744cd88ea329202fc05f05b2017c005878880bf2dd4005877900be0b243bf8e030eee1ce43c18787050a13343be405f80161de402f877f164e1e4c5a5c92b0f1d2c9e48588a280bf002c5ba877903be1e4c451867d116a088c39c87830f0e017c1c3826104ce0944129894102da17dc5a541df9a0201d62e481df0b8d017e3bc85b900ea059c3bb805f0e1101d604f80910e721e0c3c38b870236047c093841b164e1e4c2e38d0100e92c9e11188a30cfa22d412f8723164e25025c3c7390f060c14325867d0d0611bc45a88c90dc2097c2cf87230b921e0c3c3843508d2115424a83e906ea0de428486a496eb21e45ba800b110a1e54658889c96eb002c3ca888510f204945bb8945170e2dd25cac5af11b2247413685d70ab606525bac00b0f2a221443c809d070e2dd247bc25311ed2e1e21a89c0948b166c2d78b948893291422486cb0be616bc2ec85d708ea157c3094a458b6211bc2ec48a986360c5c41b8a1f0f05074661d81d106051f5e45487d6905b005438b80891059002e0058a54948730ec05d847319d619ea503c037184920b618183050e2a01b40fb8a448d231a4419d43ff8b4e236448e882d0e2e0ffc53649a987ae19de2d3824d105a196433d88cd119619dc00a80970bd205242d0866f0e2920b612686a28cef0c147188103170e245438b46638a7a01d2005c00b17d1193e2d98b4516921cdc115821b0d0a19dc1828bfd0251122e22a84691c8103c616480a18b92028437f8db0814333f4441400b808a0a2c02282950142122c00587f107c2030440688410eda03c444e44eb8b4e093432c871f12c1028627589770916028420989a886d720244058d3b0ff90286060848b07c20dac1268a0710822da405c864f05920b644a287d316aa20b40b681650e6e0284331464f89160f842dc8c6b0b91176e0b681650bd9122e2458045052a21e2078c24d1b261cdc483866f01e1122e24582950089122e5218045052a21e4417848b09d70a2c02244cd8b6632a4643448b8fe20dac0228b69017202ec5cc84710eda2104433864f11b2186c48e848b0e2a38a42ed84cd112a13ac4464c878cb219ec4658c3b012e193a5ccc71d0fa529e623a8e1891ef025c6ed48d3824e0c240388494905b233c3958b548e3b22342a28df08dfb0e8c1d085da8c9f196433d88cb119a0c0c04f816504420854469448b88e2236430d891d0dfa1c5471485db099a225220dc2c908350dae0058bfe845f08bc6b441e78e46059412f40758a5a0dd2022c04510fe0dac022800b00ea122c0f3828f0fd1) (ReplayFast.packedGroup 6 0xc5c404876510c220f43f6824d198e2d7c48f81770e5219f42a985210b7e22d421d88cd04c2378c35245498b4e27ac5fe863089cf2e4418281051c7511d62918176886f23f4221809d13c20c84200c8e3194e2e62191c24f0c9d0c5e2d382fb844e2d1a15fc4170f1d0a9e22e85c4834b225426f81a5111907862218982834b370444c41878632133a0bfc3d70801055621d85be828f0ce45448c4b09a9048e0bf8c6481e31dfc15f8778818b08540f0408d8242183a035c25500d5014638f805111b2061c4ba406b820e29d2028c2550b4e1c7c39488d90ce224743428a7514322fec4ef82a514da175c5c7808f003b143c21482a680072fa400185d105fe0f845f64003995a007444e82d700a22ea40014061815e17ba028ccad003a227416b8091000632b400e808d00a22274092876d1082219c3db8963028e09ec40688ef0cf619fc035891d0c4610d421b843d01960344057800d0bda17c431c86a50b5e17642eb846b0aa6157c44c8b9500c209544a2406b824a01aa028c01d195a227416b8003003a02340af8cad113a09a40488c6900a20314477408d85fe1744005800302be32b43cb82d704d22efc258878e803b139c13f828d003a11d43cf401d89ce049413f8cad00060074477867f0d06188c3708bab045a2ebc16081a51289007617d84e70006057c1348091011a31a4092801d01e2048c068831716ae1882046c4e70006057c134809100a20bec13f88ef02aa023217dccad09ce09fc407812510861dc41918baf10d6000c0af826901220144091843d05f5048e028812501e203140688bcf0c3e188446c891d1192048c00b83ee89cf09fc1468cad05fe174400587970eee1df427382c31772251433d825511b228344cd44e785fe1744005828d195a1e5c5a5879305fe1744005877707c22a920d2c2d711de19ec48e8b0f0cfe190c33888d90b66210c407812305a6095453a89750faa0a9405781a5143a18b2266c6e1173d0ad629d84f5143503c602881a9018a2f3a001c5d105fe0f8400185d105fe0f8407882b489132a9c3e642fb85f623ba23ac4711a922b9c1dcc91313b90c8e09286d90dca236448e86850c062f3c11681228007000c58f42fb8cf619fc17d86230459048e1128217024508b604d822c85f7247446c8afd0246167412c82570bae17c42ed42b58006002c48541e58a7616620e9c4f7111903c62d38c0a8007074c5f6828d00062fb40e9857d00160bec13f88050f5e08743ae883910b616e41dc811b0242047415a80f11032004c2d98b0904aa10d422a84690cf619f41ba88d90ce22474464850914322c1c15285d907de17e421483230d5503c63d7880503ca03c2237c46909990eee5448b5901990ee641c885b061219ec33f88d9123a188c1dd8033005a2bf458383b90b3a25142eb855901e10eee05b80ce877319ec48e88d90eba20e442d8afd182a277423c860e85f71ebc3e5889f110609fc0f28804856b026c04a80c901863094139893b035d07962e98a7e83a7000c4424071972e2922001cbed05ae1abc2be8bed00e2000a035c06b018901c6038809116b6074c13f808c83a701c4048812504460c240aa8051051a09fc3cf4155824a024433f862301961a0c37083b3175e2eac33d891d018a10d42e6851b0dfa049413f87fb016a1222062c6830dc204941dd815480e309fc134807116b635b2038c28d04fe01c404681d318d20312091c6fd15fa30542ce8998818b049410e83090cfe188c06280b70245074e2a487b4818b139c092801d01360874184867b0cfa19fc46c891d1192190c37e80c50c1e2f8460a408d9b1a202a038c22318d2049418486830dc2245a028c125166a089450940038afa2fb43578c69024a000c028806b13ca1994469406b8cfe1a0c31186e11b420342028c125003e014413f828d05f600cc11283090cfe1a0c32186e11a6e0ad403581d2803f08ac1dc8a308007049400f8945000623ba035c7c512de20fa001c5b319b611d423783a10cf619f433f868311b219c448e88c90c461b842eb8bab02aa026c04a806b051a09fc2d982b504aa25d40fe860f1552000c1b482a680d716cc66d846f07662f84046401f824a01ac00f83bb03ca01c40348a508ccb1b7406843bb88ea29e466d86db119229220f2c06b175a007c09288ef02ab12545d7867b0cfa19fc48e88c90c460eea00fc12504fe0a340aa84e7003a0794112822b05f5007600e801b003e1992273c12508ea29e40598cdb0db2167445b41e5975a02441468125173e07944cf879a83cb0a3413f809b042e089c30783050cf619f446c88c917c22aa20aac79f044e0ad2035c125061219ec33e867f0d06236448e88c90c46190c3708bab14f212540aa8d37077201ac068827f17c20ad414682fb03a706dc0d7818f030e335c37984e682ab12545d78bab0dfa0eec048809b03ca09fc1348be1055e0a340aa81d30daa3054062860e87772eac37e80d107de29245d28317077507965d786fd0122026c13f8269051a2f840f2860f15520ecc30a4aa9856a305417dc79b12de1ed215acaa90f7d079604881f305f6353408982b503a603140f2879a818b062c0d780c504e5074e0e987be982b308c57e43bb869202341dd41f983f2383a030c06118292fbe0b98268904b279406746af904a22321ddc3bb0d5e1ab4361860d0b5e))) (q (q (ReplayFast.packedGroup 6 0x251446385430a620dd422689c080871e3c4458287082e089c403824d06062c7433d867d0f9a236445a8717119602b4048846105b204e4535804280d701ac41684ad0bda0afa069c0d3082e0a3c59085d30fdd17b606985ed051e1fba2f6c003082e174c59042bf8f262dd43be41c188c22702035c28716850146001806b038201ec15f806b00a207043cb87b910a6223c2f6880f095a330444b45ed90a6223c2568897111e13d401c809d0ee615ec06f85498faa351c1d58ae10bda1aea1d5c6590cc2237c34e8c1e857f000c035805103821e5c3dc87f300f6214c13f8d5f101d0706001806b00a2105c58d4051800601ac02882bf0756296c3d884ad00061ec427a85a50f4e23f422184350f4a1cf42d385d10f66157c4f5851b0a92196445e891d0cfe175c0e083028a9313d457085491289157e38f87290c362474342817f1a3e175c182855b0242260a2a4c4af18fa0f0c24d8dba87570afc02883ab0f3e000c3d487a50e7a121c4d443ab850e1dda15fc06b057e296c00140d984b60f2420a84fd06be0d9c06c83351536306215fc05100d60afc2a485a7074627442a484ad11fa10ec22185a70ec21e2458883ab0d4a157c4f5850b0bae250439b82170d0a02ac182455f8e3e1ca448e868514da2e3c5c884790be915262a4884d0ea620d43a888450abe1ff404e884b0f12037c57086bb0f8e17b64a2815f1041152612e85ed0b4e0e8c2a445ed807220f427186b287470f5c1d145498af6152430b84f5013a15ec2f6803916e2180c48b4549813a22243b085ec857f014415f806a89cf0e8437242bf857e1e1414383d71a661ff215fc0030de6139c27684ad057e1692273c5a707ae0e8c2bd84e70ff6093460d43a3873e0e8c1d08b4c89cf139c3a38c4f0ec9139e2d38003090e1b6c4f58ac3088610ec2a4836d0a16175c39b87350d0a331c35484e702fe2022379c287153e1e1c39c87830b4e15ec00184870f22138c19c86db13d62b0c221843b0a920db42ad8b7d0bad152606f8b1d149e2d42028c06b000601443ce828f00f60a3c3bb87a50e7a1e9c13f879f134a07862d38cd90d8a1af4488868511c61cc4181830513d62b0c53685d71a3e01b428581e08303245453a405180d61bcc0c08d3d000615ec13f8a5b095a1314450885d0ec220ec4258807007202dc244894504aa29d40288afb1866199c46c8ac3012a11dc339867b08861522450c5a7043a2c2433d867d1076201c46c861b123a238c0bb80b7114e175c527852704e611dc0fe862a83031bcc060800300d6060403dc41504b601ea0c0c6f300d6228449d81810fda1f8466087d88303185c1f088b709ea00e466089170d0a2c2418187bf0426060416982b4927709fc3f084f504fe1fb419c803909c6169c48b868516120c0c3de82130a7616642c983ad0a9e0d4c59e85d6922f1a7c3788729183e146c4f548a18de62284444890b9096234e6608806916f21143fe88350ea2157a450c27f0fd51bce41684ad00d6000c45b87ed0ef6105c14386f311a622843f048d38fc61d0c3bd85a70006121c610846b0272129421a86db0b7d22de001834104fe1bcc147807b0006121c3c887390f0e1e140c784e30672308467184e69143000c3f187430ef6121c36d8139158610d460c482d8fd62066147878e8f8b041409446f381a61df2055c11d17a901ae03588a1015501ae055806b15411b6e38f8729123a1a142738a6c80d702ac0358aaa832b0a8c0a7819480d702ac03584ad10b901ae36d85a7015601ac04e891f16be154c33e88b511c635ec58886bb17ca10ec12984ad10761d84419406b8156169c11383030cf619f446c867111c6348c5f289eb0b7e10ec256883b0fd61f3413f8807154e01aa36dc6db07421ea43c3828f050e1f8c372cdff0ffd1b6e05586db15551b762d3871f0e52247434285d714da0c0c1828559020a08ac09446db81562a7c11385a7060619f445a88e317ca16fc653843b095a1d8441d86a50d5e0a1c40388cb1bc62332357c28f0fd502ae05587b91136225c2e9880f04fe0a1c3f986110f2d191646489708c5b00e40da46118aaa089c181894118b10eae1d58b108157169c055873d0f4a1ea43da87b30aaa18b43ce8645013a20c439b872f0d0a241c4718d7b06060c1457081c997ca10ec10d811d15d608ac307895304462e9c361871f0e52184448381c904a22c42332c30b0cfa196c200464f802e1c8a322c7a90f4a1cf42d38003090e1ddc143879f0c7319dc41887370e5e241c47188cb07ca16fa316c7b50f521e9439e85a7051e1ddc41887370e5e1a1447185db8b4e2f941818d9d060a16fc653822b023a3352055c0ab0ed2218c41f88930bb61fbc627880b050e1e4c04e85ed8f12037c58886bb04a205ac322830517222e3c6ef45db912620fc4318769051e09fc3c9880b0abf169c2ed8b91060a2e3c08e85ed0abe1c7c4f585bf088624cc28585d70e6e19bc0bc45ed88760f642df871f11b208c406189d88bb719ec2afc8d902f302dc11840ab8b4e02ac2af8287062e1d94430883d0fda1e4404e8789123e2d7c35d85530cfa05ac4718be5173102ae13f80ab101220f443082270b4e0c0c0bb867b0cfa148429188d90ce2238c3e785bf087605e4035c06b128902ae2e984e10aaa208c3df84c7128a02ac37b457d820620b22afc5a7044e) (ReplayFast.packedGroup 6 0x141418617901a330c59d4187830e1eda2e9c475000a25143b688410b66093c47688cf0bb20a8c152809f029618e2094c305128a1db443381288a4b024420d42838ba60a0c29243e58122106c1f241298252185c2d9824f0bb22b7c5fe45258a4a174c0018487000a25143db876d1082219c2d9827d0fe22d7c560824f0cf619f40b1816b0ce2247445a82a50bb211d431cc109160114962e9857b003a0014001829f0b721edc3b6884110ce09f423082c9111a1fc43e089c508de1f4c43484210a49185e182830300da1f1200fc127003d18565c08cf682ef169c0bb45fd887217f2216c9c30859184622b8d768bb70b6469f425b8686365a0b8c17104b50e561ca83328ba700143ca414f914619ec33e891d116a09842ce814e88eb025c129c25304c10f96446836d921e173200ec005003a22720e4cc2304dd0146115821b025100760028899000a1db4433801d108201440e48b3a80a30014433876d003a01440d08003090e11d440686dd15862234596800510ce1db44208003090e19dc1f2836c88eb00143ca828300a1053e4188b3a803b11d40f0805103420014420876d10ce1fc42e9894504f6203412a863b023a04842ed88d90ce200744ba814f13bd176e33d871f0bb5007612a85a711b219c448e8a75054a277c53685d7059602bc00e45d383c200146fc447580a200140c341e1844611d20c3c94d0f2905de2d785b100e3166c038405180a205dc0028b2c8037006c71c4177800a2232028c005113a001444c80050f6e155400284e11046131c6fd400580a200143798295050a25b40bb84ad114105de146896a80a31bcc00181771b82014400281a1052a0a140c38b8103c115f6126855f9482304466c41e1800a0684028800302ee0a541428187101e078452d861683c3014400286f311fa10d41eb85a709f616943088005000605dc379828509f6174425781e118fa146c29c89eb10021c7c48c861b074711ac0bf41e18786126c6ee41878006121c3cb87390f061e1c4d4877c82ef0144002800302ee0a540c38b8100060014379817706460a140f087be8647151446341e1800601440bb8005050a0a540c3880b170e174a0c3c4870f261ce43c3832282ef0e8c0c38051000a1bcc27d800302ee0a1416a4177898a0d0404e84870abe105414281e106da22dc0bb88308abf214c4228751106a07221d1c051000a06840018487052a0a143c987970e721e0c3c3877d0b4e18e21b6c5a710621cac4654187830e014400286f309f60e8c3b48863107e226c2d388fd088610ec2af86af13d61f4428d836d02fa142c26185d7063a29721d1c051013a030400286f309f60f842aa84df07ae0ce461a8e3f0c3e19ec358870316e2228c50f88a906fe0c741d1886b0faa05f4261851b099e15fc3758d0b0456086c39884790c290e8e2d383a30391078640787ff0e8e1fec0e4418780a2001414a82850f261e5c3be84df0aaa169c41887370e661a14483866f0caa0c1446588cd0e2e10440c383a30af90146379800300a23704002800300a20a343e38005051a1fcc14a877b050a1f643a187df03c10146002800300a20a143c4828d0fde1f6405b81c1030325140c08b4480a3000c00286f30db60a1426284fb06821e2402887df0e861f8c3f987d90fc2169c05b84151b121cdc39a86850c0619bc3548a4104e62b9c12b819308f2209445bc7370c0602dc3228ce901991916322872e8db722dc00286db051a13143f987d90b4e33644898d88916f1e2400248a796922512450cb81101120b620a8a36904b335c04688250c1d1f1e52d87e08f130a54146877a8de7001414a878f00a21fac36d86e59702201a36dc28500091abe2d38a4f0d861a945958659117a247433f8d1f011a0c1230bcb810ff918464a2824f0df62b820e4c5a7039220c43958ae082ef09340bb8c3285ab2e0440541c9813a169c2aa88310e6e1cbc34288e31af60c0c0e4830482ef093404e8a410cce2324522408d823a023206cc24d162101461468004802705dc44b40058006014406c8dc101b2001402885b900060f8416a879d0c22030430b894500262dda30bc00303820142308c2d50f3a1ed43d4873d090e1ddc20b893f06461eca16ac611128a1ed425682d50f65184616185c90b8e1bfc22685310f550b565a482230f360b544ad40d98f6200160018005162e0144001800501b2030403d81c1128a000c20a8a371112131c44540d98006001458b8003000a10541f0861101b201ea308c003000a105451b85ed8f1e222c4448287057f330c403406b8fde131c60685a4800b000c028800500d60afc2f68dc1095a213c308884c8bdb212c15fc005000601440358039013a03042dc83e10382251412786270027046c230801280d7000c028806b136e370425687ef10561fb45a485d280d71fac02889b7000500160018051000a15ec15f8dc100d6105c1438af31112201c1268ab90cce22d446688f51b4a2e842f642bf800a000c0358417125e1aba035c005000601446e0878e8087171c2e486ff0a5a11341ba4005800601440358043095a0afc14380051016224c1268ab90cce22d447a8ba10fa217b62308b6a800b17b41268cc3198e2c7439b87cf0e3225142d980050bad17b600184870ffe1d1c40483238646174e0e08944857f000c25687930f221e1c39c84870646)) (q (ReplayFast.packedGroup 6 0x10341d8c5a705f60ce4271816302d600e41828a110cf619f433f80b5123a22d447186990bae176468f8cb313d60d4c2ad84770762195a20dc83b0ec2217422d840b109600e420d8889017a222c6c08227123e15641ff441b8072217441d876109c60ce4112840d82361294255846b075a29b459e8352844b169c182864b13ea28bc33e84790ac2089465e43ff945e06dc0558cbb0c8100865d58b5900410db644787eb06da06021f2ccdd14810db6001836d07bf029c43f436d881624c2018c031182e1d5c0d38272862f124c36f835285d7029c3d742e98fb21fa413dc0b718f5034e27f85a4817b102c57940a788e233c2050c3c30a822f32022ccb90e461bea018c0b719bd006e05b88d904f62afc1394013800221ca001c01300061822009c88d0007028414a801b0006011405080bd050e268c17f85d1014e24bc17f80d30ba2002c0538013162e24fc430883d1012224c42682270606139433d867f11b2190c38a8717017202ec01881b702ce0bac3e7401394f6034c5a085d105fe002c24383e1095a139c2d38227107a20240098dff0a3a148466384770be61ca436584450b7d02f602280a10006006c06985d105fe002c05380bd050e2c5c49782e90f4e1ed426f83391c7e19ec4518bd885d7151445f42e985d2202c427818f1572072e27181ca85d315541138cc309c2131c4a287191a1222fc28d85430a6215fc400870d1906241c17540bd8142006c2e882ff014e02f43dc8287101e330c497889a859712bc43640bd808a0284001801b01a6174417f80a705960a1c05e879e85970114050801b01a6174417f80a7050e0c5c49784e7107e14ca156c21d02ce06c653381b081a7174417f800b0f3a029c143892f01a5065649787ee831732742eb401b8142006c021c2950f61006e05080030ba20bfc0058195111e029c00d818b1111006e02280a100061fac2e882ff001606544478287100e093424380a7098a330c55c85ed0cce22d43398043128a16cc15282a30a7e2ae433585ff031e093442e87cd103a087446e81c3035e040400d4043808622fc163852d103a1a84133809119050a2e64183fd132e36cc45f40318062281a0c5c45903150a0e3968ab8832b028414a80450142000c2e882ff014e1ec40ca88891bee217441d85d105fe002c24383e104fb247c5af85530cf619f448e88e314da27ac0fecac3034b11dc29086a6832b1ec417f84c5050e3612001c2ff0ba2028405380030016001414388030302065443d893f10ea0a543d68dc1198621da0cac0050ba20bfc0058195052a1eb20cac5a7000a20dc42b84871bfe331c394873713d633cc5614181800a21ca001c04500061f9a053c4170015028602280a70eee02843c780f189f6169205ec3ff09d50286002878b01421e5c233878f169e001405e878a814300143c5840b0f1a029c3bb82850ef61e1c3c187390efa2da46c980bb0e6e1a14483866f0141029e05380f10f2e00143c584670f1e24bc3c981950f1a25b4002878b044e15542648c7103010656002878b08b212e42d2418b98da310a078c0a70f1e12b43c7892f01e21e4a0c0c8a50f0903c618b8790814f1dec0d080050f160bfc205878d052e029c3cb80f116aa1cdc3428b5f16121e4c44f877881e3270c3bf40a784d600143c5840b0f1a11c43c387830e72029a05ec40b0f1a06044b640a794da1cdc39a8685120e1aa46448c3b172217d430e8ca3017a100c2cf83df0c66097a022c00301e21e5413e828b1286223443c80a705fe01142e8880d0016185c44c8195113a069421a844b08ae21a42848c3f10a2062c3e984ad055a22544138945031e25d40e5c66b0caa28fa0c5c5a710822c2433d867d11b224744718a6d0bae170c4e6852704da28340c584770c5506966498878832b320c4f988be830f170c2c38435075a1282078c28f0f160a3c07888e50f2d03c613f828f0efa0a343bb81870f1e02a4256878d0f22063c0ca8779146603c42388dcc832b072c584418784fe0a3c1468777081620644f3892f0f2501162e8840d008906062078d3b0f0905de1c28630829f1bd425888728253095446c8671123a25d44ef85d703fa143c0ca85630c7a1c02036c25514722c2200ec44f10d1000e00287f48003000c002801d00da25143b6886715c22ddc2d98b87049e196408e8671123a277c15282cb0bae1764214808d0aa60002001c003000a1fc200ec00300da00143f8809d1b16053c3e94003800a2ce40c38005101a01b405b88950682060400e800505ae04a43db8bef003a061c002880d000601b405b88950aaa09ec30f846105ae173428d87030d62121c4338841012237e40bb80cd044620c43e1802b0b06191426e81a5075a0c741b1885084f7236448e8c271481061e002812904f61eda094c129000a185a094c129000a2ce2094c005044e2254453801d0586001444a84e10aaa219c420876f0006121c113812905d2118445785cd0a361f0c2bf888d0e0a243c464841b012205da094c01d05860014001888d003a11846b3836c803b15ec00e406d8c720a0c036867b0cfa19c448e88b5000a1e543db828b0ba61fc2036c2830c72000c2438005030e0c141818d9d00da04a2141c639050615ec00e8005000620343ca813908c2061c6c587d3114619f445a824d05920f94130419584aa16cc0ca89748c73) (ReplayFast.packedGroup 6 0xc26184833387fa220a184c5b316be131c33d891d138e2a02163cdc1077a001416342fb85f60b5c49542fb936e0c2417d84ea8613220c607827f10150bee4db827f095a1022163c307095a131c43a40df81be00143d681c10516264423184511b450a2e2e884ad1af9037e14583b107c2070406f884908e20b1c216884e858f0494326890c81bf0f8421681c101be220c23888630ed220fc1f085b905f61f441638c7885f7049463f8925076e112206fc1c107fe0bec08d812508ce0b24237894f0f821f2c1ba852501bd0bee11384e5007228bc0b384ad04ee0bea175c36b10090a2e161892b136e0a2c427884908e209fc11387570ff90a2e49589b704fe12b40f0836b08123304449425b817a000c12d89451096001414587ad099a121c175428b851611dc1998309024a1fa444f8e030f950c2618483048a3b174402f87e6866700e414580050b6621cc20584590666046c252846b0bb21cdc3428b0916250cce2d9833306090a2e145888b0a3a1ebc299c3b508e2249228ecb5f061319ec48e8b52851711dc00285b306121e743d687b50816116428e811b094a11ac2ec87370d0a241c45188ed0f360244145451d8816264c709809105163692184c0390302222c22c840b0b66089c184811b094a11ac64285d889d7089c4db884918ee2d5223bc8e508ed13363d783fd824a2dca199c459081619ec33f891d0c461764068846b012212841fe83c306650c2622c840b061219ec33f891d0c461764068846b0122129425083fd0712020c1d24477936e11da251c00510e111de0028871181e09fc4014307800a21da12dc18104b60f84216425b83020ad4425888b05921ec412d84670b9a146c113830710fd0ffe1ff87e88837350c3f444098ba235f40f083ff824a11c442f43d9850a200a1dec40b08b235142d243b1800a174417f87e70382017a17dc4090f950bae3d782b5881636aa156c55515c50256510822d012a17da112c5270a3e1aaa0cac43b07b2276205ec0bd0c1202f4446418b8c1a1ab41de40bd8006062c0ca80bd110e2d042388e0119f106560c580bd032a001443d840b050a203c0018853095a225c19c822507ca251432c8255051a0ab43f9422590a60ce411242ad997e0982112c00510f6102c142880f07ca19ec497889b114638420cac18b0f72062c05e8853000a21ec205892f11362d042728227067238fc704418b800606540c582850836029c41c88050c2a0a343f44177849e169c33d8b8302ed062e0ca80bd0006062c17584ad0449062e17584ad014e062c13f87e8844b029c0f0c849100a3304440418b814e106c2d3875d1072212444082fb0672138c0f082250ac206340c542258242047401c80ab0c1a1ab42878661117a1a74392835106a627ac1c083bc83c3138c01c83b10449065605e84ad017a0ad420581e1050a065400182ad08160ffc126860509d50ffe2058285125e202a156c48700060ab44048861107a1852156c5a710621cdc397891d0d0a238c2758305060627ac3fe87ff0ff61d1c08e8c3515d507860ca82b5017a000c0f08945095a102c49782ad0f6a224c4278863107e1da40bb84e306720ffa0bbc24f0b4e19ec33e8671123a22d447182a514da23b44f58989021210a4049817687ff00e45c883051726046c046896707fe29b439b8735120e1aa447680c3080d0ffe12785a708d611dc25183ad06a61a5434f8671120e0a94476809301c10ab612785a7055a1ecc41e876516be385433d867d02c605ac338891d116a0a9453688ed021210a404985ee855b093c2d38b450e6e365439741e1856a02f40ca84ad081624bc00181e10f6a224c4278863107e1da401c84e30672246c0b3821d055a06341ff41e1800607840fa85a705f620c43d4873d0f4a1e9c39b872f0d0a238c61a8305060627ac08e8aea881b137c27087a6832b0ad405e8003081a0a140ca8945051a1f642058b3111b219a433d8731060a29b408d846b19690656146896b081613340ca43e5816e0f92266c5a710621cdc342830304463792206c2b50006030417f840d19a512e6205892e87cb236430d83e4881b0ad405e840b125e09fc3ce87ef095a169c17d87ec856b174417f82b500be133415a80bd000610344a280050fce21c43d68125060a19ec46c827f100609545068bca881b001442387e710e21eb4477867f0c4634440488cec856b02f40018487056a2514206800510ae20dc42384b90a3a1eb225cc005106e215c3ac8e0309721f2443b853b09ea2f2c01c891707561a1447688cf17222e3c5c9809918910ad6243840d000a215c41b82b50a3b0a1430a8802856b001424387ad000a20dc42b85a7056a1ca439b8cf4856b001425c8877106e215c3ac8685120e2c245c8830506061f240558213058a32e40af82b4897300142d384b88a1f32e431980931945103620684cd851a0db2206c40d099a139e00287ac899b12b400288471006330443a44c999862f2a25cc2fb1795103613f836d800a1f9a05ec88f06da000c05e883b10ba103414287b086370c6c3fd824d1aa911e62a085988837169c5c2885b0e6a0494266440d900e029c30a41a58c2a201205ec36d000606041ef884b0006217441d87610b4e0f84243840b08b6106c2068889017a222c48f8b5f0aa619ec33e891d11c617644f581a50b7d103601c84e30672))))) (q (q (q (ReplayFast.packedGroup 6 0xdee3f88cb111090db604e87290e4a241c35a8b11025225c2115c8fd08860274090822b0cc90ad633f872505690dae04e80d9016e240219dc23509fe1662199c5e10ace178c23f8add057e08d41998ae909fe21a2199c3c30bc215ac2f1847f057e08d44578ae9009a2bb404384ff083d0c8e603871e86371b0431a8655100e14e4184c4f5183d0c1e146879e85d322bc22f88e0858f0e7c64642bf8bc6178423f8db8856b0554653818112662e9c5c642ad8c6a0d4a043c235010d07560ea85e684ef110c13b427d8bc20abc0eac15d03a909ee0ea85e084ef149c2e1425b90820a343d241fd9aa20a346fc41e79466223413f8806834b238c0aa88c90b7e170c5458be10b520e042f941818886332a0aac5ab02a905de10e8e108253193c35d4087807e021a06fc24f11f5037625b8374818b01ec04f816d04cd01ee0f385f080d714ac1ba403188762fc2002c26d04de064c0c88a4680070014001401b860a0c0c08e8121042a03142fa8729120e2caa002c0010c11000e44680018036000c0d28000800700c40028003100602dc03584a308e20372035c01b0002140c4ca4031850a000603d8aab00f612b400d8001196e222c0018031024a01ec262801b0686089c5e7867b0d06186c48e86e10dfa20ec2388d35138e0dec19d85af00d500c603d803114f901ee018801b000232dc00180c10682004c03d87af0f662cfc3da407b90fe222c0018227179e19ec48e89ef111101ae2d8869280bf11c406f4013881e09da000c0030026139c01880010946017c13f8005100611c43ab8227043a096c18340318026000462381288027004c03580310006030400d805f00f6223a035c0030182006c018801300be01ac03dc40f00f501ae3d880310b4e006c009805f081e000c3f5887f0ec604941fe8471128a1c8421a83f7001202440758b230f99004e035801b000603040098415111e01ee27c832d04f62dea035c06b095a006c00180c100f600143d8888b090e20ec42e827c80d7004c00d8415000603041a082770036000c060807b090e001451a87b11116169c41d885d044e22245d185550e521cdc49185d5194e07f2009c013000a000c42b8837090e169c3d6801b018201ec1838ba310e61ca439b89eb194e2b0c29086a7084624845e54031830209fc01884ad00d500c600d8031081e060413f800301820d0413b806b800601ac0bb8886830306042568dcb0303000c060801b04fe05cc018840f0682060413bc4f9065a2dea0c0c7b111160afc44440318006004c2d3827f000a1eb440180b70302128c23880308303001440187ad0006006c0608173060e330c43a84ad0301069620782ac8003006c0d2840f144609dc000800305920ad202fc5d105fe017c1b642b587fa251213bc27710fd00060d2800100360a2e2078a2284f712b41a041a584ee000c17f800510e214741fe82c11289029e4ac8c7e8003006c0c0840f0002029c6a5417784f6203a053c27700d70f7c0014013800a21ea000c27700360bfc000801309f201ac631851c80d70a3400d801309f2174413b82ff00d6318c02f406b8036004c27c8c6300021f9c3d6827f0992200a009c2770006004c0358285111e169c42e80a706360692035c003002609dc142828d05d1004e0bb827705fe15ec00d8003002631b42078343058e251403582d3056a0a2c4408d19179d01ae035879c858f0b043f5427780362c5c00d8415055a09dc00d8003018201ec445427780362c5c00d841504ee0ab628185a484ef006c20a8277146e0b244a282d9058d09de00d8129055a223c1848285000609dc243885d100e20ec30a430980360c2415681288613006c00180c100f6222c13b8177911e000c18489450f622d7c42e817686131ec45d187291a460b143e642eb962e1faa163c889056b131c5eb8b4884ef006c09482770fd60ab622d88a4851719ec48e8b45111109de00d8415126105ce146807a8253006c58b818080c30b0416287bc8037018400d860881bf02dc06ecc1714820ee464040bd82e608ea030c88d00370a2c16380df017a000c0308129003625141b5801b0666037414283090a66093c4028a410cd21cc45a28a8080370f84216801a84230ce41f2401b850a13ec00d82110762220a108c4ad05d60ab432882770f95006e184833d0fde1fa43ec8211024a006c36c841a855b228c33d8683123a1b84156812508e227bc64a884c855b2124156888084232b243f4412981be018427d8c5b058d018614582c701be068405e8003056a08444a28285064615ec2d98309077a093c43f812511de19ec33f88d90ce22474713862317be0a946c38b0f0bb2343c2148d4f025229d40c88060877b1fa460787d8864716cc0d0833310fe0494477863b11f103763f087e9024a037449e841a84230f84216833d04220a14184832311061fbc1d8c65110150c2618487fc86470a1425a84f30e2204942388c950db2006c40343098fc2194442442b5858e0ad405e42fb89e61692163c28b01be02f400182ff000a14743f3818107b20c8c1268a410f92236433d88a31b820c1a145c28d01bd096e4b787c881bf02f4001825b01be25142d982c7000a1eb414584b90f5e0494238871b19b50a2e16380050f5a1ed4145840b127e1ecc45f8b490a8a2f5a163c2ff05f60014163851d06120dae29b84670b89) (q (ReplayFast.packedGroup 6 0x20e442d875d013a093462a80d9016602bc32c866111b21a7430080050e2a189c0c8819302422bbc19080e28137000c24380c9023a026c3ec87fb0e8e1ffc3fe8809013a0f5c19c810b0cb2198430d860102fe25c41bf8b8908f60c8436886cf0e461b0c2d486a282171d2435d8ae102be2514251846b08fa323435e89e1063a201c27a84af08be130a04dcb810135038e1f7844303160d54265834e8193121c00180c90fb21fec3a387fd1012027407183010cf619f433f861b116a23244f0862302fe2c445c4812917161b4423d40e3813a1ffc3a384870006084c07186590cc2042c30d8a15171605fa071c74915c2038c4a284ff09461e7c01c83088217027432c86610c36237c50a860102fe03444b88b89006a0d2c23d8d0313ad038e2d28339013a2b844a284a308d6126c64685970d8a1af4360854f0c06278432a84cf06960342064c36b01371d143f087ed19820c1c3ce894509fe0ccc17789cf115e11bc043c5dd117101de33e88b50cf6186c06c87e119b21fb201ec7f117022032002c035005e0012015c7f504fe00ac42187710fea203c01e8887024a01dc043889b060a19ec33f88d911be190c51582270006063c2708a0d046222ac516825904ae02cc2a8855700661592043c07700561fd401e8887024a203c043881f04aa02dc5268a41043a19b43ea8a1505a6289c0488a33111d021e3fa8077034200ac01e8887024a203c3b982c1010e038c177809b19ca27c419b821307ca324204dc0b7024a225c5308230810f00ac3fa8077007a221c09283e10182214c043841d15e5021e01c880f112e063c2718177145901de01587f5051a1ee201ec28d1aba203c6b087b880571fd413f802a805b046c1eb833902fe10141a9846b01860eb45478435094d00ae0fe87f5005a00ac0f381f7060e1d7c441894504b6385a015c57b00561fec3a387ff0e922014092843f18160c142d485ab187a19ec33e868311be2324471898715161b8416e85c301360e046708495118217ac23586ad0bbe178c2a78569139e20240328189007a135a015c1a107c203040fb83070ebe2514160802b15e613b42b48ce519f610741ab85df0bc2165c24189cf010201dc2178d6e80570b043af80b703c20d0444084fd031e08c4333866b0cda236446485ff142a1aa433d8ae708d6178c4e783cd1c5a0874180802b019a230c0d7402b87ae00ac06488f106c500b60fe80030fea044c016880b16be19ec33e861b11c62a140c081550ffe1fec65385f30da6121c1eb8809100e2c5c3fe833902fe1014085847a805b044c1838945010e20b42628307128a07d44278835108a1d445af81730cf600b401988d907ca305434841f5807205ce05b8a11023a04840b9867b0cfe236430d83e50c46290413982c70632033412c847882e72d7c584891a810f02dc0b98cc10462236433d8b5f010d05ce0fa825b1125044e0d082ff018205c40b98ce504fa1d243fe80390612128c3a485df0bc6159c2b58112861306840b88ce510120ce4235847d191a1b0418d86350caa2004403852b061109f619f80b704fa1d4c42682310cda1aa425a427d858202dc660803903ea1d9c41e886103b2087413e82ef139e22bc032846f08d630cc57382590d8a1a14301866f06020334139811d08f3026c61241e7901620146048227024a10fc4a28303124e0b0433e8523130e1efc04881e688ef096412b88c088bf14e41ba433f928a0c1e2d6830683fb1fd413f81fd0fe90c1e1eb847883fb07f41838945051a1e7c39e87a50f521ed412a8476860f07f4146879f0f6a354412dc2230a460c0c33d867d11b2238c6688a4083fb0304146830703ee1ebc0b8817303fa33943d387a10f6609542af41fd860e02dc14680c102e205cc67287a70f66336436286bd0d0a19bc4648a4104e6096412a82570326251412d827d03b207f212dc28d018205cc3d3873f0f521cf412d83d705de273c4578065079e11bc2ee845f023a023419f8cd719cd117e180821316de165a219c8e90b79044e17b88af0226117c2198800896b2b9c23584a38bc60bbc4e788af08df2384227846e88f309546aa44779482199c46c88e30cf611da0cac1f70e5206543428ad283ef049460583050b3a292a0cac0b700061c7c39488d90d0a290413983050606095c08e81f7011a17e466b86d7032a11ea23bc30317261122237c5df0ace0dd422fc45f178d11260c08155174d10b60b382850f5d108e57482be883714f41ba44098aea17820eac5c90b8e11544f940e3855e0ac46b38af101c6120c0ea43ff8a7a11a42e243fd8dfe171c28a87e483df07bc13c43c78bc2172456c86ff0b8e14541ba420d8a3208242ba41ef841a07ba153c53d054d0b0e161892a84870f1c1218478874323f421a809d116a23244718b110b3a167c2de83ed0a36204a06fc5ad01bd0b1e1d082c687bf0c6462e88a887b338945ac8b70877b10dc35e817e810f213c58b888a809b17842b3856b0bc611fc56e83e105fe03043b78869057e22bc1e1804d15da107c043829c86672b742f185e108d615a42b387ed0fca1fc43a282bf07c2117c09e833287731394175c2eb0fc10e6e142882a866730643f0817f0d8218d419985390fd50cce2f085690fda0ce43a282bf15ba159c3f2804d08be0f3c060833307361e7418e84e317cd0ec63ec8cb11009) (ReplayFast.packedGroup 6 0x188c32184750d762c4421e80d1001a167c12883ed0bee1a3c14287b9044e2c340d68b9a805b049404e884310d61dc414287b916461f541eb802d0cb2198445e8a150c0219fc6cc80d1176e08b440a837f060202d40d481a7042e17d45688bdd0e46054428886a2805b1dcc35d8ae102be2514410888e80372c6444340178fe6005c44e801b1aba214a00dc88f095a006c44d889d050a1ee411384e5007200bc1808121023a25ec0b387d502d6058c421886b0ee2225c02286590cc2186c34e8601005901165708cb3128a07cc1768ab1081100be04e867d0cfe22d4311864315c203340da8945015a061200dc89d013a1dc42bd817114b60a1404d88530f72225c00d821d005e2c8a00dc2850f72223c27a80390af61dcc2a440178fe62e04407400580560f840608005002e006c658809d1072216c3ae804502a6023433e88b51192238c35d8b110302167c61b8400811b32c43ae885b10720c14181811d0215011600d8cb10ebe0dec022867d116a1aec570815f085a251443f88210f9501161bd801b19620a143d787130af632c43af875d10b620e404e88fd171e0c14181843b088604741098217015624cc0c58ca30a1216a432c8661117a237c34e87250b7a146c28585990b2615a42b58881008a21241e683c11522018c1ba804d8902178a022c03909c613441aa81a307c6011200dc7e9024a302c18285ad0d06251437082ed1252338200bc0050056005c026808d00360a1404a867d116a2b844a282ed0bc62b744f48ac70bc211fc1ba857100c60f1445a86bb095a369402783a0812b005c026808d060a04741818285013a23f421d844307b22a845af821b0f521e94050401b8056001400b804d011a030400d867d116a2b844a282ed0bc2145c142857503de0824692401b8056001400b804d011a0a1404e83e101820c14181811b023a048400d83d707b223f421a843b0886025420a8b1713661294235847d07be222c5af821b0f5237843d54095909e2d7c3d3401b86060c140468285013a0d0c06488fd086a10ec22180c707b2006c5af840d0f5210dc04a40c7823a20f443087651126086c050c0e3174d025619c83d702361af434b817f080a11ac0638dc3094d02365e287ef0fbe1d0c3f180a10cfa19fc47186230c8605540c08ca70d861aac142879d10560ee4175803917a206d404a818d011902861cd8302805f048401c84e3067200bc1ce86bf058d00be19c84e30072121c001811d01422324017818d036a18fc323861b0d3a00b2017c33907ae00bc2fc86950dae186c0bf840508f6030c5c440a189c6190434b81b5031a00ba026c01702e2026c1428a5b009a0f5c050867b0cfa186c45a8ae1128a0bb42f18a9d03dd028647e8443087602741ec83d70af60c14181811d0242084c00d8753106a21143d38217015624cc651836d0b52241c2d085bd1096234428d84f50845006e064801b073a0e7c43082c70f52138c36080390559006e1828121023a0c0c47e8443087602741ec801b014222d44f084750d762c44190814d14d232cc31b821702dd032641e87a509c600e435940a18c420c14090811d060623f4221843b013a0f641eb801b014200e410b80cd015624cc0588ca30b5218cc3308601143e0116190804481431ba404e83d90f6622cc19c81f8809b1e7402687ec813713b413a404d87ae296c3f080390fc6121c00184e3009a0ce433d867d0cfe186c46488e30c461a640bf840502aa00b41a880b5144211ec1f381a50da5013652d87e109c600e43a187e30af6121c001830506062e3c08e82170bf21b5c19c802f0d2a1a5c30d88e302fe055423d402f86a20d4c18f818a802f005c0178d3d009a0f84060876f11fa10d4050813d0135028620f80c8805f005c01787f1009b0274050867d116a35ec5708435128a0bb402640a1908202741ec88fd086a10ec221830502362f0423e83c909560c0c109886700361f4c5598869014215041ae8598805f00bc00bc7f11082044c04e867d1af6110c45a86bb0cfe188c4f08b71002e219c2008898822721041828303013a0f6408e88671132042e10d844901c70db4055402f81c61fc433d861b005e22541d1885081c71fc41f080c1083e23f4182843502360326576876f01372a4415f402f8cfa22d43b78ae109462512002c02b05fe030401e8005013601dc17f80c9005e1f643fd87470ffe1ff44058437045619f41828303023a086c224836d0be900be5c084870fc61d0c3ef87e10fde02dc071811d060a284433d867d005e23644718a41194e06040aa847681c7000c0718121021619ec33e861b11c62b9c653818102aa17cc369847a8217000c6ce83030bf2112436b832308f616ac0ca40e3816e0c14508867b0cfa1a0401a802f11b20f94471869b039209cc1a3834508922e7430740c982e2339427f8569152e263464f88b9032e273c67d82f6800b0bfc060800500ee026e1d881f717021fa203bc4150b4a140c14b400587c20304002807702a60ec40fb88490fd220e442d875d18aa036421b80b3117a19f404d40778006121c03b87d90ff61d1c3ff87fd1012202c04e8437077a23f433e8621171610ec221830308f62e9c1b686d080ef2e0403b409b9b3a0ad203bc0770fc61d0c3ef87e10fda1fbc66c830506061af408e88e3089100162bd809b076207dc42487e91102))) (q (q (ReplayFast.packedGroup 6 0x1f4c00285b918d6203408587f1111a264444c80b70155042e00288790b7231ac05482d70b9a0fec25e888c801b00345ff40e38b5602ce52785bd0b86167422080b2818f19f44938a030cb622d422084390b3a16a4059c6a5010f0984049807a801b1fd40068125018e021c09440ad829217a2043c00d0fea031c58f8125060a19ec46c8087021a0494182867b11b202b46c8825b0fdd02b609283050cf6236465b84ad1b221f8410887ec810f0494182867b11b2104433e88b5000a215c41b87e70e2e233404380b302ca088410a80ac818f001409283050cf6236406480c7051a1ec4091823a81930a343d640c796622512043c125179e19f445a88e3119a232c527816502da024c2f885f7199216ac11288c10882249a006c00505fe0304063800d029a0014043887b01c6221a043c0050226001404387c90f96102c2d284fb0f99021e14680c91072216c3ae80870fd103260648c5b04b6042a064c00510ae1d6441b87e7010f02dc6c8875b0cce23640498099116a021a006c80d113a1f4c006894504aa290405ec5ad0cce236433988e30cf6076a006c80d0f6e1f4c00280b710f202f43f8800d01562262056c8cd02da32ca055c0ad11450036446888503a60032043c67b00f60c0c10a80aa801b1dbc00680c9010e273a071cc3118b503263b785e115ba0afc2b382471bae2ba2063c2ff0182031c4a280c901c60a5c0a887e9016220120a8c15118b613ec582880682a3001440180b10fcd038e063894501920a34582879e81932c1440640c7800a0bfc06080c70192038c0a6c7ad19a61eba071c005051a038c089c803100a316c27d880681c7038c089888704b61f2a089cc5b09f6044c094c0b10f79044e111830b0cf62364086cd910fd5038e00287c904b621ea064c0c7000a03243d687b50f5e102c5bc40c9800a0a340718803100a032440540e3800a038c058c0b70161042e27f84fb1115039629c887281c71f9c3f487ef0193102c06940c78f6e203400280b710f202f43f880b1860a02b646d87168143120407240958b161282038c0b7126d01a627d8968808b09a45198be2800b000c0028891000a000c5f5403d99821f82017cbd1036a0634568400d8ede2fe42ef85e30ad600344e7401d80c6273c456400d8ede22bc174801d11c10016022802f001a00142dc80a1007a251457088bd0cfe23bc03487cb05b2176c2e385c908aa37ba034cae1117a19fc477875d10b620e433086010cb219c404e822300e100f6002802f0142011400685b9012a2514142803d05b2171c43285c8807b03041f08ae10cc2180445486590c360b1c71288bd0cfe2854338824f013a00f40928d9914be2054180806907ae02c405a837f1a26085410b879a807b03041f08ae10cc218044548a150cb219c404e87cb0f5e2edc591811d0079028616482ed078d0256002800d008a1c7444c81d51b7e2b8432c861b058e03041f086610c0222a404e8a1516e222f433f8671049e1f4c442812514be366440a83d7060201a405880b506fe34e2022c487001a027400285b907c203040e0894515c2093c32c86610c3618041eb88a9008901c6180811d024200f6127803d05460a940e186130c5e1b2c1ed844714c9011616386a3007b16d42db8070805f0034002802f013a00f404a8435070e19f40224095807a270400f8b11117a19fc022c8ef0d9900f62bd825d05fe030423081c10b8a00f403b86e51b8e006c23e8add0bbe231410783a505ee0434253401b9b8e006a017c00d000a0bfc017809508d2115402282d4812b001400682d513221b92017c2d5002f11842e281c107fe14b400b8375025e11f456e82f70ad6177a00fc24d049e1fda00bc4610b8a0ffc296837508fa24142ef400d801a1f7c3a18005002e1fa4092802f012a0c1433d86830dc20ecc3f880a1086a11a422a801f09221f9423585090bbe178c2a783fd0ada0bb46f387ed0fb6088c142846d0f3a070c0c681fe8143003400b87e9005e02543f880050b9217146f3828507ae1e743f582230a36049418286810d3619ec30d87df0e862d84210896b09c224d42398caa812b00bc00680170fd2049400287ef07fe1fc41428df30f3a087418086830dc227b421a84550fca2fe4235848f075a2bfc4ff402f801a005c3f481250fbe1d0c00287d9005e0c1433d868311b21b841d98095086a11a422a801f09221f9423585090bbe15b405b846d0fda064c13940958fb204942e489c11bce1f6c1118a4c811b160c2a78c74805f001400687ef002e1fa455e82c9005e1f6a022c3750ace2fe469485e0805f1f64016c255024a298a00bc00d000a00b43f889bb1bce005c3f78223060626ec6f380170fde088c23085c50a361d14340869b050a1e741dc8b6308c211f456e85df05e6153c4578b290b01005e23085c50e8a005a016c00d000a070423085c51376379c016857b04461fc43ed87d904aa0bfc060807718662934235811b0bc6129c462838d074900b623085c50e8a1fbc00bc3ff0a5a1f9423e85df0ad6162445784a6801b003400b402b821a0bda00bc005136a115421a82d70dfe171c015887f06ea049428a8016805726d422a82d70dfe171c00dc53106e9005e18286830dc22ef2006c9b7000b00ac002877110861fcc04e8017110e049400d880f113a00b444d83050cfa19fc45a88c9070e) (ReplayFast.packedGroup 6 0x1d5400c8b93171e2e442fa860f0a1e1a2c32c8191088907363a7875500321be20e4c1bd049e16b43a78755003223bc33d867d0ce222d447182a30a1e16f42868cc883871d24143876e83830be413c41bd8e92017402d80550e9600940138dd10eea001c13c82db0006251a04ac44b13fa11f404a40eb86e603aa0dcc233195d06a6107857880cf019c1a941a7916a233a076c43f1311038e15e85c880eb0b4403a853d1a8102ae67f80e3039e03b40f6407180e202aa0d2c4670a6e0b442e541a399122c920cfc2a511fe16f20cdc419137906560498252832310943514189949e09dc0aa86a4830f05840b488c0830b10c451d417f87d61ac20bec9fb131105de276856903350526167896e818f031c00a8a7512ea277c2eb808902922c5200fc01f04bd03761f9832901b905ce65086f082e300dc0b7c229036905160c7814482bb15a4698415388e617ba00bc4f5002e24ba0a8c3c104050536271862c828b1684337827082530ce4271818f049a2d9c12f412380fa01641e68d14824322f42cd8a6e822713d456a410d855e08342f0403b824a00ea085c3cd0b2d03ee238840681e3059c126818f1aa503ae4fe8c5715b9039e02c83d281c70b1467f81cf056500b615b82ed05620574162802c81970adc1028dd08193000c43e80050f31031e15181fb0bad030e1b783730a9502c61b783730a9902ae5278cc8811713dc0f2408784fe1dbc46b827f111901de52787cc80e3021c0b68cb8805b09ec15b400d803600346d38005005901a64628ad8805b0b642ed8db50b8d006e4ae87f5050a00b400681d900e2251400f807700d2006c3fd8747101e022c402401b803616b40588b7f023a049404c8093018620e442d875d11061c5c063866711b20a8c45a88e30cf6097c6538d9d134d006e00d888680d301dc3fa800d00d2201c016800d0fea01dc0348d07016101de01687f50156102c2d284fb100e32fc5bf4069847a13fc0be853b095a12c42cc8d7500fe01640cf806880e300b405587f5001a0bfc06080eb00ee102c03886ed058a03ac0be84fb1b8a12bc004805500b61b1c0a2845301ce03da038c0710e2101de055802d001a1fd406980770192032c07583a70012008c02a8978819702ac016800d01d61fd407880771c5601c449c40c9801a1fd4055802d01d603c403b8e2b00e2140c49c407781e2034c16280eb04ba0bfc060845b0b4a01dc17d81b9037a03241fa8395045e07c407d81e916ba0aac2f040c981222dfc37b4071824a024403886f6805b1fd414287f5015603244a280cb051a1f6401687e88197316c27d828d0fd503263fa800d051a2fd2055c0e30155022e092808a8157032c002887b0f5a20dc3ac87f5001a076440180b701920264049824d021625142d68d910cce19b445a86730d52233415182a50296022c08e80ab0bdd042e0028e1e8197032c071c005039a1fd2065c7f5000a1eb40648b7f10050326002828d0fcd031e12785ad0cea19c433d871f060616f457583dd0c31022e12785ad060a19ec33e8671116a0a8c15288ed119e052c04580990bd102ae21584290805026e3468326811b262435c88ec80770ed45628c74802f372429b899117660fc2006c005001a1fd400b82850f5a1e6c23387b10b8a146c00287ad13221ed411188a50f4e00ec3d78125011a36b201dc40b1b52316a00bc7f5001a005c142879a802f1fd400680c70f721ec400287ad0e7a1e943d480170a46147c29387b5196e13d43d3827f18b61e743d7833d024a026c3d983390bfa1a940558bcf0cb619f445a8086802f1cf43d287a900761ed406487af002e26ba064c03b0f6a088c00287ad0816316c58b893f09ba1e9c3d98339114619ec33e86810c36238c34d85bd030e166c609403b8e7a1e943d480050f5a13d413f8c5b0f3a00ec3d740c78fea0a1400640b38d4a16ac66440878e46021a055c5270a3e0494110821503ba11b45b6812504be32e42ce86a508721c8201dc1250076031c5e7403b824a088410a80ab16da00ea055c1250b3a10ca01dc26104be0264049816515a232cc53484730c0e00ec07185bc80771c7c39487270c36180c3708407019e124c1a2803a802f148c1118dad140619f42ce85ab116a238c130809901650036002800d0156032400b87bf0f361ef43e680050f9213ec62d801b0f95005e002800d015616e400b879f18e6201c2e2851b000a200c4c884fb1016169462d8223081e20145e787fd024a023634083b50d36023200bc005001a02ac064801708ce270c4a2810b019604340928113149a088c4454113821a049423385c5196e0ffc296837500e20244697410d88ce0bfc060810d10fd032e00280c908ce042c12a85c505fe044c3f48125016e2904526866d044628543f780cb196e0ffc29680911a5e0dd2089c0c1021b102c03b8c42821717146e4853106ea042c08681251b921714298837500e2024425e8a00821b26442e2810d09f613043d7840b07e504362108c5b1106088c05b8d91149a199c08e8121116a19cc3ae883904aa1d6c46680990126059457785ef03860a82085c79d178613ec1118c5b16061fa200bc005001a02ac06487e7002e006e09280b0802f001417f80c11b6e21c42e289c1002e01dc4a288771a36293408d88731b8e006c23e8add094e23141d240c9936a119c06440ab801a)) (q (ReplayFast.packedGroup 6 0x94a00cc0070ede008c3858019128e0a4c38481c90dd9008e0038023128e26c40054023800e017c38883b500161b540ee8003044e008c37181c318e90066003805f0e220ed436a81dd0016006c1138023061619fc34086430d3637a42c3850b012a063c10c817100460c2c34186e1000e017c388874f00321e04220846d1929008e003805f0e221dbc0118025023604943848413137d002e02f876f004e01540148023000e0174384800b0d921064511833502a1002e003805d0e121dbc147895f00360934149805f0016251c36a826b004e00a41a18331039e259410883390dda07a445a88f512aa044c0af812883d3006c0c781dd0dd2134a0e7c01b1aae02520e1c54f0b0905460a8897280bb001c02a805d00b62524002894700be1c4400d876f0512317c4af415186c213f41ea405f8ede001c02f84170e12102c20a81c30d91017e3b7800700be06840e7894702a20a5438441cf839e017e003876f03d20a4c38486d504b2017c3644259800e1bb400d80070ede008c0f482930e12017402d80550052004c27c894906ca0a241eb831d12be05fc50f41e9800e1dbc36a81e90d92095e51186ec83d3006c00389470ede095c4b2809519821c2414781e912bd095e003876f04a724bc37641a9898a06a2091c4c5024505760ae8dd481971314065410d898a04320bbc1771ba9091e51b8dd4846727e46ea4159898a0562118cdfd1ba908be2778dd4845b09d46ea422b898a28d2101c4c50405082e1058dd4833306646ea422998da3752112c98d1ba9086e67d8dd4842333946ea420d95e63752104cab51ba9081649f8dd4832f065c6ea41ff89b237520fec5711ba907ee2b68dd483f3131428241f7898a141a0cec4c5033907d626d8dd483df15a46ea41d5896637520e6c4c5068103ae2628578807713b46ea402781d61d4c01d876f000e009c20b840b0e12070e00386f5000a07543a640278076009c1c68397000e070c4a384ab03de073437a41ef804e076e1c9839707e5073601d800502721cea0e1c1c30ede001c149870901d6017c3a940eb8076009c1c683930ede00a4011841506c100ee013838d07261dbc014802300761d4c0e68362807700ec003871101d61dac0ed8007128e0544113803903dd076e01d81d58ec6072600d84ad1baa33040e1c1cf0e7d03ae00d876f00760304003871104d600a40e9873f03b61d9c67280ea8077001c388873b03921cfc0e1875303c200ea0e1c027071a0e4c3b78029004610641b0403b8e761dbc1478007128e000c37181dd03861dac013851b076a089c2c3870d120e006c3a2824d11ea1d8c2a38954804f001c013873f0076251c0a8873b03930a543b74151800e000c00686e280771dbc0e4802782a21dbc013803b03aa2c5c3b141d58ede001c4a381f50e7610641b8805d00aa00a4011897909e215d41b781d483eb1dbc02e805b00aa00a4011800512920ca4207836107160fca01dc007004e251c0a8876b044e006c0d0826b0ea600ec060803903ee07d414b41f780aa017402d800512921dbc003840b03de1c420fac05500ba016c0038027128e00ec00289490ea600e40a8876b044e006c05b81ef0ebe296408d8d5b0c2107be00d80b7024a296201dc76f0e760a3c01d81510ed6001c01389470e8a37540f4cd57003507560038947000634ac371402783aa1dbc013815106e20dbc02e81e90ea61d8c2568b170aea34aa0f4c7630036330456641e785c2178202fc76f003633043b3893f0ec5009e3b7802700be1d9c274876280bf017c0eac1e10e75073627c876280bf1dbc00d876309f233043a9402782a201741b88577003600a4013800709b6375402f875303c2075202fc76300521dd43b78023000e0cac1b18365077e1064388805f0e110546014802302a213740e9873f03ba07343a941d3800e073c0e9894700061dd20eec4e3012905463b781dd007605443a9877500061d343b782930eea000c3a681cf0e7e076c6ea415186e213f40a841e185261dba0eec76f03860a4c00381dd0ea6074c39f801b00521dbc1358ce503aa37520eec0290ede008c27e81cd87820d8c195876283871dbc003894703861d4c65b83c1039a1bd420c80050e11070e00380290ede006c13581d319ca375439f81c306de075400d876f00b60a3c3a28483049a0ce46338c2c83b7006c00381d599821c220e9c76f000e06840e78947001a0a5439d41cf85221dba0e1c76f038624bc3b141cd8ede00a401184fd06cd070e3b7801b000e102c20b84150dea1c243a980050e9a070c6ea8cc103930a4439f41c38ede006c1358029052233920e0c38f074906f622984650d8d064601c897c80bf017c00d40eb80be1dd204ac767007712b43b1401b832206f414f874900ba016c0138025003617440e0401b8036001c37189470e921dbc14382850e120254388876300aa017402d80070e1200144a4873f002e0a2c3b58753044e139401d8c39179d025602a805d00b600144a480070dc6102c45f8c5b012a1d8c49f8dc70a6203ac363409588b2171420582a7012a14b4363401b80361d340c8c74905021dba00dc76f000e000c371805500ba016c0e18709000a25243b981bd0b5a1d2413f801b0e8a093c0e4875f0816073439481910cfa22d44b04191837a16b40038709039a1ca42de85bf070a0724002824f0e9e) (ReplayFast.packedGroup 6 0x1a640b48035005d00f614087d905261dec148879d028a103c01e8210828b0a4c3bd82810fb202dc148879d0fd60b443f383d700b61f6c2d68255028a300a1c6c2410e810e1e13982b305de018c2f142d18fe61fac00b892b0fce001416887dc827b04f44a6879c827b15ec3f982930fd62f0c27a892f125604f40e78419050e153c3f087d909c60ce40c784d50de219bc2948dbe870b0a440ee87dc86130ae43a042cf8b8a146c5da8a82853319ec33e88d911c60a62121c2430e8108062b58597040217820e4c3090391049e1678740823f047c093832686fb159c1be8bf8827b086c0f785930052073a097c12f02790dfe0a7892d05a22612107c707166502c605882c7057a09d4107437d8bc2046416d4371816e295a1b6c2a105a90d561c0837d06a9002e00580b105a90d9e23185c4868b2e3c1a243598ace15ca0acc2ed02b10c3e0bf8ace8553063c52b4211807608440c042838d0a289213dc25707e509c62718339031e0f5c35b83e8848f0864123422184e60ad416a418984ae30ba098c1410262006a062c8e3018a062210ac2150605083e13e801a8057177c2f1806300be083c015421584420854191416f806605ba12cc2330191080e13d8a8c818b11d406241e5846e17120f1c5e300560b5209ec13d0035074e2a18142829b23540a6415b840215ba0a1c2590b8904ce0ad819c82470bd413a85e281d708f428040e589ea2422058c1330286006a055c0b105020a4440187ad05520a0c14887ad0502200c15480b1049a02ac07285a301d6097c0af81670f9221cc2578ad50a760d6410140eb81ca168c09182a905221eb405880ab03a6057c0b387c910e609042578ad50a7631f42c9838901d6016416e41d381620a04466880282470aa414887ad0502200c149878b03a60392020c27b06ce048c02041d384320dfa072c92f10e502ae05580b185121f9a055c1e305221eb405582e100ba205c12480b103de21cc072884703a60f340f287c8816302ac02e824903c6165c1e6829301620b7c2d240ab8502200c12682910f5a345c43980ab0cce054445a8abb15261f220e9c24f141e196446c887301570a4c3c58281100602dc055827081cb0a044018291070a1eb2058cd1703a602c4139836d0f92078c07240b19a2e074c18783710161074e1c385e303a6017417382e30526092415088030f1616640e184fd06fe1eb21c3c2750052006c15082810b2a16640e1880303de13f43d68847070b0a4c660878a81cb345c0ec80b1061e09d4014801b0542165c2b380e510b10c3e2f18bf90bbe017442c858902860e5c16a40b1861e02c41398281052224bc0e9880305261eb410c878b06ff3304423430f861e14f42968859056a09cc6d7430f8b8e171412c82b510b2159c5fc85e104ee0c3c2ca437b827e0adc16a43718a7621ca1b6c5410a5e21621b5cc0106950d9610c833c81bb0374004429b84ae0fda000c29b00021e8a0bdc17b00110d76139837486af08cc2d240b38cf202ca0aac67902a9040633c8100803319e400c41a38cf2068a028c67900a1062633c8188830f19e40c3402f8cf200ba1a7c6791181062e33c818a83a319e40e8434b8cf2195a1a3c67919910d1633c8cb2820f19e408343418cf218c219fc67915a10cee33c8bd2825719e409543358cf22bf2199c67912650cc633c86aa865319e42fc43278cf2183a191c6790be90c8633c8aea84cb02746298264863f25d413880b70efd0c6e4c280a3000a2542184c27d02860b5a183c25b05790bee15980a907ed0be6150805c85df0b1c04182be85d70964174c2b506e9067e2d6819e8323138c0c842df890e107216ec48707a10b6e243848285af12a45f442d5894e2fa2163c4a517d10afe2508be8857b12ac5f4414182822fa20a1c14317d104be0978be8826304c45f4413382662fa215bc44f17d10ad62268be88567112c5f442af89362fa2156c49d17d10aae24f8be8854f0f145f442a1879e2fa213ec3cb17d109ee1e48be884ef12645f4427588fe2fa2139c47d17d109861e18be884b7115c5f4425988ba2fa212bc45b17d104e609c8be8827b04f45f44253892e2fa211bc45917d108d620b8be88467102c5f4413f827e2fa2116c3971899086620a8be8842308a419e41e9930a000c52a41bf875e110424a4181845a082a0aac8b511c611d446681550302329c419407f80f201fc0f58a17037d031e12785ad1312023453b871f11b219c448e80c6821b0bb408641e18672300a080c5ad1412067c219810100a1016e68b815100b505d60ba800883bb0684006415782ae00220e9c1ef0bbd013602e804d0035073e2f085df0b26021408c805f0402018c17b41c980ba178a055c18f180500d601a8a52800f001c055401d800e00720e1c007067506f60038d9e82e3001c1194151800e33fa04ac00704690206003862880e3001c0404063800e2a4202fc007139d017600389aa80b7001c54a4055800e2b6a014c007046d009e003898a804b001c16f4023800e235a00dc00700c5002600380088033169c038400b8ad60b942f2400783a6001c3b7800b00321b2420782568033001c00586d500be1c44013801b00b600642e8848500461c246608c0f03aa251436381bd1231008e003800303c2251a00cc0070032259400586d5003609ac3b780290dc6084466087090826)))) (q (q (ReplayFast.packedGroup 6 0x524497805b02a20b7c4a2801710a6007c507839a802b014c04181ef0a9e0a043fe818f029224bc1448293002a08cc3c2824d0156042c05b809d0cd62cdc6308655035a22aa085c29305121e141b889768107178402e82e70052042c02988f30bc2017417380290216020c6018148821713f4085408383ce25fc14489770bc20b9c014894500a61ff455c8667116a020c27a8593141e0a6a072c8d30f1d020e2f082e700520522029c14b06860a4c0728149125e13d40bb8c0309c6014c1b785391ae616642a7838904c2130c0af82df075609340b988aa80a706442b383750ad6159c0728149180605dc27a82ff009a08c42cc808300f207c41dc8385031e251402988cf02be12c41de423182ee03940a48c0305fe0a6c0f8c16702520ee2029c65911be014a0c8c34305020a440728149180605dc27a892f0526165c2c985370bbe0abc2f0801f076105de148834302ee0a44072814909ea064402e830d12561ee40f88599003e0a820f8c1f117f214e43d585df0b12007c1bd41f189ea24bc2ee8597003e0aba0c8c5e308d60a44149877705021e7c19c80b7080e1b143378d9081cb0a44149828106860e340bb80230f622a640724177867a05da0c1c8cf128905260a4814b851225da0a4c2910f62052c149878f0306223c112814915320a04403818f01ca212c65b81f10155039640380e5049a1e3c55681908307011c14982910f62060c11880ab0f1e052c56b826b06ea0a8c0c782e309fa0f045468d730b32153c2b5851b06460e4c0588a9906be10fc64b83370dd2135a171c2910f62052c56b82930f1e060c11880ab04d60dd46c782a284631e3c65b8281121608320c1c2910f620a4c3c782ff030632dc108884b19820ee20c1c14b15ae0a4c3c780ab076e09ac1ba82a3052602ac148878f0462168c191829103721664130838f03050a8e0f7803b1ae509ae2f1830f04e508c63d8818f153207c605b8b368297052c0a9c2910f61052e02e8293034207c4171880705c2251412a8a0d0cce22d4144897711da03960d080d50f1e08446608cb71095007e17f83b904d60b8402e81f102962ae40c78667116a2a4c465801f02be054c07281cb1095039602e830d01c9054e02e8cb7052613f41e682b901a9052e17f83b9029632dc14980ab061e1dda0a5c7a50e7a0b844a285ad00ba07c417f83b9049a09ac3d3833905261ddc05b8d9107ca1d6c333866d0cb2026404986730d52007c15182a5080e29c40a5815283e305dc118833c83070e3412e834905c20c241ce818303e10d261c68373059a0d221becc5f0f1d0dce1b9837c877b075c0f543b9930a0ede1408bfe87570df41408cb70ffa0a443cf82930efa01bc27a832f100214e41d584c302be233c02d8944874b0ad44c7431b97061ac45f0404585120e940a7831b00890b4e3fc8803000a1df2022c289051e0e94022813d827a21ca022c2d300890ece1ac8374874b0b4c05483a500110ec640783b10f2d0bc627182f08763330442943af837a25121d3cb5f0cf62364520878e827b04f441442418f762154660881083b309043a040c383b2030a075c0eb0e810396072874080ff01fc3a041b983721d02003c0070e8101de0ec80768117022c3a043a5933a1d020a4c1490e810e8e4b787408743176c3a04135826a1d021cfcdc50e810e764e9874087372aec3a0423f847e1d02040c0810e810e5e2e78740870b2adc3a0405580aa1d02013c0270e81012e025874086b314d43a042d985b21d0211cc2390e81092e0ec824a869323ac3a041eb83d61d020f6c1ed0e81013e027874083e307c43a043238a821d0211ec23d0e810b361668740858b0b143a042d385a61d0218bc65911b2295a177c2c705de00aa178c33918422eec61642d185d61712167c213043a0ae62cc829b8a761d02111c0c918060a6c3c9822309be122c167429b89f614dc4c88359039d07162ae81c50a25003e1a9800f0699090612082b906290a0e0558876837b06f43a042719122000c41441c9919e031c21c88bd0e4a196433888d9049a169c4c488bb14ea110408341bf8cba233a0b8c273039105360c78170827b00143c74113800a053a06dc2330535035e45a80d88137049404d40cf801a1dda04dc2270f0101be6b5879e80cf01bc033408598060ed401c8c9b05061a7a030c5ad11cd00f610b818d029a2e4200ac5a3007a1f7400a877b0f1204f420c84131762036c06b8287046a1e743f087e703021f6421f83d709c6063c19c82711a1a0c744a287eb188218fc33d80850692123423585e316120bc402f874100c20154025853b116102160c784e3140a06d40af821d00cb044c3a04015807a1f742d180c1070a001400682970fce0b44119840f042204943f084e3067200e419180850a9e00d400a80cf0dce187a01ac039024a019200ac7dd024a00341c280050fce0844271833900720c8c042854f0fbe00d43a1802f002a11ac04d8599075a322c1a9409b80aa0bd42f1401580720ce4271812513c60c5c3018649075a34442cc8015042606da042c591010a0eb40318ded062d00be01c833909c6049400284cf0de21bbc324869d0dc200bc1a881bf01350c8e3ef80350a761faa0a2c0cf1a5a187a032c065076e018c4948316805f02d41918217005d00d601c833909c604943a08bf7043a19fc52c8a2f0c86) (q (ReplayFast.packedGroup 6 0x2ecc1b38374809b387442584e30072034a013c29f003a00544c28027002e0cf4026803b83de00ec112821b042207d40cb82f6809b00fc006878e807f03944254027802a2614013814f000a2f22013c015130a009c3c5802d83ba0a5a013c015052e00544c2801d010600c401382d90745009e0028223027900760188015196e066c00e802d06e615cc4c8813c803b00741e083cd128a017c013402d802a26140188cb7033600fc016828d029e09fc067813d087e0b4c6868c02805b00544c28cb7033600fc2d68031003a0f041e68977049e009c031829703ba29cc3c5402795ae17842f183750ad6120400d401d8336009c00a8985009a00744a2802d09fa32dc018803f0b5a014c14681dd13b625dc39c87830f16006c21f8ae501fe0234394809f012e1a14483807b0429014e00a8985006232dc026803f004e00744a280cf161219f447180ed029d007601684fd196e005402f801d15ae178c240805306ea015c05d859880af00b402f8225003a178c0e68053002a2b5c2408375196e13f410080270496015c0dd836280af0cac09e4053805a017c11281cd09fa08040138cb7002a0a5420c824b125e34741af402783360054013829b196e04f2013c4fd0b3201540758cb7009a00b4018857b002a066c07f8213008a25dc4c2803f052e033c02987390f061e2c02b80271289015e21f80ed011a1ca404b8685120e068c4674053800a2f3c41b867b0cfa19c445a88e3004e25142d6824f1176233c4c4844108720daa026c4fd0b4a10644ff8cb7009a15cc2e2404d802a14dc09e402d996e00544de8419005a04f201fc797000a21ea016c03f006226f41b9841900ae13f465b8015130a013411781c30b320734067821300aa0d8c1958375005a053c13f800505a6014c3cb843f05322c22029c5c5058601a2016c015130a033c0188977052e00b422a85c4805b00b44a28a0f117a19fc3928bcf0f2e03b43c5404d8a6e146c01f89bd002a261420c84fd196e00c40a78c03000a0f5c0e6879706c610fc602403f937a00544c2803106e6106427e8cb700fa08242cc804d0a720a6c29b8375007e0b3c02982d3029e00143cb843f05320c0a029c27f12ee3814016c2ed0bc610c4016404d883232dc00a813c807f015c02c8deb007e033a018c029002a00c402981a1009a0a5c044805d00c60bcc150806b125e04f4082c25701af04bc15e40d382ce08741c181b680d700c400a80530342013414b808900ba018c15082ed128a0bd44bb89850b4608cc069806b0de2272402a82b9027901ae09e808300d6153c058406b8bbe073c139806a81a7014c0448015130a013411980830b4600c44bb81a1052e0174176894500c6090c4e486f10162153c0e780bb8a7204f2058c4e31479022602981a1007608341b2818081071e14002884680e3138c19c89e3120e23d42cf8d2680bb0054026803100a6178c2f0856b04ea068414b80bf026609e202dc2b102220562026c053046a0834026892f050e00c44bb84e3100e0ce40c78c2b1571013611a804c80a700544c2800d00a6016c14a82350f5a169402e8ad70bc2178c041856b04e604c418387aa80bb017404180710bbe0b5c2b5813080e309cc2ee87ab04b6076c15e80710b29020e2c582610bbe09cc3d5405d896e1b5202dc78b0eee08cc069405387c200544c2800d006e016c09e8777050a014c257805d0112177c2f180830ad60bdc0f1826101420dd2044c92f04e60abc13a83750a72070a041c5df0bc615ac02f812f06d9017611682b706e9014e029805b852a08d45bc4053802a261400683e1027a05d43bb403789ea13fc3d8403180a6016c1478045051a00544c2827f019e087402e814f05a6020c2d183650416138c0c7833901ca06c41eb8339031e138c00287390f0608740af8169095e3104058863f0d620dd40da837704c214e401b8591098602ec2a7831d0a3e051c01883ed0112061a05dc15f095e05a40b083d70672063c27180050e721e0c10e857b18821a5435880b106ea0ddc13085390b22130c2a7831d1156051c01883ed069a1bac04480bb069e062c2d481c48163138c19c818f188219ec2e8842118420bc41808105184633ba041c015051e24bc09e405d802a26140678211046624bc072405b80b60a3c1468015130a1ee43cb8005029e084413f83b080b70a3c00a898512a200140a7823303ca0bec3314053851e00544c28785000a053c119804d925e212a014c21913790056029828912ee32dc0558293010600542c6824900ba00a42f182751a2e01342c78245071a084c0f7856700b60edc00f8945039a059c507818f06fa197c2ff8375035e0cac6904053810600541408245071a07bc02987a70ffa063c144810b12ee016c3338167034e251200ac053002a23cc65b80ab051225dc68b80b10526005414082910f3e007e62f8776802b005414489771a2e02c465b80ab0526068404181ef076e052c186801f02922ae4495866701ae1e5a058c4fd043202c40b882028297005465b80ab0526020c0f78d1700a6063c1448977049a0524497821918be1e0c39c83d702960c4c02d8075073625143cb816711ea16b421f86590cc222f447b8a65038e1804392809f14d20fa42e0868907020c920a5c1510629005604181ef00a60a043fe818f051225dc14980150342345c0858667116a) (ReplayFast.packedGroup 6 0x57c0b380e300ca223a01dc57b050600a4017828912ee0274140801f17fe00b421f803b15260484532403b805215ec141843f005e0a244bb809d0062003c140801f17fe00b43eb85a70b760c6c682816b0cce188459a8334806f0e34565402f8052003c00e879900ea1e5c2bd802e806315ec007801d00520a041448977003e0a0c5ff802d128a00c43cc87390f0601d43cb843f018e059c53b4031928a15ec00e802905020a244bb801f05062ffc016809d01b2196433088d90ce228543008bdf14322fec59a881511520c9c1948967067629d415280af01c100b61268bfe803f0a44014800f003e054c27a802d0f7214dc49585c5062216642c9838b01ce0b72016c029052200743bb828912ee15ec0168cb1050500b60148291001e1eec0a9801d0eee007c3d3873d0f4a0a043cf828912ee00b405b803103c203ea018c6c50d7a241c4718018805b0a44014800f0f76054c27a801f0e7a1e94140879f051225dc1c6829b059a16640de8945005a072416e815f073d00b6124813b05fa0c5200fccb705220a244bb82810f3e0074014857b003e0a0a014c029007613d41ab802d008a25dc00e8031050200f401d84f518060134020838d0536164c2cc8037001e15ec141809d095e24bc0d482ab03b225141eb80de807700f43d8800f006e00b4022897700620a042bd803b0506027444883d7100e212c12680b702fe00e454780cd086a180c1cb888f0b4e168201dc03d0f62212c00e80310502039402a4031801e2614001803b112100b6018803f12ee00dc01e802d0af60154007801d019226141418281048e212c3d888070072240a02ac233041900fe00e800f0512083412c8984806300b401e800f006225dc1448270807b007400784ff052226141ab80c8806300b40078031050209c2018c02d153200dc00e803109fa00fc3d3879f067200f44664031803a00b40e68031007e1ec2016c03b130a300c144802d12ed013627a803b130a24ac29b899106221664156892e80830ec43dc402d80762614148828109ea00dc0e6802d0f3e00c43d383390afa02ac01e88cb0122036a01ec3e50cb100ee00e800f00760322016c4f5039a06840188037050200b43fe80b71526063c18b4031803a003c018402d85020bfc0b380370af6138c01c8c1d0e8e0ce401d82830d7602745b283bb0cc2197c081869d0bfe019c01681b2807713d41ab4037803a2542018c219008100be6568282805b0634095401d80460072013c14d0e290076149800f04e100560f4800f801e00541478976802b008c00a801d0f6100560078015049a005e1438806802b005c00a8985163a06f200bc031002a26144a2824f06e6005c447801d0f620ffc1ba8d65163a0b6200ec295001d005e00b83d7128a093c01885ad087e1c3a00bc14f001e104c10685a5006e24bc1438807031e0a3c4bb824d003a212c0e58a0c801f009c00e8015009a003c19e803b009a25140178977049e00540078985002e00c41b9801d005a1ce43c287830f2e1df42d683390bfa290c01e84ff0f1e015405e871704da02e40c980570a3e149c0e88b0b020d015e2d68433033e2fcc08f4055847a255c1cf829b011601fc16e403d802a003c14b802f801e01344a2801d006200544c2828d008a0844067821d00da1ff43be87fb00de138c0928bf7007a0ce452c8a2f0cfe05840b486991afe0cfa007c087001e2542010c659117a237c33f872518762e44644898911760ca422084390662142c058400f850a00544c28977019e01344a2824f0062003c0b3865317ed003e1428015130a25dc0678211009a251400b801d0062008427a829b001e214c01c802f1a22187c31288df0c6a307a017c03106e613d414d81b907c2024462883fb065e02842588055003612fc0eb859900f207aa007c24f07c215ec2d6800f0ce22e0c477867d11c6262445d844100ad003e092861f0cb219ec34a871f1756233c0ca8c3b171e2f3c5c88989064e068c16781ab08821a1c18c8835075a003a010c031002a2614092828512ee033c0268945049e007410880170042223c42580390c4e024c017861f0cb219ec5d588cf187620ec0d1402f824a212c12780390c4e024c27185ad0ce22e0c0174057887200d6127867d116a0dac467402f8b5a04944778433054a19fc21481090d320d541a04021802e25dc0188015130a0a14067804d04220074010888f006215ec00a8985009a251414280cf024a16b43908441087216b4092824f11de10cc33d867d0a162e0c45a834b119d00864a2888f109604944bb824f007200f40308627088210e404c84e30072049419c8021006a051405a802f06d22f6a026c017003a00c400a8985009a0bb4698815d0bc6153c235805700b609fc0de800d12ee0174038885280bb04940068bf7164619f404c8093116a238c47a807704a227343b0883b088217c4059405b809a0a14176815d0bc634c42b584b1033a045c6e84057809a0bb42f1846b1a62153c0ae8285003a1e143bb827f12ee016c03882c4809b254400e8031002a26140ee8211019e00b4022823b17ee19ec46c804d02f21ff2026c17b01c900b600a802d1309005e00b89450592077a013c015027a007401882df125d005e00a898512a2044c013827f004e0a1400a898512a2033c4bb803106e6014c00a89850422005c00e804c80a7))) (q (q (ReplayFast.packedGroup 6 0xa44446402f800e1ec400087eb045600bc114837d10e5010600087eb049a001c44587b10f1e21cc06a82651096091c1158aae804f223402387b1008200043f58a930cb223640134041824e00ea000c001111900fe232804f01f900060008289105100f61da820e80030bfc01e8001128a0b040ab826880032234003888b00021ec401f827f100e09541d34001834200fc000888c807f0a3c446403d814602a409e403b8b8e172437f83591b6100e61ce86ec8033007c00c801a806f012c07c403588a60fda018c0a504ae0fd2016c5e314a900ae2f08a54805309d452a402583f62952010c48114a9007e1738a5480330b9452a401583fa2952009c2e114a900061468000801f01e40e0400d849a000c0b288a30cf619f446c88b5005209bc71988ca800b093400185ad000a19ec01b830517fa040c33a866904dd00162d6824d11b219c4002826f011e2752005cb271199002646688bd0e4a196433888d9049a16b40df89d5117609bc2138521020d00161368a0b0159000e011888d00260bfc004800f0016000c52a8005029e079401e80c3001a08dc0b38233002a197c2ff8c4501ba212a00ac2ff018209740018a55001a06840078009000a053c14b82330b4a002c0f2803d018608dc1d4809107ea265c1ba802d003e0d6c08240138012003c17f800b1115003e092800314aa002401e800d18fe19f445a8167000a053c23389c10305002601180450012000c52a800d111a1d8441d80070032222a004c045001e000c52a800d034200140a780c104ba0bfc00987f5046616940208297002a00846e7837503f20e441c482bd057e043c004812f05e600aa010c005029e095c0018a550fea0bfc060825d001a0684002814f052e00b411985a50026003c00f835b01ad007e0fc81d4802b0bfc060825d0006295400681a1008a1fd4002814f0082374c00740138006295400681a10182097417f80070539003e007801311de00544c484411176333c09285ad00062954006867b0cfe19c401d86231756006401a401580062954006871f0e5200ec3428907144a00543b680070ed1004e0078021013225140de812500062954006821d17ee007c012867d0cfe1674291851f11c6188c01f834717561c8a007c00f000629540068005029e0bfc02680128043003c002814f007200c2009c1a10182097414e400f80a21fd40078013000e2a8a009c0070ed200fc048800314aa00340d08005029e030402988ed0042222c42781cd0025014e0488039824a000c52a800d16460eba007c0030fea00140a7800714aa00340d080c104ba0bfc11985a5052e003c4a28d31024602fc6e881ff021a03bc065400f8fea00140a7800700a2003c427828b1115003e04888ed000629540068005029e08cc2d284dd000e003c102888a801f00e432f85ff0cc21a7450a8769001e0ce40688bb706a20d4c08e8379031501463fa800314aa00341138091000a053c028840f046604945e78b230bf619fc4a286231442252a028c00301222954006805102ce014c47683ae80a700140a788bd0cfe289413d40518006295400680911b06099a022c88f113a001c44d8003000a053c52a800d008a0c74196885313ee08cc25d85a4809b08cc1fc4045808a2274002814f009a0a2c429404d800a053c21a889d000e226c0018a55001a026c12d82b30595011644e8007113600140a7800314aa0034022809107e622941198af710a50116002814f000e226c4dc83f510a60214119403d800a053c01e845105b21722020c233070e0a5a01fc841000e20fa01ec13507420eca01dc5ad049e2e0a01bc5ad0cf61c7c18283030b7e22ec0288439064100c612b83fa805f3604003888c805b0bcc2b7402b817e066200ec81b1662201a005c00b14aa001c00e400b805a00bc29e835d006200ac00582f90bc500c6017853d005a0ba2017c02d05a100ae0178143005500be29e802b805600b41ba8273056a0bba015c02d005609cc20d802b04a61712015c02b055a177c2c485c4805700ac0178828805700ac0168031000a25440a082eb05a900c6016803100a6053a018c02b00b200b429e8375025e0882015c02d05d600ac16a402f805a26440e983a4805b159c2ef852d03ca159c0038275005a27fc2ca815b012a006c03e802f04a607540e684af03ee26841b0402f8a5a1712016c52d04ee1712014c8b50189009600f830b0b3a2bd200fc0a711e90076001882e800309fc14480010f46033c52a4019844e2f3c33e88b511c6143c6538ccd01650056467816b02c62e445c98344801f085c1cc4007802a003c0038891003a001c3c7801900520a045ff8c0f075d00660148281051225dc016801f02ce00642d3825f1952196200cc02507c20bfc1bf888f000f0a045ff8025003a0a2c140828912ee00b400f80190f0a300c0c781cb063e001c0944019804a0a441458281001e00641208c02800f059c14d80068033009400e828b034a007c14080190762300a00cc0b7004a0a2c27a801f051225dc01485a71806330415488350ea2199c33488b511c61cc400c829b006d0096018857b00520a041448977003e0a0c5ff802f013a00ec0038a291301001e15d815f02ce08fc1c68025000e0c5201dc57b050600a4017828912ee02740188281003e2ffc016851b00760f5c0bf8a2912e235e4131831d086a) (ReplayFast.packedGroup 5 0xf4006400b80021fac3c78003105200140058045111a00043f587b11526197c2ff8a99000e222c1ab821f09ba2ccc006c0f10452212a005c88d0f1e00043f5800310520a440028007111600043f587b11532087c02040098026201c44680010fd6009c447800510761d84003888b001605b40064005911a122440d8027111e16b400087eb049e001c445800900061e3c002883b050e0a5440387b116be089c663867b14121ca446c86710a42333c083871680132234244881b00261e3c0048829000a0a046078806801322344148011027604b400d81f3026e1e3c08d8027111e00043f580091036003c002883b0ec2001c14082911116201c3d8802f002a0234476844108721964330865f117a236450a85ff0e4a2fec5108ca710960ccc114818f02dd00564148011027600640968281100e04dc00282910f62003c00d878f012200ac016801505b6330401a840f1095004644680130f1e009c44780010fd6002440d8829059a001441d8761000e0a044458807002e0c54109823901021ec401780ff003a024404688ed088210e432c86610cbe22f446c85ff0e4a28646538333066200cc039860b036e0044024401d90520b3418a82390f620204004881b001e009c44780010fd600fc015802d004204541ba80f7004a02dc21a817d0551005e41482cd004e223c00087eb0012206c2d6824f003e006402580170122023447684350cb2272c01b4017801e20a416680fd01e6114c074401390520a4c4464009801220a2007c829001e2232004c0130011003e013888f000a21cc00087eb052632c43c74009859a00e2002c88d00021fac01d881b001e20a4001878f027208d40028257014a00c416382bd0b4a0d6c1ca818501e9001600087eb00061e3c003888b004e223c41d8761029e005c00185ad049e011c0048101000a148404f88ed0eb6023432c843b0ce2041a007c81b059a04fc1408043052608cc12b878f058e11ac0078315010200a457c89150039003e40d8043046604fc12b82c708d60af41668281100e009c44780010fd616b4003888b0232020414887b1009a006400d886f135a081c123851b001e07b2026c257054e09f4614404390e60a0440380010fd60a4c597878e8077223400087eb0076000c3c7804d0086005a026c2350311010e01d80010fd6000c3c78027111e001c445883b0ec2053c021804796be055433e403b9052009c447800711160b1409f803b0b4e0a0440382910f6200043f5886f1ab100ee009802d062a00a40404027804e20a444680010fd6000c3c78017004e20a4446803b00021fac001878f049a2c74021403b85b200ea013c027008b)) (q (ReplayFast.packedGroup 1 0x20a4001878f050e2232002c80700021fac00280090f1e000c414800b111a0a44013888f00021fac3c7888d000e2a1c4458cb110e61ec454c802f043e) (ReplayFast.packedGroup 0 0x11888d000a0a0400280010fd6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2305422 : (runProg 6 (evenMask 217) (s2305422,get4 s2305422 0) p2305422).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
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
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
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
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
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
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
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
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h28 h30 h31 h43 h44 h50 h58 h59 h64 h66 h73 h78 h92 h113 h128 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u107 := (R u43 Z2170 43)
  have u49 := (R u113 Z2488 113)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u113 Z2932 113) 121)
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s2305422 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4040,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u71 Z1163 71),(R (R (R u43 Z2191 43) u44 44) u59 59),Z3337⟩,⟨⟨(R u71 Z368 71),Z4148,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u92 Z1427 92),Z2424,Z3617⟩,⟨(R u7 Z707 7),(R (R (R Z1627 u28 28) u30 30) u31 31),Z2692,Z3825⟩,⟨Z908,(R u37 Z1911 37),Z2882,Z3945⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4067,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1196,Z2276,Z3433⟩,⟨⟨(R Z462 u14 14),Z4167,(R Z462 u14 14),(R Z462 u14 14)⟩,(R (R Z1468 u30 30) u31 31),(R Z2482 u128 128),Z3661⟩,⟨Z775,Z1727,Z2767,Z3874⟩,⟨Z970,(R u37 (R u7 Z1973 7) 37),(R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59),Z3983⟩⟩,⟨⟨⟨(R Z188 u66 66),(R Z4097 u60 60),(R Z188 u66 66),(R Z188 u66 66)⟩,Z1223,Z2343,Z3509⟩,⟨Z546,(R u78 Z1532 78),Z2579,Z3721⟩,⟨Z802,(R (R Z1817 u97 97) u107 107),Z2795,Z3902⟩,⟨Z1023,Z2049,(R (R Z3183 u30 30) u58 58),Z4001⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4122,(R u71 Z332 71),(R u71 Z332 71)⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),(R u78 Z2371 78),Z3569⟩,⟨(R (R Z621 u5 5) u14 14),Z1583,Z2654,Z3762⟩,⟨Z865,Z1866,Z2824,(R Z3927 u50 50)⟩,⟨(R Z1098 u30 30),Z2117,(R (R (R Z3259 u123 123) u125 125) u128 128),Z4022⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),Z4045,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97)⟩,(R u71 Z1171 71),(R (R u43 Z2196 43) u59 59),Z3375⟩,⟨⟨(R u1 Z389 1),(R Z4153 u50 50),(R u1 Z389 1),(R u1 Z389 1)⟩,(R u92 Z1433 92),Z2437,Z3632⟩,⟨(R u7 Z720 7),(R (R (R Z1631 u28 28) u31 31) u64 64),Z2700,Z3829⟩,⟨Z921,(R u101 Z1932 101),Z2888,Z3950⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4073 u50 50),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1201,(R u37 Z2291 37),Z3439⟩,⟨(R u78 Z485 78),(R Z1473 u31 31),(R Z2486 u128 128),Z3668⟩,⟨(R Z780 u14 14),Z1749,(R Z2776 u50 50),Z3879⟩,⟨Z982,(R u101 (R u71 Z1999 71) 101),(R u57 Z3110 57),Z3988⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u14 14),Z4107,(R (R Z272 u5 5) u14 14),(R (R Z272 u5 5) u14 14)⟩,Z1228,(R Z2354 u14 14),Z3515⟩,⟨Z557,(R u78 Z1536 78),Z2601,Z3743⟩,⟨(R u1 Z814 1),Z1831,Z2799,Z3906⟩,⟨(R Z1044 u5 5),Z2054,(R (R (R Z3207 u122 122) u125 125) u128 128),Z4008⟩⟩,⟨⟨⟨(R u7 Z340 7),(R Z4127 u60 60),(R u7 Z340 7),(R u7 Z340 7)⟩,(R (R Z1339 u89 89) u122 122),(R u78 Z2375 78),Z3575⟩,⟨(R (R Z651 u69 69) u73 73),Z1590,Z2675,Z3786⟩,⟨Z876,(R u37 Z1883 37),Z2837,Z3931⟩,⟨Z1123,(R (R Z2138 u44 44) u58 58),Z3317,Z4027⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4049,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1177,Z2264,Z3385⟩,⟨⟨Z440,(R Z4157 u50 50),Z440,Z440⟩,(R u92 Z1438 92),(R (R Z2458 u44 44) u64 64),Z3644⟩,⟨(R u71 Z742 71),(R u92 Z1643 92),(R u37 Z2720 37),Z3835⟩,⟨Z932,(R u101 Z1936 101),(R Z2906 u128 128),Z3955⟩⟩,⟨⟨⟨Z157,Z4077,Z157,Z157⟩,Z1210,(R u101 Z2317 101),Z3449⟩,⟨(R u43 Z497 43),(R (R Z1496 u89 89) u125 125),(R u121 (R u113 Z2523 113) 121),Z3707⟩,⟨Z791,(R (R Z1760 u66 66) u97 97),Z2784,Z3883⟩,⟨(R Z992 u28 28),Z2024,(R u57 Z3117 57),(R Z3993 u50 50)⟩⟩,⟨⟨⟨(R u7 Z303 7),(R Z4111 u60 60),(R u7 Z303 7),(R u7 Z303 7)⟩,(R u57 Z1244 57),Z2361,Z3528⟩,⟨(R (R Z572 u28 28) u44 44),(R u78 Z1542 78),(R (R Z2616 u49 49) u59 59),Z3753⟩,⟨(R Z833 u49 49),(R Z1842 u44 44),Z2807,Z3915⟩,⟨Z1054,Z2059,Z3211,Z4013⟩⟩,⟨⟨⟨(R u7 Z344 7),Z4133,(R u7 Z344 7),(R u7 Z344 7)⟩,(R (R Z1365 u28 28) u59 59),(R u43 Z2388 43),Z3589⟩,⟨(R u78 Z685 78),Z1595,Z2681,Z3792⟩,⟨Z891,(R u101 Z1892 101),Z2850,Z3935⟩,⟨Z1128,Z2154,Z3322,(R Z4031 u60 60)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4058,Z88,Z88⟩,Z1189,Z2269,Z3397⟩,⟨⟨Z454,(R Z4162 u60 60),Z454,Z454⟩,(R u92 Z1442 92),Z2463,Z3654⟩,⟨(R u71 Z751 71),(R u37 (R u1 Z1672 1) 37),(R u101 Z2742 101),Z3861⟩,⟨Z958,(R u101 Z1940 101),(R Z2911 u128 128),Z3959⟩⟩,⟨⟨⟨Z161,Z4089,Z161,Z161⟩,Z1219,Z2332,Z3500⟩,⟨(R u43 Z509 43),Z1528,(R u113 Z2568 113),Z3713⟩,⟨(R u78 Z797 78),(R u43 Z1773 43),Z2791,Z3895⟩,⟨(R u92 Z1011 92),Z2031,Z3158,Z3997⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4115,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u57 Z1251 57),Z2367,Z3563⟩,⟨(R u92 Z589 92),(R u78 Z1546 78),Z2627,Z3758⟩,⟨(R u65 Z849 65),Z1855,Z2815,Z3921⟩,⟨Z1076,(R u57 Z2070 57),(R (R (R Z3234 u31 31) u59 59) u64 64),Z4017⟩⟩,⟨⟨⟨(R u71 Z364 71),(R Z4137 u60 60),(R u71 Z364 71),(R u71 Z364 71)⟩,(R (R Z1393 u89 89) u123 123),(R u43 Z2401 43),Z3613⟩,⟨(R u78 Z702 78),Z1603,Z2687,Z3816⟩,⟨Z897,(R u37 Z1906 37),Z2858,Z3941⟩,⟨(R u7 Z1139 7),(R (R Z2167 u105 105) u122 122),Z3328,Z4035⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4041,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u71 Z1165 71),(R (R (R u43 Z2193 43) u44 44) u59 59),Z3339⟩,⟨⟨(R u71 Z369 71),Z4149,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u92 Z1428 92),(R Z2430 u107 107),Z3618⟩,⟨(R u7 Z710 7),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),Z2693,Z3826⟩,⟨(R Z914 u66 66),(R u37 Z1912 37),(R Z2883 u64 64),Z3946⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4069,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1197,(R u37 Z2278 37),Z3434⟩,⟨(R u78 Z478 78),(R (R Z1469 u30 30) u31 31),Z2483,Z3663⟩,⟨Z776,Z1730,Z2768,Z3875⟩,⟨Z971,(R u37 (R u7 Z1974 7) 37),(R u92 Z3098 92),Z3984⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4099,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1224,Z2346,Z3510⟩,⟨Z547,Z1533,(R Z2593 u122 122),Z3722⟩,⟨Z804,Z1818,Z2796,Z3903⟩,⟨Z1025,Z2051,(R (R (R Z3184 u30 30) u58 58) u64 64),Z4002⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4124,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R (R Z1312 u28 28) u58 58),Z2372,Z3570⟩,⟨(R u78 Z628 78),Z1586,Z2657,Z3763⟩,⟨Z866,Z1867,Z2829,(R Z3928 u50 50)⟩,⟨(R Z1102 u30 30),Z2122,(R (R (R Z3260 u123 123) u125 125) u128 128),Z4023⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4046,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u71 Z1172 71),Z2261,Z3380⟩,⟨⟨(R u1 Z392 1),(R Z4154 u50 50),(R u1 Z392 1),(R u1 Z392 1)⟩,(R u92 Z1434 92),Z2439,Z3633⟩,⟨(R u7 Z723 7),(R (R (R Z1632 u28 28) u30 30) u64 64),(R u37 Z2703 37),Z3830⟩,⟨Z922,(R u101 Z1933 101),Z2891,Z3951⟩⟩,⟨⟨⟨Z141,Z4074,Z141,Z141⟩,Z1202,(R u37 Z2294 37),Z3443⟩,⟨(R (R Z490 u66 66) u73 73),Z1487,(R Z2487 u128 128),Z3670⟩,⟨(R Z782 u14 14),Z1750,Z2780,Z3880⟩,⟨Z983,(R u101 (R u71 Z2000 71) 101),(R u57 Z3111 57),Z3989⟩⟩,⟨⟨⟨(R u78 Z287 78),(R Z4108 u50 50),(R u78 Z287 78),(R u78 Z287 78)⟩,Z1229,Z2356,Z3519⟩,⟨(R (R Z569 u28 28) u44 44),Z1539,Z2604,Z3746⟩,⟨(R u1 Z817 1),Z1834,Z2802,Z3908⟩,⟨(R Z1046 u5 5),Z2055,(R (R Z3208 u125 125) u128 128),Z4010⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4128,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1341,Z2382,Z3577⟩,⟨(R u78 Z679 78),Z1591,Z2677,Z3787⟩,⟨Z878,(R u37 Z1885 37),Z2841,Z3932⟩,⟨Z1125,(R (R Z2140 u44 44) u58 58),Z3318,(R Z4028 u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4053,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1182,Z2265,Z3386⟩,⟨⟨Z443,Z4158,Z443,Z443⟩,(R u92 Z1439 92),(R (R Z2460 u44 44) u64 64),Z3645⟩,⟨(R u71 Z745 71),(R u92 Z1644 92),(R Z2722 u49 49),Z3837⟩,⟨Z935,(R u101 Z1937 101),(R Z2907 u128 128),Z3956⟩⟩,⟨⟨⟨Z158,Z4078,Z158,Z158⟩,Z1212,(R (R Z2325 u105 105) u125 125),Z3469⟩,⟨Z499,(R Z1497 u125 125),(R u121 (R u113 Z2525 113) 121),Z3708⟩,⟨Z794,(R (R Z1761 u66 66) u97 97),Z2786,Z3884⟩,⟨(R Z994 u28 28),Z2025,(R u57 Z3118 57),Z3994⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4112,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u57 Z1245 57),(R u78 Z2362 78),Z3531⟩,⟨(R u92 Z578 92),(R u78 Z1543 78),(R (R Z2618 u49 49) u59 59),Z3754⟩,⟨(R u65 Z840 65),(R Z1843 u44 44),Z2808,Z3916⟩,⟨Z1058,Z2060,Z3225,(R Z4014 u60 60)⟩⟩,⟨⟨⟨Z360,(R Z4134 u50 50),Z360,Z360⟩,(R (R (R Z1366 u28 28) u31 31) u59 59),(R u43 Z2389 43),Z3591⟩,⟨(R u78 Z699 78),Z1597,Z2682,Z3794⟩,⟨Z892,(R u101 Z1901 101),Z2853,Z3936⟩,⟨Z1129,(R (R Z2164 u105 105) u122 122),Z3324,Z4032⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4059 u50 50),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1191,(R Z2270 u107 107),Z3412⟩,⟨⟨Z455,Z4163,Z455,Z455⟩,(R u92 Z1445 92),Z2466,Z3656⟩,⟨Z758,(R u37 (R u1 Z1677 1) 37),Z2753,Z3866⟩,⟨Z964,Z1957,(R u57 Z2924 57),Z3980⟩⟩,⟨⟨⟨Z164,(R Z4091 u50 50),Z164,Z164⟩,Z1220,Z2335,Z3503⟩,⟨(R u43 Z512 43),(R u78 Z1529 78),(R u113 Z2570 113),Z3716⟩,⟨(R u78 Z798 78),Z1788,Z2792,Z3896⟩,⟨(R u92 Z1013 92),Z2034,(R (R Z3179 u58 58) u64 64),Z3998⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4118,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u57 Z1253 57),(R u78 Z2368 78),Z3564⟩,⟨(R u92 Z591 92),Z1580,(R Z2645 u123 123),Z3759⟩,⟨(R u113 (R u65 Z853 65) 113),Z1856,Z2817,Z3922⟩,⟨Z1080,(R u57 Z2074 57),(R (R (R Z3236 u31 31) u59 59) u64 64),Z4018⟩⟩,⟨⟨⟨(R u71 Z365 71),Z4138,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u92 Z1422 92),Z2406,Z3614⟩,⟨(R u78 Z703 78),Z1604,Z2688,Z3820⟩,⟨Z899,(R u37 Z1907 37),Z2859,Z3942⟩,⟨(R u7 Z1145 7),(R (R Z2168 u105 105) u122 122),Z3331,Z4036⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4043,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u71 Z1167 71),(R (R (R u43 Z2194 43) u44 44) u59 59),Z3341⟩,⟨⟨(R u71 Z370 71),(R Z4150 u60 60),(R u71 Z370 71),(R u71 Z370 71)⟩,(R u92 Z1429 92),(R Z2433 u107 107),Z3619⟩,⟨(R u7 Z714 7),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),Z2696,Z3827⟩,⟨Z917,(R u37 Z1913 37),(R Z2884 u64 64),Z3948⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4070,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1199,(R u37 Z2281 37),Z3436⟩,⟨(R u78 Z479 78),(R (R Z1470 u30 30) u31 31),(R Z2484 u128 128),Z3665⟩,⟨Z777,(R Z1735 u50 50),Z2769,Z3876⟩,⟨Z974,(R u101 (R u71 Z1988 71) 101),(R (R (R Z3099 u122 122) u123 123) u128 128),Z3985⟩⟩,⟨⟨⟨Z247,Z4103,Z247,Z247⟩,Z1226,(R Z2351 u14 14),Z3512⟩,⟨Z548,(R u78 Z1534 78),Z2594,Z3724⟩,⟨Z809,Z1825,Z2797,Z3904⟩,⟨Z1027,Z2052,(R (R (R Z3205 u122 122) u125 125) u128 128),Z4003⟩⟩,⟨⟨⟨Z334,Z4125,Z334,Z334⟩,(R (R Z1313 u30 30) u58 58),(R u78 Z2373 78),Z3572⟩,⟨(R u78 Z629 78),Z1588,Z2666,Z3764⟩,⟨Z869,Z1868,Z2830,Z3929⟩,⟨Z1108,Z2124,(R (R Z3262 u123 123) u128 128),Z4024⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4047 u60 60),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u71 Z1174 71),Z2262,Z3382⟩,⟨⟨(R u1 Z395 1),(R (R Z4155 u50 50) u60 60),(R u1 Z395 1),(R u1 Z395 1)⟩,(R u92 Z1435 92),(R (R Z2456 u44 44) u64 64),Z3635⟩,⟨(R u71 Z739 71),(R u92 Z1633 92),(R u37 Z2710 37),Z3832⟩,⟨Z924,(R u101 Z1934 101),Z2892,Z3953⟩⟩,⟨⟨⟨Z155,Z4075,Z155,Z155⟩,Z1205,Z2299,Z3445⟩,⟨Z493,(R Z1494 u89 89),(R u121 (R u113 Z2516 113) 121),Z3689⟩,⟨(R u78 Z787 78),Z1752,Z2781,Z3881⟩,⟨Z986,Z2011,(R u57 Z3112 57),Z3990⟩⟩,⟨⟨⟨(R u78 Z288 78),Z4109,(R u78 Z288 78),(R u78 Z288 78)⟩,(R u57 Z1239 57),Z2358,Z3521⟩,⟨(R (R Z570 u28 28) u44 44),(R u78 Z1540 78),Z2613,Z3749⟩,⟨(R u1 Z819 1),(R Z1839 u44 44),Z2804,Z3910⟩,⟨(R Z1049 u5 5),Z2056,(R (R Z3209 u122 122) u125 125),(R Z4011 u50 50)⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4129,(R u7 Z342 7),(R u7 Z342 7)⟩,(R (R (R Z1363 u28 28) u31 31) u59 59),(R u43 Z2383 43),Z3578⟩,⟨(R u78 Z680 78),Z1592,Z2678,Z3789⟩,⟨Z881,(R u37 (R Z1888 u5 5) 37),Z2843,(R Z3933 u60 60)⟩,⟨Z1126,(R (R Z2141 u44 44) u58 58),Z3319,Z4029⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4055,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1184,Z2266,Z3388⟩,⟨⟨Z444,(R Z4159 u60 60),Z444,Z444⟩,(R u92 Z1440 92),(R (R Z2461 u44 44) u64 64),Z3652⟩,⟨(R u71 Z746 71),(R Z1656 u128 128),(R u101 Z2729 101),Z3841⟩,⟨Z940,(R u101 Z1938 101),(R Z2909 u128 128),(R Z3957 u60 60)⟩⟩,⟨⟨⟨Z159,Z4079,Z159,Z159⟩,Z1215,Z2329,Z3477⟩,⟨(R u43 Z500 43),(R (R Z1498 u89 89) u125 125),(R u121 (R u113 Z2529 113) 121),Z3710⟩,⟨(R u78 Z795 78),(R (R Z1763 u66 66) u97 97),Z2788,Z3885⟩,⟨(R Z995 u28 28),Z2028,(R u57 Z3123 57),Z3995⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4113,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u57 Z1248 57),(R u78 Z2365 78),Z3536⟩,⟨(R u92 Z586 92),Z1544,(R Z2619 u59 59),Z3756⟩,⟨(R u65 Z843 65),(R Z1844 u44 44),Z2811,Z3919⟩,⟨(R Z1072 u69 69),Z2061,(R (R Z3232 u59 59) u64 64),Z4015⟩⟩,⟨⟨⟨(R u71 Z361 71),Z4135,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u92 Z1372 92),Z2392,Z3593⟩,⟨(R u78 Z700 78),Z1598,Z2684,Z3801⟩,⟨Z894,(R u101 (R (R Z1904 u69 69) u97 97) 101),Z2855,Z3938⟩,⟨(R u7 Z1132 7),(R Z2165 u105 105),Z3325,Z4033⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4061,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1193,(R Z2271 u107 107),Z3425⟩,⟨⟨Z456,(R Z4165 u60 60),Z456,Z456⟩,(R u92 Z1446 92),Z2472,Z3658⟩,⟨Z764,Z1712,Z2755,Z3868⟩,⟨Z966,(R u37 (R u7 Z1962 7) 37),(R u57 Z2925 57),Z3981⟩⟩,⟨⟨⟨Z185,Z4093,Z185,Z185⟩,Z1221,Z2340,Z3506⟩,⟨Z514,Z1530,(R u113 Z2573 113),Z3718⟩,⟨(R u78 Z799 78),(R (R Z1813 u97 97) u107 107),Z2793,Z3899⟩,⟨(R u92 Z1014 92),Z2035,(R (R (R Z3180 u30 30) u58 58) u64 64),Z3999⟩⟩,⟨⟨⟨(R u71 Z328 71),(R Z4120 u50 50),(R u71 Z328 71),(R u71 Z328 71)⟩,Z1288,Z2369,Z3566⟩,⟨Z594,Z1581,Z2647,Z3760⟩,⟨(R u113 (R u65 Z856 65) 113),Z1858,Z2819,Z3925⟩,⟨Z1089,(R u57 (R u43 Z2076 43) 57),Z3257,Z4019⟩⟩,⟨⟨⟨(R u71 Z366 71),Z4139,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u92 Z1423 92),Z2411,Z3615⟩,⟨(R u78 Z704 78),Z1605,Z2690,Z3823⟩,⟨Z903,(R u37 Z1908 37),Z2863,Z3943⟩,⟨(R u7 Z1148 7),(R Z2169 u122 122),Z3333,Z4038⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),(R Z4044 u50 50),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u71 Z1169 71),(R (R (R u43 Z2195 43) u44 44) u59 59),Z3351⟩,⟨⟨Z386,Z4151,Z386,Z386⟩,(R u92 Z1430 92),Z2435,Z3620⟩,⟨(R u7 Z716 7),(R (R (R Z1630 u30 30) u31 31) u64 64),Z2697,Z3828⟩,⟨Z919,(R u37 Z1915 37),(R Z2885 u64 64),Z3949⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4072,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1200,(R u37 Z2285 37),Z3437⟩,⟨Z482,(R Z1472 u30 30),(R Z2485 u128 128),Z3666⟩,⟨Z778,(R Z1737 u50 50),Z2773,Z3878⟩,⟨Z976,(R u101 (R u71 Z1997 71) 101),(R u57 Z3106 57),Z3987⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u14 14),Z4105,(R (R Z269 u5 5) u14 14),(R (R Z269 u5 5) u14 14)⟩,Z1227,(R Z2353 u14 14),Z3514⟩,⟨Z551,Z1535,Z2600,Z3735⟩,⟨Z811,Z1828,Z2798,Z3905⟩,⟨Z1028,Z2053,(R (R (R Z3206 u122 122) u125 125) u128 128),Z4005⟩⟩,⟨⟨⟨(R u7 Z339 7),(R Z4126 u60 60),(R u7 Z339 7),(R u7 Z339 7)⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),(R u78 Z2374 78),Z3574⟩,⟨(R u78 Z635 78),Z1589,(R (R Z2668 u50 50) u60 60),Z3784⟩,⟨Z875,Z1869,Z2834,Z3930⟩,⟨Z1109,Z2135,(R (R Z3263 u123 123) u125 125),Z4025⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4048,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u71 Z1175 71),Z2263,Z3384⟩,⟨⟨(R u1 Z398 1),(R Z4156 u50 50),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u92 Z1436 92),(R Z2457 u44 44),Z3641⟩,⟨(R u71 Z740 71),Z1634,(R u37 Z2716 37),Z3833⟩,⟨Z926,(R u101 Z1935 101),Z2895,(R Z3954 u50 50)⟩⟩,⟨⟨⟨Z156,(R Z4076 u60 60),Z156,Z156⟩,Z1209,(R u101 Z2304 101),Z3446⟩,⟨Z496,(R (R Z1495 u89 89) u125 125),(R u121 (R u113 Z2519 113) 121),Z3690⟩,⟨(R u78 Z788 78),Z1755,Z2783,Z3882⟩,⟨(R Z991 u28 28),Z2022,(R u57 Z3116 57),Z3992⟩⟩,⟨⟨⟨(R u78 Z293 78),Z4110,(R u78 Z293 78),(R u78 Z293 78)⟩,(R u57 Z1242 57),(R u78 Z2359 78),Z3524⟩,⟨(R (R Z571 u28 28) u44 44),Z1541,(R (R Z2615 u49 49) u59 59),Z3752⟩,⟨(R u1 Z823 1),(R Z1840 u44 44),Z2806,Z3913⟩,⟨Z1051,Z2057,(R (R Z3210 u122 122) u128 128),Z4012⟩⟩,⟨⟨⟨(R u7 Z343 7),Z4131,(R u7 Z343 7),(R u7 Z343 7)⟩,(R (R (R Z1364 u28 28) u31 31) u59 59),Z2385,Z3579⟩,⟨(R u78 Z684 78),Z1594,Z2679,Z3791⟩,⟨(R Z887 u50 50),(R u101 Z1891 101),Z2847,(R Z3934 u60 60)⟩,⟨Z1127,(R (R Z2143 u44 44) u58 58),Z3321,Z4030⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4056,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1187,Z2268,Z3390⟩,⟨⟨Z450,Z4160,Z450,Z450⟩,(R u92 Z1441 92),Z2462,Z3653⟩,⟨(R u71 Z749 71),(R u37 (R u1 Z1666 1) 37),(R u113 (R u101 Z2738 101) 113),Z3854⟩,⟨Z950,(R u101 Z1939 101),(R Z2910 u128 128),Z3958⟩⟩,⟨⟨⟨Z160,Z4085,Z160,Z160⟩,Z1217,Z2330,Z3488⟩,⟨(R u43 Z503 43),(R (R Z1499 u89 89) u125 125),(R u121 (R u113 Z2532 113) 121),Z3712⟩,⟨(R u78 Z796 78),Z1765,Z2790,Z3886⟩,⟨(R Z996 u28 28),Z2029,(R u57 Z3124 57),(R Z3996 u60 60)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4114,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u57 Z1250 57),Z2366,Z3545⟩,⟨(R u92 Z588 92),(R u78 Z1545 78),(R (R Z2620 u49 49) u59 59),Z3757⟩,⟨(R u113 (R u65 Z847 65) 113),Z1849,Z2813,Z3920⟩,⟨(R Z1075 u69 69),(R u57 (R u43 Z2067 43) 57),(R (R (R Z3233 u31 31) u59 59) u64 64),Z4016⟩⟩,⟨⟨⟨(R u71 Z363 71),Z4136,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u92 Z1373 92),(R u43 Z2394 43),Z3596⟩,⟨(R u78 Z701 78),Z1600,Z2686,Z3805⟩,⟨Z895,Z1905,Z2856,Z3940⟩,⟨(R u7 Z1135 7),(R (R Z2166 u105 105) u122 122),Z3327,Z4034⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4063,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1195,(R Z2273 u107 107),Z3432⟩,⟨⟨Z460,(R Z4166 u60 60),Z460,Z460⟩,Z1447,Z2479,Z3660⟩,⟨Z768,Z1723,Z2762,Z3873⟩,⟨Z969,(R u37 (R u7 Z1971 7) 37),(R u57 Z2928 57),Z3982⟩⟩,⟨⟨⟨Z186,Z4095,Z186,Z186⟩,Z1222,Z2341,Z3508⟩,⟨(R (R Z541 u73 73) u107 107),Z1531,(R u113 Z2577 113),Z3719⟩,⟨(R u78 Z800 78),(R Z1814 u97 97),Z2794,Z3900⟩,⟨Z1019,Z2048,(R (R (R Z3181 u30 30) u58 58) u64 64),Z4000⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z4121 u50 50),(R u71 Z331 71),(R u71 Z331 71)⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),(R u78 Z2370 78),Z3568⟩,⟨Z599,Z1582,Z2653,Z3761⟩,⟨Z864,Z1865,Z2821,Z3926⟩,⟨(R Z1097 u30 30),(R u57 (R u43 Z2080 43) 57),(R (R (R Z3258 u123 123) u125 125) u128 128),Z4020⟩⟩,⟨⟨⟨(R u71 Z367 71),(R Z4147 u50 50),(R u71 Z367 71),(R u71 Z367 71)⟩,(R u92 Z1424 92),Z2418,Z3616⟩,⟨Z705,Z1606,Z2691,Z3824⟩,⟨Z905,(R u37 Z1910 37),(R Z2881 u64 64),Z3944⟩,⟨(R Z1151 u31 31),(R u43 Z2183 43),Z3335,Z4039⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2305422 ok2305422)
