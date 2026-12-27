import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1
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
private def s2481022 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 100066027552796) (lf 286727) (lf 286727)) (lf 11476983971) (lf 125907840344261) (lf 59930565189677)) (node (node (lf 95118293049477) (lf 125356540198966) (lf 95118293049477) (lf 95118293049477)) (lf 1384489) (lf 663631) (lf 1859763)) (node (node (lf 86321931657363) (lf 126459138850916) (lf 86321931657363) (lf 86321931657363)) (lf 1433767) (lf 119311374549144) (lf 3326211)) (node (lf 120407194837147) (lf 12416639143) (lf 59930162520133) (lf 3244399))) (node (node (node (lf 4630683653) (lf 102265856147496) (lf 4630683653) (lf 4630683653)) (lf 29140078338053) (lf 1646665) (lf 69826438324327)) (node (node (lf 1433759) (lf 13422362688) (lf 1433759) (lf 1433759)) (lf 8560118005452542083208) (lf 123709085524113) (lf 17114783975)) (node (lf 30238650327059) (lf 97318390276241) (lf 761933) (lf 3326231)) (node (lf 8117288054694580748428) (lf 67074169126954) (lf 61029808365607) (lf 12080021511))) (node (node (node (lf 319495) (lf 11543273516) (lf 319495) (lf 319495)) (lf 125906229469349) (lf 8560262142083443769480) (lf 17248886993)) (node (node (lf 11879587985) (lf 1835075) (lf 11879587985) (lf 11879587985)) (lf 1053944579064422562) (lf 6241853461) (lf 17114816699)) (node (lf 7896026205551422750854) (lf 12550840499) (lf 140202833862871) (lf 3195179)) (node (lf 1302683) (lf 17114292407) (lf 57731273498665) (lf 1105999))) (node (node (node (lf 92918464454789) (lf 12080242740) (lf 92918464454789) (lf 92918464454789)) (lf 88859811084653856798556166) (lf 1925339) (lf 811091)) (node (node (lf 1220629) (lf 14362992726) (lf 1220629) (lf 1220629)) (lf 8707709974640019669132) (lf 9076770979996205891734) (lf 17249067247)) (node (lf 101715631349909) (lf 134702591025301) (lf 9445746397715736690848) (lf 3195211)) (node (lf 123705863954585) (lf 581699) (lf 128108474212521) (lf 100065759117336)))) (node (node (node (node (lf 1335429) (lf 13087506460) (lf 1335429) (lf 1335429)) (lf 24741763391523) (lf 918844288368394372) (lf 59930162339885)) (node (node (lf 918828892453707908) (lf 12482797626) (lf 918828892453707908) (lf 918828892453707908)) (lf 57727649128485) (lf 1712335) (lf 16443539636)) (node (lf 99516339658901) (lf 26941189365801) (lf 6241869907) (lf 3326221)) (node (lf 120409073868947) (lf 12282290327) (lf 486445941139456036) (lf 3342703))) (node (node (node (lf 11074084997) (lf 109962437656616) (lf 11074084997) (lf 11074084997)) (lf 88253503491431971867082756) (lf 3837319124235667931144) (lf 16040943847)) (node (node (lf 2214731789) (lf 1835072) (lf 2214731789) (lf 2214731789)) (lf 32438613270563) (lf 712787) (lf 16577781943)) (node (lf 84023517438318590189256710) (lf 797232803100295312) (lf 123709890977949) (lf 3277083)) (node (lf 8117414157133615890572) (lf 549471593488007194) (lf 4353900032388126785574) (lf 12482723847))) (node (node (node (lf 1368199) (lf 13892943916) (lf 1368199) (lf 1368199)) (lf 125905692565637) (lf 745551) (lf 1153052362330144944)) (node (node (lf 1204243) (lf 15435874371) (lf 1204243) (lf 1204243)) (lf 59926672416805) (lf 48384015106068) (lf 8255283293)) (node (lf 18143619751945) (lf 12282388643) (lf 122610245099679) (lf 3178801)) (node (lf 1318945) (lf 17114259615) (lf 7047258185) (lf 1835015))) (node (node (node (lf 110512261111941) (lf 125356405981236) (lf 110512261111941) (lf 110512261111941)) (lf 127004935774371) (lf 7315628109) (lf 2023669)) (node (node (lf 1946329107) (lf 15302516836) (lf 1946329107) (lf 1946329107)) (lf 3288719399) (lf 5973401673) (lf 17114718431)) (node (lf 119309428007049) (lf 6936804533563976614036) (lf 7181475939) (lf 3342667)) (node (lf 123705863905425) (lf 1630403) (lf 7315742819) (lf 13087473688)))) (node (node (node (node (lf 1335443) (lf 117658213859356) (lf 1335443) (lf 1335443)) (lf 55528357404707) (lf 56630687899719) (lf 15906726061)) (node (node (lf 647199) (lf 13893058618) (lf 647199) (lf 647199)) (lf 468400752277356552) (lf 1712209) (lf 974935)) (node (lf 810731505810817156) (lf 26941055115281) (lf 14832853203) (lf 3260687)) (node (lf 51129505521691) (lf 101717107974297) (lf 130307497435301) (lf 10200743943))) (node (node (node (lf 13221601413) (lf 15033761832) (lf 13221601413) (lf 13221601413)) (lf 125905424130211) (lf 110514274869385) (lf 17114718383)) (node (node (lf 3288604689) (lf 13422362691) (lf 3288604689) (lf 3288604689)) (lf 102816082665643) (lf 5839151123) (lf 1007723)) (node (lf 100615985504407) (lf 3557187619) (lf 1826911) (lf 3277089)) (node (lf 6375612447) (lf 103916399665325) (lf 9076870068535266394278) (lf 548871))) (node (node (node (lf 40134925950981) (lf 126455380754476) (lf 40134925950981) (lf 40134925950981)) (lf 1368103) (lf 1695949) (lf 1153051262549885104)) (node (node (lf 5570207763) (lf 13422420040) (lf 5570207763) (lf 5570207763)) (lf 97318390292621) (lf 52232641372183) (lf 8188166236)) (node (lf 396334361072533512) (lf 1482805) (lf 123710025212113) (lf 3350935)) (node (lf 18143888220177) (lf 139650460401822) (lf 15638257893) (lf 15435874311))) (node (node (node (lf 110512261243017) (lf 12214337590) (lf 110512261243017) (lf 110512261243017)) (lf 100617059360931) (lf 15906513101) (lf 2007219)) (node (node (lf 29138736029701) (lf 17047347326) (lf 29138736029701) (lf 29138736029701)) (lf 7449468967) (lf 729161) (lf 3162371)) (node (lf 7969822186296669536392) (lf 9002857884217955877012) (lf 15504023779) (lf 3211615)) (node (lf 3422855203) (lf 5167980613) (lf 7181459499) (lf 117657945423896)))) (node (node (node (node (lf 1089541) (lf 139648446742556) (lf 1089541) (lf 1089541)) (lf 55528357437477) (lf 127008023060679) (lf 15906480301)) (node (node (lf 1302673) (lf 126456320278586) (lf 1302673) (lf 1302673)) (lf 128105521225897) (lf 15101206733) (lf 8523800631)) (node (lf 30238247673875) (lf 11215908654132681342992) (lf 1810525) (lf 3227925)) (node (lf 103914386137229) (lf 101717040857240) (lf 9003056068993060733092) (lf 11274616839))) (node (node (node (lf 7231862348606289805445) (lf 98967589650476) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 99517413531813) (lf 8560262142083443769540) (lf 17248919785)) (node (node (lf 14026940557) (lf 1597519) (lf 14026940557) (lf 14026940557)) (lf 129205167055019) (lf 981902380672499858) (lf 8255266875)) (node (lf 118209782145171) (lf 3691405331) (lf 12913288357382577569822) (lf 3211559)) (node (lf 10805829783) (lf 103916332548252) (lf 9076870067985174806694) (lf 13422362631))) (node (node (node (lf 40134926082057) (lf 12080119860) (lf 40134926082057) (lf 40134926082057)) (lf 56628003282983) (lf 1794255) (lf 974899)) (node (node (lf 10134659219) (lf 125357748158536) (lf 10134659219) (lf 10134659219)) (lf 6936768500368374268044) (lf 122609976533143) (lf 69827176611950)) (node (lf 101715631349911) (lf 29140413874196) (lf 9445746397716005191888) (lf 3211591)) (node (lf 10625473221738958618640) (lf 4362469408) (lf 15638257833) (lf 85772107743256))) (node (node (node (lf 95117487743109) (lf 12214460470) (lf 95117487743109) (lf 95117487743109)) (lf 6715398561535624495238) (lf 15906611405) (lf 2056419)) (node (node (lf 1946329093) (lf 139652339056726) (lf 1946329093) (lf 1946329093)) (lf 16040468655) (lf 123709622509769) (lf 3252619)) (node (lf 10404368998033204142098) (lf 64874877435942) (lf 15504007331) (lf 3342687)) (node (lf 6644129827) (lf 55530236715013) (lf 16040943787) (lf 139648178307096))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 102265050841116) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 15235113123) (lf 112713432342661) (lf 7315742765)) (node (node (lf 112711552966797) (lf 126456051843126) (lf 112711552966797) (lf 112711552966797)) (lf 26940786663461) (lf 647239) (lf 1728691)) (node (node (lf 99516071190675) (lf 139653278580836) (lf 99516071190675) (lf 99516071190675)) (lf 16040452263) (lf 123159866572952) (lf 3350935)) (node (lf 102814874558611) (lf 16577405111) (lf 59930162520101) (lf 3260783))) (node (node (node (lf 4630814725) (lf 11274813480) (lf 4630814725) (lf 4630814725)) (lf 55528894341157) (lf 40136939708425) (lf 69826438291503)) (node (node (lf 1695919) (lf 647232) (lf 1695919) (lf 1695919)) (lf 8560118009301034123400) (lf 14027399313) (lf 17114783959)) (node (lf 47832446984211) (lf 11879686313) (lf 6241755165) (lf 3162395)) (node (lf 8117414157133615939732) (lf 67074169126938) (lf 56631493189671) (lf 12080701492))) (node (node (node (lf 581639) (lf 13087637548) (lf 581639) (lf 581639)) (lf 125905424130181) (lf 8560262142083443753096) (lf 17248886961)) (node (node (lf 14027071633) (lf 1835203) (lf 14027071633) (lf 14027071633)) (lf 1417261) (lf 6241689621) (lf 16846250171)) (node (lf 1253401) (lf 12148170915) (lf 123710025162911) (lf 3260715)) (node (lf 14966579355) (lf 17114292399) (lf 7047274569) (lf 1695879))) (node (node (node (lf 110510650499205) (lf 13893009460) (lf 110510650499205) (lf 110510650499205)) (lf 88859811120685952352403462) (lf 1053962173398220994) (lf 811059)) (node (node (lf 29138736029715) (lf 1835087) (lf 29138736029715) (lf 29138736029715)) (lf 8707709976289488437388) (lf 9076798002144061472918) (lf 17249067231)) (node (lf 101715094446217) (lf 103915996881045) (lf 9445746396616225063072) (lf 3244363)) (node (lf 88521223381137) (lf 680003) (lf 15638012073) (lf 102264782405656)))) (node (node (node (node (lf 1597573) (lf 109961632350236) (lf 1597573) (lf 1597573)) (lf 29139809902627) (lf 1026930679425286276) (lf 7315497005)) (node (node (lf 385041) (lf 13087752250) (lf 385041) (lf 385041)) (lf 468400752277372964) (lf 1695943) (lf 2023543)) (node (lf 99516071190661) (lf 35737416622125) (lf 6241869851) (lf 3162383)) (node (lf 981871590655615122) (lf 16577388711) (lf 468429893160960036) (lf 3252619))) (node (node (node (lf 13221568645) (lf 11274936360) (lf 13221568645) (lf 13221568645)) (lf 88255274378863047984037892) (lf 3837319128084159971336) (lf 17114718443)) (node (node (lf 2214731785) (lf 15301640256) (lf 2214731785) (lf 2214731785)) (lf 10994736874783114616866) (lf 745555) (lf 16577650871)) (node (lf 84023517546408279781031942) (lf 1466419) (lf 123709890863261) (lf 3326235)) (node (lf 1302559) (lf 12550758555) (lf 4353927054535982366758) (lf 12483354682))) (node (node (node (lf 1630343) (lf 117659287601196) (lf 1630343) (lf 1630343)) (lf 125906229436549) (lf 876623) (lf 1071986469257216176)) (node (node (lf 1543675923) (lf 15436636262) (lf 1543675923) (lf 1543675923)) (lf 216197523944275980) (lf 50583038361620) (lf 8188166236)) (node (lf 396334361072549908) (lf 12282388627) (lf 140202699612319) (lf 3211569)) (node (lf 18144022470681) (lf 102266796621982) (lf 7047258153) (lf 1835143))) (node (node (node (lf 92919001391241) (lf 126455917625396) (lf 92919001391241) (lf 92919001391241)) (lf 100617059377319) (lf 7315496973) (lf 2056437)) (node (node (lf 3556941843) (lf 15435874383) (lf 3556941843) (lf 3556941843)) (lf 7449485359) (lf 729175) (lf 9445881521099734106334)) (node (lf 6789122479188201341064) (lf 9002857885867424759972) (lf 6778806307) (lf 3178833)) (node (lf 1335331) (lf 1728707) (lf 7315742763) (lf 109961363914776)))) (node (node (node (node (lf 1597587) (lf 15033663516) (lf 1597587) (lf 1597587)) (lf 55528894275619) (lf 98530627489893313900199942) (lf 130307900350637)) (node (node (lf 647215) (lf 117660227125306) (lf 647215) (lf 647215)) (lf 97318121824421) (lf 1513254010252525584) (lf 974903)) (node (lf 810733704834072708) (lf 35737416605713) (lf 14832853147) (lf 3293455)) (node (lf 86322065875085) (lf 101717107875993) (lf 9003074085041039229124) (lf 10201653272))) (node (node (node (lf 11074183301) (lf 125355600674856) (lf 11074183301) (lf 11074183301)) (lf 99517413499043) (lf 119310502125705) (lf 140203773485287)) (node (node (lf 5436088337) (lf 13423370312) (lf 5436088337) (lf 5436088337)) (lf 102815948431523) (lf 14698602707) (lf 1007707)) (node (lf 118208171548823) (lf 3557187603) (lf 69825364451415) (lf 3326241)) (node (lf 2080595991) (lf 103916399665309) (lf 8781695141208057757862) (lf 1597447))) (node (node (node (lf 22541666230281) (lf 139649520484396) (lf 22541666230281) (lf 22541666230281)) (lf 30239321546787) (lf 1679555) (lf 1007735)) (node (node (lf 1812127763) (lf 13893173320) (lf 1812127763) (lf 1812127763)) (lf 95119232770189) (lf 4353854988144777773126) (lf 884828)) (node (lf 88520954929301) (lf 3557179428) (lf 123710025179345) (lf 3178821)) (node (lf 35736342732825) (lf 139650191966366) (lf 128108608659657) (lf 15436144742))) (node (node (node (lf 7379382255801213173892) (lf 12214362166) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 127005338427555) (lf 14832738501) (lf 2023651)) (node (node (lf 1677893637) (lf 15034138710) (lf 1677893637) (lf 1677893637)) (lf 11879702699) (lf 5973286937) (lf 3187075)) (node (lf 7969822190145161576584) (lf 9002857885867424645268) (lf 15772459235) (lf 3244383)) (node (lf 6644080675) (lf 55530505183301) (lf 4501501009324950700074) (lf 15033630744)))) (node (node (node (node (lf 1409359877) (lf 94569274638376) (lf 1409359877) (lf 1409359877)) (lf 29139809902597) (lf 7896134315035445444742) (lf 130307497500845)) (node (node (lf 1433745) (lf 139650460008506) (lf 1433745) (lf 1433745)) (lf 6789194545579406164104) (lf 123709085556881) (lf 7986798679)) (node (lf 47830433718291) (lf 97318524526761) (lf 761947) (lf 3277077)) (node (lf 121506572181645) (lf 101717040758936) (lf 9003074083391570215076) (lf 11275395112))) (node (node (node (lf 1105927) (lf 100067101294636) (lf 1105927) (lf 1105927)) (lf 95119098552453) (lf 7969930299079227113608) (lf 15906709713)) (node (node (lf 10805715081) (lf 1695939) (lf 10805715081) (lf 10805715081)) (lf 837765199746654370) (lf 6241804357) (lf 8255135803)) (node (lf 118209782210711) (lf 3959840803) (lf 123710025195735) (lf 3227943)) (node (lf 1319071) (lf 103916332482716) (lf 1908841) (lf 13422878792))) (node (node (node (lf 79790579942186610048679940) (lf 12080144436) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 56628540153895) (lf 1925327) (lf 1007715)) (node (node (lf 10403094675) (lf 126457259802696) (lf 10403094675) (lf 10403094675)) (lf 8707709976289488486564) (lf 9076798002144061571270) (lf 69827176611934)) (node (lf 119307817394327) (lf 3557064724) (lf 8302034753247350751392) (lf 3227975)) (node (lf 10625612834976808796176) (lf 4362469408) (lf 128108608430249) (lf 92369177608216))) (node (node (node (lf 95118293082253) (lf 13893025846) (lf 95118293082253) (lf 95118293082253)) (lf 8486285992611741450374) (lf 14832738445) (lf 2056403)) (node (node (lf 3557007381) (lf 15302656100) (lf 3557007381) (lf 3557007381)) (lf 11745452199) (lf 123709622509721) (lf 3260675)) (node (lf 10404369013426501156891) (lf 64874877435926) (lf 15772442787) (lf 3178861)) (node (lf 3615787041520735256611) (lf 6778626117) (lf 9224444023324234498218) (lf 92369446043676))))) (node (node (node (node (node (lf 1106053) (lf 10469507100) (lf 1106053) (lf 1106053)) (lf 8338730055520019054755) (lf 125907571875973) (lf 7315693645)) (node (node (lf 918820095555379332) (lf 139650191573046) (lf 918820095555379332) (lf 918820095555379332)) (lf 22542605918217) (lf 778319) (lf 9224480056518695862450)) (node (node (lf 99516339626131) (lf 139653412798566) (lf 99516339626131) (lf 99516339626131)) (lf 1958063) (lf 1794139) (lf 3211529)) (node (lf 120407060603027) (lf 12282388647) (lf 59930162274341) (lf 3285391))) (node (node (node (lf 9463472261) (lf 11274838056) (lf 9463472261) (lf 9463472261)) (lf 55528357404677) (lf 3837319128084159971396) (lf 13503516619794991923246)) (node (node (lf 927837191354318982) (lf 1695808) (lf 927837191354318982) (lf 927837191354318982)) (lf 8560118009301034107016) (lf 15101206673) (lf 17114783927)) (node (lf 47832447049751) (lf 11879686289) (lf 761885) (lf 3195163)) (node (lf 8117414157133615939724) (lf 67074169061402) (lf 4353927054535982596166) (lf 12214255623))) (node (node (node (lf 1122439) (lf 109962706092076) (lf 1122439) (lf 1122439)) (lf 99517413499013) (lf 647245) (lf 15638077617)) (node (node (lf 14027202705) (lf 15301640259) (lf 14027202705) (lf 14027202705)) (lf 59926672416811) (lf 50583441129540) (lf 16846119099)) (node (lf 18143619768341) (lf 12148170899) (lf 140202833862815) (lf 3309867)) (node (lf 1302679) (lf 17114292383) (lf 7047274537) (lf 14362001415))) (node (node (node (lf 92919001325701) (lf 117659824472116) (lf 92919001325701) (lf 92919001325701)) (lf 96218610196643) (lf 6241755205) (lf 679987)) (node (node (lf 1677893651) (lf 1835215) (lf 1677893651) (lf 1677893651)) (lf 1433647) (lf 9076798001593970114710) (lf 17114816751)) (node (lf 119309428007061) (lf 134702859460757) (lf 1859683) (lf 3260747)) (node (lf 123705863938201) (lf 811075) (lf 1049465172316979368) (lf 10201071640)))) (node (node (node (node (lf 1204359) (lf 10469629980) (lf 1204359) (lf 1204359)) (lf 55528088969251) (lf 1026932878448541828) (lf 13429720636300764741676)) (node (node (lf 647185) (lf 109963645616186) (lf 647185) (lf 647185)) (lf 468396903785332744) (lf 1827023) (lf 1040503)) (node (lf 99516339626117) (lf 35737416622121) (lf 6376087579) (lf 3211535)) (node (lf 981886983952621714) (lf 9076626847213796245654) (lf 486444291670442020) (lf 3187075))) (node (node (node (lf 10000375941) (lf 13892911144) (lf 10000375941) (lf 10000375941)) (lf 95119098552483) (lf 3837319128084159954952) (lf 17114718439)) (node (node (lf 3288473609) (lf 15435874368) (lf 3288473609) (lf 3288473609)) (lf 10994736881380318601250) (lf 679955) (lf 2056315)) (node (lf 100615582834835) (lf 3691421747) (lf 123160135155916) (lf 3178785)) (node (lf 2214846491) (lf 16845856939) (lf 4353927053985891008550) (lf 524295))) (node (node (node (lf 1122313) (lf 15033794604) (lf 1122313) (lf 1122313)) (lf 8412490009117514285188) (lf 876611) (lf 1153052362329948336)) (node (node (lf 1812111379) (lf 17046683715) (lf 1812111379) (lf 1812111379)) (lf 486415151055323172) (lf 50583441014804) (lf 999532)) (node (lf 396330512580509704) (lf 12550824099) (lf 140202699579551) (lf 3260721)) (node (lf 35736342749213) (lf 139650460467374) (lf 57731139051561) (lf 15301640199))) (node (node (node (lf 110511187435657) (lf 139650057355316) (lf 110511187435657) (lf 110511187435657)) (lf 127005338443943) (lf 14027432133) (lf 2007267)) (node (node (lf 29139004497941) (lf 15436734566) (lf 29139004497941) (lf 29139004497941)) (lf 3154468903) (lf 5973401625) (lf 17249067233)) (node (lf 7969714099905612644488) (lf 9002857885867424759956) (lf 7181492323) (lf 3211601)) (node (lf 2617548835) (lf 1859779) (lf 7449960547) (lf 10201194520)))) (node (node (node (node (lf 1597603) (lf 125354795368476) (lf 1597603) (lf 1597603)) (lf 29140078370853) (lf 98531217785703672605851654) (lf 15906676941)) (node (node (lf 9961593105864873607174) (lf 15033909306) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 128104447402149) (lf 14027432137) (lf 8523800679)) (node (lf 1237015) (lf 35737416572945) (lf 14967070875) (lf 3326223)) (node (lf 121506572230797) (lf 101716973658265) (lf 9003074085041039229092) (lf 10469212167))) (node (node (node (lf 13221666949) (lf 126455112319016) (lf 13221666949) (lf 13221666949)) (lf 125905692565667) (lf 128106595147913) (lf 9372022478413690945710)) (node (node (lf 9731940489) (lf 647235) (lf 9731940489) (lf 9731940489)) (lf 129204227498147) (lf 14430134419) (lf 1007675)) (node (lf 118209782161559) (lf 3959873587) (lf 69825364418591) (lf 3178789)) (node (lf 6375596055) (lf 103916399599773) (lf 9076843046387410583718) (lf 1105987))) (node (node (node (lf 40133852274697) (lf 100067638165556) (lf 40133852274697) (lf 40133852274697)) (lf 56627600613411) (lf 1794253) (lf 974947)) (node (node (lf 3422740499) (lf 117661166649416) (lf 3422740499) (lf 3422740499)) (lf 97318390243469) (lf 4353854988144777773078) (lf 2089087)) (node (lf 84122774184073) (lf 3557179412) (lf 123709890961617) (lf 3227973)) (node (lf 35736342732817) (lf 532528) (lf 128108608659625) (lf 17046683655))) (node (node (node (lf 7379454313395251101828) (lf 13087719478) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 127005875298467) (lf 15906480325) (lf 2023635)) (node (node (lf 3556974613) (lf 125358687682646) (lf 3556974613) (lf 3556974613)) (lf 11879702695) (lf 729113) (lf 3195139)) (node (lf 7969822190145161560200) (lf 1499191) (lf 15369789603) (lf 3277151)) (node (lf 2886000675) (lf 6778593349) (lf 16040960235) (lf 125354526933016)))) (node (node (node (node (lf 2483101701) (lf 98967321215016) (lf 2483101701) (lf 2483101701)) (lf 55528894308389) (lf 8486430125394151096454) (lf 1067481769849749676)) (node (node (lf 1302663) (lf 548928) (lf 1302663) (lf 1302663)) (lf 8560118009301034123428) (lf 14027432081) (lf 7986798647)) (node (lf 30238650343447) (lf 11879702701) (lf 6241869853) (lf 3211543)) (node (lf 121508719730837) (lf 1531963) (lf 9003074085041038983332) (lf 11543085063))) (node (node (node (lf 73735) (lf 102266124582956) (lf 73735) (lf 73735)) (lf 125905692598437) (lf 8560226109437932765320) (lf 17248919729)) (node (node (lf 11879456905) (lf 14362001475) (lf 11879456905) (lf 11879456905)) (lf 1053937981860438178) (lf 6241804309) (lf 17114816747)) (node (lf 6715326495144419672198) (lf 3959840787) (lf 140202833862875) (lf 3326247)) (node (lf 14966595743) (lf 12550856879) (lf 7047274597) (lf 647175))) (node (node (node (lf 79791760533807327459983364) (lf 13087703092) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 56628540203047) (lf 1794243) (lf 1007699)) (node (node (lf 10403111059) (lf 139651399532616) (lf 10403111059) (lf 10403111059)) (lf 8707655931444491223180) (lf 8191327264458147414166) (lf 69827176546398)) (node (lf 101715094462601) (lf 103916265447573) (lf 9445746397716005191840) (lf 3342663)) (node (lf 88521357631641) (lf 1597507) (lf 15638241481) (lf 94568200896536))) (node (node (node (lf 112710479126669) (lf 117659958689846) (lf 112710479126669) (lf 112710479126669)) (lf 8486322024707362447494) (lf 8707854109071898083468) (lf 2056371)) (node (node (lf 3556941829) (lf 15436873830) (lf 3556941829) (lf 3556941829)) (lf 1433771) (lf 119311441666201) (lf 3285391)) (node (lf 87421711769747) (lf 531454995955236886) (lf 8634112179769926238370) (lf 3309933)) (node (lf 11208532131) (lf 6778560517) (lf 1941613) (lf 94568469331996))))) (node (node (node (node (node (lf 1204357) (lf 10469531676) (lf 1204357) (lf 1204357)) (lf 1351717) (lf 1026932878649893058) (lf 7315693613)) (node (node (lf 918828891648401540) (lf 12482773050) (lf 918828891648401540) (lf 918828891648401540)) (lf 26940786663433) (lf 909391) (lf 16443547829)) (node (lf 86321931657349) (lf 1450033) (lf 6376104027) (lf 3326217)) (node (lf 120409073885339) (lf 100617327796375) (lf 486445941139456068) (lf 3309935))) (node (node (node (lf 10000343173) (lf 13087604776) (lf 10000343173) (lf 10000343173)) (lf 55528894275589) (lf 3246987285079943315464) (lf 13503584176538449985582)) (node (node (lf 1187857) (lf 14362001472) (lf 1187857) (lf 1187857)) (lf 1400875) (lf 1728595) (lf 16577781975)) (node (lf 84022336846697872777953286) (lf 11879653521) (lf 6241755165) (lf 3244315)) (node (lf 8117414155484147122316) (lf 549471593488007194) (lf 4353927054535982596134) (lf 12214919222))) (node (node (node (lf 1237127) (lf 11543371820) (lf 1237127) (lf 1237127)) (lf 125906229502117) (lf 745549) (lf 1153052362330144976)) (node (node (lf 7674638256168252833928) (lf 15302418532) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 59926403964965) (lf 50583441129492) (lf 1144052309766652090)) (node (lf 18143619768329) (lf 12550856883) (lf 140202699612375) (lf 3326251)) (node (lf 1826975) (lf 17114259631) (lf 57731273269289) (lf 14362402902))) (node (node (node (lf 110511187370117) (lf 15033860148) (lf 110511187370117) (lf 110511187370117)) (lf 100616656707747) (lf 7315497029) (lf 549504032302579762)) (node (node (lf 29139004465171) (lf 15301640271) (lf 29139004465171) (lf 29139004465171)) (lf 3288719403) (lf 1777753) (lf 17114816735)) (node (lf 119309428072601) (lf 134702322458773) (lf 6913040483) (lf 3293515)) (node (lf 123705863938193) (lf 1614019) (lf 7449976939) (lf 10201096216)))) (node (node (node (node (lf 1335431) (lf 13892812828) (lf 1335431) (lf 1335431)) (lf 29140078338083) (lf 1630279) (lf 15906726117)) (node (node (lf 253959) (lf 12482895930) (lf 253959) (lf 253959)) (lf 468400752277372936) (lf 1958095) (lf 974951)) (node (lf 702645114753925252) (lf 35737416605737) (lf 14967087323) (lf 3244303)) (node (lf 1286173) (lf 101717107974313) (lf 486445941139210276) (lf 3219847))) (node (node (node (lf 11074117765) (lf 117659019165736) (lf 11074117765) (lf 11074117765)) (lf 99517145063587) (lf 114912455614661) (lf 16040911023)) (node (node (lf 5435957257) (lf 17046683712) (lf 5435957257) (lf 5435957257)) (lf 96218878664867) (lf 6107619411) (lf 1040507)) (node (lf 118207768879251) (lf 3959857203) (lf 121510666272924) (lf 3211553)) (node (lf 2214846487) (lf 9224218816401005428890) (lf 9076870068535266394310) (lf 1105984))) (node (node (node (lf 22541666164741) (lf 125355869110316) (lf 22541666164741) (lf 22541666164741)) (lf 8412526037914533249156) (lf 12175328519692063703106) (lf 1153052362061512880)) (node (node (lf 3422724115) (lf 17047249022) (lf 3422724115) (lf 3422724115)) (lf 486415151055323148) (lf 1761367) (lf 999516)) (node (lf 396334361072549896) (lf 12550824083) (lf 123710025212121) (lf 3326257)) (node (lf 35736342749209) (lf 139650460467358) (lf 7047028777) (lf 15301927012))) (node (node (node (lf 110512261177481) (lf 102266795671606) (lf 110512261177481) (lf 110512261177481)) (lf 127005875314855) (lf 14832771277) (lf 2007251)) (node (node (lf 1946361877) (lf 17046683727) (lf 1946361877) (lf 1946361877)) (lf 7449468971) (lf 5973401673) (lf 17249059040)) (node (lf 7969822190145161576596) (lf 9002839869819446395028) (lf 6913024035) (lf 3244369)) (node (lf 2885984291) (lf 1613893) (lf 7449960491) (lf 13892780056)))) (node (node (node (node (lf 873787397950718084) (lf 126454307012636) (lf 873787397950718084) (lf 873787397950718084)) (lf 24741763391493) (lf 98531217821735768159698950) (lf 15906676909)) (node (node (lf 1187975) (lf 125356808634426) (lf 1187975) (lf 1187975)) (lf 128104984289447) (lf 114912724066449) (lf 8523800663)) (node (lf 17044108140563) (lf 11215841098488869093392) (lf 9224371956933029675162) (lf 3178773)) (node (lf 88521223348365) (lf 101717040857256) (lf 8707908163813707907236) (lf 10470088732))) (node (node (node (lf 13221798021) (lf 139649252048936) (lf 13221798021) (lf 13221798021)) (lf 125906229436579) (lf 119311039013061) (lf 16040960209)) (node (node (lf 11879456909) (lf 1695811) (lf 11879456909) (lf 11879456909)) (lf 129205167038635) (lf 14698569875) (lf 8523833403)) (node (lf 100615985488019) (lf 3691405347) (lf 12913148743045081579550) (lf 3309861)) (node (lf 10805829787) (lf 103915996946589) (lf 9076870068535266164902) (lf 1597575))) (node (node (node (lf 40134926016521) (lf 102266661453876) (lf 40134926016521) (lf 40134926016521)) (lf 30239724216359) (lf 1925325) (lf 974931)) (node (node (lf 3025491222364862709779) (lf 15034024008) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 130303739076749) (lf 4353827965996922093590) (lf 572024230805094494)) (node (lf 119307280507029) (lf 29140413874196) (lf 141302345441489) (lf 3342661)) (node (lf 35736342700049) (lf 532512) (lf 15638257865) (lf 17046757502))) (node (node (node (lf 9887797112474236461060) (lf 109963377180726) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 127005875364007) (lf 13758931085) (lf 2023603)) (node (node (lf 29139004465157) (lf 126458199326806) (lf 29139004465157) (lf 29139004465157)) (lf 1450159) (lf 5973286937) (lf 3227907)) (node (lf 1269787) (lf 30239925518358) (lf 15772475619) (lf 3318163)) (node (lf 3422904355) (lf 4899512325) (lf 15906726115) (lf 126454038577176)))) (node (node (node (node (lf 2483200005) (lf 100066832859176) (lf 2483200005) (lf 2483200005)) (lf 55528088969221) (lf 8486466157489704943750) (lf 1957999)) (node (node (lf 1433735) (lf 1597504) (lf 1433735) (lf 1433735)) (lf 8560081976655523119240) (lf 15101206729) (lf 7986667575)) (node (lf 47832447000599) (lf 11879702697) (lf 6241869853) (lf 3227927)) (node (lf 6936696433977169445004) (lf 32438948806682) (lf 1892455) (lf 11543830572))) (node (node (node (lf 188423) (lf 11543248940) (lf 188423) (lf 188423)) (lf 99517145063557) (lf 8560262138234951729288) (lf 15906513073)) (node (node (lf 14026940553) (lf 14362894422) (lf 14026940553) (lf 14026940553)) (lf 1053944579064430763) (lf 5570600981) (lf 17114816731)) (node (lf 7895918115861830975622) (lf 12282405043) (lf 123710025195679) (lf 3162411)) (node (lf 10671579287) (lf 12550856863) (lf 57731273498697) (lf 1695751))) (node (node (node (lf 84122371432581) (lf 109963242962996) (lf 84122371432581) (lf 84122371432581)) (lf 88858040197222780681601030) (lf 1925315) (lf 1007667)) (node (node (lf 7748434236364146507923) (lf 14362001487) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 8707709976289488486540) (lf 9076798002144061571222) (lf 69826908110942)) (node (lf 119307280507017) (lf 101716973625493) (lf 9445746397716005126304) (lf 3162443)) (node (lf 123705863954589) (lf 565315) (lf 15638241449) (lf 98966247473176))) (node (node (node (lf 112711552868493) (lf 15033876534) (lf 112711552868493) (lf 112711552868493)) (lf 8486322024707295297670) (lf 1695823) (lf 1859795)) (node (node (lf 83417800140907063963435012) (lf 17047486590) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 16040452267) (lf 123709622395033) (lf 3293443)) (node (lf 102815008792731) (lf 64874877337622) (lf 1876069) (lf 3211631)) (node (lf 11476967587) (lf 97926681079912863791333380) (lf 7315742821) (lf 98966515908636))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x241e47984ef11ad 0x242626a866506f5 0x131222fc45f002d 0x9bc151490b87ea) (w 0x8fc00b490d8bb2 0x9bc414490f845e 0x24462de85cb11b6 0x244e0f381df0149)) (q (w 0x245635e86bf08c5 0x245e1da83ab05bd 0x246611c82470bc9 0x1e343a4491b85c6) (w 0x1d2604a83170e16 0x1ad4366491d8162 0x1c02490c88d123f 0x193a380c0030e06))) (q (q (w 0xf52491c4a5064e 0x17f43664925860e 0x24a61ca836e924f 0x113c37b878b0ec5) (w 0x26c1e5492b8006 0x4541bd492d8132 0x24c61968354925f 0xd4a499c4b309c9)) (q (w 0x1be437b4935865e 0x21da49bc0030df3 0xcbc196888d0782 0x1bd43c7870c9273) (w 0x93249dc003012a 0x162249ec0070022 0x157a49fc5670432 0x7fc1604941894a)))) (q (q (q (w 0xd520ffc2e305be 0x8741a94943865e 0xc9c03582a2928b 0x185c1238594928f) (w 0x252e1f784c89293 0x9fa4a6c25b06f1 0x88c1a9494f8402 0x254e03d80c692a3)) (q (w 0x1c524aac21506a5 0xb8a38ac0950e06 0x1464369495780f6 0x23624adc5fd12b3) (w 0x198c1be495d8bbe 0x131a4afc69d0b4e 0x258627584a90a4a 0x2924b1c5c511b5))) (q (q (w 0x1494367496583d2 0x14ac294846292cf 0x25ae12d85a692d3 0x1b5a4b6c1c10a2d) (w 0x71409f496f8a62 0x1e3c3b04971871a 0x254227870d12e7 0xe5412082a092eb)) (q (w 0xe5441149778bc2 0x25764ae882892f3 0x1d0a4bdc5dd10d1 0x5a3a1c7290f0a) (w 0x243a4bec88b0f56 0x162a487c8b30f76 0x11024bfc5670b7a 0xe5442c4981893e))))) (q (q (q (q (w 0x261611c884e9307 0x20fa3a0c78f0e81 0x40c1b649878646 0x1e3c3924989868a) (w 0x137a4c5c71d0e4b 0x12a4264498d8d46 0x10324c8c4eb131f 0x264e220843f08da)) (q (w 0xdaa4cac34306d5 0x6ec0524997845e 0xde24cdc2f71333 0x267e349899d865a) (w 0x26861f383e9087d 0xcb41ab49a3802e 0x99c1a4838c934b 0x996132829e934f))) (q (q (w 0x1b3a4d4c97f1155 0x181c36649ab8d6a 0x13824d7c6af135b 0x118a4d8c4190d4e) (w 0x9bc15049b38a2e 0x8e419182a4936b 0x26e61198370936f 0xa824ddc5710b25)) (q (w 0xbf405249bd8462 0xd3c1a68016937f 0xc8c11e82a49383 0x271618f82a29387) (w 0xa924e3c2b305b5 0x158a4e4c2a303fa 0x1b4a4e5c49f09fe 0xc6c05249cd8c0e)))) (q (q (q (w 0xebc0dd89be939f 0x1c0e3818768937f 0x5b24e8c18708c5 0xacc1d749d383ca) (w 0xf0c1e280a493ab 0x2766120836e93af 0xe8a4edc24106e1 0x1d8422749dd866a)) (q (w 0x27862ba859493bf 0x278e1de83bf0149 0x137a4f2c65f0d9d 0x13fc4e949e7894e) (w 0x27a634c837a93a7 0x193a4f5c1e51151 0x278a4f6c631063e 0x1adc1d049ef80f6))) (q (q (w 0x1b7c32986dc93e3 0x9405a80728dbb 0x9614e829f0726 0x1b7e1aa86650991) (w 0x10924f9c0f509e6 0x1352057c429015e 0x17b42c349f58952 0x2ac1ec49f78bce)) (q (w 0x1abc36649f9815a 0x107c2ed841a93f7 0x27fe3c786f493fb 0x1382500c5670b11) (w 0x161a501c1350832 0x113a502c6670976 0x292379c6f30ebe 0x29217cc0c105f2)))))) (q (q (q (q (q (w 0x9bc2d84a078946 0x9bc2da4a098c5a 0x183c2b985929417 0x283e18f80a4941b) (w 0x136a508c1c907ad 0x16ba509c53b0966 0x137a50ac6290aee 0x8d400b4a178266)) (q (w 0x3040524a198492 0x90c15041bd837a 0x287607a835a9437 0x287e12d85c70519) (w 0x28862e0825b0515 0x288e2c4865b0d99 0x289601f804106f9 0xda61b4867106e5))) (q (q (w 0x16d21b9c69d1299 0x15c435384190ba6 0x28a609a838c944f 0x10224b2c1e112c9) (w 0x16542cc84750056 0x2552515c2430542 0x196c2c44a2d865e 0x10142cc4a2f8da2)) (q (w 0x16427b814c9463 0x28d60df818c9467 0x28de17d82010581 0xde251cc25b0b51) (w 0x20c1714a3b84ae 0x113c37e8764947b 0x1d9610b82908dfb 0xe9a51fc5e30ca1)))) (q (q (q (w 0x29061708177054e 0x1652521c0f50991 0x1a3c4824a458baa 0x13cc02c8150948f) (w 0x162c33084c89493 0x28d606e8a349497 0x1382526c2510515 0x159c2c34a4f826a)) (q (w 0x294e25484c494a3 0x113a52ac1d307ad 0x1a4c44247638ec6 0x296609c838c94af) (w 0xdc252dc5d10b29 0x12a42634a5d848e 0x298617982be94bf 0xf6a0e1c1c30319))) (q (q (w 0x1c3404a4a63861e 0x2996268842a8e1b 0xdea533c4110b51 0x25c2534c11f0d3e) (w 0x1b14231497184ce 0x19942634a6b8d86 0x2942537c35714db 0x46449d4a5187ea)) (q (w 0xcb41a94a71823a 0x29d632e84c694e7 0x29de2b6856f1255 0x13a453cc3f50991) (w 0x197c3684a7b8952 0x134103829a94fb 0x54253fc15106ae 0x181c4294a8181ea))))) (q (q (q (q (w 0x2a1635a89ac9507 0x26661c683011331 0x1b4a543c32d06f9 0xec41b84a898bfa) (w 0x1da42274a8b8682 0x29b653683548ed3 0x18b42d74a8d81f6 0x4640a64a8f8d42)) (q (w 0x2a4e17483789523 0xa3aac78b0ea9 0x6a254ac78d0de2 0x1b6a54bc07b03c6) (w 0x175c2d84a998d5e 0x2a6e334866d0c5a 0x282e334866d1415 0x2a76193806f0545))) (q (q (w 0x38454fc1830345 0x8b411d89a5002e 0xacc1024aa1840e 0x8b415982d89547) (w 0x126c15b8462954b 0x18411d80c705b2 0x2a9e03d8aa5002e 0xd522fcc5f90579)) (q (w 0x3d45364aa993ca 0x2ab628c8aab89ea 0x2abe360888b1229 0x2a3a558c7ab0149) (w 0x18b43754ab38ae2 0x2ade35786ce956b 0x286a55cc65906a9 0x17742c94a1b80d2)))) (q (q (q (w 0x2af625484d69577 0x165e2ce866d0b2d 0x1676367865d0989 0x2afe24784890c9d) (w 0x16542a886690dd5 0x177c30785730c8e 0x29cc4a882071156 0x18ac48a832d0dda)) (q (w 0x227c295852908c6 0xd522a8c8a9114a 0x15444028ac181f6 0x31a2a8c871065a) (w 0x104426b4ac380d6 0x4d40b94ac58952 0x7a43418998958f 0x150409a817309be))) (q (q (w 0x13ac45088a700e2 0xe4c35284e709e2 0x1582564c7af114a 0x297c4534acb8942) (w 0x5d40b980e1026a 0xf1c1e480a4959b 0xa6a568c06b159f 0xb4017816b0712)) (q (w 0x18ac23185290112 0x2b0c23d89150dd6 0x15542a78acf064e 0xe4c3528519159a) (w 0x227c45287af15a2 0x153c0f48ace8a9f 0x2b243d788a50586 0x2ab42a886ed0fca))))))) (q (q (q (q (q (q (w 0x28b4443454f9152 0x191c31688ac8aa3 0x15422aac5bb0b8a 0x15462a788230782) (w 0x208c438821514e5 0x1eea2a7c5510a9e 0x20a22a8c79b0b9e 0xfa421c491592c6)) (q (w 0x170c41a496387ce 0x1baa48ac9150b9e 0x12c2db4a2d8cf6 0x187c4b74aad8092) (w 0x291e3468a4692df 0x143e288850f09b5 0x5aa288c61f0db1 0x118a564c4d7022a))) (q (q (w 0x193c32884790bea 0x2b46096816a959b 0x22ba569c519156d 0x14642a78ad5956e) (w 0x2b5e12883788a9f 0x162a56cc12f09bd 0x1b2a25fc661097e 0x24bc4e94adb8cba)) (q (w 0xcb407080fb100a 0x6544e083ae925f 0x1c44974add8102 0x22a449880f50fca) (w 0xdea497c8710d26 0x4541968adf8d26 0x13fc0f2816f15c3 0x3ec40280e11152)))) (q (q (q (w 0xe5c49880f50fca 0x24be497887106a2 0x2b8e25484eb0989 0x1552572c41909b5) (w 0x3ec4984555893e 0x18ac308864c95cf 0x2bae0c7852e95d3 0x193a576c4eb1519)) (q (w 0x1e4a577c5d70c5a 0x11c022879713a6 0x222c4b4880295e3 0x10361f3840c9117) (w 0x226a4b1c9631599 0x1932566c6cf0d5e 0x1ec0cf4af38c32 0x254e251895295eb))) (q (q (w 0x2bde348869310f9 0xdca57cc4eb11e5 0x13d43f94afb865a 0x295e3468a5695fb) (w 0x1c4257fc2071349 0x106427147118f0a 0x19d42714b018d4e 0x8f42cb44dd89ba)) (q (w 0x1a9c2d844e38c2e 0x1c2c3c6872c9607 0x1cb612981fa8e17 0x252582c4f111ad) (w 0xed456e470b8e16 0xfd425f84c495bb 0x60c50c88ab0b92 0x81c53780e1033e))))) (q (q (q (q (w 0xed427887af113e 0x286430882e09433 0xed415b86c315ba 0x25a40f289ab110e) (w 0x22842788a8d100a 0x146444f88a50f5e 0x25d2497c8a9125e 0x24aa4b4c5350a66)) (q (w 0x86c10584ad0956 0x5b250cca6f098e 0x3ec5544a6f946a 0x146455587e495bb) (w 0x1294574492f925e 0x153c497883e960f 0x24be30b85968a9f 0xf04584c9ab110d))) (q (q (w 0x22ba2a7c54f0a32 0x5a2a7c54f15a6 0x11e43264b0b8566 0x8743fa4b0d88de) (w 0x2c1c5674b0f8fb6 0x1c40ba4b078dda 0x2c4e28c89aa9623 0x1372558c8911561)) (q (w 0xcbc5604b15826a 0x2c6628c86ce962f 0x2c6e27584f50fe1 0x5d423d802d0111) (w 0x229a58ec06b1586 0x157c27d849114ca 0x22ba532c5310aba 0x22845328a9913ae)))) (q (q (q (w 0x13403580710b76 0x2a84128829b053a 0x229444f837906f6 0x22a419686930f5e) (w 0x5a58fc3b513d6 0x4bc083829b045a 0x2940b981750602 0x229c0e384a100e2)) (q (w 0x13ac2ae85631142 0x153c58f84e709e2 0x22a43d788a5113e 0x18442314b1f93d6) (w 0x61c1d5808305b6 0x15740b281a30352 0x40454b4165876a 0xf0c29e80a5154e))) (q (q (w 0x14c40e38a99115e 0x229444f8aa102ca 0x27ac45486930f5e 0x127c4504165876a) (w 0x2a8627384f10ac6 0xaac22787030e8d 0x1b340f782ed0bd6 0x1c0e35a83a106a6)) (q (w 0x1c0c4438165163d 0x153c28d852106f2 0x1a4c451889d0586 0x1e143984aa7865a) (w 0x2c7c58447318e9a 0xeac16c474d954e 0x2c2258fc3b5034a 0x153c553874d02ca)))))) (q (q (q (q (q (w 0x2c7c0708afe82cb 0x1d361da807b152e 0x109414284c31349 0x229c2e784d114ca) (w 0x13fc27d84911142 0x2a64298855d0abe 0xdec3a689d7115e 0x1ebc452854f06f2)) (q (w 0x594411832d0d26 0xde20b2c9eb1152 0x2a840b288870e06 0x146c29088a913d6) (w 0x228c44e82c30a9e 0x2b520b2c32d0d26 0x22942a7874d13ae 0x2c244f581650f5e))) (q (q (w 0x17642d9416582ca 0x199c2b285a1115a 0x227c453841b0952 0x187c12887af114a) (w 0x137c33f85b089a3 0x156c20e86410d4e 0x227c26884fb09ba 0x187c12887af114a)) (q (w 0x13fc24f855a89a3 0x1d843c7877e8b43 0x229a320c44f0c4a 0x12a42b885d11606) (w 0x17b450286671156 0x173c45686410bce 0x2284268882306e6 0x14c430f82f10b42)))) (q (q (q (w 0x22bc3578a990db2 0x1d34128811513ae 0x22742a7837906f6 0x1a4c3d788a51146) (w 0x148428d8165065a 0x17b643889eb1152 0xf361e780a10799 0x59445485ed0dda)) (q (w 0x1d344eb43cf90e2 0x1ebc452854f0dde 0x48c07e80028bdb 0x3ac50c412394be) (w 0x48c29b8129088e 0x1e1437b871f0eea 0x18943c087830f16 0x1344411837304a6))) (q (q (w 0x6d417885e70b42 0x1b6436581150a62 0x153c1bc837b1532 0x1a4c451889d0f5a) (w 0x22bc3578143065a 0x111e29886da8247 0x48c27888a10b42 0x1a4c2a788af0d5e)) (q (w 0x5942f686ed10e2 0x1bba091c3cf10e2 0x48c0f281e313ae 0x21c40b287af114a) (w 0x1c9a091c3cf1612 0x5960bc80030df2 0x7bc06981b301fa 0xe841d1894306a6))))) (q (q (q (q (w 0xf3e35a832d06f6 0x2044e08a6b075d 0x7040d2808305a2 0x292168c3b50376) (w 0x229444f82d1064a 0xf3a268c2f70f5e 0xf3e34989ab0a36 0x153c26885a1910e)) (q (w 0x63c438889d0f5a 0x1b44a941238246 0x4040838b0a89a3 0xed403d8a9705be) (w 0x250c26089aa8bdb 0x1be60bc83a68983 0x1c0e192831d0149 0x113c10d862104c1))) (q (q (w 0x1bdc39d87610006 0x1dcc3b8878b0f1e 0x7b428d85210a6e 0xadc4d946f785e2) (w 0x129c16d83ab075a 0x1bdc36584c70bfa 0x1abc36c8a990a62 0x20c03d89d7115e)) (q (w 0x47408c8207163e 0x29a41bc837b134a 0x227444f87ad0a9e 0x1a4c3d788a51146) (w 0xed407a84f5065a 0x29fc41143ad8fca 0x2a044d28251050a 0x13d4196869306f2)))) (q (q (q (w 0x1f941d681c901ea 0xeb41688702875b 0x1ebc452889f0a9e 0x63c09183990b42) (w 0x21c444e87ad06a2 0x48c57388048247 0x18444e8412390e2 0x1ec2f681a50c32)) (q (w 0xed41de83bf014a 0xe662928adc85a3 0x153c16883ad900a 0x48c3d788a5113e) (w 0x22940f189e285a3 0xb4409183ad0f5e 0x1ba4579846285a3 0x2c1c37689410a7a))) (q (q (w 0x26c04c84a507a2 0xbbc53b8640875b 0x27c433386d90be2 0xd5407e80eb097a) (w 0x2b3c457868d065e 0x227c3d6854f075a 0x1ebc45288a3113a 0x221c45486b50246)) (q (w 0x26ac290851b05a2 0x24aa1d6c2d1110e 0x1b341a981f30bd2 0x12f435a832f0cce) (w 0xcbc1aa80fd01d6 0x18320f9c5210a36 0x113c3af878d0ef6 0x17b658b88048b43)))))))) (q (q (q (q (q (q (q (w 0x8ac378878d0e69 0x27ac2f645f18006 0xb461688887075a 0x69401981830221) (w 0x29403d8b1f0352 0x4461de83bf076a 0x4441d6c943110d 0x1ebc452854f06a2)) (q (w 0xb443f280f50246 0x3d42928aa88223 0x17b408888048bdb 0x22a2088c2d10fca) (w 0x1ebc45283bd1226 0x1f942f688050246 0x3d41d6811105a2 0x1b2a088c2d10fca))) (q (q (w 0x198c2c442d18d5e 0x1bc630c82de875b 0x1c0a37bc6790b61 0x48c3d788a5077e) (w 0x7cc55b47278222 0xf24381474d8d1a 0x1eb43a688ae8ebf 0x1d7c44388a3113a)) (q (w 0x44409187af114a 0x15d410241118e4e 0x1c9e37689ca8247 0x6923afc0f506a9) (w 0x3044cd47619482 0x1e061fa858e8183 0xfd421247838b96 0x266e15a82da92a7)))) (q (q (q (w 0xa6a4d2c25b0519 0x1bd400149b380c2 0x113c4b987708deb 0x3d44a149738a6e) (w 0x272e07a8ab89383 0xccc198821b126d 0x27ae2928a8c93a3 0x27fe00189ff0e39)) (q (w 0x1352388c7110129 0x16ba502c4a9023e 0x157250cc6a70832 0x29d43674a418a82) (w 0x29ae2b385a694cb 0x10722fcc2ff0bf1 0x123c31a441d87d2 0x106e1f4841a8c6b))) (q (q (w 0x15f220fc3e9083d 0xf9c205457d87da 0x101e1f384068817 0x9fa25cc3eb0971) (w 0x12413c427f8092 0x9ee024827a84f3 0x253a13ec04904f9 0x11c09e494f85f6)) (q (w 0x5060238140827b 0x1ca09fc047027d 0x11403a4073808a 0x10261f3840880eb) (w 0xbe20dec48d0379 0x1a1c4a442f9891e 0x4a601f81289293 0x124a095c03f0255))))) (q (q (q (q (w 0x10c20944938902 0x105602184148827 0x16a20bc043082d 0xf402e405b807a) (w 0x14e6242853880bb 0x189229bc4850a6d 0xf7c1ff4625890e 0x189e243862687ff)) (q (w 0x49a130c04104c1 0x10412f4127807e 0x98e020826284bf 0x25da488c5c91221) (w 0x177c4e1497780e2 0x27a619a89e89387 0x28024fec3e913f9 0x22444454a018b7a))) (q (q (w 0x29fe2f18a9c9117 0x24fa502c4ed1409 0x26844c9493f8b82 0x26862758a5e9327) (w 0x190253bc3e514ed 0x2c5154641890e 0x29c601f8a709457 0xa4b1cabf12c5)) (q (w 0x1bfc00146fb8df6 0x1bfe38780948007 0x113a04ac7130129 0x1e34391444f8ece) (w 0x1c4e3c6873e8e1f 0x277a37ac78f0de9 0x1e2c3ad47238f1e 0x1c663c587188e7f)))) (q (q (q (w 0x1cea38fc78b0e3d 0x1e1437d473b8f16 0xe3bb80028df7 0x113a04ac7770129) (w 0x1d44383444f8eee 0x1c263a887088e0f 0x1caa390c7510e41 0x1d44399472b8ea2)) (q (w 0x1cf63a8873c8e67 0x1d3a3a3c7510e8d 0xfb400b474f8ea2 0xf9e1f3801687db) (w 0x5a229c453002d 0xf7400b43eb87d6 0xfa61f4801687bb 0x5a22ec45d002d))) (q (q (w 0x22e400b47518f66 0x1d9e45d80168eb7 0x5a3bbc8b3002d 0x209c00b47859086) (w 0x1e3646780168f17 0x5a3c7c8c7002d 0x232c00b47b39012 0x209e45f80169013)) (q (w 0x5a421c85d002d 0x21d400b485d913e 0x1fa63f4801690eb 0x118a00bc8c3002d) (w 0x2c23140138026 0x5600a84628017 0x104a231c7b708c5 0xf8420a441387c2)))))) (q (q (q (q (q (w 0x105e1f08416882b 0x1052209c4830825 0x120c20b44158906 0x1d9e3e18766882f) (w 0x106a20ec48b0839 0x122c20f441b8916 0x1ede024894e883f 0xfa21eec7b507b9)) (q (w 0xec3a843e98096 0x1d6e3e0875a8ea3 0x27f2231c7c308c5 0x1eec3bb47c38916) (w 0x1e163cf87848eef 0x1e323c5c79b0f15 0x1f3c3c7478d8fae 0x1e5e3cb87b28f1f))) (q (q (w 0x209a3d9c7d31011 0x1e8c42148098f8e 0x210e3d7885c904f 0x1fa242ec7a710e9) (w 0x1f2c00b47e98f26 0x21d634f8a04802f 0xacc15b80131085 0x229415b800b114a)) (q (w 0x54005824e913f 0xb7c16c86110c2e 0x1d8c302822a849f 0x8ae54a89370e6a) (w 0x292459c0310109 0x1d9e15882b30ece 0x16da45cc18908b9 0xeba2d9c5b30ce6)))) (q (q (q (w 0x1b1422e88b9069e 0x22ee196837a9173 0x22fe3fd821d1029 0x22e4461c34d075d) (w 0x1d8a45cc5130d8a 0x1b3428f85270d62 0x15ac33348c78da6 0x233e03080c69197)) (q (w 0x1a3452382750f19 0xcc41998936929f 0x27f625180c693bf 0xd3422e4a0580da) (w 0x1a9c20e4a81869e 0x145a54ec4dd09be 0xc8414d4aa18d8a 0x4c41de80a500d6))) (q (q (w 0x99c1028673071a 0x2a9e1a382b3045a 0x2afe31985770bf5 0x2c456ac7150ef1) (w 0x1b3c0d885070a6e 0x1abc54c83d707aa 0x255e1da895695bb 0x2bfe25286ed0ca1)) (q (w 0x2c0e25286ed0ac5 0x58e14f81630539 0x2c1e1da807b05b1 0x5060df80dd0281) (w 0x6fe41588251275 0x2c2647d85cb1061 0x2c2e35086330b5d 0x102258fc69906f1))))) (q (q (q (q (w 0x2c862cc859508ea 0x2c8e12982090519 0x2c9612b825314e1 0x2c9e00a80130f2d) (w 0x2ca600a801312f9 0x136a595c30f07a9 0x2cb620c85af0cfe 0x6a40d281050319)) (q (w 0xc3a282aa831b 0xfaa598c5ef165f 0x12c25984b5002a 0xdb2599c4dd09be) (w 0xdaa59ac345020a 0xaaa59bc3430466 0x210a3a1c1790e86 0x2ce600a80130016))) (q (q (w 0x54009800b104d 0x12b408c80d69677 0xaa42b781fa81af 0x2ca60058b2883f7) (w 0x170459ec5670b51 0x10522e0c69d04b6 0xfd42c54b3f8e7e 0x2d0e19f836a9683)) (q (w 0x21725a2c30104f5 0x21ec00a800b0026 0x2d260e98812968f 0xe340e280d9027d) (w 0x218e4318b3a827f 0x53259dc21506b5 0x2c9a5a5c03f007a 0x229459c4b278016)))) (q (q (q (w 0x2aee2008aba9673 0x2c00a80130f15 0x2d3e1228368969b 0x199a5a6c82d1699) (w 0xcec106856b097e 0xf8c1f2866696a3 0x121c24286d696a7 0x2d5e38581da96ab)) (q (w 0x1b6a5acc1b10db5 0x4aa5adc6b7036a 0x12a42568b5d93fe 0x12ac28384c696bf) (w 0xc540eb83d896c3 0x2d645ad814a96c7 0xc341ea4b5b8d6e 0x2d9e0e783d696cb))) (q (q (w 0x2da61f183df0991 0x1b6c5b5cb610a6d 0x1dc413186b714d2 0x11942644b6d8e72) (w 0x119c2664465898e 0xcec46583fe96df 0x1da437987010ea6 0xfac1f6868496e3)) (q (w 0xda419f839a96e7 0xf40a74b7586e2 0x15bc2d44b77807e 0x2d4c19a887296f3) (w 0x2df602c828c96f7 0x2dfe426824711f5 0x2e06082810d0fd1 0x76145801d051d))))))) (q (q (q (q (q (q (w 0x2e0e1198a3d0029 0x2e1602981d702a1 0x2e1e082810d12f9 0x1d8a5c4c20d0b11) (w 0x127c2af4b8b93be 0x27d634889f4971b 0x166a5c7c4990abd 0x290458d4b9187de)) (q (w 0x52a520c4e715fa 0x45e27a80e5022e 0x24da57ec0d3074d 0x2e4e07280f316a2) (w 0x2d6a5cac08308f9 0x7b41474b978d1a 0x20401c4b998522 0x1aec23287689737))) (q (q (w 0xa425cec65d0d72 0x2b3a5cfc04f043e 0x2e8e2a08ba19282 0x14f4052807b0319) (w 0x11ac03b4ba58a8a 0x82415482cd0596 0xb2e2ba859a80ef 0x104c2d442cd8812)) (q (w 0x2e9e2a0855e88d7 0xdea5d4c1d70dfd 0x1d92592c379164a 0x1540a84765809e) (w 0x2eae259868480ab 0x25d25d6c4f90ab9 0x2ebe47388c50f9a 0x2dd42cd80e11295)))) (q (q (q (w 0x1e7442089749763 0x2da44ba4bb3908e 0x174c2ca4bb59696 0x15ac5c44bb78ae2) (w 0x289651287a49713 0x2ee61f183df0989 0x2e625ddc0590855 0x43400b41498292)) (q (w 0x2c925dec813020a 0xe8a592c053009e 0x2c940958bbf8366 0x26443328657095a) (w 0x1c843a983ff0992 0x13d45b487690de6 0x1a3436c4721809e 0x23ec3768902964b))) (q (q (w 0x2f0e32c83a09783 0x190c2ee8a3d0811 0x15d42cd8595178b 0x2dd45de810d178f) (w 0x1a1c409884d16fe 0x4345e3878c9793 0x20641238b75020a 0x1a1c5e486ed10a6)) (q (w 0xedc4264bc19782 0xedc40c4bc99026 0x2f045e486ed10a6 0x180c2f385ff164a) (w 0x23ba5e0c5fd0d6a 0x121c4718b250dda 0x1f2446089749797 0x1f544668974979b))))) (q (q (q (q (w 0x2b741f084d6979f 0x135c4b94bd192ea 0x5145e880430f62 0x2f3c34683d70db6) (w 0x2ed425e8bcd0dda 0x2f045b38bcb16c6 0x1b3c29284690a36 0x13d435a8b650d9a)) (q (w 0x1a1c1238b7492e7 0x264408d8b709783 0x1b6c02785370952 0x76c524814b02a2) (w 0x1ccc27a8b970d1a 0x2dc639187710ed2 0x12b4333856716d9 0x2db65cf8937067a))) (q (q (w 0x210a5cfc4ab0989 0x2dd4082810d178e 0x22ac1db8687048e 0x17f430185ff107e) (w 0x1c0419e8afc978f 0x2db430682c7042e 0x2c45cc828f0522 0x22c0298151029a)) (q (w 0x1a3427a8b9716e2 0x1df43b187230ed2 0x7e41d0477d889e 0x12f4380833b0cce) (w 0x1da43be80e501e6 0x1bb4457868d178e 0x11a428d88051152 0x1eb436686cf0a4a)))) (q (q (q (w 0x1ad44b988a3113a 0x2bf6129837883f3 0xdca5b6c68d1531 0x179c4ba4b71866a) (w 0x2d945b38b63164a 0x219c376885910da 0x216c43084690a36 0x270436686cf0f42)) (q (w 0x82c37a4b978d6a 0x7e60fc8b969797 0x179c5ac831512e9 0x1a3459283d707aa) (w 0x146c3f986ed0ff2 0x2d9436686cf08d2 0x1fb43c887e70d6a 0xcd41d44b978fca))) (q (q (w 0x15d45c0837097a7 0x292a5eac6870d02 0x2e5a5ebc3fd043e 0x6bc5af41f983f2) (w 0xfd45198a490992 0x9d42d84b9789ea 0x2ca25ecc6a90af2 0x204041897d030a)) (q (w 0x22445c381a90346 0x45e0e78116830b 0x15d44a48bc50b35 0x91c5ba810d170e) (w 0x22525e2c6170d0e 0x27ec5edc89b0dda 0x2d9c4ba4bdd83f2 0x1ea428d8bdf96ca)))))) (q (q (q (q (q (w 0x2f865b1888f1112 0x2f845edcab717b5 0x20f25f1c5ff0c0a 0x2f845e28be58c06) (w 0x1f8c29284691006 0x2f8c44b8bdb110e 0x2f740fc88870fc6 0x2f841db8be4978b)) (q (w 0x2f6c29284691006 0x1f8c4438bdd178a 0x10440954bc583f2 0x17440d7842b1132) (w 0x1645198a490926 0x17f41f783ff0b2e 0x290c3b7871d0ea6 0x1bd454a88970d9a))) (q (q (w 0xccc19689df0a42 0x82c10e865f0cca 0x1d7c55482070436 0x22243d4835b170a) (w 0x215c44380f509ea 0x7e43f18bc50ea7 0x1dbe2a08bac83f3 0x151459c80830319)) (q (w 0x103c2724b858a7a 0x28cc21584b3022a 0x228459c86a300b2 0x124424f84990a02) (w 0x2e165c2855f0aba 0x157c574831d1749 0x91c2b9859a975b 0xfbc1fa88ab0d0e)))) (q (q (q (w 0x127c4508059085a 0x2e143088bad0922 0x2e163d788a509ea 0x1be633284ad0df1) (w 0x2ef42ba8bc59762 0x23ec5bf868716ea 0x2f3439485eb0bfe 0x1f244718bc90e22)) (q (w 0x146c29285fd0d6a 0x5e41d24bdb8a42 0x1ca437c8667067a 0x13d45a58bc30e22) (w 0x2f7619d83a69787 0x68c37f893702ee 0x3cc5e088150f9a 0x17fc5e180e101ca))) (q (q (w 0x112c22685e90bd6 0x2f8628d85250d6a 0x14f45d2831d1705 0x234424f855f175a) (w 0xdac1cd8375172e 0x4343ad81eb0686 0x2da45a58b75020a 0x2d2e3e0847f09ea)) (q (w 0x1a4424f8ba711bd 0x16041fa866711a2 0x150455a4b978992 0x12a42d288df11d6) (w 0x121c24186570cc2 0x237a55ac66b0cd2 0xcd426988791746 0x11fc2418b970cb2))))) (q (q (q (q (w 0x2d2a5cbc7c1090a 0x12ec55a8a4b040e 0x17f427a8bd7172e 0x15d41558bc4956b) (w 0x414086875b03d6 0x1dec5ba870f0e26 0x2ebc3068687048e 0x13d45da880d156a)) (q (w 0xaac1d2460d8bfa 0x25d43b480010e8e 0xda4567839a8003 0x81c387c1a900f6) (w 0x22dc1f287b50b16 0x1c4e0d181770002 0x1dee3ca880712e9 0x1c4e5e08baf0e26))) (q (q (w 0x127c4bf8aef11d5 0x6a4468820705aa 0x1f0440684250e1e 0x1c4c240848308fe) (w 0x3842618bc1175e 0x149435a8be10c1a 0x2d9c5ed85210a36 0x183627a8b6316ca)) (q (w 0x3cc49b817917b9 0x17ac3948bc301ca 0x1c4e37f87110bd2 0x211c3ce88411766) (w 0x148428d85250d6a 0x201c389877a956b 0x18341db880d0f2a 0x2d8c5b28b67156a)))) (q (q (q (w 0x148428d85250d6a 0x1d8c2b589368c1b 0x81c2ff858b0e27 0x130c5e0870f1156) (w 0x2e1407080e501e6 0x2014454883f076e 0x22743d688a50f5e 0x247c0fc860d1146)) (q (w 0x1836290851b0a4a 0x51400087b117a1 0x1a340d183d702ee 0x2ed45e780e1097a) (w 0x146c29286b50ef6 0x2d9c5b28b630a42 0x2c94477400189ea 0x2f840004b4b890e))) (q (q (w 0x2d8c5b28b67156a 0x2c92000c6b51696 0x20643bd8b858bce 0x2ad45a58001076e) (w 0x1ad45b18b6516ce 0x6290851b0a4a 0x127c24c82cd1085 0x2f042af8105021a)) (q (w 0x22ac2988687048e 0x17f42f385ff0dae 0x2e4c3be4ab5876e 0x1a3455a85a10ec6) (w 0x2014454883f115e 0x4451889d0f5a 0x247c35a81f90c1a 0x6290851b0a4a))))))))) (q (q (q (q (q (q (q (q (w 0x5440a58a490e41 0x1dc49b460d89ea 0xc2430680e501e6 0x1c243b1871503b6) (w 0x1c0203bc7690e66 0xe8c02782a9067a 0x6bc0d6814d074a 0x18363b484f50c1a)) (q (w 0x24dc19d82a90741 0x1d8c30680e501e6 0xe9c069814c8553 0x85c380833d01ca) (w 0xc445cc8291058e 0x1da4154807700a6 0x2cac451889d0f5a 0x148400086070c06))) (q (q (w 0x13d435a85250a36 0x1af43754001923e 0x4367460d8c56 0x19842d440018d6a) (w 0x28cc0d78a488e13 0xcd408e837a8e43 0x1df619a8a3a8e67 0x190251dc5690b0d)) (q (w 0x6b41d14ab585d6 0x2e4e35a89669697 0x23e04781db16ed 0x76e17882eb0515) (w 0xcf45bbc4ad0ccd 0x23c1548076972f 0x1de391872f09ea 0x1892047c33b1195)))) (q (q (q (w 0x1d82154c7410efe 0x177433284090106 0x16542cd810d1762 0x1a1c1238bc117aa) (w 0x17fc30187f50fba 0xf5a312c5fd0d6a 0xc541ea47419696 0x1f9c5b2879112ea)) (q (w 0x6b41d247618fda 0x2cac1eb833b0556 0x1da43a387610e82 0x6b65b287ed0fce) (w 0x180c31283b70fb9 0x2e4c3ec86cd035a 0x1ad436785210a36 0x1a3436d41ad8fca))) (q (q (w 0x29042ae87f90a62 0x1ad43f981ad09ce 0x1bd2000c1f90002 0x394079817917ba) (w 0x1c942f485eb1786 0x2d945b3870d12ea 0x216428d852116c6 0x1b343d0885b10c2)) (q (w 0x1ad44e08b930d9e 0x2e8c3f841ad8002 0xf3c34887f90fc2 0x26ac0f987f30e9a) (w 0x1fbc3ef832f1582 0x1e4c3f387910fda 0x60fc8001035a 0x22443d583c71749))))) (q (q (q (q (w 0x6b644887ab1742 0x224c2af85430319 0x12a422a84990106 0x166c5d885dd0812) (w 0x1a1c30b85751292 0x24620f9c2330012 0xb4c24f8649157e 0x2eb431586bd05aa)) (q (w 0x6140d4870f0c22 0x61644887ab170e 0xce408b817b01ad 0x1c045eb889681af) (w 0x38406b81eb03e6 0x21bc0c282330e1e 0x22443d581f9035a 0x1f8c27a88890f52))) (q (q (w 0x1cac0008803110e 0x2f040f98b8681af 0x5ee03d81a8822f 0x13d42ff8117112d) (w 0x2d8c5ef41178fc6 0x1ea40fc8117030b 0x1b34443888f1112 0x149440185210a36)) (q (w 0x43f186cf112a 0x6b625684c8822f 0x45c0f9cb2b1079 0x7ca08bc001110e) (w 0x200c08b81f9876e 0x444386cf0a4a 0x1da406b81f2822f 0x1b4c2928521112a)))) (q (q (q (w 0x1ac4443888f1112 0x45c357889b0d66 0x35c44a41f38002 0x1da407786af1136) (w 0x222435986b108ce 0x1b24263859d111e 0x13d408b865d03e6 0xf6a06bc0010fc6)) (q (w 0x52641e830f0292 0x3943b4870101ae 0x167426384670042 0x22243d481f30d92) (w 0x221c3f184f5111e 0x1acc358865d0002 0x7e440140d7822e 0x5220f9c6d30a4a))) (q (q (w 0x1da44018701076e 0x119c01080ef01ca 0x7cc364859d098e 0x197435886b301ae) (w 0x22243d48887022e 0x43f184f5111e 0x45e2928a6481af 0x35c3a9414981de)) (q (w 0x2522000c0010fc6 0x22ac45680d78ae2 0x18b432341f392e6 0x2404584849f03f3) (w 0x1eca16ac5bb11b2 0x15d401a8817020a 0x2f044a4892f0ae2 0x2e1448143cf848e)))))) (q (q (q (q (q (w 0x239c46282d50b42 0x14842fe81f3079e 0x2e4c36786cd0a36 0x171435a85bb0586) (w 0x2aca0f9c5cb0b9e 0x235c47e83cf8832 0x1c3e376862591e6 0x22a23a3c419151d)) (q (w 0x22aa3a9c6ed12e6 0x4140d4476192e6 0x92c11b808707ce 0x2edc05385931576) (w 0x20fc5e380770ae2 0x1ebc45088ad100a 0x14844b988a3113a 0x1ad42dd85250a36))) (q (q (w 0x247c3b086870bfa 0x172c2e785c503e6 0x1eae35a86cf0002 0x1fbe46b841911e5) (w 0xca2465c8e31799 0x1924252891985ea 0x15c431685b10c8e 0x22842aa88a89483)) (q (w 0x180c46545558b9e 0x1a845204abf909a 0x232430189749483 0x290442888eb0fa2) (w 0x2d8c5b28b67157e 0x172c2dd82d50aaa 0x15562fe85c50b9e 0x2cac5d98b8510a5)))) (q (q (q (w 0x1ad45b18b6516ce 0x1a344b78646957f 0x22bc454849f171a 0x16ec2aa8abf1142) (w 0x247c2fe86b50b9e 0x25be367851b0a42 0x435a81f30f56 0x1eae37687f283e7)) (q (w 0x1f725a5cb2b0fc9 0x1f942b889491656 0x7cc5c2c7f50fee 0x42e285cb0b76) (w 0x220c1e7887683e7 0x191a1e7c69315ee 0xb5455f4b87885e 0x17f4234851b076e))) (q (q (w 0x2e4c36686cf102a 0x171435a88ab0ec2 0x4a16ac5cb0b9e 0x10045c683e70a7a) (w 0x23f43e988ed080a 0x15c42ba8573122a 0x16ec1238949125e 0x4c00583e88ec3)) (q (w 0x2e8c46a8b8d0a7a 0x2f6430a860f0916 0x18b45208a8f155a 0x1dbc47b4a418ae2) (w 0x18945208abf922a 0x16ec3458691079e 0x11a428d85549483 0x1d4c3b086cd0d9e))))) (q (q (q (q (w 0x2ada2aac6b50b8a 0x241440b87538a4a 0x1d861db89490ae2 0xac1f384010025) (w 0x110450984390c52 0x289c20c82750b5e 0x23e42b8849f09f2 0x295c3eb88f111ba)) (q (w 0x1a2c3468691148e 0x22c32086d89733 0x11a45e3851b00ee 0x22bc41f86cd0d9e) (w 0x2e644b988a3113a 0x63c3b086b50dde 0x15543b083bb12de 0x17140f986b505aa))) (q (q (w 0x42dd85cb0b9e 0x17142e585bb170a 0x19bc2c940778002 0x7ce4e088688117) (w 0x122c24f8ba311a9 0x18b45478aad0c8e 0x290430b8abf0ae2 0x16ec3878625079e)) (q (w 0x23fa16ac6910d16 0x16ec34682d51732 0x1c3c3b7886485ab 0x105429c886d09a6) (w 0x1de43928b250df2 0x1c342f385eb0eba 0x2d945b389750e2a 0x219c234851b16c6)))) (q (q (q (w 0x216c430885f10b2 0x270436686cf0f42 0x172c2dd81f305aa 0x13d435a85c50b9e) (w 0x1eac0fc41f39726 0x7e43a687f883f3 0x1f9c5a587dd0c2e 0x1fcc24f87ed0f22)) (q (w 0x17143fb85cb0fea 0x1f7c2e787eb0b76 0x1de000807703e6 0xfa425b83450d09) (w 0x92c11b8b29155e 0x164c2cc86150c1e 0x10644498ae307de 0x15c444886a1151e))) (q (q (w 0x2ca20f9cacd0d0e 0x191c29e86150c1e 0x2244376862d171a 0x180c0c241f9893e) (w 0x226c44386af0d9a 0x146c290889503f2 0x1ea44a4883d03e6 0x15c4446888f1112)) (q (w 0xd6c14483d4830b 0x61442b80f5110e 0x1dc3f188971132 0x16ec2e585cf0b8a) (w 0x13b452f40018002 0xedc082837080ef 0x7ce276898e830b 0x7e609c84b51361))))))) (q (q (q (q (q (q (w 0xa26400810d10b9 0x91c16ac24b0f09 0xdb41b483450686 0x155628d86ce879f) (w 0x17ac0bc872b0ed1 0x34c312c3a10746 0x15d44a446ef8746 0x161c33084c48df3)) (q (w 0x1cae123892e8e1f 0x1b6a3a6c30304f1 0x2bca3b0c6af0d32 0x1bd224ec325093a) (w 0xf9a3bcc3370672 0x24aa3d5c3490696 0xe324b7c4af0962 0x1b624b9c33f0722))) (q (q (w 0x127c221498f8cbe 0x27060dc813c9363 0x283a520c3ef0875 0x89c1ab4a0f864e) (w 0x2ab635a886e94bf 0x165a557c5710b69 0xe3c4b84abf88e6 0x1c043ab49718686)) (q (w 0x10442d2475787fe 0x2bce08a84dc959b 0x225a592c4a909a5 0x10325a5c857043a) (w 0x19cc5274b8588e6 0x196c3654ba18cfe 0x49e06581269747 0x2e9601580370541)))) (q (q (q (w 0x2e9e01380330541 0x27461ad89d106a9 0x1d8a5d6c21d0b1d 0xeb41a94bb18bfe) (w 0x277c0718354976f 0x2f0638686ff0dea 0xd6c1a980f113bd 0x3b6076835a81e3)) (q (w 0xd4a5e1c65b0b0d 0x1b3a141c3790506 0xa0c1ea4bc58d66 0x1de41be4283865a) (w 0x39407986f4978f 0x1a7408f8ac4979b 0x17fc106892a958b 0xd0c1a2897c979f))) (q (q (w 0x12d40e2813c97a3 0x2f562a084db09ba 0x14e25edc46d0811 0x180c3664bdd8ee2) (w 0xc8c3244bdf8d62 0x2b6e56d84c497c3 0x1baa0c0c1810a2d 0x2f8e31686a1038e)) (q (w 0x2f962a086ed0dd5 0x2aca5e1cbc30d99 0x2f8c5034ab38ba2 0x11dc2044a0795de) (w 0x1d3450c4be78062 0x28f23a6c571144e 0x15dc2d84be98646 0x15dc50c4beb8c52))))) (q (q (q (q (w 0x174406b4bed8c52 0x2fbe109893681af 0x2fc61a986630b15 0x25125f9c0e706a9) (w 0xba42d34bf58cc6 0x13c436f4bf785d6 0x6e45074bf987ea 0x9bc151817502e2)) (q (w 0x6e40b84bfb8726 0xe4c4864bfd82ea 0xe4c098817297ff 0x26d61c989b49803) (w 0x300e1a9865f0d99 0x2ec2602c2230c0e 0x2ec6366851f0a4e 0x197c19889e5126e))) (q (q (w 0xd6c1a980e701ee 0x27944ef8bb0980f 0x147c5e24bb18cbe 0x18142ff87630a3f) (w 0xd540738937118e 0x301c10982271762 0x231e3d48889111e 0x2ec61fa85250b39)) (q (w 0x84c11380e70455 0x15a43894bc59552 0x132433085868e27 0x181c1118bb69813) (w 0x1ac42ff86cc9817 0x303e53a86ca981b 0x207a608c6111335 0x4f2609c83b042a)))) (q (q (q (w 0x1a8c27284db09f6 0xfac1f488090a82 0x30562318013002a 0xfa402386a31265) (w 0x265260bc45d1012 0x13924cac687046e 0x123424786a3145a 0x1a8c5d54a2d8916)) (q (w 0xc041024bab8d7e 0x111c28b4c1985fa 0x16da223c4a70cba 0x16de35385db0832) (w 0x106a407c80f164d 0xfa42da44338866 0x2c9e2b882430462 0xa8252cc34b14b1))) (q (q (w 0xfa260dc29d017a 0x149403b4c1d8692 0x3086015840c983f 0x308e0b7802702e5) (w 0xe32612c07502e5 0xe8a613c34904ea 0x1ca44ba81790d72 0x1bc15247118e22)) (q (w 0x30ae03882a49853 0x1236247848d0dd5 0xaf2616c3b706d1 0x1d3c3b442bd85fa) (w 0xd241a588428e9f 0x30c623a840c985f 0x265a619c3b306d9 0x8fc3c649978686)))))) (q (q (q (q (q (w 0x11d43284c35845e 0x30e612182a4986f 0x30ee34a86230db1 0x1cec2d681f504bd) (w 0x1bfc2ff86210be6 0x159c34a86af12ea 0x17ce137838c8b5b 0xa92384c70909ad)) (q (w 0xa41514c3d8476 0x4141b74c3f853a 0x1241c64c41868a 0x8fc1f54c43808e) (w 0x14a428b4c45845e 0x312625c8684988f 0x24aa625c1c50719 0x299a1f9c3f307f2))) (q (q (w 0x69a1fcc5bf0ace 0x136a533c3b50306 0x1cc1504c4d8d06 0x12c20d40739836) (w 0x2abe2ea8aae8837 0x26ca50dc5e11435 0x1aa455749b38476 0x19a42ca4c4f84de)) (q (w 0xaf41d74c518ce6 0x6241a7801108c2 0x54009878c8313 0x2cd43c64c5391e2) (w 0x315e15b83ae98ab 0x42c62cc23f06dd 0xa9417a827e98b7 0x159c2df8b4098bb)))) (q (q (q (w 0x23c40058c529683 0x2040c1878c98a7 0x317e1da81a90346 0x10724cdc2351335) (w 0x12c20f441d8096 0x1f0e02587c2883f 0x2f42459c4771165 0x12c2194bd18682)) (q (w 0x22464488b288867 0x2e02585c5771615 0x175c5f64b298212 0x29663558a589703) (w 0x27d24a7c94f14ad 0x185455d49f589d6 0x6161a281849577 0x296a1e7c687079d))) (q (q (w 0x1aac5274a5b8ae2 0x2f963518be4949f 0x26ca528c5bf14a1 0x1b140c449b38642) (w 0x266e309899a8313 0x15520fdc33b03f5 0x174c3a64bed8d66 0x2fa630c8be88e9b)) (q (w 0x2c9a562c4e91589 0x13f45014b278baa 0x286e50d8a2a9407 0x6fa4cccc431331) (w 0xe4c55341bf8f32 0x1dee406877a9457 0x25ba553c03f16bd 0x444b8496f87c6))))) (q (q (q (q (w 0x1a5e34b86d692e3 0x25a236bc3b71705 0x1a7c4844969890a 0x111e32b84469213) (w 0x2fea1f9c3df07e5 0x123c2d946578bb2 0x12c2d94b5f8916 0x1afc4484b838092)) (q (w 0x280a5fdc6c10d7a 0x3c5154a038d56 0xf8e1f18aa69457 0x5aa4b8c00f12e1) (w 0x19fc0454aa780d6 0x2a860c38aa08117 0xadc30886290bf5 0x318e318864898c3))) (q (q (w 0x2a8a632c6991175 0x319e1a68579045a 0x24da385c70b03b1 0x30ca634c21b0416) (w 0x11743634c338212 0xf42363cb7308be 0x31ae625820505fa 0xb6256cc4b515b1)) (q (w 0x183c2ca4c6d8562 0x230e36188c298df 0x2542638c5c50521 0x181c3684c73865e) (w 0x25604a87868da3 0xdc23c3c08105c5 0x13c46044c75846e 0x31e62e48c7787ea)))) (q (q (q (w 0x31ee307862b0c99 0x192263ec5fd13f5 0x2f5a238c64f08e2 0x3d42634c7f81e6) (w 0xd5e1d683569903 0x27521d6c5e10811 0xed40c386c51502 0x2a0607b89de93ab)) (q (w 0x93a641c61b0029 0x17ea127c2df0c32 0xf4c60c830505ae 0x230c36181c113c6) (w 0x1ec00a89d70af6 0x27541da834d0106 0xb5e159800f0012 0x22a22bdc32d14d1))) (q (q (w 0x184c6414c8587aa 0x321e11a82e11907 0x3c5528321139d 0x2a961348c66939f) (w 0x49a141c6930505 0x49e07e80eb13fe 0x27fe331865506f1 0x319e254811f09ad)) (q (w 0xdda644c4790349 0x21aa1bbc37f0cb2 0x29321bfc901043a 0x184400a4a4d860e) (w 0x322e007800913aa 0x5fc645870305bd 0xacc16b80151186 0xed4007800913aa)))))))) (q (q (q (q (q (q (q (w 0x9f617a827c85bf 0x22ac4568a2110e1 0xb5c643820707aa 0xed400489d50566) (w 0xb82461c00f060e 0xb5c4618a218c32 0x230e16f83b50566 0xed415982d70de1)) (q (w 0x1bc2461c8c305be 0xacc3784c8b8e06 0xc1c1ea88228de3 0xb5c16f88c30de2) (w 0x5fc64448c3876a 0x230c11689cf05c2 0xacc16b86f10182 0x1bc616f83b5001e))) (q (q (w 0xb7c37883bf1915 0xed400782b305ae 0x230e1198a208de3 0x3040d2852b1909) (w 0x322c127817f060e 0xacc16b82df1186 0xed4007800913aa 0x292127c6f1154a)) (q (w 0x23c216bcc4b077a 0xcd458f42df93f6 0xce408c837c8de3 0x23c437688e49187) (w 0xc1c32789cf93f6 0x177c244848f07aa 0xf4a4eacb2b105a 0x1a9424643d38daa)))) (q (q (q (w 0x2a961c7836a9443 0x275258fc38f1685 0x114430e88a50bfa 0x25d2424c84908b6) (w 0x32c1be49d58626 0x273e2fe89ce9687 0x234c2ec8a5111d9 0x123c244864f0bc6)) (q (w 0x20b42fe89cf0646 0x20b6424861711d2 0x1abc44883c111e1 0x116422d84510d6a) (w 0x81222cc6cd08a3 0x253443d445b8cda 0x1a3c366865f08a2 0x15e422c827888a3))) (q (q (w 0x11444768a8f16be 0x122c0518c7d11e2 0x28e41682810bfa 0x2f5222cc25b0de1) (w 0x45427248498d46 0x1876161861c91a7 0x28b433c83890b71 0x23b443d88e11442)) (q (w 0x1a3c349869111e2 0x122c247868b0d1a 0x123435686cc8917 0x23b216fc2df0d42) (w 0x18e42fe82df08a2 0x2802051c82d0146 0xb417142df8c0e 0x8ec3c344518476))))) (q (q (q (q (w 0x1e1e12d8376891b 0x1932416c3f50b39 0x123c376887b924a 0x157a051c0a30912) (w 0x1bb447844898392 0x25d2245c68d0916 0x11a42838b590162 0x2adc1eb85e705d6)) (q (w 0xf5436d86d913f6 0x11fc05188f10d5e 0x2a2a051c8b70f7e 0x28a23fc687048e) (w 0x28e45288e50916 0x122e19f839106d9 0xdba247c12d0719 0x12223dfc33f0722))) (q (q (w 0x80413c44898a32 0x2296084848a8403 0xd5a45bca8106b5 0x1a1c52e4357843a) (w 0x239629386d291c3 0xe9a452c3b71149 0x2040d348e98556 0x7b449d41a7821a)) (q (w 0x23c620884d291db 0xe00187370451 0xe3239bc0090581 0x103c214493b868e) (w 0x5e44c5812a929b 0x12cc550498b81a6 0x1b0c63049cf8a52 0x286c0394a218aee)))) (q (q (q (w 0x1ce2ea8571164e 0x18c20184970885 0x100e051891280c7 0x278a052c0a30149) (w 0x28c4df44978146 0x259605189649227 0x26624dfc0a313dd 0x28c38149998146)) (q (w 0x275e05189d68e07 0x3024f1c0a3159d 0x28c00a40c18146 0x27be0518b32802b) (w 0x4a515c0a31455 0x28c00540138146 0x1b5e05186d68017 0x195a507c0a3141d))) (q (q (w 0x28c50346578146 0x28b60518c14940f 0x320a52ec0a3190d 0x28c1274a818146) (w 0x28e05182d6849f 0x21f216bc5fd0b29 0x1a7c47b4acf8d36 0x1a745674b339106)) (q (w 0x18b42d84acf9666 0x23f434e887e9667 0xb5e10382d696bf 0x1dda5eac6310149) (w 0x175c3a34c15802a 0x31862eb8a8e8e8f 0x320e31685d70c8d 0x321620d8ab311ed)))))) (q (q (q (q (q (w 0x3214643c94511e9 0x13e45724c898cb2 0x322e3168be495cb 0x4c00a800b0f65) (w 0x1a4432c8c86991b 0x324632c8944991f 0x2c00980151011 0x325627c85609927)) (q (w 0x307264bc4b30a2d 0x12d43424c1d8696 0x9bc60e8aae9933 0x16d461f8c1c9937) (w 0x1b3264ec68104de 0x194c32c835305ae 0x1a3c34888f685af 0x6ce0d9898a993f))) (q (q (w 0x262e2ea85711665 0x328631985770b71 0x16ca37bc6f717c9 0x106c651c5d90c5a) (w 0x16e43e185b0994b 0x18b42ec86f68f87 0x329e29d8c528def 0xa6a55ac5e71569)) (q (w 0x308c0b880c10066 0x175450d4ca980ca 0x2e9c060816a9957 0xe4c137838d193a) (w 0x78c0ba4c9d80ca 0x32be03680a4995b 0x278a036c06d1959 0x19542c54cad9886)))) (q (q (q (w 0x32ce10e83f51963 0xd4c00f80eb1795 0x26f25e5c65906aa 0x31432449bd84ce) (w 0x78c26840c58c8e 0x7a42b044d1864a 0x137420e89e3093e 0x32d609a84fb0a82)) (q (w 0x137a65bca0f1219 0x28b265cc67b0dce 0x4cc1e54a2d8016 0x4c00a878e9977) (w 0x78c0524cbd8016 0x330600987e8997f 0x2e6a661c4010b31 0x151c3754b9b820e))) (q (q (w 0x17645f045478d7e 0x3316239852c97c3 0x2abe5578c1d0719 0x29641c683490f19) (w 0x9bc64e8aae998f 0x130c4a64aaf8726 0x5b43678a4f009a 0xd5416b80e10cde)) (q (w 0x4d4329865909e2 0x1fe434888f914ae 0x2e642e7868d1396 0x1744557883711fe) (w 0x4d43eb868b0ae2 0x1fe434888f914ae 0x125a5ccc68d1396 0x32444814cc989a2))))) (q (q (q (q (w 0x331a5ccc68d1732 0xe4c13785d9193a 0x23fa648c1350fae 0x324441b8b9909f6) (w 0x272c3fc8a570d16 0x2e66346869111f2 0x2ae2648c68d11fd 0x32440f2881901f6)) (q (w 0x1a344e587f91732 0x2e664e587f29573 0x2f942d883891971 0x15c45cc862d0ba2) (w 0x1a443f88ab90d16 0x2e664e586930fc2 0x2c3c648c65906a5 0x2c3e14089cb1732))) (q (q (w 0x2e6632584910849 0x2a64ec69111e5 0x15341f580a500c6 0x12cc024827704ea) (w 0x174c5138b011616 0x4d420c8a0303f2 0x15343818b9880c7 0x137c42684c30bfa)) (q (w 0x19bc4aa86cf0d9a 0x2acc16b8b83081e 0x173c1aa862d0ba2 0x4d40318b0511ae) (w 0x2ae432986590d16 0x21fc64e8571161e 0x7e664780638d26 0x2a3a16bc9451101)))) (q (q (q (w 0x235c3f785d71742 0x23ec10e8cb107ea 0xa0455c86911612 0x21fc0fc8063161e) (w 0x4044e940638d26 0x101421883e9025a 0x2c2c3098bd90b2e 0x1c9a0fcc5d30c66)) (q (w 0x14ac649454d83ca 0x1a440fc854d0a52 0x8544258c8515ee 0x2ae43478c91040e) (w 0x1a4432c8ac11022 0x7e63488659190e 0x15364c6867b1915 0x2ae40fc8541026a))) (q (q (w 0x22c2008b468e4f 0x174c50984db1616 0x2a02045c5410832 0x10643a6808b1426) (w 0x1af435f80148117 0x130c20b84288e9b 0x1c04367804d0eba 0x79407080eb02ea)) (q (w 0x2b04278880106aa 0x82c04588770b9e 0xe5c6488c130436 0x196439387a510e6) (w 0x1a4434783510ca6 0x2c3c03181f90502 0x22e34586931572 0x1964045872705ad))))))) (q (q (q (q (q (q (w 0x18e0318b0f0d26 0x3222045c5cf1965 0x272c3f88c9d09fe 0x18c55c86910d1e) (w 0x13f404588d683f3 0x22e4e587f311f6 0x18c55c87470a05 0x124a16bc57103f2)) (q (w 0x130c20b8425015e 0x1b3c3ac876d08d2 0x173c1aa8bcb0d9a 0x23043e488d7072f) (w 0x194c32c82d709fa 0x18c27386910d1e 0x7e4031808b03f2 0x1e441cb87ea8117))) (q (q (w 0x22c27d84f90fce 0x196403184e703f2 0x1a4434789cb0ca6 0x2c00a8cc080c7) (w 0x7e601a85988117 0x26d416bc2071269 0x326a1cbc0710bb6 0x19c4340826f1956)) (q (w 0x1c9e2dd8b328a07 0x32c44d982231099 0x23ec00283f513c6 0x9bc55c88d7002e) (w 0xe5c65247478726 0x1fc455c83c11126 0x18c417826f1396 0x2bc02d43978d22)))) (q (q (q (w 0x18c418475d8852 0x2ae4345898a931b 0x17f401282dc9317 0xd4c36682c1040e) (w 0x1f741e083c7064e 0x1fac2e48c0b13c6 0x2fac2db8b8317b2 0x262c3fa862d0bb2)) (q (w 0x272c32986590d16 0x263413783971572 0x280c3938746804b 0x1a0434183490a06) (w 0x4d41c98a59071a 0xe5c55c868b004a 0x1a4c43f898d04de 0x140e0c180de804b))) (q (q (w 0x4d42a084fb0a99 0x1a444e587db105e 0x153601280631572 0x15341cb826f0ded) (w 0xe5e3458ab9004a 0x19ec1808a170149 0x1bb464586f71246 0x13ec2a0862d0bb2)) (q (w 0x1f8440f87a70a9b 0x18c012839715ee 0x1a4c4e5868b1572 0x12c3768cb4804b) (w 0x220c09a854109ba 0x1fdc64f84fb0d26 0x1a3c47e8a471396 0x8bc6354025804a))))) (q (q (q (q (w 0xe3c137833f0af2 0xe5e5df86ee80c7 0x214c11982450f19 0x16de1038291061e) (w 0x59e0b381e31331 0x196608081071011 0x1aa41a38c43092d 0x312c0af8cb68ddf)) (q (w 0x17642da8681071a 0x57e1c9826f0d52 0x6ec0b5802900e9 0x2a5438b46f78132) (w 0x309a38bc0ff16a2 0x3f41ad47278d52 0xd4a10dc21b0e8f 0x2af43e248b7916e))) (q (q (w 0x2fca4c5c03f0086 0x75437f498d8666 0x56c0b349b3839a 0x272e083882682cf) (w 0x1b620afc41b02bd 0x1bdc1b74a038d5e 0x285e508816a9427 0x1da40e681d50e29)) (q (w 0x291e28f8bdf14c6 0x298e081810b1085 0x2a5611b824b1085 0x340c18af50149) (w 0x2bd60228cae9573 0x67a585c4111015 0xc543854b0f83ba 0x16825c1c3d507ae)))) (q (q (q (w 0x1c0c1714b998d62 0x25ca5dfc6171743 0x8dc00b4b45968a 0x77465f4bcb8496) (w 0x1ac0f1816a97b3 0x304e208842897e7 0x292613c221126d 0x41c5f9816b03ba)) (q (w 0x42c1b741dd80ca 0x8bc11f8808990b 0x904343836e990f 0x8bc11f88429913) (w 0x41c0808016991f 0x2c4185870a9923 0xa6a64dc3d707aa 0x8fc00b4c9d941e))) (q (q (w 0x9ac14d4c9f845e 0x285e1c98a16994b 0xa6c18d83210149 0x30745274cab845a) (w 0x2ec4cc4c1d8d06 0x4d405dc17102de 0x29c4b44caf8d56 0x32ce5c988129963)) (q (w 0x162a587c17f161d 0xa9c1024cb597ea 0x40c08583e89973 0x33062518440997f) (w 0x331e096810102e1 0x27404f893b07a1 0x266249dc0470092 0x1eac09681730186)))))) (q (q (q (q (q (w 0x110421f84051346 0x1c41c985e1137a 0x332e2f18cc09347 0x1aa42ea8b271369) (w 0x4b40b849b584de 0x42c5904ccd8206 0x333e12085df06de 0x26f4202804907cd)) (q (w 0x10fc4c9839312ee 0x2e6a668c393199a 0xd525cdc4050492 0x1b3a669c33301d6) (w 0x12d42814cd58d5a 0x1a1c54a83708a07 0x92c11b878a952b 0x213c1fa884499af))) (q (q (w 0xe42898cc499b3 0x144e04081a9033e 0xde2662c3fd0b15 0x81c2c54cdb8ef2) (w 0xd3c097850299bb 0xfc02083768a07 0xc540ea83d899bf 0x338e12d83f899c3)) (q (w 0x3132281c1010a05 0x19c5cd4c4d8cee 0x8dc12587b29737 0x339e122878e99cb) (w 0x3312674c24506e1 0xdc21f4cc5843e 0x2cac42549939326 0x271e11989c699d7)))) (q (q (q (w 0x2bca4c7c98f06f1 0x17142d5895f081e 0x315c009495f84b6 0x30ca1a7c34f0306) (w 0x4cc26e4af38682 0x2d3e0858b4e9867 0xe20c5c1c10315 0x3844984ced80ce)) (q (w 0x62e0c583ae99df 0x20c16988b90a59 0x4a2169c19f0346 0x83c1a9452d8e3e) (w 0xc6c636420f93be 0x16d4026894c9173 0x121436e494d8542 0x3ac0d646dd890e))) (q (q (w 0xe54120836a835b 0x297e07e8a5e98db 0xda2678c23906d1 0x2ff40524cf381c2) (w 0xdba036c10900da 0x5c67ac3450206 0xbac5ac870a99ef 0x1b641ea83d70162)) (q (w 0x238c0a1875319f3 0x33ee45486af0f92 0x267405882e911d9 0x1e32476c3d507ae) (w 0x23fa4cec1030216 0x17a43664cfb99f6 0x22ec06588ec99fb 0x42461648bb803e))))) (q (q (q (q (w 0x986310826091db 0x188625584ad02f1 0x2aa41aa851b1715 0x30b602781509717) (w 0x33fe24b832512ad 0x11a42f3851b1195 0x2e2e5ef8b8a9197 0x192a4eacbdf13a9)) (q (w 0x170c20b4d018bba 0xdb2213c427085a 0x3272216c33f071e 0x2ef41b64c9d9896) (w 0x340e19f838f132e 0x1b2a682c6050d95 0x1a1c4ed4d078bfe 0x12d409c84de93b7))) (q (q (w 0x342630b86508273 0x30b2685c249177d 0xcec3884c2d81e6 0xdaa388c799037e) (w 0x2ca2686c3b1048e 0x1b1a687c36d132a 0xdb459a80330466 0x2782363c3b706d6)) (q (w 0x232c36649e1846e 0x2adc5b38b6516c6 0x33ec3f986af0db2 0x75c38648cb8daa) (w 0x2c417587489a23 0x1b645b383d507ae 0x1fcc3e488e30d5e 0x232e36a88cb19f6)))) (q (q (q (w 0x27525b3c68711f5 0xf541eb830b039e 0x2adc290851b1a27 0x1fcc46087c911c6) (w 0x232e46586d519f6 0x275268acb4907ad 0x8cc3c54d178616 0x1e1268cc81b048a)) (q (w 0x346411c822f047e 0x9c01a89b09a33 0x335e1208cd69363 0x346e41083b30ff5) (w 0x12a4478c4e911e1 0xf841f285a49a3b 0x348611c88ec9a3f 0x2c52691c815109e))) (q (q (w 0x2bc2d64d2589f6 0x104429985350c0a 0x201c40883f514a2 0x23b44254533902a) (w 0xfd44bf89af040e 0x15d466745ad91ea 0x2c5446a4ccf8f2e 0x178c4c04d27883a)) (q (w 0x26bc69088449303 0xfaa694c8d91016 0x24ec4d3810b0206 0x1aac09a8caf149e) (w 0x32fa695c33f09f6 0x4d46578d2b134e 0x32fe19f84fb0d56 0x13fc03885e119a1)))))))))) (q (q (w 0x34b613b83d09a57 0x205c4d78d2110a1 0x34be357890112ce 0x34c62dc840f09ad) (w 0x272a565c4ff1595 0x2a5c37749cb8202 0x293e3378a4e8ddf 0x2cb25d2cc5d1749)) (w 0x4240ba4b2d8d4e 0x4d420f4c5d83ca 0x13fc038898102e2 0x57e27d815e9303)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,8117405154332609019945),(1,1338767792904755849467804898082820),(5,128657491853445),(9,128657491853459),(10,128657491853475),(11,123156175143044),(14,468400752277372933),(18,974901),(42,3246955737339543060497),(45,9740061028098951421956),(46,9740205143287027277828),(49,628947897418113011544965324963),(54,4381498181901819741783397713903750),(57,40878710350326970631920519491712385170),(58,900812294115631236),(59,50583373553684),(69,1053962173263577112),(71,4501537034272000925731),(74,13540261456164526620678),(81,609123023399700154888886550662),(82,95668115996806),(87,3837319124235667931153),(93,609131788111892360949530804372),(96,11879587974),(98,1153052362330144913),(107,127008962420909),(118,29139474292761),(120,14647012061240264695814),(136,11610357813),(139,5905817620),(145,8449410519962276364451),(147,1338772747384774692662241008984070),(148,10256777031044749778962),(149,10256777044239291965458),(156,9076798002144061350035),(158,819742003801809042),(159,609131183648982553635815882901),(160,117659959255191),(164,5905817625),(175,571996308233986758426548707462),(177,70124191552762045392953493),(178,1825580282690812405835944039596036),(179,74356944617484283339317401),(189,66497856833787026402869393),(192,75566055071195379098968221),(194,9002826354621578190995),(196,986391685037916307),(197,619035913036677177452637946002),(198,4462669911486872444990746554245260),(211,66497856869822970247463045),(214,48383075459091),(217,3320801272524366372887),(222,1004400035360940166),(223,415961757322706005379592093700),(225,1004422576154566802),(237,499956736397221924),(238,455614528965879823710009999493),(249,47833319415828),(252,73753035317191151377883269),(253,3800295016303744548899),(255,584378427639960483573290868876),(256,819750801170038951),(263,119988322805685196861521924),(269,3557105669),(277,1215534907998890583072978362745919069040459780),(295,102815948365981),(303,10846928735012546469922),(304,727947130590235460932083179554),(305,10847144912193109418018),(306,70124191579785292424700040),(316,819750800968704162),(317,1035923583082487970),(318,1035927981732987047),(319,1035927981531652258),(321,35737819324457),(324,55012803243485373355442204),(340,1346637318593495086),(350,128654404575394),(357,9003074083389556687011),(358,604186074244150467317208473732),(360,8523710556),(361,304924241412300781796745722934886331891844),(362,69217681669002059599462444),(363,11073445941),(367,56631627194404),(380,1076457628526428294),(423,619035913626977496358974627987),(427,3984965149811403989012),(436,846777897163456660),(441,56628540227625),(443,3691298838),(447,8486529193584326156325),(459,20272937941219549022912571888621551639),(460,434205),(470,8597214174826726760580),(486,17047175350),(487,8449455563656137965612),(489,100067236364415),(494,89070240825411),(497,3062402729309374701572),(499,887298196832829572),(500,109412279795844),(501,950348591616016516),(502,1022406185653944452),(505,2150185509078721673959301611405318),(508,4353895527688249614374),(511,11953940561512800755716),(513,1013405584475791494),(515,125358017413317),(516,112163609419908),(517,125357748953220),(518,125358017388676),(521,179226167279687),(522,179227241021511),(523,179227241136199),(525,14362935495),(526,15436677319),(527,15436792007),(531,98530701312902803938115592),(534,9002857885317668872340),(537,119311374540937),(547,9224362949179656364115),(551,14942340130748496445506),(552,71333560125763489614700677),(553,923326993851793540),(556,572013781484757033),(557,9039706330320982016163),(558,986377388634980484),(559,1058434982672908420),(561,128657491853447),(562,48384015179796),(565,807172572763133262769930436646),(568,1153052362061488304),(575,1031427131153162388),(580,9445746397715198877729),(581,9002857885317668741268),(582,71333560125763489614766213),(583,74355727132375418844422291),(585,184723389906960),(587,102816619298950),(590,1153052360249286801),(604,119861130453138),(607,468429892154064917),(608,5973172277),(616,905318643394617489),(622,999917878962077846),(625,1044961020786090153),(641,968376734759198867),(647,9076793500193768792262),(648,131400163344502),(649,4543725268964838428998696873033861),(655,745501),(662,14647102120587623063570),(665,1397796081332146914064744753759192633449601103838920802310),(667,1576312102422495262),(668,1576329145188302878),(675,9445881518900173824215),(678,631423777496859430071611629702),(679,14831583285),(680,109962438172777),(682,999515),(701,47832447229977),(702,1053968771944571042),(715,1062977070777794724),(718,6174736452),(720,269902968788186869195566759980),(726,37887338771141927978553488776486371401),(729,1071984270166769830),(731,5152180223495322671225823971057672),(736,463926291654434857),(758,3557007385),(760,2028404381750012634529708617285636),(761,74357461130824696754151574),(764,131403183644834),(774,1153061708850094302),(782,1067481769849749549),(784,1270060726664527899),(786,166075907614470545595699788911587885285394),(787,1648386740300103726),(794,1144045712696983726),(800,33551602663466231138893870),(811,571993586896374400416123781254),(812,7895936133009253769302),(843,572024230268092503),(867,42207978943104538286714888120928804998),(872,67076988043309),(875,584378428746742609997659922589),(878,1040463),(879,48383075459092),(887,38385920973924228040186737512083038356),(888,69822948237350),(889,14352044320389790793794),(890,14499438098204019703812),(891,495231632500703573028054941844),(892,1044961019779457187),(893,14794586003383372529668),(894,14794766178158820032578),(895,14610172612439680614406),(896,15089733908562725355524),(897,97318390186118),(899,3350793),(900,292185285143085369019565654038),(901,193132549993065123368197554182),(902,14462598659850004201478),(903,3984965149814021619780),(904,15346770831689142003257941821977427638911552847876),(905,2048768509300306193827614299308036),(906,15089787958356128956422),(907,91302018008589070658852940215855747113961104095625220),(908,3252501),(911,3252503),(912,328785314866995220),(913,14499618272979467206722),(914,3219739),(915,1040432681274597526),(917,1044961020786155693),(918,29620711947609596695445539),(920,2498849),(921,531457195313979417),(923,1053944579064422533),(925,3252519),(926,3350823),(927,3252551),(928,549474892626935839),(929,17614096474918247351157474233877225490),(931,3557064709),(932,193133457167108237248782532614),(934,140204578537635),(935,11252991316006586122306),(936,89070240825351),(937,1040413),(938,3252549),(939,2028429149014349121198275170451460),(941,89070240825423),(942,5354813653491273922465216791248900),(943,3557179417),(944,8523595831),(945,14610298737421724516418),(946,3837138964855463813125),(947,463041867043928677747883294852),(948,15053020595190753755202),(951,77380661308244735919988896),(955,900808995714924616),(956,14499438109751106387972),(957,386269332112014665571836854288),(958,531457195314110505),(960,486445941139251236),(961,486444289992499236),(962,774708206148550700),(963,56628540153878),(965,756693807639068712),(966,1144003375592931454),(967,1026909785281298532),(971,729668911339962396),(981,887309743919513732),(985,1035916984536039526),(987,126456052408487),(991,9002835366218879410324),(993,74357719596934553090203814),(1012,729666712316706840),(1015,1040454672580264008),(1028,963859390498111574),(1031,1053962173263609884),(1043,810737003167514676),(1046,55531511939145),(1057,89070240825408),(1060,77077323008161509486805144),(1070,819744202422255670),(1073,1053962173263806516),(1082,51682885427225),(1085,1153052362329948225),(1093,8634089657920746111004),(1096,1053962173263855674),(1103,8043699253277296517184),(1106,9002835366219483422873),(1113,108312365498509),(1115,14647012061240264728582),(1116,56826413392396192471875724),(1117,19607695129204326215243715266788630534),(1119,8412471988114417819676),(1121,531454995149824019),(1123,837725059920863261),(1125,123153826103361),(1127,62870636635070970534658181),(1129,9076798001593970114583),(1136,8449455562006669402260),(1138,7248388125),(1140,6044460151296494579917000215379994),(1142,6789217065776431997081),(1144,4353895523839958990921),(1155,123159665246297),(1156,423386749323370518),(1157,454914145805549641),(1158,8523224525002375504008),(1159,7379512873936181411912),(1160,900820541996081253),(1161,619026846056096037842839535750),(1162,126457260343401),(1163,71333523232275341390340236),(1164,797231703320223888),(1165,4787225616040715379506563222184076),(1166,193133457167108237248983973894),(1167,884795),(1168,109963645911112),(1169,9445804950009054306449),(1170,1450049),(1171,1941626),(1172,73751153519580715926364308),(1173,2150158270771006118228631549427716),(1174,12483739793),(1175,1044961020786090148),(1176,3691421716),(1177,9076798003793328914582),(1178,3959857188),(1179,14647012050793696116740),(1180,1148527860974526515),(1181,1144049557631852679),(1182,1026915284316102803),(1183,486445391383207977),(1184,9445746397716004733073),(1185,3959857172),(1186,55528894382121),(1187,8560118005452541993105),(1188,1044961022799421613),(1189,108307801587732),(1190,2743307479841811935775876164741025327001182276),(1191,1144006124372000887),(1192,55528894382125),(1193,3837377679277832085574),(1194,29140413947945),(1195,71333523232275341860118673),(1196,1810540),(1197,1941725),(1198,1049448671051579432),(1199,549710667369599468961834393641),(1200,5838708756),(1201,633895425966095133300089233584),(1202,1013405584475758726),(1203,999453),(1204,2576128491667288936085706539925510),(1205,35667370430758769427669033),(1206,9224371956933029675167),(1207,262469585527588075253608267780),(1208,74356833937021490886369432),(1209,9076622342513851834518),(1210,2150158270771006118235229424582662),(1211,8449514108801221181593),(1212,833265447134036008),(1213,1049449226176331828),(1214,837758600931737658),(1215,56631627382820),(1216,569520427565048129924006879380),(1217,833258850064269364),(1218,8412530542063915925548),(1219,97318120980524),(1220,9002857885867424555155),(1221,117655663738887),(1222,3557007379),(1223,572022031244517414),(1224,5839028244),(1225,70126110225834137408020616),(1226,1031427681110368419),(1227,9002857885867424686243),(1228,74355727132375418508853392),(1229,8671001142324062691491),(1230,9371761230047717007486),(1231,3691421734),(1232,6174728212),(1233,4990039804325714370577877165088902),(1234,3837386668332527419400),(1235,9076626847213192241302),(1236,1026877344453230628),(1237,753723),(1238,8188108845),(1239,8523653165),(1240,8560302678878136213637),(1241,119686534126683053747314694),(1242,69823915515782244624121992),(1243,8560118012050081652872),(1244,73751411787513495148585108),(1245,9003074085041173471428),(1246,70126146975197199200444552),(1247,6899906537417474154630),(1248,819743653069250706),(1249,1031425481348817032),(1250,8560118008751278309512),(1251,71333560175307484032245923),(1252,8560118009301034098824),(1253,6641557535997004259380),(1254,6778748973),(1255,8302034752697527656605),(1256,14647012061240600199174),(1257,68009493651589786521206920),(1258,14955397168716224046159771735574167558),(1259,140200283078790),(1260,73752924434039987816964244),(1261,8449455562006669369492),(1262,67074169167898),(1263,14647012061241271173124),(1264,9003074085041038860451),(1265,140200014643334),(1266,753715),(1267,9076798002144061079635),(1268,69822948237334),(1269,5906014237),(1270,9445881511201578803369),(1271,609137229680181815514833797252),(1272,69822948196394),(1273,40136738250777),(1274,6308945942),(1275,499958389490360388),(1276,4362215433),(1277,1040492),(1278,7416383839136319111304),(1279,6644228134),(1280,59380540940324),(1281,8523792494),(1282,7416383839136856023180),(1283,633902378359527612239668691078),(1284,77078097843478997297979561),(1285,9039949558238112309417),(1286,1099007517265797316),(1287,97318121750662),(1288,1318977),(1289,40545510808977309375805990321282793620),(1290,1108014716520554694),(1291,55314591935999414864248897),(1292,8781695141208057897161),(1293,604184865318429923084078465157),(1294,3557064729),(1295,3800358072196287201288),(1296,129208119943341),(1297,59380608049188),(1298,100063477383175),(1299,1040457422434017446),(1300,74356870835014338048475289),(1301,6899906537418279641241),(1302,631420150498008126055739801686),(1303,486445941139406884),(1304,73753035317191153861034117),(1305,328785314464317460),(1306,119859250946199),(1307,128655344099495),(1308,35667149065323534627561513),(1309,486447590608248900),(1310,71334187369106840803901597),(1311,9445795929614049476777),(1312,7969930299079226622021),(1313,396361851749179417),(1314,73753182900152593737392292),(1315,1582216135920475978430958513922054),(1316,328785314934104084),(1317,3837377679277026476052),(1318,797228950245154852),(1319,9039877491847981359257),(1320,59380540940361),(1321,50583441170500),(1322,4362313753),(1323,17047142519),(1324,968375087236694163),(1325,1099008066954502308),(1326,69219046800125506727731340),(1327,55528894382085),(1328,1053944579265757355),(1329,815240603264786496),(1330,6174736404),(1331,66497819940297229112336524),(1332,47832447205401),(1333,4353927054535982620710),(1334,50583440891924),(1335,539807145985594446414204797064),(1336,1582191373794443236556237485244420),(1337,3691421732),(1338,67626139844628),(1339,255045572327589054522597621764),(1340,454911946379567124),(1341,55531176271892),(1342,7248511027),(1343,905324691513983121),(1344,1067479020399337635),(1345,1144008871808704613),(1346,6778478637),(1347,531454996156563478),(1348,1941596),(1349,9002853380617992962196),(1350,50583440891933),(1351,1148545463832297670),(1352,3246874668697624141832),(1353,531454995955327023),(1354,69217939963958634065576000),(1355,66497856833785376866992273),(1356,8523792478),(1357,1148552610657673382),(1358,67103352950441143751065734),(1359,66497856896837421186056339),(1360,8191345281055680061597),(1361,68311208692245968312369315),(1362,73751411796522344006361252),(1363,55616823422429918951276689),(1364,6174449684),(1365,6174449689),(1366,102266796204086),(1367,4990047236500454856520821634154630),(1368,837765198806908986),(1369,140203236565190),(1370,33551713343930673396203569),(1371,1040476),(1372,3813556047655863219273580453986451),(1373,1099004218328064201),(1374,531473140380385302),(1375,8707908163813372436644),(1376,3557179421),(1377,62870636635070971071570060),(1378,463918595274367001),(1379,65289927187904618030112904),(1380,30575489467444036638753360534628352070),(1381,77379554490079065412935825),(1382,35667370430758769427931209),(1383,126458199982199),(1384,55617339931263982684496008),(1385,1810559),(1386,12949965645805820968966),(1387,91817140215858),(1388,9076798002144061104275),(1389,59379802636356),(1390,38387748591718325020901382),(1391,3691397142),(1392,10133889077),(1393,6174728260),(1394,74357461315493724436447433),(1395,3691421725),(1396,9445881512850846253229),(1397,121510666272797),(1398,50583373783069),(1399,9445881510651823202480),(1400,8301940138067320078360),(1401,9002853382267797217433),(1402,905319193217540233),(1403,14362787959),(1404,15034138713),(1405,56628540252201),(1406,531454995955261475),(1407,9408902454662380519569),(1408,8523395679932774949014),(1409,9408852908468805566609),(1410,15034024025),(1411,56523776100114064710279313),(1412,125359359328361),(1413,7379400247656378327068),(1414,1153052361323290800),(1415,56826413320329801267052684),(1416,65289410679062857581273236),(1417,1810491),(1418,8191327264457341984921),(1419,3959857181),(1420,1810554),(1421,14362542169),(1422,300845505733192607123278528083850012336273),(1423,9002857885317668872356),(1424,73753035317191153793925252),(1425,3837170490052855488520),(1426,531476438982516806),(1427,74357461333478982599090322),(1428,815240603533221912),(1429,4362444841),(1430,71939646596774211337511113),(1431,2150098839976533167854894152990724),(1432,2251510887994791519974630409420804),(1433,9408947490659057287334),(1434,9002857885867424587923),(1435,9002857885867424719011),(1436,128657491853376),(1437,29140078370836),(1438,4353900032388328112166),(1439,218259903807559),(1440,56631627423780),(1441,4353679326865300561939),(1442,609136019315358511308014297238),(1443,1053962173263822902),(1444,1008892082800304153),(1445,8412553066102185599013),(1446,1053962173263708200),(1447,6936804533563640979589),(1448,302093036734689081968336068629),(1449,67078128689202),(1450,69827176611919),(1451,193137990638882247014594248710),(1452,572024230804463647),(1453,38387748600715076633305108),(1454,1744450650320982405170890815881220),(1455,126458871070839),(1456,52232909946900),(1457,35736879570961),(1458,4362461225),(1459,134705208270948),(1460,5906128916),(1461,12913148741945569558548),(1462,1040478),(1463,490942942824472596),(1464,56628808704041),(1465,619044377583409274917980520580),(1466,73751411787507996986376340),(1467,549504032302317587),(1468,4353900032386247475235),(1469,819722210310119483),(1470,3837251552646923583513),(1471,1008905833407086636),(1472,129208120172745),(1473,193138292870373179468906954758),(1474,125359158239364),(1475,77380034168492421826535621),(1476,486445941138989091),(1477,193141618154300934088848097284),(1478,9445746397716005068960),(1479,9445746397716005101728),(1480,9003074083391569952837),(1481,483357),(1482,71334740861516989100040349),(1483,549504032302391315),(1484,304566196582542227864623267884),(1485,8449514104402369257605),(1486,123314971896093960961482772),(1487,50583642505284),(1488,71333560112247742191992966),(1489,7248568412),(1490,38552277319775392979926055206345834629),(1491,8560118005452541960325),(1492,980472087565787576298069237766),(1493,9408938480160462266546),(1494,3984965149812410720297),(1495,564532698138107373520033136656),(1496,55531243380765),(1497,425883413369146834369548369936),(1498,17614096578915487738135293733546131472),(1499,486445941139087396),(1500,6174736451),(1501,31435318297265438485454873),(1502,1008905833206161436),(1503,69217939927922141136257158),(1504,12961311729172318836749695477174288388),(1505,59380608049220),(1506,9957661981301662436909773011700297789901233168390),(1507,973056536625205464232729034756),(1508,1008910232526880796),(1509,1031447472118210706),(1510,14499438098204489588742),(1511,148379895306585960579731324446134734209028),(1512,99517815881786),(1513,549471593823551514),(1514,1148549307223376006),(1515,3837377679275214405637),(1516,783714856385847430),(1517,114912388489348),(1518,1765480329537863710),(1519,876589),(1520,9445804952208480247977),(1521,1153061709118496927),(1522,1148555359906701527),(1523,13423386765),(1524,7564011842069960360093),(1525,1108014716520554662),(1526,91),(1527,982954919004746136508650536964),(1528,468429891147571236),(1529,55616823408919120069165201),(1530,55531981414441),(1531,4353900032388126613551),(1532,55530236583956),(1533,140204578537530),(1534,7969822189595405746312),(1535,8523220017553987543176),(1536,65288746528717261757423752),(1537,7248191524),(1538,6778429485),(1539,30528254934611600232128518),(1540,3984965149813753020436),(1541,57181383073837),(1542,876645),(1543,59379802636308),(1544,8670816488142069334179),(1545,31435871735624143573909512),(1546,70730204146716229030150216),(1547,77077212341178725563400278),(1548,1017911384065999011),(1549,8560118005452542083217),(1550,7969961814379738636420),(1551,47830702170132),(1552,125358017388681),(1553,7969822190145161576581),(1554,4381495706021261492624337459609732),(1555,982944340424173133790978392070),(1556,70125113957525223174865041),(1557,70125113957525223174865049),(1558,396339309344661509),(1559,100617327509568),(1560,130307430326404),(1561,8191327264457341788313),(1562,9371761233896812986494),(1563,9445777915215808602288),(1564,70126146975193350909526149),(1565,69827176489007),(1566,70124486732196270763475077),(1567,8560118009301034123397),(1568,9002839869818506813587),(1569,1107986675685277831),(1570,7785341243557791547526),(1571,75566165760667020611002522),(1572,619044377583625478490983645330),(1573,9076626847213796245663),(1574,999917878962077875),(1575,1040457421293019305),(1576,1112518865903722660),(1577,1144042962843959422),(1578,5152336210892998292204052458537086),(1579,75566534542408513138040986),(1580,73751264213560905203613829),(1581,73751264213560905203654789),(1582,68010047175524581379350664),(1583,5152276789468475225108085965226110),(1584,1148544913740734662),(1585,9445881513402212679855),(1586,69822679785494),(1587,4353827965996116664345),(1588,119988322805682997972582406),(1589,42207978898538696872450205423345369251),(1590,73752924452054386326446233),(1591,9003069581441411858596),(1592,463897152649986056),(1593,55529297059885),(1594,73752924452054386326397076),(1595,486445941139251220),(1596,59380406493204),(1597,9445881512852255801520),(1598,1941631),(1599,3837377679275214446597),(1600,414379549733068825),(1601,9445881513402145833161),(1602,73751264213560904868110469),(1603,7896021708000048857174),(1604,8449437547608159887508),(1605,1148555359436939479),(1606,1053968771273293926),(1607,815244452360765504),(1608,1008895387510186133),(1609,1053962173935091798),(1610,77379554490086765215948960),(1611,9224371956933029716122),(1612,75566940623001156840734867),(1613,23576451761893328933814278),(1614,4989928379747691993691319534944390),(1615,1008905833676054674),(1616,9408947492308324499622),(1617,1148544911861424294),(1618,55617340003333672759754888),(1619,76775423635187974798934142),(1620,534845713794733730273137049733),(1621,455614226734465457947457683590),(1622,9408947464267556602000),(1623,65289927187904619238072468),(1624,2941263861339510191078807211196422),(1625,15033663547),(1626,3837377668280903606308),(1627,69822255308815611099938950),(1628,8338730053320861573163),(1629,7932937721293034430615),(1630,1053967671761666148),(1631,628941549967255217183837724825),(1632,8560262138234951311496),(1633,73753035317191154129772708),(1634,468429893160738821),(1635,65288783485254154289569928),(1636,60755422342172533503238278),(1637,7969898772230621503624),(1638,65288783485267348429103240),(1639,2721002646103267909077956466339343494550683676),(1640,38551993375948693448139347437254934660),(1641,434195),(1642,2056284),(1643,1031423831544315944),(1644,1026930677746540588),(1645,118781315506006526395465732),(1646,743151119899574340),(1647,450567),(1648,35736879603729),(1649,35667112162822140841091113),(1650,8486533697737938059366),(1651,68915450218602001933156452),(1652,73751411787513495148462213),(1653,963864884029169705),(1654,60755754297986471634763909),(1655,9999671349),(1656,6936804533563641110676),(1657,846777897163456533),(1658,9002839869818506780819),(1659,604182445806381054213051588740),(1660,314473646569767753916602318854),(1661,139653010366582),(1662,8188158051),(1663,71333523263800539251712134),(1664,8781713154505847677104),(1665,73752739984614748943884316),(1666,67076988043341),(1667,67077390770268),(1668,9445777926760881848493),(1669,69217939927918841393365125),(1670,73752924447552436167917741),(1671,604183957111243045235001106456),(1672,970568567251504534098876243974),(1673,222852783929053307267155435526),(1674,123155771826201),(1675,1825610005946804693134737693458438),(1676,815242252061605928),(1677,6973684503757633945628),(1678,531481387187494985),(1679,531485236149411907),(1680,6789217065776767541401),(1681,564556275180318225435271200796),(1682,8302034750497363517593),(1683,569519521424157798756376035400),(1684,4624884621265561193590016025624604),(1685,4645228933009739118754179115589764),(1686,9371986423225238479006),(1687,569521333632210023893225693286),(1688,40878588655868440772857385713144578070)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2481022,get4 s2481022 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2481022 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x292699c2670539 0x30a62f18a0f1852 0x4de09b817d01bd 0x283c614826b0539) (w 0x130c1ad417d8bc6 0xf5c0d88b829a6b 0x6bc45d4d3796ca 0x6141448a8a9a73)) (q (w 0x1b0c00942899002 0x14a4295834f869e 0x244c362834e9a77 0xa3a69ec08300f6) (w 0x34ec0d14d3f80b2 0x60c4134d418306 0x93c0d481a30102 0xf7c1f285869a87))) (q (q (w 0x190628686409a8b 0x1c2a377c3b50ddd 0x73c5d44d47835e 0x35260d8870a9753) (w 0x67a6a5c10d1011 0x20c1a743ab8756 0xd7c42e8d3b14ce 0x20ec1278289048a)) (q (w 0x244a1a7c8010766 0x61c29481a303ce 0xa241a7835f0d8a 0x1e9c1db8341049e) (w 0x121434b42899076 0x30521a7c8df090e 0x1d7a1afc0130016 0x73c6884697865a)))) (q (q (q (w 0x34462fe8646982b 0x184e30d861310c5 0x28a230dc5291541 0x14846824a298d56) (w 0x34163438b749543 0x317269bcd370db5 0xe546904d4d80e2 0x353e08a8abc9a43)) (q (w 0x14d417589d51239 0x2a6436c83d507ae 0x2adc28d85210d5e 0xf541758adc8a6b) (w 0x14d635786d90a6a 0x29ca48ec4ff1a99 0x31941eb89311a72 0x11c09d80a493ab))) (q (q (w 0x2b7633084ca8277 0x802632c06b0535 0x1a84650420185f6 0x151e351854685f7) (w 0x4e24f0c68713c1 0x4244e541398d56 0x69e1db81a69397 0x271a62dc39518b5)) (q (w 0xe4466649c78762 0xfe634d83f89943 0x31b2665c06f1995 0x1a6c68e4c6d8d0e) (w 0x34363438d0c999b 0x4da565c1e91595 0xed469d41378696 0x34e60128a869a3b))))) (q (q (q (q (w 0x32b269dc6a91959 0x3c6554cad8726 0x338e34f8ce29957 0x342a0eec00503b9) (w 0xe546914d0b800a 0x35061da8d409a47 0x317a000c2810001 0x310c0514c5f849e)) (q (w 0x2abe2ea8aae8147 0x32a22a6c6a30a99 0x1aa40314ca9800a 0x1bde0e286f680c7) (w 0x1c4a55cc3b51571 0xe4465f471387ca 0x57e27f815e997f 0x32726a1c3b51a85))) (q (q (w 0xd246354c9d9886 0x284e0e28a1298d7 0x1c42698c6911a61 0xd046864711904a) (w 0x32b63528cac9a1b 0x2aba051c3470145 0x17243c043478d52 0x2abe0388cd08f03)) (q (w 0x257a144c2891001 0x20ac388469d8d3a 0xf540588d488e23 0x4b43cb495f87ae) (w 0x352608387b299a3 0x353635b895f0db5 0x354636e87951006 0x1b743e88d4d1131)))) (q (q (q (w 0x354e57a843a9a9b 0x7e61b881f91641 0x2dce005801516e5 0x2dd26aac40302f5) (w 0x13e420e4d57840e 0x356e11c8a8a9ab3 0x17ce1c786a90be5 0xbc0c181eb0f15)) (q (w 0x73c0d481a3037e 0x1adc5bd41bf8392 0x18142c34d5d9112 0x37c33a89989abf) (w 0x343e3438d0e9ac3 0x259c3f687911a6d 0x14d26b1c68d0d5e 0x1f9c3f687910d1a))) (q (q (w 0x1042d44d639ac6 0x159c69b80438086 0x35963468b550b8a 0x35946b3c7cd1a6d) (w 0x1abc3468b550ea6 0x2bcc59587fc9acb 0x1e726b4c6871a1a 0x34dc6a888a51656)) (q (w 0x1a345b28b551ad2 0x35943a986af0d0e 0x93c6a08ce6914b 0x178c4d88aae99cf) (w 0x34624c0c98109fe 0x26bc1b4881b1a82 0x1fec419810903ca 0x33324d8c39d1a36)))))) (q (q (q (q (q (w 0x14d2299c8110a66 0x1a344158799104a 0x16b44af8ccc955f 0x34a4278898b0a66) (w 0x2abc3468b551876 0x170c2de88d88a67 0x32fc20f89810a66 0x259c2cf86d5155e)) (q (w 0x229434688cb0d5e 0x4240818cce8a67 0x316c20f836f1a56 0x1a1c5578cbf0482) (w 0x167c19f86d50a66 0x1a3446586af12ce 0x1dda299cd63114a 0x35043d945ad8216))) (q (q (w 0x93c08481e5048a 0x2296428881711da 0x15e413a82331545 0x40c08587fd0f2e) (w 0x34da4c0c33f0212 0x30ee3578b550f2a 0x33642624c5b8d1a 0x31740d484ff0a32)) (q (w 0xda40f28029005e 0x4542888d308053 0xa4126872704ea 0x1a3442584a909d6) (w 0x2b8a014c3690d52 0x14643bb880907ea 0x1bbc6a08cc9048a 0x19b41b48029049e)))) (q (q (q (w 0x316c0f28af30766 0x24ec35782811196 0x26bc4c086d50d52 0x13ec65740298d1a) (w 0x26bc45289810052 0x1d4c19f868d1196 0x339c595884e8053 0x4240f283b306d2)) (q (w 0x1a344658029102a 0x2d946a640298ea6 0x9d41198c6a805f 0x42c3fe87970af2) (w 0x144635481090206 0x1bbe5aa879d1a6d 0x1abc5aa87511a6d 0x4dc6968972914b))) (q (q (w 0x8cc12288a5025a 0x30ec36388ed0cde 0x1aa449d85110dde 0x1a3436a89af005e) (w 0x359a288c6af067e 0x1abc014851111ce 0xa63468d630ea6 0xbc06b8b2b0ddd)) (q (w 0x1abc3a980291ad2 0xdba014cd630d1a 0x34ba017c10b0496 0x205c41a81091912) (w 0x306c0514511867e 0x17641378063045e 0x40c08587fb0f2e 0x28a363c6a90212))))) (q (q (q (q (w 0x57c137865700d6 0x343c4d846ef8d52 0xe743778d1b0ff6 0x1b1c354893b067e) (w 0x18c66846ef8daa 0x57c2f9865700ca 0xfa2452c33f0ff6 0x1940318a0b025a)) (q (w 0x17640af85f30cae 0x24ec19f836f155e 0x1b1c34688cb0d52 0x11a4312415f8daa) (w 0x2606295800a8caf 0x30024d8c03707cd 0x15cc6374a0b83c2 0x126430c8b94955f))) (q (q (w 0x141c25784d295e7 0x31a407189d089a7 0x248c05240e381e2 0x179c2b685a481e3) (w 0x2e560718ba893a3 0xeae03d83ab160d 0x2c1e30586030ed1 0x2adc23485071569)) (q (w 0x18542cb4ab593f6 0x30ee19a8a689753 0x316e1d983b10ff9 0x316c3ff83b51071) (w 0x1fec1db881a98b7 0x31ae4f2837a98d3 0x24da637c58503b5 0x14842d04c89972e)))) (q (q (q (w 0x33262f385a0997f 0x333e44983b31021 0x26da65ac21d1969 0x34d465a49b780e2) (w 0x14cc0144cb5843a 0x1a3446540298722 0x1bbe377851099a3 0x339e00680050fd1)) (q (w 0x1abc3468d370a69 0xa41c886ee8a6b 0x33441c8853306ea 0x1bbe3a98d6306ea) (w 0x21843d0885b0a69 0x1bbe3a986ef1a1f 0x34a62e58cb5156d 0x2d6418b873103b1))) (q (q (w 0xf541eb82eb0162 0x1abc4d787318db2 0x1bbc694cd290d1a 0x1bdc1e846ef8ea6) (w 0x5bc2f9830109fe 0x34640f2812d12e6 0x1b1c0af893b114a 0x1b544d785110d52)) (q (w 0xa42998391067e 0xdd46688d0f0722 0x1d4c6b186ef1a52 0x231447385348053) (w 0xa63a980290f9a 0xd6a0afc5e30c9d 0x21cc29a451181f6 0x14ce3a986dd0f4a))))))) (q (q (q (q (q (q (w 0x131229ac51b173d 0x14ca363c58708d2 0x1b7467c40298052 0x1d4c357868d19be) (w 0xe5448e40298052 0xe542f189b68a67 0x1cc634687308ddf 0x24da452c4011751)) (q (w 0x8841ad420f841e 0x2d5248ec20f01fa 0x1ec4391493b8d1a 0x2d640ec870b0e5e) (w 0xf5c5ef83130616 0x2adc28d852107aa 0x2d54357868d0ea6 0x1cc20ecc6af0d1a))) (q (q (w 0x1eca385c6af0ea6 0x33244fd472f849e 0x15fc69b87b10db2 0x146c357868d0052) (w 0x93c41d47318a42 0x24ec3988ab6936f 0x76438547318d5e 0x7663a981d90e62)) (q (w 0x2e82385c49f1a01 0x1cc60028081048a 0x1d9e1588d550ecd 0x4145338d3d1a81) (w 0x315a49dc341001a 0x2f3c2c34a678d86 0x2e7e29a87130b16 0x31a5d0c38f02f9)))) (q (q (q (w 0x1abc5aa4ba980de 0x2f3e389858a96ab 0x3d43ff8d431071 0x1d9c16d4c5781c2) (w 0x2ecc68c803b091a 0xa041d983070e92 0x26bc4ed8bae891b 0x12361d98341091a)) (q (w 0xf743a885cb173d 0x11fc0408baf0f16 0x6fc6824767938e 0x2ecc4d7830f175e) (w 0x5fc0c1848d0ece 0x130c1d981a90346 0x1dec07080e501e6 0x17f417585e7176a))) (q (q (w 0x1b6428c851b0a42 0x50c3578ab713f6 0x2c41838b551196 0x73c0e981c907aa) (w 0x6fe34684f507ae 0x315c3d0885b1a2d 0xbac2f38bb501ea 0x1b6428c851b0a42)) (q (w 0x2d543578ab713f6 0x74c0e483d50162 0x1a3427a83d7039e 0x1ec43a741bf837e) (w 0x345a18bc749062e 0xdbc4c5838f1aba 0x19fc340841d09b6 0x192c2ca8a5b0aae))))) (q (q (q (q (w 0x177c1208c510c92 0x232c183870b0d0e 0x1c44410448d8d1a 0xc5c4d78baf091a) (w 0x2ed407080e501e6 0x187c17585e70002 0x146c29085fd0a62 0x27ec54c86d90a32)) (q (w 0x2d540a186af156e 0x7241ea80b1037e 0x13d41eb81cf03a6 0x216c4ba41bf8d1a) (w 0xbac5da80f50f42 0x1b6428d85210bce 0x1abc55b89fb037e 0xf541eb80b1039e))) (q (q (w 0x6fe34684f516aa 0x74e29083fb0b39 0x2ee435884670df9 0x2fb436786d30b3a) (w 0xc5e298887485d7 0x25d429086050da5 0x1b4a246cbed181a 0x1c2e29085578c16)) (q (w 0x1c4645e87c512e9 0x33a23a7c24b06e1 0x1a445924767821a 0x232e5078ba88f63) (w 0x276e2418b2511bd 0x2ea6201852b1281 0x21a2493c9270c99 0x21843d0885b091a)))) (q (q (q (w 0x1c4646f87109767 0x262a62bcbed1255 0x276a664c4ed099e 0x33fc4264ce9890a) (w 0x81c01185fd1716 0x204c50e86df0d9a 0xcbc2908525112a 0x13d41aa8aa90cbe)) (q (w 0x23043e588e301ea 0x9540fd4b8b8f92 0x4c5b941fb8412 0x33e625584c696e7) (w 0xdaa5b9c46316e5 0x10b41c78105186a 0x2fb468b4d01867e 0x34a61ea8d0f8e16))) (q (q (w 0x28b2695c6ed10fd 0x14a45d48d2d8c56 0x2e3a697c4031282 0x18ac5b98b8f8a56) (w 0x15044e78d358dd6 0xf5c0e483410d46 0x245c68e81a49a6f 0x93c3b3807b1012)) (q (w 0x1f1c4eb8d0f1096 0xd0469b88df117a 0xf5c0e781c919be 0xb4a69bc3d5060e) (w 0x1ec4ab8bbd122e 0xb4e426824f0ece 0x23043e58d0f13ae 0x337c1a08d3711c6)))))) (q (q (q (q (q (w 0xc1c1eb81cf0392 0x13e448d4d3787aa 0x19442af856108f6 0x2d414f447b8932) (w 0xb8c2ef8451010a 0x238468682470736 0x11ec5168bab0afa 0xd04645862b04fe)) (q (w 0x271c35185410dd6 0x20345a48d0f0ffa 0xc1c69b8811100e 0xf5c1ea81c9039e) (w 0xf0c1e2814319be 0x1d9c59a885c816b 0x34bc3754451849e 0x1a8c40087a70a82))) (q (q (w 0x275c43f857d90fa 0xf0c1e280b50f4e 0xc1c68782d2816b 0xf5c1ea81c9039e) (w 0x238c46087cb13ae 0x1bb468a83410f92 0x325c44840b5816a 0x200c3158b8f1116)) (q (w 0xb4e35185410dd6 0xc140e0892d1561 0x7243768be505a6 0xb4e449889507ae) (w 0x275c2fa849b16e5 0x1f04375855f139e 0x1c445da86a30a82 0xde40a282e90ef6)))) (q (q (q (w 0x148432f86b106f6 0x7240e781d70a32 0xf545f686d30d9a 0x17f41a0869307ae) (w 0x1e9c2be89d68937 0xf0c1e284f50936 0x1ac454989748937 0x29c0e785210cbe)) (q (w 0xf545f686d30d9a 0x23043e589d707ae 0x21fc3e488e30d26 0x126e2fe849b0afb) (w 0x17f424d86ed0af9 0x2e3a05ac2d3016a 0x15041eb81c90dda 0x2fec4498803112a))) (q (q (w 0xe5a05ac0b50d82 0x2fb436686cf08d2 0xb143a1449b86f6 0xba40fa85eb0afb) (w 0xf545f686cd0232 0xdec1bc83a30742 0xcd435a86930e66 0x17d62598c468bd7)) (q (w 0x2e3c20e8933168d 0x14643b78c8b0c56 0xf2c20181c50d9e 0x1a8c2a086eb060a) (w 0x17ac43e87a71002 0x1d0e05a86b5073a 0x2e3c24c80c10c99 0x1dee5a386cd0bfa))))) (q (q (q (q (w 0x1b9c2f587a71002 0x1d0c35f86bd0dca 0x126a2f5c0b50d6a 0x230447183350d26) (w 0x2d435a85eb10fe 0x188428584c68937 0x1c945ce83a302f2 0xba40eb8c150e2a)) (q (w 0xf5c1ea8119028a 0x13d41bd83790e66 0x15f22f5c3350d26 0x46417681f50896) (w 0x17ac1ea8bed0d9a 0xde439983a30742 0x1a4c5bd8cdf06f6 0x34ac0fac6b5066a))) (q (q (w 0x2b5205ac49b016a 0xddc241853905d2 0x262c08f8c6710ea 0x1142176c4cf09da) (w 0x20ec40083410512 0x2e34280855c8513 0x1ec05281c708a3 0x1d2411c82e505c6)) (q (w 0x17f428c8001103e 0xa2455686cd0d9e 0x21fc687883b0dda 0x21cc43c87a71002) (w 0x73c0eb830705da 0xf5c1ea8bed0392 0x6fc0a186911316 0x2d605a84ed099e)))) (q (q (q (w 0x6ca144c5e31245 0x6ce35a83a30aaa 0x63224dc5751721 0x93203ec52b00fa) (w 0xaec1b885fb0c1e 0x12e40038011020a 0x2c64000418d8d0a 0x25c459a8d4a849b)) (q (w 0x20ba15dc38f085a 0x100c35a82bb049a 0x1a942a087c71126 0x34d215dc3c1078e) (w 0x250428c852919aa 0xf1c35289e30806 0x310c1c7879a885b 0xcfc352842d0973))) (q (q (w 0x19ec5088d348aab 0x3c0258c1709ca 0x10b40068047000a 0x1af4649442d8d4a) (w 0x2ea44a085291a6a 0x10b43e389e30806 0x1a940a183c70576 0x115403e42bb867e)) (q (w 0x12e619f84b880fb 0xaea2bec2391549 0xcfc2be42bb8dda 0x441e082c08afb) (w 0x2e4087809b15d2 0xb6c171802d010a 0x35c12388e108f6 0xc3424688150c2e)))))))) (q (q (q (q (q (q (q (w 0x1ff4376857d0ff6 0x73c0eb83071a1e 0x15041eb83d50392 0x20444038795101a) (w 0x21619f81430576 0x278a05ccd031061 0x2dfc30b82e300f6 0xc34426848d11f6)) (q (w 0x2d8c59581cf060e 0x238c46083d707aa 0x2e43e588130f92 0xa2466c4085810a) (w 0x343c2fb818d03e6 0x2ba463d814507c2 0x27d43d889db0c9a 0x1b9c37484a516e6))) (q (q (w 0x278c03e85310a7a 0xf241e383c10aaa 0x724267898b067e 0xf5418383d7039e) (w 0x1a9425c84f50d22 0x343c2be87fc80fb 0x43e403880d0ff6 0x262c08786ed00f9)) (q (w 0xf5c0e783d5099e 0x25d203ec4f50d22 0x119c35886b5111e 0x2b8c36786d31772) (w 0x133c4c580010a32 0xf04087c69117da 0x50c03e818d861a 0x75c0e781c907aa)))) (q (q (q (w 0x2e203ec4f507ae 0x73c0eb807d031a 0x2141eb83d50392 0x1f605a814309ea) (w 0x21669a85291281 0x22f443e85eb199d 0x2d1a05ac7c511be 0x100c0e08b8f0bea)) (q (w 0x18ac31887a70796 0x15041698be503ea 0x2fec5088b8e8173 0x1e9c3bd418d83ea) (w 0x1afc35e86e5031a 0x1bb42a080b90d5a 0x21fc0fa88948173 0x63405c80b4831b))) (q (q (w 0x343c41d40b58766 0x75c176887310f2 0xf5c1ea8bed039e 0x2d426786911316) (w 0x2d627a81bf076e 0x73c4018d2918b5 0x1e5440683d703ea 0xd4405a8801100e)) (q (w 0x18542ee8646816b 0x1bb42a08554831b 0xa261d98895199e 0x12944178a0f124d) (w 0x15544f185410dd2 0x1a9425c86ed0792 0xdbc4f08bbc8577 0x181c47d82410bbe))))) (q (q (q (q (w 0x2f2435a86cd0bfa 0x1ad415d8831071e 0x20f2144c33f0512 0xaee444888f1a1e) (w 0x2ed41f081451579 0x262c5ef830b1a2e 0x33a40eb81cf17da 0x90442742d3899e)) (q (w 0x1e140f98c4107fa 0x5920f9c01901e6 0xe841d2833d0676 0x25c40f9874905ce) (w 0xb4c6348841071e 0x1ad4367852119d2 0x2fb40e781d70576 0x1a444c583d707aa))) (q (q (w 0x1a940a18289099e 0x7ce1db83b309ea 0x2f2437685410859 0xedc675833f1656) (w 0x73c186810e8513 0x2d8c1eb83d50392 0x50c1d981f30512 0x178c395410f89ea)) (q (w 0xfdc1fe880b102a 0xcec264816507de 0xe940708665067a 0x8e4173836f0742) (w 0x43fd8749071e 0x200c35a86cf0a32 0x75c6878c5b0ffa 0xf545f681c9039e)))) (q (q (q (w 0x201c3ca880d07ae 0xd440a184f5021e 0x1f603e80b5067e 0x73c0eb8d0f0e91) (w 0x21205ac3d707aa 0x1bac31889d70806 0x1dc28c855e810b 0x10ac29881450922)) (q (w 0x1a6c2088ccd09ae 0x24ea03bc1c90952 0x34b2087c1831a3a 0x1b044e78be5078a) (w 0x2e40b2c541099e 0x15041eb81c9171e 0x21f205cc6ed099e 0x220a0f9c8650d2e))) (q (q (w 0x3202144c86b0af6 0x319c2ae88550a32 0x12a420887b10a62 0x15ec43b42bb89da) (w 0x72414482bb10be 0x140456781f307ae 0x1a5c40042898286 0x2e605c82bb8ffe)) (q (w 0x2204169c0f517f1 0x75c176885510ee 0xf5c1ea8bed039e 0x7cc1448ab315ee) (w 0x6fc37680b90836 0x219c34b887e8173 0x594295876e83e7 0x1a5c176885710ca)))))) (q (q (q (q (q (w 0x1bb40df869303ea 0x73c0e48bed07aa 0x2d1a0b2c3d703ae 0x2e345798ae90a7a) (w 0x343c28c83ef1076 0x21e407a8aab0dbe 0x59442a88730f4a 0xf540e481cf060e)) (q (w 0x127c37684f507ae 0x2e60f980b90576 0x2e2042c6c10109 0x6cc42b416580fa) (w 0xdd409583c101aa 0xf041cf88568257 0x95414681ef03e2 0x28cc0728bcd02f2))) (q (q (w 0x164392871f0256 0x218405a870d0dfe 0x2fb42e1885b0f42 0x4ae1eb81d7039e) (w 0x15b43678cbf0d99 0x6ce5f6865b0ace 0x2d402c80770255 0x73c68781b317ee)) (q (w 0x1a3c2e183d707aa 0x216c42f886b09ea 0x1de37688610f42 0x38e37f80e30e91) (w 0x12cc5f2862b16e5 0x4ec27286830cf6 0x344c24c80e305ca 0x146c29089410abe)))) (q (q (q (w 0x10743528aab0a32 0x7241ea85410dda 0x2232071c3d703ae 0x1d7c195832f010a) (w 0x216376880b0f76 0x278a095c03b13c5 0x250409580e30f82 0xf5c55581c90a32)) (q (w 0x27ca071c5410dda 0x73c071412b87be 0x1504042812b07ae 0xfdc5e040858d4a) (w 0x27cc0e781d717ee 0x170c331833107ae 0x22f446a875f07aa 0x21447b87c511be))) (q (q (w 0x1f4c24b4085804a 0xf0444640e39132 0x1ec419780e30822 0x157458185310ebe) (w 0x2aac1eb85190392 0x133c28084ed0dda 0x1de03b8143010a 0x1bb424f85411929)) (q (w 0x1ad41e08856810b 0x17745fb8bb281c7 0x1b342fe86510b76 0xc1c68781b301c6) (w 0xf5c1ea81cf03ae 0x1e8442d886b0d1e 0xf0444940e390c2 0x7c63af812b865e))))) (q (q (q (q (w 0x1b3401185850ead 0xcc41998a1d0dbe 0x2aac290875f0cbe 0x10840f884ed1992) (w 0x72404280f5004a 0x264445e41f387ae 0x72404281f307be 0x38c0f9c0f507ae)) (q (w 0x1de03b849f0dda 0x151c5c786bd10c5 0x18b437685411916 0x51429889f481c7) (w 0x2b8c28c89910aba 0x2194559886907ea 0x72407185010836 0xf5c42f86ed0286))) (q (q (w 0x127c4928aee81c7 0x38e37687ff01c6 0x1f3c4278cff112d 0x17f41648a5b102a) (w 0x1b7c36682070b0a 0xf5432f832f143a 0x38c07a84f50ebe 0x1de0b2807d00ee)) (q (w 0x1dc071cb8b10cd 0x10f203bc07d02ca 0x6ec1e5407d80de 0x18dc201855e82cb) (w 0x15ec47942898c62 0xe7e6ac84de8577 0x139203bca5500ed 0x128c51f439f873e)))) (q (q (q (w 0x10b60778c1e874b 0xaee43f82bb10cd 0xfd41eb84890b39 0x34bc25288151016) (w 0x139402381c5014a 0x150437684cf083a 0x284404241c58c62 0x714273884888f7)) (q (w 0x7165f2847b083a 0x16f41ea8bf70169 0x1f245af88fb0ace 0x11ee47e88c111c6) (w 0xf5c1bb81470851 0x21fc47d85c907ea 0x29540e2414789ea 0x19a433786871916))) (q (q (w 0x71603b866b0286 0x103c3f78251028d 0x17643168a8f0b62 0x19b414081c508f6) (w 0x1dc34384cf0cd2 0x11ee5b2848c828f 0x12261eb81cf03ae 0x230447187c911f6)) (q (w 0x1a1c0a381c51062 0x19a4572414780ee 0x26ac44541c58cde 0xf5c0e489410a32) (w 0x1504306813b14aa 0xf045f286310cd2 0xe7c03b866b0dda 0x19ac33485411916))))))) (q (q (q (q (q (q (w 0x51c248c0770cde 0xf545fb848c828f 0x16f41eb81cf03ae 0x109225cc68f0ace) (w 0x1cfc3b584170926 0x30340eb87630de6 0x2fb42ce852107ae 0x318226bc3f50b92)) (q (w 0x23f426b88d70fde 0x238c3e488fb0972 0x19b40a384f51182 0x51e03b8687099e) (w 0xe7e3378669073d 0x295405c849101c5 0x281c46a4147828e 0x23dc26b82e50dda))) (q (q (w 0x22f447a84b9091a 0x51c03b866b0f8e 0x12461ea830709ea 0x18b45f185d901e1) (w 0xc34441881f0dda 0x21cc24684b905ca 0x124417688810f4e 0x33a44c583d517da)) (q (w 0x2e40e781d70d0e 0x19ac0df8a5507ae 0x51c57b84f500ee 0xddc17483d48173) (w 0xf5c0e781d7091a 0x21fc343811f11f6 0x23cc46088e30f92 0x51c03b80b90576)))) (q (q (q (w 0x17f448f88928173 0x129446a8c830782 0x13d437689e309ae 0x23dc47987c70172) (w 0x22f446f87c50972 0x219434388f5028e 0x278a078c14700ee 0x193c252849f0f76)) (q (w 0x2d46668bf70b76 0x114400085310dd2 0x268468785190366 0x73c0e4814316d2) (w 0x51c4c58ce907ae 0x13d434883d5060e 0x2d605c83c10dda 0x11443ba851905d5))) (q (q (w 0xaee5f685310a72 0xaec4fa81450169 0x7240e78ce90dda 0x13d40a181bf028e) (w 0x2d6078869107ae 0xbae480868710d5 0x1f3c2808b0313c5 0x2d41758ab318c2)) (q (w 0x51420789a10a32 0x1bb415d89f50f62 0x2e433681bf0286 0x33a41eb81cf0392) (w 0x13d4078869100ee 0x2d9c07140b5828e 0x2d605c8077016a 0x29ec25c8b3f0ec5))))) (q (q (q (q (w 0x1ec40a283e108ca 0x2fb460682bb13ea 0x7240e78ce91316 0x13d40df814307ae) (w 0x51c37686910952 0x1f0a078c0b501e2 0xf54186883104de 0x75c47e848d0c5a)) (q (w 0x1f241eb84b9039e 0x2d407888c111c6 0x51c03b86690cda 0x14e43d840b58172) (w 0x1c8c39f8771082a 0x119453d8b690ec6 0x7c405c40f18952 0x1eea0f8c0b5028e))) (q (q (w 0x278c3d887d30822 0x15745598b030a62 0x1464280841b0392 0x7cc34483d70dda) (w 0x1dc0a180e31552 0xd4405c84f5028e 0x1de0f880b501ea 0x93c3b381850f19)) (q (w 0xf5468788530472 0x226c0e783410766 0x1f5444281f507ae 0x295440c88cd11de) (w 0x34a205ac077037e 0x23bc3ea83d7039e 0x2e60df8077119a 0x2d468083b710a6)))) (q (q (q (w 0x1dc0df8a551032 0x17f44ab80a4816b 0x1b3417283bf040e 0x221444d8749143a) (w 0xc1c0e781d710a6 0x2e432f832d065e 0x21b43af83d507ae 0x23bc3ea8281016a)) (q (w 0x6fc52a88190fae 0x1d9c62a40b580ee 0x214c1a083b3049e 0x7d41cd80b91136) (w 0x295440c8143110a 0x38e05a8077037e 0x41451e82cd0f19 0x240c4708617048e))) (q (q (w 0x214c24683b70ece 0x2cac0e78307061a 0x1f541eb83d516c6 0x295440c88cd11de) (w 0x1dc0df80b5106e 0xf9a0a3c0e3067e 0x91c39586f9030a 0x2e442983b70ece)) (q (w 0x295440c87d70bba 0x38c19f8077037e 0x1f5424440e3828e 0x6fc03b88cd11de) (w 0xf5c1868b94828f 0x240c071886d07aa 0x1f5405a8837028e 0x6fc03b88cd11de)))))) (q (q (q (q (q (w 0x7145c08ca6816b 0x3c447c84d711ba 0xedc5f48bed181a 0xf5c42981cf0472) (w 0x206447f84f50172 0x1f5425c890514aa 0x51c41b88cd11de 0x1dc05a86871206)) (q (w 0xddc44240e3837e 0xda41ea82e9071e 0x51411c83b7091a 0x214c0e781d701c2) (w 0x20dc05c83d701c6 0x1f543438903028e 0x206405a88cd11de 0x38e03b81bf14aa))) (q (q (w 0x26fc1da89170349 0x724442889b0c2e 0xcb4197830710a6 0xf5405c83d70a32) (w 0x21b43448aab0ebe 0x206405a87d701c6 0x1de03b81bf14aa 0xe205cccdd06e1)) (q (w 0xeaa01cc0610476 0x18605284030642 0x38e295852908c5 0x186a078c541073d) (w 0xa644f041458a7a 0x6062a58180828f 0x6160ff807b0149 0x2fba0dfc38f19e1)))) (q (q (q (w 0x7b42f841c5844e 0x75e118829c839f 0x1820f8c26f1945 0x19fc55140618476) (w 0x185432841f38d06 0x89e18583d483eb 0x25624380950c4d 0x1a4420885c30b51)) (q (w 0xb360f48cfa8577 0x904174c5df0549 0xb9c162874885db 0x1b341d0874107aa) (w 0x175c20f42c58d6a 0x225a1cfc4430876 0x1b3c35a883d139a 0xcfc1c78c588757))) (q (q (w 0x20cc54288208807 0x8643038a2288a3 0x20d2248c5cb0913 0x12e642888ad1656) (w 0x16e20bdc3b702f5 0x86441144d78c5a 0x135a276c8ab107e 0xac5d244d78d42)) (q (w 0x152e06786668057 0x155635285d91411 0x32aa2bdc5df1a11 0x15cc15e45eb84ce) (w 0x17d63508b32857b 0xbbc36c45f78bb2 0x29fc4f1461b8742 0x69c0db81a88dcb))))) (q (q (q (q (w 0x69e1db87310102 0x1b9e19f838f13b1 0xde41d082511971 0x27442d043a1866a) (w 0x1c7e36686cf08d2 0x2a6436c8ab507a9 0x1a12395c6af0d1a 0x1ac468347318d86)) (q (w 0x1d2619f8cae8e87 0x1d5e59a89951085 0x26e23b3c3b31009 0x171c69f476b8686) (w 0x2f605e843c8edf 0x1d5a21ec6b50ccd 0x20fc1db83cf021a 0x1dd635b86d88eaf))) (q (q (w 0x1dee012869110c9 0x3660a980d91381 0x17bc0f780cd165d 0x7c4f883a30db2) (w 0xfcc6af40cd8c36 0x54e25884af12de 0x13820f7cc231849 0x10321f9c4b5025e)) (q (w 0x70a23bc03108ee 0x2fb43b141c38a2a 0x83c257cbdf0e16 0x145666980fd0963) (w 0x1b3c358851f1789 0x291230dc6d30c0e 0x142433347c38ae2 0x1c42ed82a08a13)))) (q (q (q (w 0x1fbe27587b08f8b 0x315a424c4bd0ccd 0xcc41a9487599a6 0x19943af488b8416) (w 0x17a4333491b9486 0x1d261c88748924f 0x24b612d89ff0575 0x24ee55083f5173d)) (q (w 0x11ea4a0c1db0db1 0x73447588c90fa2 0x75648083d703aa 0x11ee30786150015) (w 0x9443a84bd124d 0x250c19786cf08d2 0x2d605a81d892af 0xaa612982a90555))) (q (q (w 0x25be12282330f65 0x4244bac0770fed 0x29cc45d83549373 0x195a4dfc3350e82) (w 0x1b3c069850b0322 0xe8c3a083d70d9a 0x1ad419a869306f6 0x64647588c901a7)) (q (w 0x23dc46d80851209 0x1dc27584f103b2 0xd2c5f98cac8a17 0x32b232bc393025a) (w 0xe4c1a4826718ca 0x8bc11f87b29383 0x2d124e7c1090cae 0x24024e8c011025a))))))))) (q (q (q (q (q (q (q (q (w 0x25bc428849119ca 0x205c1db885092df 0x1a1c17581d50922 0x2e4c40b49d986a2) (w 0xf041dd49f19132 0xda44ec836e93e7 0x7624ecc96f067e 0x24144568a0780ee)) (q (w 0x28241e089f09413 0x20d44e8896e93e3 0x27c4084836f139e 0xe4450486a5067e) (w 0x273e45680770fee 0x332a4f8c10315a1 0x2ec440b4a23883e 0x1ac5118c5d11b6))) (q (q (w 0x282447e833f195a 0xbac03b87f70722 0x13ac4568351139e 0x4244ec4a2391ee) (w 0x20d44e881d5102e 0x1fdc1c88a090d4a 0x22b44e7868700ee 0x28b63038bc293b3)) (q (w 0x149440b8d2110a2 0x236c2e483f5098a 0x12a44ec8a2309fe 0x1fdc47e88f709d6) (w 0xd444e782eb00ee 0x4d407849d9915a 0x1dc3fb89cf13b2 0x3c645688fd1412)))) (q (q (q (w 0x24044e7c60710a1 0xff449b49d98472 0x1b4629286d09413 0x8663038219145d) (w 0x2262511c6b70db5 0x22b407888830322 0x142c0f489d681e3 0x241407887f70fa6)) (q (w 0x23f4456807703b2 0xec44e782ea8a17 0xd041a8836906de 0x9044ec49cf81e2) (w 0x299436980e1139e 0x14943fb83950a16 0x291a3fbc8ad00ee 0x1f4430589cf844e))) (q (q (w 0x11fc42888eb1192 0x1fdc41a81d501e2 0x149c4e749d9915a 0x11fc42889d90da6) (w 0x3c447588c90fa2 0x22b43fb883503aa 0x384285811683ab 0x25d445641d583aa)) (q (w 0x25bc6a084b88a17 0x205c0f289b9106a 0x22b428588fd03aa 0x181c3c044b981e2) (w 0x240446d88510fef 0x12e463685331a42 0xecc47e8341040e 0x142c07881d5102e))))) (q (q (q (q (w 0x2ba44c087b28973 0x93c0878a97064a 0x20d4252849110a2 0xbac1ca89d7028a) (w 0x12e41b883690cde 0x1f4c0ec89050dda 0x26e447e834106a2 0x75440b83b3115a)) (q (w 0x3c6285814301e2 0xdc2087c7070f11 0x12a448541d58216 0x75e13381d685d7) (w 0x1cba25cc0651871 0x2b1a299c101020e 0x7143b1470789fa 0x1b7c011835a8e5f))) (q (q (w 0x1ac4f146df81fa 0x2ac21547898fa6 0x33635b80cc8157 0x275a485c31d18c5) (w 0x309c45b496f9596 0x25ba45bc98d1366 0x13ac46d88f70a82 0x14944828a8d09e2)) (q (w 0x50c47e87d303b2 0x1bb4078886b0a16 0x50c47e81d9120a 0x2bb247bc8170a16) (w 0x149c495496f8a4a 0x3dc073861b0426 0x303428f893114e6 0x3de0ec890481cf)))) (q (q (q (w 0xf0c14180611069 0xf044418b0f0fa6 0x21ac0a181d9120a 0x35043d9808101e2) (w 0x7941da8533049e 0x214447b88fd0a16 0x1b3a141cb2b00c3 0x14ce1a9865f196a)) (q (w 0x2404435861b8b96 0x20d21bfc0f106fe 0x301403042838506 0x1922030c0f110d6) (w 0x1bb45078aff17aa 0x19d414486ea8f67 0x32340a285290a7a 0x1b043e9860f0c2a))) (q (q (w 0x1eca0a2c8fd0dda 0x24042ef8145078a 0x23dc3e9828300c2 0x142c0a180f711fa) (w 0x3de28a835480c3 0xcbc47588c90fa2 0x3c443580611132 0xd4c1098956828b)) (q (w 0xcbc5fc86cd01fa 0x17ac6a442838d6a 0x1e246638a0b02ea 0x23f428581e50726) (w 0xa241bf88348513 0x220c14188db09fe 0x2b0448288170322 0x23ac46487d103b2)))))) (q (q (q (q (q (w 0xcbc285814311fa 0x18444c80f110d6 0xa262bf814510a2 0xe4c0a289c310a1) (w 0xa2448081911106 0x51628580611132 0x5143c4872b1209 0x142c46481911106)) (q (w 0x255a0a2c0611132 0xd4c07e81918416 0x51441a83550d9a 0x18444c832f0d6a) (w 0x21ac47588c90fa2 0x644366406181e2 0x12c2078c6b5126a 0x184456414599a6))) (q (q (w 0x64600a82c080c3 0x340028a071085 0x1dc6734289801e 0xf0414487d686ff) (w 0x27c04e80971562 0x150469240978f4e 0x1e4c0ec878d0f96 0x14006884300ee)) (q (w 0x7663d3804b001e 0x3c40b583930f35 0x1e5c07080fd03ca 0x11c006896f06aa) (w 0x1f0401d800f000a 0xcbc3d380450f6a 0x11c4b987a3012e 0x7643e380490f4e)))) (q (q (q (w 0x3c002800d002e 0x7663d7800f06fe 0x3c002800d002d 0x1a9404e83d08513) (w 0x27c04b839d03b2 0x2a643eb40978f4e 0x27626e85310a82 0x11c27587c70f96)) (q (w 0x139c04b86930096 0x76602c89a4813f 0xdfe3da87c101a5 0x68c041818708c5) (w 0x2b414644638352 0x3844b040ad8516 0x11c59489d28963 0x142e3c98045001e))) (q (q (w 0x14942ce849f1481 0x3427f850b0f2e 0x12c022800f000a 0x1e6a285c0770f26) (w 0x1f3c2d08c6d139e 0x1b4c35883f507e2 0x14945e8859d17da 0xec0028b9312ce)) (q (w 0x1dc3c987b50f82 0x27c144850b0f76 0x2acc1b980608a2b 0x28e23c4c0970096) (w 0x1e2403086630822 0x142c3dd804b1566 0x1e6c04f80970d26 0xa240f2816b072a))))) (q (q (q (q (w 0x1e5c5948045008e 0x1e3442180770f26 0x1e260078005001a 0x2f442b2866d0171) (w 0x338c3e980d309ae 0x1f043c487cf07ea 0x1eec02580490f6a 0xe543cd809f0a16)) (q (w 0x11c14481e502d6 0x14543cb8b29008a 0x210c03b8793012e 0x3c002800d0f1a) (w 0x5ac1ca8551140e 0x14543cb8b2903ca 0xa2402280470a16 0x210c03b8793013e))) (q (q (w 0x2e6007800d000a 0x1a1c66b89290f35 0xfc42d087cf139e 0x38457186d307ea) (w 0x25842928bd10d62 0x140068b9312ce 0x2fb43da87c10076 0x1dc3c9850b0f76)) (q (w 0x1e6a04fc09f0512 0x5ac3cf83951656 0x1e5c59481e5076e 0x3403b8793013e) (w 0x1140078005008e 0x1163d780b90512 0x1dc3c984fb0139 0x11c02287c70f5e)))) (q (q (q (w 0xa2404b86930096 0x2760d783d6808b 0x344be837f012d 0x1e5a04fc00f000a) (w 0x27c3d740b995ce 0xdfe28d8cf8813f 0x3c002800d0171 0x1604b80450f46)) (q (w 0x22ea006c3d70f5d 0x2bc43dd8ccd0362 0x1ed43e0803b0d2e 0x140c787af0512) (w 0xd54070869306a6 0x25c02287a3065a 0x12417d8061001a 0x13ec3c9400d8096))) (q (q (w 0x1f1c2a084dd0d2e 0xa240258047001a 0x3604b80450f46 0xec00689d50fad) (w 0x1143d187b50f82 0x363d780970d26 0x118a007ca110f5d 0xec0a24047876a)) (q (w 0x11c3cf87b50f82 0xd4c070801f001e 0x1400680e306aa 0x1143d1832d013e) (w 0x191a002c0970512 0x1744030400d8c1e 0xee4868060801f 0x18d2022c59f0839))))))) (q (q (q (q (q (q (w 0x167c20f40478b3e 0x12e2b880608093 0x18204bc57700c1 0x16bc030409f8c5a) (w 0x38e2da80608173 0x182144c5b100c1 0x16e403042fb8b66 0x9fe2cf827e883b)) (q (w 0x1eda13dc59f04f5 0x175c030441f8b3e 0x142e2e9806088c7 0x179228ac6a900c1) (w 0x176c03045518b3e 0x15de2ea80608ae3 0x1822d7c5d900c1 0x1a8403045b18d4e))) (q (q (w 0x9be13780608b67 0x1822bcc57900c1 0x18cc03045b58c52 0x174631780608b73) (w 0x18220cc41900c1 0x9a4030427584ea 0x9b6136806084d3 0x18213bc27700c1)) (q (w 0x289c030427384e6 0x175654d80608ba7 0x1822ebca8f00c1 0x167c48a45d995de) (w 0x179655980608bb7 0x182314cbe300c1 0x2e04030462d97d6 0x18ce50c80608c5f)))) (q (q (q (w 0x18206bc0d700c1 0x28840304635964e 0x1ce03980608d2f 0x9f2350cb0100c1) (w 0xd1c030427d8b3e 0x1a9e6458060868f 0x1822a6c54d00c1 0x26ec03046a99906)) (q (w 0x1e4e65b80608f13 0x1823cdcbe100c1 0x18c030479f9a76 0x1c9e393806080c7) (w 0x1823d1c9b500c1 0x167c69347a7929a 0x1ece62780608f5f 0x1822f9c5f300c1))) (q (q (w 0x2cb403047b59a62 0x1eee50a80608f6f 0x1823e0cbff00c1 0x167c01541f183e2) (w 0x17d62fa80608057 0x1822fbc5f700c1 0x1f1403045558aaa 0x135e26b80608f8b)) (q (w 0x2742030c7c300c1 0x29f41ac459f8b3e 0x1f21acc52501f6 0x1fa203ec5e30946) (w 0xfc5ae47c380ee 0x21bc4db88008f8f 0x1f3e2098b788f97 0x2923e8c5250da5))))) (q (q (q (q (w 0x1424b40a5800a 0x1f4e0028912892f 0x6f23ebc00512c9 0x1417c41bd800a) (w 0x1c0e002870285f3 0x278a40bc00513ad 0x140604835800a 0x21460028a9c8183)) (q (w 0xfaa229c00508a5 0x1422f43eb800a 0x1176002845c88bf 0xf9a1f6c00507d9) (w 0x1450743e7800a 0x1eae00287aa90d7 0xd1a441c0051889 0x142a64347800a))) (q (q (w 0x1e4e00287928a9b 0x268a44cc005177d 0x1403648ad800a 0x5f6002817c80db) (w 0x2e82464c0051851 0x1446548db800a 0x61600281849197 0x1b92475c0051361)) (q (w 0x145ec46e5800a 0x23de1118a00800b 0x44159824f0315 0x6b407e87128317) (w 0x240608f89e891fb 0x29204ec09d1175 0x1f1245dc1dd0262 0xf2a482c39304de)))) (q (q (q (w 0x71c40b82f7106a 0xbde3758649018a 0xf5a1e5c3c11129 0x16bc17d490d839a) (w 0x245604f86ea9227 0xbe1c8833f005d 0x167a3a7c10b0e9d 0x10641f949298d4a)) (q (w 0x75612281d4929b 0x25961a18345002d 0x23fa0f7c13103dd 0x12c2fa4975956e) (w 0x15d41f64981801e 0x51611081449347 0x238c46087c914e6 0x1dc45449a5909a))) (q (q (w 0xf2a4d9c7f31363 0x23043e48145126a 0x269443f884d11c6 0x26965958830828b) (w 0x7c43c980710835 0x9467d47938726 0x204a0a2c9b3028a 0x33ea4dac1090fa2)) (q (w 0xf2e32986b50796 0x194e45489a51099 0x1a1c017824119ed 0x26b447d49b78722) (w 0x21343298267136e 0xf2e1e5814510ce 0x4b40358c9f1939 0xcfc1e5838d106a)))))) (q (q (q (q (q (w 0x51443386a50722 0xf2e454884d134a 0xf2c47f868d19f5 0x2fb438583968797) (w 0xcd43a989e913f6 0x1a4c67d43978d5e 0x155a4d2c3cb10fe 0x23043e489cf0a4e)) (q (w 0x149e418884d11c6 0x22a22abc5251025 0x151c20d45278a4e 0x280456b85f6935b) (w 0xda41b682070cda 0x155a4dbc3410d26 0x197c1ca89b70766 0x1b4c36686b5112a))) (q (q (w 0x194c4d283cb10fe 0x28c22abc14510ce 0x18f431449b78bc2 0x1654152802b10d6) (w 0x259403285df0b32 0xdbc340867d0686 0x26941e586870482 0x5144338653072a)) (q (w 0x23ec30385568057 0x26d4015c84d0056 0x2134303814510ce 0x2eac4b088f28797) (w 0x177455d8aaf002a 0x204c4b280e1134a 0x15d45e586870212 0x40c00b83cb11f6)))) (q (q (q (w 0x514433802b0216 0x2c842ef85268aaf 0x1a1c08488130aae 0xf2c47d85751796) (w 0xac0858103002e 0x17da015c14510ce 0x280a0a2c57904d2 0x149460743cb8c3e)) (q (w 0xdba2abc5fd0a4f 0x26ca2fbc33f071e 0xd2c247402b8056 0x8e449a8866891f) (w 0x194e44a802b040e 0x2252426ca3705b9 0x178c61549a59966 0x115c041884c936b))) (q (q (w 0x194497829d0812 0xa0c47d89c30bbe 0x348443389b511ae 0x23043e48323134a) (w 0x17f4329802b11c6 0x1ad403b87f30d9a 0x4d42f94283912a 0x219c479887f067e)) (q (w 0x9434786910d26 0x219c4df887e8be7 0x17cc14183950726 0x1fcc47188c10f92) (w 0xa0e44a86b500ee 0x204c5708bf3102d 0x1f2449880e701c2 0xa0c14088e31182))))) (q (q (q (q (w 0x9403b87f319f6 0x39c1e0887e81cf 0x1dc3f98cfb0506 0x2741bd40e7804a) (w 0xcb40128a7306aa 0x238c46087c9013b 0x23ec073839310fe 0x304a073c0770fe6)) (q (w 0x235c2e188f3120e 0xfcc0f983ea8be7 0x57402285f309c2 0x134032807102d2) (w 0xa0c14e8981053e 0x1dc3f98cfb0646 0x314449783ef004a 0x39c11e85df0c2e))) (q (q (w 0x22cc16e415d8056 0x1ac00b824f0566 0x21fa0b4c02b00ca 0x270c0f9c393013a) (w 0x238c46087c902d2 0x1dc3f983230506 0x8f42ef892f0c2e 0x192a0b4c02b01ce)) (q (w 0x24bc191809f17b6 0x138630b85df047a 0xb7404d83b51165 0xf0420f827f05b6) (w 0x5a4003801109c2 0x1fcc67d83230506 0x8f4497802500ee 0xac07386170bbe)))) (q (q (q (w 0x7cc4da415d82ba 0x238c46087c902ba 0x8f403b87f30646 0x23ea073c02b01ce) (w 0x235c5828525105a 0xe5437788131a1a 0xac07388671a42 0x22a414180770fe6)) (q (w 0xc8418d80a481cf 0x2fb45cc86ce82bb 0x16741fa83f10da6 0x238c46088d7160a) (w 0x21fa0b4c02b0586 0x95412985d50916 0x338402e828d04a2 0x2c242c287051152))) (q (q (w 0x11fc2d087231256 0x225423386b10762 0x1b3c07080f901d2 0x16745c986d317da) (w 0x238c46087c914ca 0x39c418802b0586 0x1fcc29281690842 0x1b8c17b41f39362)) (q (w 0x1a8c231809f0f6e 0xf041b9887e8507 0xa0c1f8c0e71062 0x279444a85fd0d5a) (w 0x2be45c986d30d9e 0x219c0b481f309ce 0x14944ba85250732 0x9543ac846a83e7)))))))) (q (q (q (q (q (q (w 0x11ae1e08cfa8507 0x3c607880fd06a9 0x20c447188c10f92 0x2254270c32f01ce) (w 0x21fa235c68f08d6 0x20c44d9846b15f6 0xc346a3446b81ce 0x24ea2eac3d507ae)) (q (w 0x197c19c88d7160a 0x331440b83f109a2 0x11fc43f88fb0ace 0x238c46087c90782) (w 0x1a3c67d81090056 0xfc607388310b8a 0x83404784bb12fd 0x23ec6068cc51256))) (q (q (w 0x2e5c0d3896511c2 0x2fb42fe85190a42 0x1ad436686cf0366 0x23043e483f1112a) (w 0x1a3c01582c311c6 0x42407388310b8a 0xb0c23588671792 0x26cc0f988130056)) (q (w 0x3c619780f0834f 0x235c1f8c4d1102d 0xac07388310b9e 0xfc61f8802a88d7) (w 0x5c0408b0f1a15 0x17941f8841b0a06 0xac1278c91076a 0x23ec10e853287e3)))) (q (q (q (w 0x138444a846b07e2 0x144a073c0e71062 0x2ae400b824500be 0xf141e18817000a) (w 0xac1618bc9049e 0x23fc07388670212 0x204c0d388a919a2 0x34a00bc9b303e6)) (q (w 0x5a202fc8e31182 0x78c268817b0a32 0x21fc1c8833f0f3e 0x42400b889500be) (w 0x334447f80e710ce 0x204c4d981a71152 0x170200bc02b03e6 0xae4bf8a1f0846))) (q (q (w 0x2d4c02fc72f0b41 0x1ad41978935123e 0x121c2d240e7804a 0x15142b041698906) (w 0x194448587030fae 0x185c24f84ff0bba 0x13dc5dd417b8dda 0x942e28168834f)) (q (w 0x27b43eb808483e7 0x23ba042c49f0dda 0x12404283f18dba 0x13fc038849f0882) (w 0x1dc45140858bbe 0x5c042846b8fda 0x940b485c311a2 0x5a20f9c1f31056))))) (q (q (q (q (w 0x940f988e70b7a 0x12ee0128b5483e7 0x1bd4142870500b5 0x1d7c669842b003e) (w 0x13c41a985ab06aa 0x120401288d10b86 0x2343de84870906 0x7cc2b78663116a)) (q (w 0x5ee0bd846a80b7 0x1fb404289551055 0x5ec42386630ebe 0x239c25d88ef00b6) (w 0x16e00b81f30ace 0x120c24085bf12a5 0x5ee2e781a6810b 0x1a9a0d3cb5511dd))) (q (q (w 0x2a1c43c41f38cf6 0x7cc4288115026a 0x13ec02d8025050a 0x1b0435341f38a82) (w 0x23bc0f98935111e 0x5c02d802516aa 0x1fb4278842b19d2 0x120401285cf02f6)) (q (w 0x1fb20f9c4210906 0x292142c54d00ee 0xbec33c826d0c52 0x228c142841b0bae) (w 0x23bc04f86ed1246 0x108402d85af0976 0x7ce00b81f31056 0x54009800b0eb5)))) (q (q (q (w 0xbee23c8abe850b 0x5a0f3c1e7002d 0x1bb400b41e583ca 0x12ee295801688f3) (w 0x5a24cc499002d 0x14f400b44d18a82 0x13de29f801689c3 0x5a289c545002d)) (q (w 0x127c00b452b8a86 0x12862508016893f 0x5a252c4a5002d 0x13fc00b45338aa6) (w 0x13e627c801689ff 0x5a27dc4fb002d 0x14ec00b45298a52 0x7860f080168a77))) (q (q (w 0x5a0efc1df002d 0x158c00b41e983d2 0x14fe2ac80168a7b 0x5a2a0c55d002d) (w 0x156c00b45438abe 0x5e2b080168a8b 0x632271c5df09c5 0x1a64511418d892a)) (q (w 0x154e34c87748a9b 0x232a2acc4fd1299 0x171c0ec455b8132 0x157634d88f083b3) (w 0x254a2afc4d11629 0x120c24085618b92 0x127c328456389e2 0x1a8c268860c8b8f)))))) (q (q (q (q (q (w 0x1504061853e8baf 0x159c34781688187 0x8dc3ad45f38b7a 0x120c240817a8c53) (w 0x194e2b3816882f7 0x23ba34cc4d1034d 0x194a353c6dd08f2 0xfbc21246ad8b7a)) (q (w 0x29457a8cc08dbb 0x106435081330dc7 0x14ac37146a189fa 0x18cc18186a109fa) (w 0x142c20c85d30096 0x1a861208cf48607 0x237a371c4eb1649 0x121424183030fde))) (q (q (w 0x1a4c5aa430388d6 0x17944d6847a8ddb 0x21e437688ef013e 0x16542cc80350dce) (w 0x1a9c2bb82411642 0x7cc43086870096 0x18a223dc30311a2 0x3c2cc46298496)) (q (w 0x13441f78ad90c52 0x16cc674842509f6 0x1bb40bd88ef0fda 0x12c24184810d26) (w 0x7cc430868709e2 0x234423d882b0b9e 0xbc235417b8606 0x7cc43086871642)))) (q (q (q (w 0x120436e46ed91a2 0x20ac2e784f10906 0x11ee18188d108f6 0x12dc34286bf07e1) (w 0x28342c98615050a 0x3c376862908f6 0x5ec43c8515067e 0x23440f988610d0e)) (q (w 0x10e20bdc04b0606 0x7ce20c84f9093e 0xc0e20c84f90871 0x127c231848513b6) (w 0x13ac0f9871087e3 0x11140498091011a 0x7ce231844b0892 0x20d424a80bd08e1))) (q (q (w 0x10643178547050a 0x23bc3888879013e 0x23434686910d26 0x112422280930122) (w 0x2f623186a70896 0x13e429e81bd0a7d 0x1abc1a7856311a2 0x194404f85d111de)) (q (w 0x1a9c23984750c8e 0x237a0dec17b11ce 0x110420c82858f62 0xa121a7c4850906) (w 0x101c610834f09f2 0x5ec2428483037a 0x118c2b188d0837b 0x6f60bd88e7037a))))) (q (q (q (q (w 0x16ec231895311a1 0x5ec47384830902 0xfd46888586850b 0x23bc468809f0b92) (w 0x1a9c32a868d017a 0xa140de817b11ce 0x5ec2b188e6817b 0xa141f888d0850b)) (q (w 0x2f624f81bd017a 0x120405e856111a1 0x2f60bd88e70906 0x191c328852b05f1) (w 0x11cc23a853f0a7a 0x127c0f984411842 0x1c44468841908c6 0x2f427384eb09e2))) (q (q (w 0x11140498091011a 0x5ec353844b0892 0x56406c836e817b 0x56624f843a81b3) (w 0x5ee27c8b1508d5 0x4f60dc80d90279 0x12d409e849f002d 0x16c43086a70cde)) (q (w 0x13e462684dd017a 0x1a8c0d3413d82f6 0x2f4347813d09b6 0x172c329413d89f2) (w 0x220c314882b11ce 0x23bc35184db096a 0x16c430868f16aa 0x1ab4473417b817a)))) (q (q (w 0x5ec09e41a78c52 0x1a3c0d3413d89f2 0x69e05e805b10c2 0x27ba0dcc5f30179) (w 0x18342ee853f05f6 0x23bc0178135093e 0x228c03b8a070fda 0x69c0dc8baf0d0e)) (w 0x11140498091011a 0x2184353844b0892 0x4e435580bd00b6 0x13989f2)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,990894183341555753),(1,1338767792904755849467804898082820),(2,95668317429913),(5,128657491853445),(6,9445804951658792001744),(7,15638241382),(9,128657491853459),(10,128657491853475),(11,1153043564894748832),(14,468400752277372933),(18,974901),(20,125352848924696),(21,3800484182882397790244),(23,9003042532902390931589),(28,59243748495756043683463301),(29,6789226074625289551974),(33,531481937547378695),(34,13423403111),(35,1144045712696524903),(36,14362927207),(37,15369789542),(42,3246955737339543060497),(45,6912860213),(46,9740205143287027277828),(47,148380726074083326152151943372592503734278),(48,9003074083387744747622),(49,76773652558582621500891238),(54,534850852282936980198168666248),(57,40878710345366445172223426327276044390),(58,900812294115631236),(59,532505),(62,905332389907341457),(66,463926292862591049),(69,1053962173263577112),(71,4501537034272000925731),(74,38085258972452033805811718),(75,15772442726),(78,2877989348811915829254),(79,17114718310),(81,9076640358562769715344),(82,11678236816),(85,31435318297265438485389329),(86,468396903785332753),(87,3837319124235667931153),(90,16375603265),(92,9076870068534930620518),(93,609131788111892360949530804372),(94,835663),(96,1450145),(97,1153043565163249809),(98,1153052362330144913),(102,2576158193462486458232429323919366),(105,351317059181174839),(107,125906229502054),(108,604169751974581125365510643863),(113,9076843043636752203878),(115,2150158270771006086713881263226886),(118,29139474292761),(120,2877989345513246629894),(123,2877989342214510452742),(135,3006729),(136,11610357813),(139,5905817620),(145,8449410519962276364451),(147,1338772747384774692662241008984070),(148,10256777031044749778962),(149,9408803348523214348339),(155,7748456757111532191891),(156,999917328266616911),(157,968374536876777616),(158,999917328266739791),(159,609131183648982553635815882901),(160,117659959255191),(162,140199075274854),(163,71335072799314329027813539),(164,5905817625),(169,144297005587189144928536317850731700862980),(172,972888033719779464),(174,97318390276254),(175,9445804936813304217769),(177,70124191552762045392953493),(178,102266796621985),(179,74356944617484283339317401),(180,531481937547378767),(189,8191327264457341837391),(190,7416419880579332604062),(192,77078245363381793302241437),(194,4787228079226556281432398797979805),(196,986391685037916307),(197,75565907353110007013286051),(198,1153052361860161737),(200,8634058123377506631851),(214,48383075459091),(217,463925192679768108),(220,827471),(223,6936800029964013740180),(225,122608030015634),(226,119989614136321549866778630),(231,2028404381750012643538557139468292),(233,6778716237),(234,73751411787513495148503173),(235,70126146975197199670255779),(236,3800358072196287201305),(237,499956736397221924),(238,55617007930405251917725829),(239,10805829789),(240,10805829785),(242,10805813401),(243,10805813393),(244,10805780625),(247,4381495706021814930979194659872912),(248,1148526768912932966),(250,9445777926760882086064),(252,4949482416688578001972811191959716),(253,463903200232415267),(255,584378427639960483573290868876),(256,100067035119783),(263,119988322805685195720671236),(268,468429892758118441),(269,3557105669),(275,4362461229),(277,1215534907998890583072978362745919069040459780),(294,837757501822681129),(295,102815948365981),(303,10846928735012546469922),(304,727947130590235460932083179554),(305,10847144912193109418018),(306,70124191579785292424700040),(308,92919941062758),(310,96218610196582),(311,100616656707686),(313,96218475946086),(314,100616522457190),(315,100617059360870),(316,819750800968704162),(317,783718705347706983),(318,819752450236145767),(319,819750800901554279),(321,7950996749916597936591788721905699),(324,9076870068534930358374),(340,2251609940123301666887350513639463),(349,463924643527991334),(350,1031449120781721762),(354,23576451824954719638519814),(357,9003074083389556687011),(358,1144002826306986102),(360,8523710556),(361,55530236583961),(362,69217681669002059599462444),(363,11073445941),(367,56631627194404),(372,8449437544858776797320),(373,454914145805590601),(374,8449437547608025669768),(379,77380661420849021799203048),(385,8560257638483816382566),(395,122601385418777),(419,8449433037409784873062),(427,3984965149811403989012),(428,59377184964637),(431,1053962173263970376),(436,846777897163456660),(441,56628540227625),(443,3691298838),(447,6107627540),(459,4685824311781004599341),(460,434205),(463,7969957324525483360392),(464,559602701007230945246801518647),(466,9445795925764081000593),(469,125356809224284),(470,8597214174826726760580),(485,16040058998),(486,17047175350),(487,8449455563656137965612),(489,100067236364415),(494,89070240825411),(497,3062402729309374701572),(499,108312768168068),(500,109412279795844),(501,116009349562500),(502,124805442584708),(505,9076770979995400216723),(508,463926292795432998),(511,11953940561512800755716),(513,9002835366219214913669),(515,125358017413317),(516,112163609419908),(517,125357748953220),(518,125358017388676),(521,179226167279687),(522,179227241021511),(523,179227241136199),(524,118210990497894),(525,14362935495),(526,9076870065234516426854),(527,100067035111527),(531,98530701312902803938115592),(534,5838708761),(537,119311374540937),(542,531478637602889778),(547,9224362949179656364115),(551,14942340130748496445506),(552,1026922980896514088),(553,112710814679172),(556,572013781484757033),(557,9039706330320982016163),(558,120407396073604),(559,129203489095812),(561,15638012006),(562,48384015179796),(571,15302434957),(572,2105599),(575,1031427131153162388),(580,57181383008297),(581,9002857885317668741268),(582,30528254934607751538671622),(583,9076626847212990832787),(584,6778363945),(585,184723389906960),(587,12550856848),(588,1712333),(589,9003074083387409195077),(590,1153052360249286801),(591,1712329),(592,14027399313),(594,1712273),(599,217708537331757),(600,9999933469),(604,70126146975193350909665413),(605,14832738461),(607,468429892154064917),(608,5973172277),(616,17114587351),(617,4353850486194484994118),(619,1148542163082330214),(622,999917878962077846),(624,17114587355),(625,125907236135081),(630,1026915284315275301),(635,14967070879),(636,14564384969),(637,14564384921),(639,14564270233),(641,968376734759198867),(644,4501537032623471943730),(645,128108474212454),(647,9076793500193768792262),(648,3557064733),(649,17114587295),(650,16577388646),(655,745501),(659,59379533717524),(660,14832853149),(662,14647102120587623063570),(665,14967054545),(666,6107627588),(667,1576312102422495262),(668,1576329145188302878),(669,14967070935),(670,1153042465383121056),(671,1153043565163249872),(672,1153043565163249824),(673,1153043565163184288),(674,999920078052524192),(675,1153061708313092311),(677,4501537032622733172755),(678,69825297080375),(679,14831583285),(680,1049464070926041191),(681,69826370822199),(682,1148542162075721830),(683,130298033709076),(684,9076766468696171503718),(685,7674750851107746095244),(686,463922444504809545),(687,9408812373322172391577),(696,128106594902118),(699,128108473950310),(700,15235047526),(701,9445764404414980137129),(702,9002857885317668905129),(715,1062977070777794724),(718,6174736452),(719,74355690229874573739974759),(720,269902968788186869195566759980),(726,60452969431753403866955848),(727,15637749862),(728,16577650790),(729,17114783846),(730,16040943718),(731,5152180223495322671225823971057672),(732,140203773485158),(736,463926291654434857),(739,1153051262549827760),(744,16040452198),(745,1031442525658071142),(746,193138292685847188637785128966),(747,140754603040983),(748,9445881498006969516134),(749,109962437927015),(754,140203102093414),(757,55617339989819574940057736),(758,3557007385),(760,2028404381750012634529708617285636),(762,1148545463496261734),(763,9002835366219215044756),(764,131403183644834),(777,8744788135111843749940),(781,55528894308388),(782,1067481769849749549),(784,1270060726664527899),(786,166075907614470545595699788911587885285394),(787,1648386740300103726),(790,1108014716520022118),(791,129207046316134),(793,8781695138458540515430),(794,74357387276285060783947878),(800,274854729019137883487955435547),(811,77075773269958246540673171),(812,7895936133009253769302),(843,129205167038566),(844,122609975869519),(846,67103352950386161659338793),(848,73752924434039987212853395),(851,2105423),(852,9445881513400602271846),(867,31435797993684395369275460),(872,67076987658269),(875,584378428746742609997659922589),(879,5906014213),(881,64877494984774),(882,9408744802284324855974),(883,9003042532902391062676),(887,905323042515001497),(888,69822948237350),(889,14352044320389790793794),(890,14499438098204019703812),(891,60453080139246041629401236),(892,1044961019779457187),(893,14794586003383372529668),(894,14794766178158820032578),(895,14610172612439680614406),(896,15089733908562725355524),(897,11879686302),(899,64987179224166896868991112),(900,292185285143085369019565654038),(901,630829),(902,14462598659850004201478),(903,3984965149814021619780),(905,250093812170447533423001124868),(906,15089787958356128956422),(907,91302018008589070658852940215855747113961104095625220),(908,3252501),(911,20273120517575859659861438919218839596),(912,328785314866995220),(913,14499618272979467206722),(914,3219739),(915,828762947690086502),(917,69825834008641),(918,29620711947609596695445539),(920,74357940975877835846017202),(921,531457195313979417),(923,1053944579064422533),(925,3252519),(926,3350823),(927,3252551),(928,549474892626935839),(929,7181475932),(931,3557064709),(932,7969961814379872854164),(934,140204578537635),(935,73752924452054386326315141),(936,89070240825351),(937,1040413),(938,3252549),(939,73752924434039986406817836),(942,5354813653491273922465216791248900),(944,8523595831),(945,14610298737421724516418),(946,3837138964855463813125),(947,851283146057449500),(948,15053020595190753755202),(949,9002857884217620324500),(951,3800358068347996520473),(955,900808995714924616),(956,14499438109751106387972),(957,14362771575),(958,531457195314110505),(960,59380406493220),(961,486444289992499236),(962,774708206148550700),(963,56628540153878),(964,9003074085041038983270),(965,756693807639068712),(966,1144003375592931454),(967,1026909785281298532),(969,77076917031147808721412198),(971,729668911339962396),(973,9445804952204587901030),(975,9408668240540567994470),(977,69217755442460957411967078),(979,2743307479010192540067842427035027538925133892),(981,108314177724548),(983,549710666816489904365827178568),(985,1031433178601300070),(986,4990062090267444351976442084081686),(989,1108014716520284262),(991,9002835366218879410324),(992,6752301057431114416230),(993,729666712316706881),(994,60755311598653848641806438),(995,212945636025510547506212257796),(997,6715348961458999623708),(999,807172572763133256171920867363),(1000,884765),(1001,75564800543957035869487248),(1012,729666712316706840),(1015,6308945990),(1019,55530236518436),(1028,963859390498111574),(1031,1053962173263609884),(1035,17114292368),(1043,810737003167514676),(1046,55531511939145),(1050,17114259600),(1057,89070240825408),(1060,4501537032623471607829),(1062,584378427566128469632441680012),(1070,819744202422255670),(1073,1053962173263806516),(1077,11879653534),(1082,262466865186185469466119290884),(1085,1153052362329948225),(1093,3557105699),(1096,1053962173263855674),(1100,8449455557607683244172),(1103,8043699253277296517184),(1106,1044961021390299300),(1110,609135718301478805002182271129),(1115,12961311758884995842572564388192165894),(1116,56826413392396192471875724),(1117,455617249233495442757501714565),(1119,8412471988114417819676),(1121,531454995149824019),(1123,837725059920863261),(1124,7416419875631530279070),(1127,62870636635070970534658181),(1129,9076798001593970114583),(1133,7416415375880193605790),(1136,8449455562006669402260),(1138,7248388125),(1140,6044460151296494579917000215379994),(1141,108312969625746),(1142,6789217065776431997081),(1147,486445391383273517),(1150,16783511628191130728216892694925058054),(1152,572004985391734809),(1154,7416415369282788204646),(1156,423386749323370518),(1158,4362330141),(1159,7379512873936181411912),(1160,900820541996081253),(1161,1071965574308085862),(1162,9445881521099733975142),(1163,71333523232275341390340236),(1164,797231703320223888),(1165,48383075459097),(1166,14647012061240868618246),(1167,884795),(1168,109963645911112),(1170,1450049),(1171,4501537038671725346866),(1172,77075773324007489383063655),(1173,2150158270771006118228631549427716),(1174,463918595274367017),(1175,1044961020786090148),(1176,3691421716),(1177,9076798003793328914582),(1178,3959857188),(1179,14647012050793696116740),(1180,1148527860974526515),(1182,1026915284316102803),(1183,486445391383207977),(1184,38387896309800395216330788),(1185,3959857172),(1186,55528894382121),(1187,8560118005452541993105),(1188,1044961022799421613),(1189,108307801587732),(1191,1144006124372000887),(1192,55528894382125),(1195,2474723866150556723066008588304388),(1196,1810540),(1197,1941725),(1198,1049448671051579432),(1199,28714866200682208015089670),(1200,5838708756),(1201,633895425966095133300089233584),(1203,999453),(1204,2576128491667288936085706539925510),(1205,35667370430758769427669033),(1206,9224371956933029675167),(1207,5838905373),(1208,74356833937021490886369432),(1209,9076622342513851834518),(1211,8449514108801221181593),(1212,833265447134036008),(1213,1049449226176331828),(1214,837758600931737658),(1215,56631627382820),(1216,140203101831270),(1217,833258850064269364),(1218,8412530542063915925548),(1219,97318120980524),(1220,9002857885867424555155),(1221,117655663738887),(1222,3557007379),(1223,572022031244517414),(1224,5839028244),(1225,70126110225834137408020616),(1226,1031427681110368419),(1227,9002857885867424686243),(1228,74355727132375418508853392),(1229,8671001142324062691491),(1230,9371761230047717007486),(1231,3691421734),(1232,6174728212),(1233,125909316288644),(1235,9076626847213192241302),(1236,1026877344453230628),(1237,753723),(1239,8523653165),(1242,7416419876731041906841),(1243,73752924623202166678782085),(1246,70126146975197199200444552),(1248,77075773301490041740353689),(1249,1031425481348817032),(1250,8560118008751278309512),(1251,8707705475438841536675),(1252,8560118009301034098824),(1253,729669461565677620),(1254,6778748973),(1262,67074169167898),(1263,14647012061241271173124),(1264,1062977070777671843),(1266,753715),(1267,9076798002144061079635),(1268,69822948237334),(1269,5906014237),(1272,55617340025843423485517960),(1273,1148521821110632604),(1274,6308945942),(1275,499958389490360388),(1276,4362215433),(1277,1040492),(1278,7416383839136319111304),(1279,6644228134),(1280,59380540940324),(1281,8523792494),(1282,7416383839136856023180),(1283,1040449),(1284,119989614149839495373144070),(1288,1318977),(1289,4949403174923987960913817177890964),(1291,55314591935999414864248897),(1293,604184865318429923084078465157),(1294,3557064729),(1298,100063477383175),(1300,7932928714643804045465),(1301,6899906537418279641241),(1302,57181383196717),(1304,73753035317191153861034117),(1305,328785314464317460),(1306,119859250946199),(1309,486447590608248900),(1310,71334187369106840803901597),(1315,1582216135920475978430958513922054),(1316,328785314934104084),(1317,3837377679277026476052),(1318,797228950245154852),(1319,9039877491847981359257),(1320,59380540940361),(1321,50583441170500),(1322,4362313753),(1323,17047142519),(1324,968375087236694163),(1326,69219046800125506727731340),(1327,55528894382085),(1328,1053944579265757355),(1329,815240603264786496),(1330,6174736404),(1331,8670816494189718904986),(1332,47832447205401),(1333,4353927054535982620710),(1334,50583440891924),(1335,539807145985594446414204797064),(1336,1582191373794443236556237485244420),(1337,3691421732),(1338,67626139844628),(1339,255045572327589054522597621764),(1340,454911946379567124),(1341,55531176271892),(1342,7248511027),(1344,1067479020399337635),(1345,1144008871808704613),(1346,6778478637),(1348,1941596),(1349,9002853380617992962196),(1352,3246874668697624141832),(1354,69217939963958634065576000),(1355,66497856833785376866992273),(1359,66497856896837421186056339),(1360,8188108877),(1363,55616823422429918951276689),(1364,6174449684),(1366,102266796204086),(1367,1099007517265797284),(1371,1040476),(1373,1099004218328064201),(1374,531473140380385302),(1376,3557179421),(1377,62870636635070971071570060),(1378,463918595274367001),(1380,30575489467444036638753360534628352070),(1382,35667370430758769427931209),(1385,1810559),(1388,9076798002144061104275),(1389,59379802636356),(1390,54432000147476),(1391,3691397142),(1393,6174728260),(1395,3691421725),(1397,121510666272797),(1402,905319193217540233),(1403,14362787959),(1405,56628540252201),(1406,531454995955261475),(1411,15053034105989635784749),(1413,7379400247656378327068),(1414,1153052361323290800),(1416,65289410679062857581273236),(1417,1810491),(1418,8191327264457341984921),(1419,3959857181),(1420,1810554),(1421,14362542169),(1422,300845505733192607123278528083850012336273),(1423,9002857885317668872356),(1424,73753035317191153793925252),(1425,3837170490052855488520),(1426,531476438982516806),(1429,4362444841),(1432,2251510887994791519974630409420804),(1435,9002857885867424719011),(1436,128657491853376),(1437,29140078370836),(1438,4353900032388328112166),(1440,56631627423780),(1441,4353679326865300561939),(1445,8412553066102185599013),(1446,1053962173263708200),(1447,6936804533563640979589),(1448,302093036734689081968336068629),(1449,67078128689202),(1451,193137990638882247014594248710),(1452,572024230804463647),(1453,38387748600715076633305108),(1456,52232909946900),(1458,4362461225),(1461,12913148741945569558548),(1462,1040478),(1463,490942942824472596),(1464,56628808704041),(1466,73751411787507996986376340),(1467,549504032302317587),(1470,3837251552646923583513),(1473,193138292870373179468906954758),(1474,125359158239364),(1475,77380034168492421826535621),(1476,486445941138989091),(1481,483357),(1483,549504032302391315),(1485,8449514104402369257605),(1487,141574247927602372103234391018089413132292),(1489,7248568412),(1491,8560118005452541960325),(1493,9408938480160462266546),(1494,3984965149812410720297),(1495,564532698138107373520033136656),(1498,17614096578915487738135293733546131472),(1499,486445941139087396),(1500,6174736451),(1507,973056536625205464232729034756),(1511,17282012691426659095524608977703845892),(1513,549471593823551514),(1515,3837377679275214405637),(1517,114912388489348),(1518,1765480329537863710),(1519,876589),(1523,13423386765),(1524,7564011842069960360093),(1526,91),(1528,468429891147571236),(1529,55616823408919120069165201),(1530,55531981414441),(1532,55530236583956),(1534,7969822189595405746312),(1536,65288746528717261757423752),(1537,7248191524),(1538,6778429485),(1539,30528254934611600232128518),(1540,3984965149813753020436),(1541,57181383073837),(1542,876645),(1543,59379802636308),(1544,8670816488142069334179),(1546,118477608307068424572575750),(1548,1017911384065999011),(1549,8560118005452542083217),(1550,7969961814379738636420),(1553,7969822190145161576581),(1558,396339309344661509),(1559,100617327509568),(1560,130307430326404),(1561,8191327264457341788313),(1562,9371761233896812986494),(1563,9445777915215808602288),(1565,47832715681817),(1566,70124486732196270763475077),(1567,8560118009301034123397),(1572,619044377583625478490983645330),(1573,9076626847213796245663),(1574,999917878962077875),(1576,1112518865903722660),(1577,1144042962843959422),(1581,851283137400242204),(1583,628940037776913478527738871934),(1588,6973684503756694421532),(1589,64877360504854),(1590,8449455562006669369497),(1591,33551713352943919494979625),(1592,463897152649986056),(1593,55529297059885),(1594,73752924452054386326397076),(1595,486445941139251220),(1596,59380406493204),(1598,1941631),(1599,3837377679275214446597),(1602,73751264213560904868110469),(1603,7896021708000048857174),(1604,8052418705686226328834155154030596),(1607,815244452360765504),(1612,75566940623001156840734867),(1613,23576451761893328933814278),(1614,609122116668419432823647404168),(1616,7969817698090406273160),(1618,55617340003333672759754888),(1620,65288783422208707308732549),(1622,9408663734191557648528),(1623,65289927187904619238072468),(1624,2941263861339510191078807211196422),(1629,7932937721293034430615),(1630,1053967671761666148),(1633,73753035317191154129772708),(1634,468429893160738821),(1635,65288783485254154289569928),(1638,56631157776457),(1641,434195),(1643,1031423831544315944),(1644,1026930677746540588),(1645,118781315506006526395465732),(1654,60755754297986471634763909),(1655,9999671349),(1657,846777897163456533),(1658,9002839869818506780819),(1662,8188158051),(1666,69217939963953137581228180),(1670,1031427131354554541),(1675,1825610005946804693134737693458438),(1676,815242252061605928),(1677,6973684503757633945628),(1679,531485236149411907),(1680,815246651652546713),(1681,68915450200581002192322588),(1689,70124486763723117422739619),(1692,30240126844950),(1698,59380608049219),(1703,680108420825276486),(1705,534852968530387177594783252633),(1707,73751411787507996181037093),(1709,9002853380617993003156),(1711,468429893161033796),(1712,3732416506929425325266455986593936),(1713,83571407069208)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2481022 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x69e2e2825b0b55 0x1004217852f0a7d 0xd0c2ba8bab0b32 0xa9417a827f00da) (w 0x1a1c12085e112ee 0x4e409e84f90d4e 0x1fb4415839500e2 0x2f402d886100ee)) (q (w 0x69c4518a0711de 0x4e443c81b9175e 0x24404684870906 0x112c22484450126) (w 0x203209cc0bd0d1e 0x259c2a08175033a 0x13406c839518da 0x10ac0bd882b0cb6))) (q (q (w 0x313443c869d02d2 0x1fb427d8b1509ba 0x121c241848100ee 0x1a1c2e180450d4e) (w 0x23442788085175e 0x1124048868f0272 0x112c0468093088a 0x228c05e805b10c2)) (q (w 0x16e05e868f0d32 0x121402d86e311bd 0x16e05e868f0906 0x126a042c2411309) (w 0x149429384cd0bfa 0x1d5c03b87dc811b 0x424343835d076e 0x24e03b883e8123)))) (q (q (q (w 0xe843f040bd8fba 0x8cc03b857d15ee 0x1f6a06cc6b50686 0x19bc25980d90002) (w 0x6443a681850302 0xad410181970336 0xb6c1718a3d055e 0x8cc6b187f9076e)) (q (w 0x4143f4824f0fc6 0x3660848077021a 0x1ad41ed81c90499 0x4143f4824f0fc6) (w 0x1f6c06c8307021a 0x36419180770212 0x93c48f87e281b3 0x1dc08681050fd2))) (q (q (w 0x2f406c85fd0212 0x98439140d98212 0x2dac3b987710e76 0x29a42a9854d05e2) (w 0xb4429087330de2 0x16c34684f5066a 0x16f437c88aa8273 0x177c37c413d8b76)) (q (w 0x2e5c011800282d3 0x159c3478a011812 0xd440a28003827a 0xa040f5889d0f5a) (w 0x93c44386b509ea 0xa09ec1691156 0x7ac44e87ad06a2 0x18c09c88708007))))) (q (q (q (q (w 0x22ac09e88af0006 0x2fa459c850502d2 0x7ac44e89871822 0xedc27a82810466) (w 0xe12788870d6a 0x265454081470dad 0xa644cd4063876e 0x2654540806313c2)) (q (w 0x3840014063876e 0x2f4082810d1086 0xe08480d90fca 0x278416584550759) (w 0x10f2031c23300c6 0x12a427a84c90b02 0x22ac09cc3350d22 0xd841c7887100c6))) (q (q (w 0x210c127888701c2 0x1f9405e8105021a 0xc2fe810901b2 0x25c409c887080c7) (w 0x265c4ca86691156 0x1f9407088a700c6 0x434421824f110e 0x42405e83b7020a)) (q (w 0x292031c00301b2 0x66c15785170a92 0xb8c16d819300f6 0x19bc4c38c110dae) (w 0x8cc1db89970cd6 0x17f4082810d1086 0x80c5d583cc8273 0x261c60886d705b6)))) (q (q (q (w 0xd8412783430466 0x4140868843071e 0x17f40318139076e 0x36408480bd0006) (w 0x18e0ef80008007 0x93c08485290001 0x208c082810d1086 0xabc38182d88273)) (q (w 0x4f60ef81e7014a 0x8cc1db8139032e 0x4e6082810d1086 0x210c11983b70279) (w 0x4f60cb8105021a 0xad40c884bb00c5 0x18e050824f05c2 0x8cc1db8c110dad))) (q (q (w 0x18c0cd8000828b 0xedc08481450e06 0x434421824f0466 0x184459c4063820a) (w 0x4f441180630c32 0x2f406c80030272 0x128421d40038212 0x9bc52c841a80c7)) (q (w 0x16c53841398f66 0x51602d8a76827b 0x1bfa0a3c05b0455 0x16c3b1417b80b6) (w 0x61602d870c8303 0x1da20c8c05b0e29 0x16c391419380b6 0x67602d86fc832f)))))) (q (q (q (q (q (w 0x113a0d3c05b0de5 0x16c5da41b980b6 0x7ce02d85a0837b 0x1892115c05b16ad) (w 0x16c603426180b6 0xa6602d8b82850b 0x291a15ac05b0e25 0x16c64d42d980b6)) (q (w 0xbee02d8d1685f3 0x30521a7c05b12bd 0x16c5e7435d80b6 0xe8602d848c86c3) (w 0x2c1a1d6c05b1255 0x16c5cf43cd80b6 0x6ce02d81b287b7 0x1c7a162c05b0589))) (q (q (w 0x16c25743f180b6 0x10be02d88748857 0x255a0a9c05b02a5 0x16c069444580b6) (w 0x112602d88b681a7 0x3da225c05b11f9 0x16c1cb40f780b6 0x27602d809c872f)) (q (w 0x3c2227c05b0ba9 0x16c02f40f180b6 0x16e02d80e680bf 0x5ea073c12d12e5) (w 0x1d540c0446b926e 0x11ee2d9891488e3 0x253a006c5b50019 0x4d46578c230206)))) (q (q (q (w 0x295c19f83911452 0x1a4443688f909f6 0x2640f74481804a 0xe4409a899883df) (w 0x21b447c81e9067e 0x1a2c01286910902 0x120e2e8864a8903 0x121623485e703e5)) (q (w 0xccc33380d106a9 0x34601281c50b06 0x144c374886b0c9d 0x1944370864a8667) (w 0x12362f185c6890f 0xf541eb80b10589 0xc24188813c8163 0x7643b78b23042e))) (q (q (w 0x5a0ecc25b00b2 0x127c2204495894a 0x25dc50d8b208883 0x12c12086870aee) (w 0x39e28a80e6895f 0xdc2259c7030c99 0x13e429f44b78cd6 0x129404f864c8a57)) (q (w 0x152604f879a8a5f 0xa722b0c39111d9 0xe3c13785af0646 0x11bc00b45638472) (w 0x2e1c3c445818a82 0x168604f85e5001e 0x5d22d5c4e108f5 0x11b432345b583ca))))) (q (q (q (q (w 0x79c05245c78b26 0x17ce2e18acc8bab 0xd1e1a3812d0f45 0x119c1a980f700bd) (w 0x167436989e50d62 0x18366698bed0d9e 0x189608381010f19 0x10ac429824f18be)) (q (w 0xd544a189df1136 0x1dc3fc88cd0faa 0x249c02d46298dbe 0x226c19786b5123e) (w 0x943ea885318be 0x16c107842a80b7 0x79431480e1097a 0x146429285211032))) (q (q (w 0x2fb466986df0c1a 0x1dc3fc88cd0faa 0x83e1c9817c80b7 0x2472314c5030f19) (w 0x2334329c42b19a6 0x7840b946858faa 0xe54176886b0266 0x2a7a099c4fd00e2)) (q (w 0xe5435042ed8766 0x841ad44fd8d0e 0x4dc05240238046 0x4de096810117e6) (w 0x12c13489b70f19 0xc1c1ea88ae8d17 0x1a2c59084b90d33 0x15dc02584fd095e)))) (q (q (q (w 0x12be1208687072a 0xbc150831f04fd 0xe5400480650972 0x23e213fc2410d0e) (w 0x2064292813315c6 0x1664590810907de 0x1e341a1857506de 0x13f4120868704fe)) (q (w 0x4ce1ca85df095e 0x12fc257c2110759 0x133425584ad01f2 0xcfc514468b898a) (w 0x1a4452b826f11f2 0x133234ec3950d1e 0x28b442946a18a4a 0x167429288191a42))) (q (q (w 0x4cc48185c907ea 0x148c0c946a789e2 0x3a426287010a3a 0x28ec330856b003e) (w 0xfd42c38c770b1e 0x12ba291c4f10b92 0x214a257c6090c02 0x3e425786ad8dde)) (q (w 0x133425584ad097e 0x23343ea8525098a 0x2a0a257c1331206 0x1b5e09989031a42) (w 0x12be36b84af1031 0x81c2b886990549 0xe542c3858f0ace 0x12bc03881331206))))))) (q (q (q (q (q (q (w 0x2712257c6a711ba 0x40c5fe426d84da 0x1f141518c3510d6 0x16f42dd8071072a) (w 0x2922b8c1331206 0x26745fe8175059a 0x9b434e857104d2 0x16ec09989030b7a)) (q (w 0x12bc27f839500e2 0x1ab2134c6a711ba 0xb344cc426d8c0e 0x15c627f88dc895f) (w 0x4d425746998d4e 0x127c22144af8e0e 0x4242da469d8bc6 0xfbc34c869c8b6b))) (q (q (w 0x1a9c46e807104d2 0x16d43e8881884d3 0x2374038826909ce 0x240c13683950d4e) (w 0x4ce35388dd0266 0x6d417889f70129 0x2af41fc85a5015e 0x10442b383f5199a)) (q (w 0x2be07786a0812b 0x1fe4134c077115d 0x2aba099c13304db 0x179c2f946998482) (w 0x1ac436686a18bd2 0x147c4c6805e8d4f 0x23343ea82848d5b 0x1f542ff86050d5a)))) (q (q (q (w 0xa163e88c05119a 0x127c0f284ff0a79 0x33141fd83ac8d5b 0x2e24365865b0b0e) (w 0xcdc39646d78e86 0x1b7649b82b5041a 0x3e41fe8add1989 0x1b740fb8afc8dc3)) (q (w 0x1b5c3028181075a 0x1cfc3e741f78e86 0x47c08e817b027a 0x4f61a28c98823b) (w 0x221a36bc243136d 0x127c32346dd8ece 0x1ba627f8b108dc7 0x14f2188c3110455))) (q (q (w 0x127c28046ed893e 0x5ea379c5430a82 0x5a37cc3130616 0x592250c1e90942) (w 0x150441a8817060a 0x1a8c27d86eb0186 0x596222891e8187 0x1bf60f481e10149)) (q (w 0x211237fc8c71005 0x5ca383c8dd135e 0x21a2386c07109fe 0xcc3bb47118bbe) (w 0x1c5617886268e27 0xafa38fcb1d0a79 0x312c33483bf155e 0x75c179886b0646))))) (q (q (q (q (w 0xd2413382310246 0x281c45041d78726 0x1ddc1a58cad11ba 0xafe035806503ae) (w 0x223443582d70549 0x281c46e83c10792 0xafc45084fd10be 0x16f446c83930b76)) (q (w 0x20d446e42d78b86 0x12e4391c327140e 0x23640eb82d70eee 0x16ec2e185bd1142) (w 0x301442242d78726 0xf0450388dc8b77 0x30f2396cc73111a 0xa446e472f80ca))) (q (q (w 0xd243a1ccad0e77 0x32b4383474d8eee 0x1ddc46c8349045a 0xa741518c3f057e) (w 0xe4c43580a504d6 0x19415f874c853b 0xa7409881e102d6 0x78645083930286)) (q (w 0x90c11d85bb11b1 0xc9c15289c90eee 0x8b40b1429d80d6 0x99c39688450646) (w 0x19415f877711b2 0xe4c450829d03c2 0xa944e487128547 0xa740f082a30e46)))) (q (q (q (w 0xa820f0c8a10726 0x4ca14ec267045e 0xa941938029195a 0xa743bb827f047e) (w 0xcfc45083930286 0x1ac15f8742853b 0x78442f833f053a 0x1d0a0f0c8a10286)) (q (w 0xcfc450814300d6 0xa860f4816a853b 0x32b41c482a38726 0x19a464e80290266) (w 0x22841c9814306de 0x1a9464e45bb867e 0xa43bb813304ce 0xe4c0a185bb0216))) (q (q (w 0x177c14e833f1142 0xd4a14ec90f03c2 0x22840a1873b1272 0x217c0f085df040e) (w 0xb5c60545bb853a 0x202c58b888c8e0f 0xe241c981dd0782 0x2114191829b04d6)) (q (w 0x1c1e1c980650e0e 0x1cea066c0cd1285 0x25742ef81430e0e 0xa7442f828103c2) (w 0x24d2383c5bb1142 0x223446e832f019a 0x21141918a2b1382 0x22c43dc868f180a)))))) (q (q (q (q (q (w 0x27041938cac819b 0x3343bb47138692 0xa7442f85bb0e0e 0x33614081e112ba) (w 0x32920f0c3491959 0x1a1c201429d8636 0x195c405431b8216 0xb12201c0e101f6)) (q (w 0x32b444680a71272 0xa0450388dd0782 0x13f442f834b0f72 0x40c15045bb9142) (w 0xe4c396885f0e0f 0x237465688d9025a 0x22842dd81430052 0xafa2ddc0cd0696))) (q (q (w 0xa0439688d912ba 0xa2391c8a10b76 0x2374391885f09fa 0x50c2dd806b195a) (w 0x16ee066834b1142 0x704052806b0545 0x19bc24780df04d6 0x40c11c8cf50cd2)) (q (w 0x706096834b0726 0xf0420189431119 0x257415f89c28547 0xa8c46e80290afe) (w 0x22841c981430502 0x16ec42281c110be 0x1bfc44b40cd819a 0x70607081011286)))) (q (q (q (w 0x17c2151c12d142d 0xd5427883310dbe 0x15fc3d4888906b6 0xa8c07081c11286) (w 0x1ac06482810782 0xcc42f841c18586 0x14441aa86df17f2 0x38408084e71032)) (q (w 0x2334166816b02e6 0xa0416181c10faa 0x1ac09680c90726 0x5cc273805a8383) (w 0x112215fc68f059a 0x200c1eb83d50616 0xcbc0218889107a 0x1a3c1aa86630662))) (q (q (w 0xf0415180e10202 0xe4c03581c1057e 0x4b406682d70d1e 0x70465686848383) (w 0x15bc2f842a38696 0x4da15fc2bb07f2 0xe4c51484b504d6 0x2542f841378696)) (q (w 0x23e427782bf03da 0x3ec00f8819026e 0x125c44d8943126a 0x32b43ea88cd0546) (w 0xa04064834b0382 0x4de06682d70d1e 0x19403581e11011 0x4ae0958ac08383))))) (q (q (q (q (w 0x4ac0f0c4fb0abd 0x1ac052412b808a 0x229c50388f88547 0xe4c19382e8859b) (w 0x772121c24300ca 0x12e450d82f5070e 0xba633886810726 0xba217ac3931175)) (q (w 0x1ecc09588110bbe 0x32b418d88650836 0x195a121c243059a 0x4dc43242e98cb2) (w 0x229c121880909fa 0x106c3d982cd0daa 0x8c40e08c9c8487 0x90c008834904ce))) (q (q (w 0x90e16686a50726 0x121a185c93510c9 0x26419388c90b22 0x1eac21b8cad078e) (w 0x22b41c985e1080a 0x1a9403883470092 0x1b5c404431b859a 0x32b434086710696)) (q (w 0x26f4024831b00fa 0x90c03885e1068e 0x10fa121c2cd0726 0x1a042aa804909fe) (w 0x9ba18dc071059a 0x32b4372807d0092 0xc6e16683930636 0xcfc432832b12a1)))) (q (q (q (w 0x100e12188f5070f 0x100c42583230e5d 0xd2c1a488090726 0x32b404c87928807) (w 0x2d0446a4437859a 0x81c21fc24311ea 0x2641c9886b054a 0x10dc1668cad00d6)) (q (w 0xc6e18d8403086f 0xe2174c2e90599 0x181c528440380f2 0x23542d7824311ea) (w 0x1c4a224c31b0bc6 0xe417a422d845a 0x204414e86590102 0x4dc09581c11012))) (q (q (w 0xb3436a88a70726 0x4de08584028073 0x4dc404812d0e0d 0x219419f8cad00d6) (w 0xb3411683930072 0x8ec24788088073 0x212c1168039052a 0xc6c2d785e30892)) (q (w 0xe616686a50726 0xa6c14e838903b9 0x224a09bc3230726 0x4ac43283b11726) (w 0x17f417181371022 0x26d416b85670b0e 0xb341c983230076 0xc41f7824311ea)))))))) (q (q (q (q (q (q (q (w 0x212c16681c10072 0xee01c88eb07ce 0x115c23a807f1099 0x4de003840c8257) (w 0x4ac0ff82390771 0x4dc22b847500fe 0xba465683c70642 0xec1a583c1091e)) (q (w 0xb3435283931096 0x121a01dc0390486 0x11b423a82950526 0xe412182cd026e) (w 0x1fc0be840a80ff 0xb341c980070792 0x83a03fc0390486 0x26401c807f11d6))) (q (q (w 0x31a095c2cd195a 0x88c21f4137894a 0xb320eec24311ea 0x78c1dd41ff8782) (w 0x11b40ff8369119e 0xa5c0ee8865080e 0xe4c656812b086e 0x9bc01d82c30486)) (q (w 0xc401a88eb059a 0xe1c01c807f07ce 0xee01d824311ea 0x23ac14d83271069) (w 0xe4c01d848f0382 0xe601c82cd0d4a 0x32741038c870615 0x99c0e083c11126)))) (q (q (q (w 0xe4c01c80110692 0x2fca008c2cd0d4a 0x32ba01cc7ff1396 0xe144cc403b89f6) (w 0xe4c6118ca903d2 0x4427d86ab026a 0x4ae0f4817280ff 0x11458a41c180d6)) (q (w 0x2664052870d038e 0x28a4135826f0382 0xe4c27d807f183a 0x4600886ab026a) (w 0x21b203fc3c11005 0x16fc04a41dd940e 0x1f401b88c883ff 0x75c25c8826806f))) (q (q (w 0x32b2107c39310d6 0xe4c1a482311836 0x15fc24788270e22 0x8b61c9886d0d4a) (w 0x1c444358615090d 0x22406342438afe 0x129443589c30486 0x1ac0f48039031e)) (q (w 0xd2c09683c9195a 0x21b41168267104e 0x13fc22040398726 0x281c01c408980e2) (w 0x83c1e481dc8073 0xe4003857f0e22 0x83e0cb8bdc8073 0x64a116c46516c2))))) (q (q (q (q (w 0x11e443642438e7a 0xa4e01c81430052 0x50c014883510d9 0x66c29e42958072) (w 0x1ac06381750e3e 0x944247419b83d2 0xb41fc89a7104e 0xb6008839302ae)) (q (w 0x13a4208819b1592 0x31c23b807d10be 0x21ac25280490d36 0x21a426783930f26) (w 0x21b435280110952 0xa4c01c81430052 0xa540f4806b0132 0x209c03c81368337))) (q (q (w 0x17ac0ae81e9025a 0x1e603583930132 0x1e4c252802d018d 0x13fc42f807902d6) (w 0x4443484cf0726 0x50c014886d0d4a 0x5740f4806b0072 0xb614a80990336)) (q (w 0x66c01680790381 0x3582016c393052a 0x1d201cc099036e 0xe40b5816f09fe) (w 0x26419f80070206 0x150a01cc3910262 0x166c28c86390c76 0xfd448184c71642)))) (q (q (q (w 0x26740fe84c907de 0x284c27380e10216 0x19bc33f88dd03de 0x2644cc8c4b094e) (w 0x4c419f8675038e 0x151203cc3910792 0x66e2638519093e 0x10d42cc8b3d1205)) (q (w 0x23e458a840f0862 0x7f42e2819b09d6 0x253c1f580e104ea 0x13fc611816f02e6) (w 0x71c503883700f2 0x19d4625899904a2 0xcfc33f866f094e 0xe441e481310132))) (q (q (w 0x12a40cd40798072 0x5bc47c80e109d6 0x8b20cdc4ff09be 0x10442548b250ada) (w 0x5ac47c80e10576 0x7bc03a84f109f6 0x9ec004819b11ba 0x4c40d580990142)) (q (w 0x12040e381bb119a 0x2e5a0cdc38b04a2 0x2a841ed828d0b06 0x240c1fa86b50d9a) (w 0x237450985cf0d0e 0x5ac27384ff009a 0x1e344ce80191846 0xcfc128819b0e4e)))))) (q (q (q (q (q (w 0x1f5403c80390262 0x226c0dd8837119a 0xe441e48481077e 0x1dcc1fb8c888073) (w 0x13240f586b90ada 0x26745b0822d0a72 0x2374509855d01c2 0x12a446687d50356)) (q (w 0x149440c407989d6 0x38408489a10337 0x145403c84ff02de 0x28a44b988f90cd2) (w 0x4c419f84810072 0xf241df889b0376 0xa201cca070722 0xcfc05d40798d0e))) (q (q (w 0x13415040bb8722 0x94413b828d014a 0xf5a0d5c515071a 0x65c3b885390362) (w 0x6ac08a89f50a0e 0x13142c584690ad2 0x13ec3c088f90952 0x2d044668391067e)) (q (w 0x172c2788a4b01c2 0x20620dbc3f5040e 0x15a41d680e90b6a 0x13402884690ad6) (w 0x16dc262858b0a0e 0x4b4254878113ea 0x32bc05d88f9022a 0x292c28a80e1036e)))) (q (q (q (w 0xcfc27883f51682 0x172c46687d50722 0x118c46e41b7840e 0x28a44b088f88383) (w 0x4244ce881903fa 0x7be1c8833f01c2 0x95437a890d0309 0xa3466280c9062a)) (q (w 0x206417285b70522 0x7940268af50ace 0x2ec0b781710a2a 0x23343ea839103de) (w 0x6dc46e82070b96 0x5620b8c039106e 0x264c0e0897f07de 0x2af42db840f009a))) (q (q (w 0x4b409a88f909d6 0x15fc2408171022a 0x6dc46e82070b96 0x237427f8039106e) (w 0x56641b8039036e 0x122440c856110a5 0x5c625484c50a4a 0x15c41fa84fb11f2)) (q (w 0x5c20dbc5cb09ce 0x66c26641718b96 0x23e465780e10212 0xcfc27883f502e2) (w 0xc0457a419b8722 0xcfc3558a29095e 0x2bd409541c18722 0x4ae1c48301014a))))) (q (q (q (q (w 0x18c0b9840f1a9d 0x18e0528af503d2 0xdba0b9c49f073d 0x19cc3348c19133a) (w 0x1e3422d836e83df 0x7bc1c6848f02aa 0x4ac17e817300ce 0x12040e08391067e)) (q (w 0x13ac0b883ef00c6 0x66c46e81c111f2 0x5640db83910902 0xea031c039106e) (w 0x145201dc391067e 0x328405d804d18e2 0x6d4235404d825a 0x9540288057157a))) (q (q (w 0xa442088ccd04b2 0x173c145825101ce 0x13ac02684ff11ba 0xc3c064803b11f2) (w 0x8dc429899d0f1a 0x23343ea8207048e 0x1362408687005e 0x1a1c028c4b106dd)) (q (w 0x2374278808c80af 0x206402b88f90382 0xdbc3c680e10212 0xbc240804d19ea) (w 0xcfc03189030d0e 0x13641b80390722 0x1e1202bc41b0839 0x18e0178247046e)))) (q (q (q (w 0x17ea044c5e30111 0x181402f408d812e 0x128c2ad41558bfe 0x5c62f082a482b3) (w 0x60204bc0970e61 0xe40954173838a 0x212c00888451452 0x20fc27384eb09e2)) (q (w 0x66e19f80bd0722 0x3840dbc1170ff9 0x31b434385f70122 0x2f419f884f010a) (w 0x4426787928123 0x13c43ce809103fe 0x214c1e480110d22 0x211441f8a07017a))) (q (q (w 0x1c9c02281e08123 0x1ff4028884b026a 0x321467a80030f0a 0x2f41c8833f06de) (w 0x14641f8a0710a6 0x11e4252809f10f5 0x1ad43cf86cd0bfa 0x212c41e8691012a)) (q (w 0x1674292803b18b6 0x1a1c1b2884f19b2 0x20e41c8833f0f3a 0x214c42285cf09e2) (w 0x14bc3cf41c1940e 0x2541f841ef88f2 0x1b342fe81ef0822 0xf5441e83070d6a))))))) (q (q (q (q (q (q (w 0xcfc420879d18b6 0x173c2788bed0722 0x206c5038853108a 0x20e441f80bd0122) (w 0x63c4f941ef8d22 0x7bc41f8a0710a6 0x7bc01d884a83df 0x20fc0e0805106c6)) (q (w 0x20e4048881b017a 0xdac0228a4e80a3 0x40c3c281fd04ea 0xec51484fb0216) (w 0x213a085c391067e 0x1a1c0e0c0e114f6 0x135a0f7c36b06d2 0x213c5a081ab0712))) (q (q (w 0x1e41b3868710a6 0xe4403b833f0cda 0x211440d85cf0072 0x18c0e041ab840e) (w 0x7bc0d589890916 0xcfc085884b0836 0x24402888450722 0x14641c80bd107e)) (q (w 0xda40708003036d 0x2460cd80bd0722 0x346403884ff1941 0x42e05e80911036) (w 0x66e08183cf1279 0x1b2031c68700c5 0x2e4c3fe806d89fe 0xf041e3883d15ea)))) (q (q (q (w 0x18c01488530072 0xa0403b83910336 0x20fc05e80910216 0xf0403683ba80c7) (w 0x214c1e483c715ea 0xe4441f8063140e 0x13fc0954063817a 0x20e4031805080db)) (q (w 0x18e11b82d480a3 0xafa048c49f0a7d 0xc9c3e0410b839e 0x42a0cdc5bd106a) (w 0xd4c4a18cd301fa 0x1e74422841b0f66 0x14441e832f1082 0x206c05e8011099e))) (q (q (w 0x13fc456410b909e 0x6ae03883470092 0x214c352884f0216 0x44267883f140e) (w 0x1b1a085c81b017a 0x1aec35c819307f6 0x334c2b387010cce 0xd4c1038213120a)) (q (w 0x21043ce80710336 0xcbc2548a5f004a 0x2f400884eb00a2 0x172404a81f08337) (w 0x42c0cd88450836 0x214c00884cf09d6 0x1e7441e8a07017a 0x206c41f8051004a))))) (q (q (q (q (w 0x28c31a8c1a8217 0x14542bb826f091e 0x281c41f40a38726 0x66c1e088528337) (w 0xbc412f410b8216 0x17620cdc5a50b52 0x29ac13741b788f2 0xf0441e41c184a2)) (q (w 0x1e74503885301e2 0x42c41f80511082 0x42e48f883c80a3 0x73e49a820b0889) (w 0x2dba0f7c5cf16f9 0x21403041f18a42 0x24c441c40858d0e 0x213c2fe808503fb))) (q (q (w 0x20fa042c0511076 0x14441d884101a6 0x144498883a83ff 0xce450484c88417) (w 0x20ea116c665066e 0x2fca12fc05115be 0x64213dc109072a 0x95c12983ad0242)) (q (w 0x9ec40d85cb17ae 0x4541bc8817014e 0x20e44b387fd04be 0x1a4c0ff883d0416) (w 0x8b40c980930fba 0xdfc0f8818103e6 0x2104028883b10a6 0x1b2453a41218f3a)))) (q (q (q (w 0xa441f41218242 0xdfc0f881f30afe 0x48604988410242 0x1b620f8c33916ed) (w 0x1ac4028883b0d26 0x25aa0ffc1210bce 0x2462105c6930b8a 0x26040078649018a)) (q (w 0x214a116c479013e 0x213c2fe822d03fe 0x179c40d820b0bfe 0x14441d81210bd2) (w 0x4842ff808503ff 0x9fc27e8784810b 0x2140fe85df13c2 0x17f4028883b03fe))) (q (q (w 0x17fc42780930fba 0x18c1b840858242 0x48604289fa8127 0xd041768c5b0125) (w 0x24e41c86870ffa 0x1ff441c81090216 0x7943fe410b9262 0x303c28c85250a82)) (q (w 0x21426880bd09f6 0x42c66c41fd88f2 0x26443fe81e50d5a 0x2f460785190a4a) (w 0x11e404280511076 0x214a042c1fd1096 0x20f2042c0850242 0x210462d810b81a6)))))) (q (q (q (q (q (w 0x20f2090c0511076 0x14640f280d305da 0x384028883b1082 0x143748cd883fb) (w 0x140c42583c315c6 0x346442981fd0756 0x4841e783690052 0xa041a880e10ffa)) (q (w 0x2f41ca883f00ee 0x1c427f869c800b 0xfbc0f9857f19b2 0x1b4c2ce86b108ce) (w 0x1429289670a3e 0x160428841017a 0x119c0f985cb03ed 0x147c369859d0d62))) (q (q (w 0x3e4074852512ce 0x1a4c04288410f3a 0xdea0fec0511076 0x840fb81ff8196) (w 0x1e745f689e50b3a 0x1a4c2e580851082 0x1440d80511076 0x1bec19b8afc845b)) (q (w 0x2b8c01080ff0e36 0x18c06485031096 0x21043ce834106e2 0x20ec1a880e10d26) (w 0x42c34387fd00a2 0x2f4420822d109e 0x206c0fe812100ee 0x20fc028883b000a)))) (q (q (q (w 0x97a031c08506a2 0x20ec04283390196 0x113c12f410b80a2 0x87c3318291062a) (w 0x42c1ed8cc50036 0x172c0fe8077010a 0x214261879d1082 0x7c41ed410b8a42)) (q (w 0x159c2c38cc50d92 0x24c085884e8243 0x14640f280d3107a 0x2f40fe87fd00c6) (w 0x2140708841107e 0x20ec002881b06a2 0x1484090400580a2 0x24e19c8b4280c7))) (q (q (w 0x42e00d801f0519 0x12b4090cd5f07b5 0x1acc0c041fd8cc2 0x1e74306422d8d62) (w 0x95e00288391082 0xffa12fc1ed133d 0x33f40c0427b88e2 0x95c25e851b0cce)) (q (w 0x20ec349832d045a 0x3f43ce893700a2 0x1441c80eb1082 0x14843064085810a) (w 0x20e4420879d010a 0x97c1a94085800a 0x14441d832d010a 0x13c4002c0051072))))) (q (q (q (q (w 0xa603b8028810b 0x5c61ca807102e1 0x210402880d31075 0x95e060801680a3) (w 0x175a12fc4a1102d 0x13ac002429188f2 0x134412f42939096 0x2114273885308f2)) (q (w 0x21400280bd140e 0x161498051107a 0x3442c185090301 0x17fc3028353156e) (w 0x54a028c6af13f6 0x1441f40858cc2 0x2f624f8bda800b 0x1312068c1df0ba9))) (q (q (w 0xbda0a9c4ab0a3a 0x1a2a149c5b3013e 0x18042e483f51772 0x12ac1d642958c12) (w 0xc0a14bc4c5095a 0x125214dc49f08c6 0xa761e188170dfa 0xad2150c0770fbd)) (q (w 0x1312152c0e50a42 0x13cc1fa8c7f03fa 0x9bc03941fd8b9a 0x24bc00240738272) (w 0xafe17382aa8273 0x2684571802101fd 0x137c14e8cba859b 0x1f7c37584fb0c62)))) (q (q (q (w 0x77403b84d108f2 0x19bc335866906ea 0x6c42ae429d90b2 0xf5c04482fb10be) (w 0x124595881d07aa 0x19ac42d87a108f6 0x1c2c5f688650952 0x1dc3ef81dd08f2)) (q (w 0xb9e17d83d485ab 0xb5429889f5024a 0x216c3d08bed0e16 0xa7642c829d10ca) (w 0x1be216ac6fd002d 0xde40d783390a5a 0x1c442fa825106ee 0x2cac1ea83d7103a))) (q (q (w 0x12c2bf86930f42 0x216c42c872b10da 0xfd42c342e98286 0x181c2e486cd0cb6) (w 0x216417482a085db 0xba642f82ed10d2 0x2d64305850705f5 0x2db41ea8ab707ae)) (q (w 0xbd634986af13f6 0x30c08a851918d5 0x1f7c27d847909ba 0x11434984d100ee) (w 0xbd443686c110ca 0x216c17480d310ae 0x1942061c7a110b2 0x13e426880170182))))))))) (q (q (q (q (q (q (q (q (w 0x181c4bd8479093e 0x2adc369886d0bfa 0xbd623c853e85d3 0x13e424f81dd09a2) (w 0xbd624f82f483bb 0x30c174851903b9 0x27d2061c85910ca 0xf5c17381b1035e)) (q (w 0x21643d0885b0186 0x20720eecbed0a42 0x1f7c0248b2b0112 0xf5c23c835d0b42) (w 0x182c3598869032e 0x1b3c43685fd0c0e 0x89c0ee8ab70da6 0x216c06184cf053a))) (q (q (w 0x77642c8bdf0f42 0x64a055c0b30155 0x64428f83cd11ca 0xf541898bdf05f2) (w 0x6c40d789088167 0x64403b80b28323 0x217c277822707ae 0x1e8442c80c303ba)) (q (w 0x8f400240c390b6 0x77603b87f08363 0xfb200dc01b06b5 0x2524002423d8af2) (w 0xb9e03b87f4853b 0x54005801307d1 0x8d611a800485d3 0xb5217bc3cb0511)))) (q (q (q (w 0x8413d42d5893e 0x167453286b108ce 0x9ee5f686cf0da6 0xb1217cc6170009) (w 0x142c51842c58626 0x91c00243018496 0xc0e24e8004848f 0x29b2185c6150b8d)) (q (w 0x13e4024430f89e2 0x90466143138886 0xcd4058431b8d0e 0xc866b187e48163) (w 0x18cc128861f131d 0x38e20c85b101c6 0x31d219bc4f10fd5 0x198c1b943438686))) (q (q (w 0x1484217420b8416 0x201435688a08693 0x1774328434b8a9e 0xf942d4435d893e) (w 0x44411436387c2 0xac4002436590e2 0xd9e27d85408563 0x149a1c2c9c70009)) (q (w 0x20b21c3c4f501de 0x394548438b89e2 0xa3c16486cc871b 0x1e1a0f7c05903de) (w 0x47c20941d983b2 0x1d644ff83770b52 0x230c10b82090dea 0x4743c3420984b6))))) (q (q (q (q (w 0xa3405681db009e 0x171410581d90412 0x7da0ecc69304b6 0x1b8408b80e917da) (w 0xb1c48f82ac8413 0xab61db8004842f 0x12163c3b50009 0xc8c00242398472)) (q (w 0x92612480048593 0x12122c2450009 0x8ec00242338466 0xc8e1d880048477) (w 0x121bbc6190009 0xb0c1dd439f8c22 0xec648b80048757 0x12171c2e30009))) (q (q (w 0x20c00242db85b6 0xb7616e80048107 0xca2170c2e10009 0xb0c04343298586) (w 0xace1598004810f 0x12040c0810009 0xc7400242b7856e 0xc961928004863b)) (q (w 0x12157c2af0009 0x2a2c002407b80f6 0xede54b8004876b 0x121dcc2c314c1) (w 0xb0c2fc43bb8e06 0x44608880048797 0x6221e6c89f0009 0x297400241898586)))) (q (q (q (w 0xfae62f8004879f 0x121fcc8e10009 0x93c002440388fe 0x101e44c8004849f) (w 0x12205cb9b0009 0x1bbc002440d9a1a 0x10c653380048833 0x1221ac4e30009)) (q (w 0x22e400244378afa 0x6fe0df8004887f 0x12220c2c309d9 0x15ec00244438ed6) (w 0xaf616182bc8893 0x12161c5eb0009 0x35c002445b8f36 0x119634b800481af))) (q (q (w 0x12235cb370009 0x62c002415d82ba 0x5a60b480048317 0x12236cb4f0009) (w 0x152400241d583aa 0x11d62b1800488e3 0x1223fc4b30009 0x184c00244819ab6)) (q (w 0x163978004890f 0xe5c980031009 0x1f0a173c2e71155 0x20ca247c0130016) (w 0xdaa24bc2470472 0x1f8224ec3410646 0x128e43884a180ee 0x210c443834103a9)))))) (q (q (q (q (q (w 0x3a426341d58886 0x13c41ed4443895a 0xec2257c5cb07ea 0x10c40ca817f0776) (w 0x16f423a43b18682 0x12f601a8b848967 0x123a26bc5df155d 0xdc618448f802a)) (q (w 0xde04c83a500fa 0xd621d2c0770fd5 0x4941bd43598c0e 0x14845d1858c824b) (w 0x7d21fdc60507f6 0x124441b41f58932 0x14ec28044df8266 0x1d2a271c53d0a86))) (q (q (w 0x13c18c811d178e 0xa34056828b007a 0x96c349836303b6 0x8dc3cb403d8b8a) (w 0x18c6378626809f 0x146c2f381970efe 0x171410584850a42 0x18e28d8a070d1e)) (q (w 0x24c408ec1451091 0x1a3c36f832d19a6 0x1e5c1648384828b 0xe541b4846d0206) (w 0x5143ff8c5b0472 0x201c3ca80630ff6 0x17f440280770fb2 0x18e364851b0a42)))) (q (q (q (w 0x201450383c11031 0x18e03181459002 0xd5407580fd0239 0x146c290868f065e) (w 0x201c3a0826081d7 0x126c3cb411d900a 0x91c01784c919ea 0x1c6c40a80ff0d0e)) (q (w 0x1e541d686fb0bfe 0x146c29085fd100e 0x76e3ff87d90722 0x166c67a82cb07d9) (w 0xff440a8687048e 0xdba130c01907de 0x25fc40a8687048e 0x98426480e1003e))) (q (q (w 0xcd4400839103b6 0x47419586650676 0x17f403b87d9172e 0x3ac3ff851b0a42) (w 0x1e5436480631006 0x201c0d988050d1e 0xdac1e083aa80c7 0x1e5a075c391067e)) (q (w 0x3ac12082371252 0x1e5a075c687005e 0x13f42ef827f13c2 0x89c313820b0ff6) (w 0x194c3ff80eb1002 0x180c40a81970efe 0x148428d80630c0e 0x1dc3ec88070f2a))))) (q (q (q (q (w 0x201450388190bfa 0x3ae347837a80c7 0x2004017804f0f7d 0x3fc06480cb01d6) (w 0x9ec1fb871901c2 0x167432f822d14ca 0x1dc3ec88070d9e 0x20543438351100a)) (q (w 0x13e03186070c16 0x96c40584190ff5 0x2054065837d0716 0x1c6c20180ff1002) (w 0x67407080210782 0x1ac453284671006 0x167432f86b50d66 0x201c1a8804f0d9e))) (q (q (w 0x206403b87d90d1e 0x860318805140e 0x18c010860d0ffd 0x97a010c8070f2a) (w 0x1344278880b08f2 0x2044503881909ce 0x1dc3ec802109d6 0x1b4514404f900a)) (q (w 0xcfc1c880110072 0x20045b880b080c7 0x200c26087ff00c6 0x13c4408880b009e) (w 0x1f643ca802109d6 0xbd2010c80500ee 0x1b4c40c851909a2 0x1dc3ec84fb140e)))) (q (q (q (w 0x2062027c8050042 0x18e29884d10ec2 0x454366865f01d5 0x1f6427d806309ba) (w 0x2014010804500ee 0x784503881880c7 0x13c02280631002 0x13e40280770fb2)) (q (w 0x6d429086b1041d 0x2af436986cd17da 0x201c4058b0b199a 0x281c27580210d1e) (w 0x247c03f4063900a 0x201450388190042 0xdcc04487fa80db 0x200403186cd0cbe))) (q (q (w 0x13c408804900da 0x8440280770fb2 0x13e1c889f08043 0x4a2031c2c90919) (w 0x27e40d7805d125a 0xce43c3807707b2 0xdcc3bc871d0e0a 0x96c2e2801d051e)) (q (w 0x2fc426189e4803b 0x205445f835306b6 0xcb40a2405d8502 0x1b61a989351006) (w 0x281c40c84790525 0xbe4010800f100a 0x85417c85950cd6 0x12c007806d040e))))))) (q (q (q (q (q (q (w 0x1b202ec02100ba 0x11e4354406d842a 0x20145038819093e 0x2054405806d05f2) (w 0x8402e85cb0b9e 0x8459580d680bb 0x1344508854080db 0x203a03fc47909f6)) (q (w 0x151c148807f161a 0xd3c22789f51022 0x24941ea830d062a 0x1dc3ec879508f2) (w 0x840148819013e 0x201402e87ff00da 0x9bc4a3883480bb 0x1e405a406d8b5e))) (q (q (w 0x1294199407980ee 0x200c360847b102e 0x1b4400847901a6 0x201c1ca80791032) (w 0x8402e87fb0b5e 0x1b640280770fb2 0x129448f88171005 0x11c404f864f0bfa)) (q (w 0x194c40c84790592 0x201403687ff140e 0x1e5402e87fb0b5e 0x17ca010c021100e) (w 0x1762f282bb0e2a 0x146346832f00a1 0xec2036c4df1205 0x12ec2948c53073e)))) (q (q (q (w 0x1fe406c81e507d6 0xa6a03cc32300ee 0x1cfc1f784130b82 0x3a411688f90996) (w 0x19740fb860509d6 0x147c36982090dc2 0x1e4010852512ce 0x23343ea80d31136)) (q (w 0x221441b84210b96 0x1dc3fc804d14ae 0x22bc481806d0266 0x82403c802080db) (w 0x22bc069889b0912 0x172c03688dd09e2 0x233409988371206 0x7941f5406d8faa))) (q (q (w 0x146429280210212 0x122403b87f900da 0x172c45780d31136 0x233409988371206) (w 0x1fe4026888514ae 0x1b609988af04d2 0x22ba03cc6870685 0x1fe1368133009a)) (q (w 0x34c44d8b2b0805 0x9b4084806d119a 0x20dc03f88850042 0xb6203fc8af0266) (w 0xdcc06b82270e16 0x23343ea89670cbe 0x22bc099883700da 0x134136406d80fe))))) (q (q (q (q (w 0x4cc457806d110a 0x1341cc886c809b 0x134342886c80db 0x93c31488f880ff) (w 0x3c402d889b09d6 0x21b446687d50816 0x13c402d40b5809a 0x16e46e804d10da)) (q (w 0x10ba05ac021016a 0x162401183310c0a 0x172c5f88c0d06a6 0x2d4481821d17ea) (w 0x13443688cd0faa 0x9c415781228047 0x1b403f8022816b 0x6aa011c26d115e))) (q (q (w 0x82036c011099e 0xe4c37481e501f6 0x21b44428023106e 0x22bc02d80e1009a) (w 0x1345fc886c80b7 0x66c269824280ff 0x28c16b84110d4e 0x226c234807f1206)) (q (w 0x198c198832f0d9a 0x13bc1aa8aa90cbe 0x4401288cd11ba 0x21b44428023106e) (w 0x1e3202dc05b009a 0x25bc36b8021198e 0x1b44de86730cd2 0x221400883930bc2)))) (q (q (q (w 0x1c427f804d10da 0x1b6011883700b6 0x300431286530585 0xa1401081e50dd2) (w 0x13fc038806d1206 0x23343ea839300b6 0x21b40118837110a 0x272011c26d009a)) (q (w 0x21b401188cd0faa 0x8c41324023809a 0x8e01188ae809b 0xd6202dc1e50041) (w 0x16ac011406d8446 0x29540e680b280ff 0x6da051c22707ae 0x26bc01140b3893e))) (q (q (w 0x16f41ea83070166 0x1e2a059c5c91052 0x335c1b740d98e4e 0x55c06c40e98d0e) (w 0xeac24b40d98206 0x3641b7848b0782 0xcfc2bf8687005e 0xfd429284c481b3)) (q (w 0x12c407440eb8952 0x3ac41980d90b3e 0xcfc27384ff1052 0x3660c780230d4a) (w 0x36606c84fb105d 0x20d44108b13076d 0x3ae08482ad0782 0x167c01d84330bc9)))))) (q (q (q (q (q (w 0xf0402784510d4a 0x3fe1ce845081e3 0x3a407f83c11041 0x4240b380eb01e2) (w 0x8c35280d90042 0x148a06cca07067e 0x2e4c41040e9852a 0x108420d805c81d7)) (q (w 0x273432d883304f6 0x281c011852512ce 0x2fb40cb877f099e 0x13ac5ef870b104a) (w 0x1d0410740f18d22 0x179402e8ccd0cc6 0x11e435688290836 0x1ad422886cf0a32))) (q (q (w 0x3c40108d1b0766 0x2fb438581970efe 0x281c011882517be 0x133c41180770fb6) (w 0xc8c075405d8d22 0x17602e8c6901d7 0x1e6441280a301d5 0xb141ea40eb9046)) (q (w 0x36465740f1866a 0x3c440f833f0722 0x846348d1b0212 0x1f6c02e882f01d6) (w 0x1763cc882300ee 0x208a06cc4110e11 0x17bc1d440eb80ee 0x1dc4392819702f2)))) (q (q (q (w 0x10fa07fc3350a6e 0x30c42a41038476 0x4762a788588187 0x194a094c7cd0ca5) (w 0x4ce42c889d0f5a 0x3d607a8a7d06a9 0x5163c887e70ca5 0x22820abc1dd114d)) (q (w 0xfa40444167874a 0x2c009848f169a 0xfd45f8419b802a 0x6de278835e8357) (w 0x3a20edc0291155 0x13dc4b640e989e2 0x79629d852a83c3 0x7de4348c7710bd))) (q (q (w 0x83e43e842d0fc1 0x8561dd84830149 0x2071c66d01c5 0xe5c36e423195a6) (w 0x216409981108477 0x80610085fa8487 0x12da0d4c1a90041 0x182c365424f8cfa)) (q (w 0x1344011425f8a42 0x1ad41978b5284c3 0x11e40114025804a 0x23615b808c84cb) (w 0x8204fc09f0045 0xb1c01042698766 0x9c61e0802284db 0x1e9213dc41f05b9))))) (q (q (q (q (w 0xa1601f80411a72 0x2502145c499186d 0x8a146c6b70d1a 0x344010428f89c2) (w 0xa461778b3081a3 0x443d984cf0835 0x19dc4bc836e8527 0x34c41042958cd2)) (q (w 0x178418d42af904a 0xaee34386e6856f 0x1562017c687005d 0x177445242c38b62) (w 0xb1e1648448858b 0x1a62165c6870e9d 0x3c00642d98bbe 0x5c61208170801b))) (q (q (w 0x176a0ebc5df03ad 0x12c18042d785ae 0x62e1a6818a85df 0x23205ac2350169) (w 0x80c15e408d8d86 0x9fe2ef827e8407 0x2ca15ec4ff05a9 0x1a7c09240b38b96)) (q (w 0xb5634d85f2824b 0x4aa17ac6910d41 0xa4c039412b8702 0x36634d80d880e7) (w 0x6ca0fcc68703f1 0xfc09341b387ca 0x25634d8094824f 0xda10bc2170555)))) (q (q (q (w 0x2ee414b4037864e 0xaae3608022852f 0x8a180c6a50045 0x1af401143198d46) (w 0xc9e35f80228637 0x8a195c5b30045 0x18c401143338c56 0xcee1e480228673)) (q (w 0x8a1a1c3c70045 0xf0c0114359878a 0xdbe2dc802286c7 0x8a1bec5130045) (w 0x1b5402340238dd6 0xe0636a83d0808f 0x820c1c1830041 0x654010417f82fe))) (q (q (w 0x61e0c38020832b 0x82041c0830041 0x41401041098212 0x4060808020820b) (w 0x820f1c1e30041 0x43401041998332 0x41e0838020821b 0x82040c0810041)) (q (w 0x14a4010407b80f6 0xec625d80208753 0x820f3c1e70041 0xab401041df83be) (w 0x68e0d18020855b 0x820d0c1a10041 0x67c01041a5834a 0x44e0c781128043)))))))) (q (q (q (q (q (q (w 0x191a0c7c18f0755 0x1f4a0cfc265013e 0x194c08843ab83ce 0x2921d9c89d0f5a) (w 0x159c16a43b78672 0x11fa1e0c61f013e 0x21ac0af43c3873e 0x178c145807c82bf)) (q (w 0xa2c189407d90d6 0x294435807d00de 0x229a037c5e3093e 0x5c19a84f914d2) (w 0xd640dd8871110e 0xea42a1407d8676 0xec459c41bb83ce 0xf160ef80a48627))) (q (q (w 0x210a1e3c3430149 0x229a1e4c1070202 0xf462988261199a 0xf6608681051085) (w 0x27f21f4c6790409 0x20408180a503ce 0x5740c5884300d2 0x9b40bf8183030e)) (q (w 0x7841e9828e80d3 0x692081c3a90a2e 0xf3404183b10756 0x1a41d782fd0206) (w 0x19bc335867104da 0x40e03d80c680d3 0x19e033810702e9 0xd4c07e83310759)))) (q (q (q (w 0x60c218415d86b6 0x7860c1884282ff 0xeba17ec5310045 0x9b4159818b030e) (w 0x150413088a68317 0x28721d5c4e709d6 0x118c37143eb843a 0x150c0ef83ba87fb)) (q (w 0x79c10a440b8ca2 0x1ec0d4421583be 0x7ac052842d87b2 0x21c41d683bd077e) (w 0x229c55e811f0236 0x854000854509f2 0x14642928531055a 0x67c3578ab70db6))) (q (q (w 0x1cfc231849f082a 0x12445f68c0d0302 0x216444e87ad07f6 0x31fc0a188a10766) (w 0xfbc14d411b89ea 0x1954348858b114e 0x69208dc8a10236 0x27c489411f80f6)) (q (w 0xacc1f4818a833f 0xa6e17480b8834b 0xcac33c83270636 0xfee180802287d3) (w 0xfea219c48f1671 0xcac14d43fb84ca 0xa6e13283e900fe 0x1c437484bd0d39))))) (q (q (q (q (w 0x254414443f89fe 0x1332224c833105e 0x13d419b444f81de 0x4c1f6841c866f) (w 0x2e00582e9002a 0x114613083190045 0x11a6193831b06bd 0xc6426d84fb0865)) (q (w 0x22aa174c2e904c2 0xc6c17444719656 0xba6228867b064e 0x68a23cc0771ac5) (w 0x8bc699447b8306 0x20408381a88907 0x2e4228841a8913 0xc6c100841c8173))) (q (q (w 0x34a100c32b06de 0x3c4440441d90b6 0x2202258c7cd0937 0xbf225bc8c501a6) (w 0x2142b384d5013e 0x21633e86770b0e 0x266217ec10906d1 0x30ca0adc15b03c6)) (q (w 0x1d6225dc4fb06fa 0x281c42c44bd99b6 0x132e18180a48983 0x104a268c07b0149) (w 0x4241734413897a 0x134e1568369097b 0x1fc65e83590995 0x994155809f08ca)))) (q (q (q (w 0x197c4b382988997 0x132c3c38373035e 0x1f341ea83d7061a 0x225c1b1888100ee) (w 0x45a0d7c1db096e 0xda446c80e109e2 0x125c1ca84191a46 0xc8c17381af1066)) (q (w 0x6a20d7c4b7112e 0x56c35a807b1632 0xd0c05d8897014a 0x8cc3c7812d04e2) (w 0x12f469184d30072 0x11b40ed8301067e 0xa6617381af0722 0x9c41b9c9ab112d))) (q (q (w 0xa6429281af03b6 0xc8c2928372835f 0x12c20d7c1af055a 0x6bc1a08897067e) (w 0x11c441942998502 0xa660d7829906e7 0x126a1b9c373035d 0x9a444b81db0602)) (q (w 0x6bc3e6866906da 0xe541408299097a 0x242447a447186e6 0x60c06f8115025e) (w 0x8fc117866f0f1e 0x89c1b4836d069e 0x13c4078889704d2 0x1f3402d86e911b2)))))) (q (q (q (q (q (w 0x50c14c84bd035e 0x37e1b983950502 0xcec0ad8aa7078d 0x1e3a097c3950176) (w 0x32720adc23f045e 0xf1c035815b0712 0x22040978131025a 0xe540ed847101be)) (q (w 0xb9c25e829906e6 0x1bf424a80a481bf 0x23143e680a2825f 0x38a06fc0df035e) (w 0x82c04f40e388c6 0xf4105415b8c3e 0x37e06f88aa835f 0x22020c5c34d0315))) (q (q (w 0x23143e68271013a 0x8be0ed80df10d2 0x73a11fc375096d 0x20cc366835501fa) (w 0x1ec25283bb1586 0x220419d8343014a 0x225c19786b5047e 0x16c46287cd045e)) (q (w 0x37c43480770fea 0x6820e7c8ab03b6 0x29403d80bf14de 0x71c02d828f0686) (w 0x3740e18544817f 0x73c462812881bb 0x2c52094c0df10d2 0x6d409341c784c2)))) (q (q (q (w 0x6d627889ea824f 0x37c43483990251 0x4a61be82bc81bf 0x14fa0e7c31d0776) (w 0xdf42a141db92b6 0x8fe1ac80a4845f 0x8cc4214299860a 0x2ec2368369025a)) (q (w 0xad2173c3910602 0x161c10f866303fe 0xfd42e5878118f2 0x331409041ff8d26) (w 0x7fa182c661095a 0xfd456d85350a42 0x81c3c041ff89e2 0x7fc438839106d2))) (q (q (w 0x9840a0434d8f5a 0x1fa0a0c54102da 0x15941008b39064e 0x208c2e5802b0b16) (w 0x482100c37504ca 0x8042c1821f03e2 0x1d40a084fb0836 0x68c03d80830102)) (q (w 0x131428c86c90352 0x16c1ba8693060a 0x208c2e5889d0f5a 0x228427883f504ca) (w 0x1ec03a41418bfa 0x210c28c804f0352 0xda4453823314a6 0x21c41c8803b08da))))) (q (q (q (q (w 0xfd4278834d0282 0x424411805b1142 0x56c23f4141855a 0x5c438895b06fa) (w 0x13fc24f82e70a7a 0x42415682650282 0x16c06f83b310b2 0x24fc1fe41419046)) (q (w 0xec44ad8b390666 0x13fc24f853d0752 0x16c13287f71142 0x50422080df0c0e) (w 0x13440d441419046 0xb9e1ac83630403 0x209a11fc363047d 0xd36155818b0306))) (q (q (w 0x217a1b9c2ab0315 0x31221c4ca730f02 0x159406480cb010a 0xf6c195807f10ca) (w 0x114451d858703a6 0xaac1fa84f114a2 0x2d2c3d0885f03ee 0x247c1c4821d043e)) (q (w 0x1a4c0ad8d451712 0x1a2413280df0b96 0x7de6018854810b 0x9c4601891f10ad) (w 0x9c442b41f783ee 0x7dc10e8855123e 0x15a042c0df010a 0xd8c2b2845104f2)))) (q (q (w 0x162c19582ab0316 0x10741fa802b10ae 0xdd41328a7310be 0xa5a015c5cb02b6) (w 0x12bc27881f10d92 0x83442d87a110be 0x8742c28583043e 0x18142ff86930056)) (w 0x57 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,990894183341555753),(1,815233450465779756),(2,70124486732194070666453036),(5,74357719610440953254690918),(6,1153050712592744550),(7,15638241382),(8,100616656592982),(9,128657491853459),(10,128657491853475),(11,1153043564894748832),(13,29139474128901),(14,31132275118058646479904774),(16,6936696432327499284508),(17,9445859000902036996222),(18,4496777269),(20,15301861441),(21,272255804574412738628175688222433314414620),(22,6752319071829623316532),(23,1031424932129742981),(27,633894216302315666135517044881),(28,6752323574879898247233),(29,968374537346556052),(30,2251602503416454389421705592602649),(33,531481937547378695),(34,13423403111),(35,1076488965479981159),(36,14362927207),(37,15369789542),(38,70126146939164004134969480),(39,6752323570481449033864),(40,4685927894572434104326),(42,3246955737339543060497),(45,10805780508),(46,103915996905512),(47,18112881600839644942529369742768226310),(48,9003074083387744747622),(49,1153051260469190700),(51,65289410679057909309022236),(52,606651374672174001429181464604),(54,55528894341149),(55,77378816525725682053136487),(57,609140252252913194481826996326),(58,900812294115631236),(59,532505),(60,1031427680908894356),(61,79724055724060),(62,633892403171854158275453386777),(63,1153058958258192486),(64,77524495597596),(65,112709404557340),(66,8412616116501532737577),(67,918813498284212269),(68,110514207531161),(69,1053962173263577112),(70,8781713157802972463148),(71,4501537034272000925731),(72,1153043565163249865),(73,531454995149791251),(74,311992325771710000764004409350),(75,74357940975869038209417318),(78,297273313225777158),(79,16040050790),(81,297273312554491910),(82,11678236816),(85,3837319124235667644433),(86,468396903785332753),(87,48383075262489),(88,292766415063416838),(89,756662468537229357),(90,8449433042359063699500),(92,5192915902912189920106097669029990),(93,74356907723997784650727572),(94,14027366532),(95,303568429444879184142819914594158689746972),(96,1450145),(97,100067638149165),(98,1153052362330144913),(102,7379521881134630494280),(104,11678261276),(105,36288246276151),(107,125906228920364),(108,31435871735624143573663766),(110,66498890009095434948272279),(111,1867876),(113,74054639456641084067463223),(115,6752323573779983917158),(116,30528771474978008920727558),(117,11274616857),(118,29139474292761),(120,2398342472199846559750),(122,59379802349593),(123,297266715820400646),(127,1360496558267688988070319976922159433623240722),(128,84122639949852),(129,62870636594530326946349084),(130,99515802738716),(131,84122639835164),(132,99516071190556),(133,468396903785209861),(134,99515802624028),(135,3006729),(136,4295401516),(137,810729856341934109),(139,5905817620),(141,4786906188821300545919023900295193),(142,14832533568),(143,66497856775236931906011164),(144,17282012711236721743482820319198101508),(145,8449410519962276364451),(146,47832447205407),(147,235228556732732963046406938645),(148,9445638284932575076478),(149,7969898763984150184089),(151,9445732883615500714137),(153,12080119853),(155,792721505079361672),(156,1044961020786016300),(157,968374536876777616),(158,75566940623001156840759443),(159,609131183648982553635815882901),(160,8412471986470049546268),(162,83566440849432),(163,148380726074053605918843234574035759185924),(164,5905817625),(169,50033685200925),(170,2211032737889233873287638094594054),(171,14362542166),(172,905316444572622988),(173,131400095686697),(174,262470491963644313353777725446),(175,9445804936813304160414),(177,70124191552762045392953493),(178,36874672734205436844097540),(179,13423018056),(180,1031423831812890668),(184,8449514108801690968217),(185,2150185509078647855449013489909766),(189,1783450743219552262),(190,7416419880579332604062),(191,71031328720402175523913756),(192,1783483732595408962),(193,102814740275228),(194,1765436344710070278),(195,120409073868828),(196,986391685037711405),(197,1126002722118926364),(198,1153052361860161737),(199,103916331442205),(200,396364599655669791),(201,1837526928123854914),(202,121506437898268),(203,1769972933713297474),(204,103913849200668),(205,8634058123378512371752),(206,1806001730732261442),(207,891805646093008998),(208,8117288053044910587932),(209,8117414157133414563868),(210,56523849855561863553974300),(211,1751958535203815490),(212,8117414157133011845148),(213,468429891483115556),(214,48383075459091),(215,255037411118972363560699854873),(216,125905424130092),(217,6913024044),(218,4899381277),(219,1053962173263970393),(220,1824016129241743426),(221,9445732885267049750556),(222,2150158273793320577191013385404432),(223,6936800029963745132588),(224,55314591999032214910992485),(225,122608030015634),(226,119989614136321549866778630),(227,7969961822626344280190),(231,9445638286581439643692),(233,6778716237),(234,4949373463455317594288030157848620),(235,1031424931324518553),(236,31132275073017152178167814),(237,1153051811634675920),(238,117657945423937),(239,10805829660),(240,6899811951928016371740),(241,88520954880028),(242,9445723878068265287881),(243,10805714972),(244,10805780625),(247,36876074749801035976720409),(248,549504032302358547),(249,32947139744651717296799788),(250,1153049063325278384),(252,574473397570418529681878171812),(253,463903200232415267),(254,30528771474978008652259334),(255,3984951623619493306374),(256,544750443219276808989480157212),(257,125909316493357),(260,19608222558517985375477421441519165446),(261,60480052191273),(263,963870386016403485),(266,71335183583350562564177948),(267,10994736874783047458850),(268,468429892758118441),(269,3557105669),(275,4362461229),(277,19344510362924130330869766),(278,217711557312578),(279,9445723872017259946110),(280,837757501822722089),(281,99516876611628),(282,125905155678252),(284,99517145063468),(285,467996043428981573367720419356),(286,124804368728166),(287,12550537342),(289,1474624),(290,99516876365868),(291,125906229436460),(292,125905155432492),(294,837757501822681129),(295,1130506872711053460),(299,1153043564894748849),(303,8187912237),(304,14967038078),(305,10847144912193109418018),(306,2105470),(308,103916399665180),(310,103916398542876),(311,100616656707686),(312,12550856830),(313,96218475946086),(314,100616522457190),(315,100617059360870),(316,819750800968704162),(317,584362711161498060632718368812),(318,819752450236145767),(319,8449424030210529992807),(321,7950996749916597936591788721905699),(322,12214247431),(324,9076870068534930358374),(325,1153049061714600112),(326,4685941401522220113956),(327,14967070846),(328,274842637620885214372311384068),(329,8449509606301105332326),(330,74657847821232495856713768),(331,262471096869321022679870914564),(332,131404190056574),(333,71939720388256304020308070),(334,1044961022799421484),(336,98966247579700),(337,783719254499467401),(338,250093812281182013023441698820),(340,2251609940123301666887350513639463),(341,16845856894),(342,103915995889692),(343,837761894030172200),(344,102816082649132),(345,102815814148140),(346,30529029805961730265759748),(347,8449626711988192583849),(349,1031424932129874068),(350,1153043563887837337),(351,10994736876432382058530),(353,968384431072108646),(354,125907840344228),(355,1153047412648255532),(356,11879653420),(357,8449455562006669238405),(358,83419276146160732375023634),(360,8523710556),(361,55530236583961),(362,495452590436966473),(363,900820541056557159),(364,1099007517064077481),(365,8707709976289287110700),(366,8707655929794820931628),(367,56631627194404),(368,8707709972990349377580),(369,8707709976288884260908),(371,544750443698892149406893965340),(372,1153052360920629374),(373,454914145805590601),(374,6778593325),(375,9003042542797995417702),(378,490951190168395849),(379,74357498213454679251009638),(380,15906676780),(381,222852179097204106082656698374),(382,6936804533563036999708),(384,16577388670),(385,1153052360249057324),(386,257522056795305159695456870406),(389,77380255538428507475165389),(391,50582434258964),(392,1298195546661864191600162242789382),(393,1053963823469821980),(395,122601385418777),(396,16577650814),(397,16846250110),(398,11879702572),(400,10201587736),(401,103916399665196),(402,11879456812),(403,16846119038),(404,797232802831663149),(405,16576921702),(409,16040943742),(411,13423018073),(412,16040452222),(413,12282224766),(417,12282355838),(419,8449433037409784758374),(420,32039965611452097852653572),(421,9445422056068992114716),(422,463043982073700088398630715420),(423,3505174133271240572934),(427,3984965149811403989012),(428,12550660222),(430,1153051262348501168),(431,1053962173263970376),(432,2109620689871344523598971118075908),(433,12550791294),(434,689098026283089960),(435,9445732885817275449497),(436,846777897163456660),(439,131407411134566),(441,842262748972023836),(443,15906480172),(446,14966579326),(447,6107627540),(448,102266259619967),(450,8707705475438841454636),(451,7247994905),(453,6778749001),(454,396347005456244744),(459,571993440519643181),(460,434205),(463,15906725932),(464,3726539565755516715014),(466,109961363914817),(468,14832853020),(469,9445723845626698604608),(470,262470491963644302907209203716),(472,14832738332),(473,524341),(474,9002853380617388851244),(475,131402243899518),(476,1053944579265749037),(477,11879563308),(480,1076429586952806473),(481,9445804951657180807212),(482,95668317323292),(484,729667262273290268),(485,131403116462125),(486,8043699253277161422892),(487,69219046800123856990339116),(488,1004371993048981568),(489,100067236364415),(492,815240602995654684),(493,17282012686474294180316370933691498500),(494,89070240825411),(497,3062402729309374701572),(499,108312768168068),(500,9261337509270549151846),(501,55528894308377),(502,124805442584708),(504,2474746156930646931135429018665004),(505,9076770979995400216723),(508,8449455562006669197356),(509,1126030763625996414),(510,1153052362329890918),(511,11953940561512800755716),(513,1031427131152957484),(515,8449455552659478118444),(516,112163609419908),(517,633896635297761134148405526556),(518,1031427131354554412),(521,2393537280680938683422664728559620),(522,179227241021511),(523,179227241136199),(524,905323042246434860),(525,14362935495),(527,100067035111527),(531,98530701312902803938115592),(533,26575650861),(534,4462595632968009599549268671430684),(535,32039338422153591727898628),(536,8670816494189718749228),(537,128657491853464),(538,125907236102188),(539,9002857885317668872236),(542,531478637602889778),(543,68916926084239134094000281),(545,50583440695315),(546,302090315249453244967412613124),(547,9224362949179656364115),(548,37887338810752079082853087881560653830),(549,2048768509300675128710190350901254),(551,414379548793348121),(552,1153058959533990014),(553,112710814679172),(556,572013781484757033),(557,9445804952204318916652),(558,120407396073604),(559,129203489095812),(561,15638012006),(562,129205166456876),(564,1130515670078832712),(565,9002857885867424636972),(570,824258248953348140),(571,15302434957),(572,10201587777),(573,66497856896837420582068252),(575,9445804952206936621100),(576,9002853380617724395564),(577,70124486763725866671612067),(578,33551713334925124348428332),(579,8744788135111842758700),(580,66497856775236381344890908),(581,9002857885317668741268),(582,1153051260469248169),(583,1053962173263577153),(584,6778363945),(585,184723389906960),(586,1153043564894355601),(588,1712333),(590,9002853382267797274668),(591,1712329),(592,100065759207478),(593,12215058486),(594,1712273),(599,250086860219741388362139877380),(601,6752323575426029756460),(604,70126146975193350909665413),(605,968382782207369342),(607,468429892154064917),(608,12080635956),(619,1099007517063979172),(625,77379370009131380410417304),(635,14967070879),(636,14564384969),(637,14564384921),(638,1031423831812808851),(639,14564270233),(647,9076793500193768792262),(650,16577388646),(659,59379533717524),(665,14967054545),(666,6107627588),(670,1153042465383121056),(671,1153043565163249872),(672,1153043565163249824),(673,1153043565163184288),(674,999920078052524192),(677,4501537032622733172755),(678,69825297080375),(680,1049464070926041191),(681,69826370822199),(683,130298033709076),(704,1153043564894724256),(715,1062977070777794724),(718,6174736452),(719,74355690229874573739974759),(726,60452969431753403866955848),(727,15637749862),(728,16577650790),(736,463926291654434857),(744,16040452198),(745,1031442525658071142),(749,109962437927015),(758,3557007385),(774,414379548659326982),(781,55528894308388),(782,1067481769849749549),(784,1270060726664527899),(787,1648386740300103726),(790,1108014716520022118),(791,129207046316134),(800,274854729019137883487955435547),(809,36287440855046),(846,972888033585340552),(872,67076987658269),(878,851279839670779932),(879,5906014213),(884,7416419872882147139732),(886,1153042465383063712),(888,69822948237350),(889,9445732885817208340632),(891,60453080139246041629401236),(894,11678261401),(896,15089733908562725355524),(901,630829),(903,3984965149814021619780),(907,91302018008589070658852940215855747113961104095625220),(908,3252501),(912,328785314866995220),(915,828762947690086502),(921,531457195313979417),(923,1053944579064422533),(927,3252551),(928,549474892626935839),(931,3557064709),(932,7969961814379872854164),(936,89070240825351),(937,1040413),(938,3252549),(942,5354813653491273922465216791248900),(946,3837138964855463813125),(957,14362771575),(958,531457195314110505),(960,59380406493220),(961,486444289992499236),(965,756693807639068712),(979,2743307479010192540067842427035027538925133892),(983,549710666816489904365827178568),(986,4990062090267444351976442084081686),(989,1108014716520284262),(991,9002835366218879410324),(993,729666712316706881),(995,212945636025510547506212257796),(997,6715348961458999623708),(1000,884765),(1001,75564800543957035869487248),(1015,6308945990),(1043,810737003167514676),(1057,89070240825408),(1060,4501537032623471607829),(1070,819744202422255670),(1073,1053962173263806516),(1077,11879653534),(1093,3557105699),(1096,1053962173263855674),(1124,7416419875631530279070),(1129,9076798001593970114583),(1133,7416415375880193605790),(1140,6044460151296494579917000215379994),(1147,486445391383273517),(1152,572004985391734809),(1160,900820541996081253),(1161,1071965574308085862),(1165,48383075459097),(1167,884795),(1168,109963645911112),(1174,463918595274367017),(1176,3691421716),(1177,9076798003793328914582),(1178,3959857188),(1179,14647012050793696116740),(1185,3959857172),(1186,55528894382121),(1189,108307801587732),(1196,1810540),(1197,1941725),(1201,633895425966095133300089233584),(1203,999453),(1204,2576128491667288936085706539925510),(1207,5838905373),(1212,833265447134036008),(1214,837758600931737658),(1217,833258850064269364),(1219,97318120980524),(1220,9002857885867424555155),(1221,117655663738887),(1224,5839028244),(1226,1031427681110368419),(1227,9002857885867424686243),(1232,6174728212),(1233,125909316288644),(1236,1026877344453230628),(1237,753723),(1254,6778748973),(1262,67074169167898),(1264,1062977070777671843),(1266,753715),(1267,9076798002144061079635),(1268,69822948237334),(1269,5906014237),(1274,6308945942),(1277,1040492),(1279,6644228134),(1280,59380540940324),(1281,8523792494),(1282,7416383839136856023180),(1283,1040449),(1288,1318977),(1294,3557064729),(1298,100063477383175),(1300,7932928714643804045465),(1302,57181383196717),(1305,328785314464317460),(1306,119859250946199),(1309,486447590608248900),(1316,328785314934104084),(1317,3837377679277026476052),(1318,797228950245154852),(1320,59380540940361),(1321,50583441170500),(1329,815240603264786496),(1330,6174736404),(1337,3691421732),(1340,454911946379567124),(1346,6778478637),(1348,1941596),(1354,69217939963958634065576000),(1360,8188108877),(1366,102266796204086),(1371,1040476),(1373,1099004218328064201),(1374,531473140380385302),(1378,463918595274367001),(1388,9076798002144061104275),(1389,59379802636356),(1393,6174728260),(1395,3691421725),(1397,121510666272797),(1402,905319193217540233),(1405,56628540252201),(1414,1153052361323290800),(1418,8191327264457341984921),(1421,14362542169),(1423,9002857885317668872356),(1424,73753035317191153793925252),(1426,531476438982516806),(1429,4362444841),(1436,128657491853376),(1437,29140078370836),(1440,56631627423780),(1446,1053962173263708200),(1448,302093036734689081968336068629),(1453,38387748600715076633305108),(1458,4362461225),(1464,56628808704041),(1466,73751411787507996986376340),(1476,486445941138989091),(1481,483357),(1483,549504032302391315),(1491,8560118005452541960325),(1494,3984965149812410720297),(1499,486445941139087396),(1500,6174736451),(1513,549471593823551514),(1519,876589),(1523,13423386765),(1526,91),(1528,468429891147571236),(1542,876645),(1558,396339309344661509),(1559,100617327509568),(1565,47832715681817),(1573,9076626847213796245663),(1576,1112518865903722660),(1596,59380406493204),(1598,1941631),(1599,3837377679275214446597),(1607,815244452360765504),(1616,7969817698090406273160),(1623,65289927187904619238072468),(1624,2941263861339510191078807211196422),(1634,468429893160738821),(1638,56631157776457),(1641,434195),(1643,1031423831544315944),(1654,60755754297986471634763909),(1655,9999671349),(1657,846777897163456533),(1666,69217939963953137581228180),(1679,531485236149411907),(1698,59380608049219),(1705,534852968530387177594783252633),(1707,73751411787507996181037093)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2481022 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x198c18a87410741 0x162c1ea86b516ca 0x21541fa827110ae 0x186c42d87a110be) (w 0x9841b340578b96 0x146436486670ef6 0xf6c14b8a79019e 0x1e8442f84f1060a)) (q (w 0x160c10f820d10b6 0xac02b821d0b0a 0x16c04285ff0c0a 0xae13280df0b96) (w 0x9e403f83030015 0x62c1388465047e 0xcac13283630556 0x1e0c490400b813e))) (q (q (w 0x31202bca010016 0x994005823f0aa2 0x4941438426810b 0xc541d089ff0926) (w 0x1d643b683d5061a 0x198c1f28197144a 0xfd4278858b0a6a 0x3162e5869306ea)) (q (w 0x33e45880d31119 0x37c0ad8085018a 0x12941928650810b 0x994005823f0aa2) (w 0xd3c06589f4818b 0x10943d48361082e 0x98c24983a70216 0x5dc1868315057e)))) (q (q (q (w 0x1db43a281a307aa 0x6e428c87590e72 0xf942b584c5032e 0x162c25f86630cb6) (w 0x13c45a08a4b0a6a 0x172c02d814307ea 0x18142ff82ad0212 0xd0c28c82008217)) (q (w 0x223401c86b50d9e 0x214062810b10ee 0x15c2fe85ff0c0a 0xab4084805b01be) (w 0xc9432740578056 0x2c11f8551094a 0x1ea40ff408584ca 0x56c48f8085111a))) (q (q (w 0x2c437408581be 0x21443b8a51123e 0x2774444400b81be 0x68c0f88177095e) (w 0x262c14b85190d92 0x1a4c30285ff09e2 0x9940ad8451019e 0x2d940bb88e8810b)) (q (w 0xeb40d18745067a 0x16745f685190372 0x21cc4378aad09e2 0x31404288770f4a) (w 0x17fc30285850b06 0xda41c8800b0bfa 0x81c10f820d049e 0xac08482ad00ae))))) (q (q (q (q (w 0x292005c0df00b6 0x11fc19c8af50206 0x5c4ad837d0776 0x2c27f849f0a7a) (w 0x2e0a0805b04ca 0x112c0d387350451 0x161c51d801f0ad6 0xfd42e48c790b1e)) (q (w 0x6b40e2401f89e2 0x1e64412881d17e2 0x11fc29980be8057 0x1124335809f0046) (w 0xc0401d848b0a32 0xabc40f859d0072 0xac08482ad018a 0x7c2fe85ff0302))) (q (q (w 0x13c40e9853504ca 0x37c41485c907ea 0x2c3cc88250282 0x66c199847e8057) (w 0xdf414783b112b6 0x99424f80170a7a 0xac02bc4ff0073 0x2e0a0805b0016)) (q (w 0x14f2015c3f51459 0x20a427f849f12b2 0x181c02d82650056 0x50400580b31656) (w 0x172c0d5400b81be 0x10b411f402b843a 0xab400082ab0316 0x11fc1bb8b38810b)))) (q (q (q (w 0x2ce14783390786 0x2c3f283eb01bd 0x3161be807c817f 0xfd4450849f08fe) (w 0xccc22888a714a6 0xec44ad84330636 0x13d413285190752 0x181425740cf8fca)) (q (w 0x292c07280f30f02 0x13d444e87ad07ea 0x212079c5cb0fca 0x28042314103819e) (w 0xce423f864f0bfa 0x77c0f383bb014a 0x3cc450849f0206 0x32c25740f384ca))) (q (q (w 0x7f40a78a490a42 0x1eb402c81030392 0x87c3f284f5113a 0x30ec25140cb81e6) (w 0xc9c2288343114e 0xf0c44383770866 0x29419c836308fe 0x127c04281df03ce)) (q (w 0x1f9406780cb1142 0x37c05f885904ca 0x4343e140858016 0xfec00e84a2817f) (w 0xf0c326837d060e 0xfd41d2849f07fa 0x11440ee8b1b14a6 0x256c247831b0666)))))) (q (q (q (q (q (w 0x1f9c28c83a90762 0x7603b82650f22 0x1f0a065c21d0c35 0x31c0d480db004e) (w 0xeec03d84a5023e 0xaac0c58359047e 0x1f7c50882ad0002 0x21403b801d0196)) (q (w 0x37c248800b01be 0x9e07587da803b 0x1bb2005c00b003a 0x13ec048401d89fe) (w 0xac45388a104c2 0x216408e826512de 0xac07687e48057 0x2c32015c859043a))) (q (q (w 0xc9c575846f04ae 0x984005815b08a2 0x4ac022408589f6 0x2c54531833b04ea) (w 0xcfc1c88a29195e 0x98427d808510e2 0xae06f800b0056 0x354a042c0a10251)) (q (w 0x11fc19c809f0092 0x13fc4ad849f010a 0xfbc1fa82191142 0xac45384eb14a6) (w 0x2c29280df0b96 0x126419c82e88057 0x13ec29f85410dfa 0x2cc37e409184c2)))) (q (q (q (w 0x127c00e80850a7e 0xfd410c88a109fe 0x24445384eb14a6 0x149406f85cb0056) (w 0x279a015c2650016 0x7240a584c7022a 0x228424f8091802e 0x229c44e87ad03fa)) (q (w 0x228427c84f51342 0xc6444e87ad03fa 0x9944d088a704c2 0x1142050c52501de) (w 0x11f2059c31b0666 0x2843f240c786ee 0xae06f800b0056 0x21415e833908fd))) (q (q (w 0x103c6a940a1893e 0x14c423f87ef0672 0x17f4050849f010a 0x2b8c369885f07de) (w 0x1494065838b10ca 0x32c1c5885e819f 0x33a06dc52509fe 0x2c29280db139a)) (q (w 0x181c05040cf81be 0xe2c42f86d30bfa 0x98406f85250196 0x32e132800b019e) (w 0x2234104827110ed 0x1a4427586cf0d6a 0x172c1c587b91162 0xaac01140cf8a4a))))) (q (q (q (q (w 0x22c4069815b111a 0x1ebc39385ac81b7 0x21dc1c8803b026a 0x98427d8ad901b6) (w 0xe2c06788d50632 0x2a241fe40cf8a4a 0x11dc50240db813e 0x2bd4052840f0876)) (q (w 0x187c19c86fd0b4a 0x17f430383bb08fe 0x36c34785670da6 0x33c27f849f010a) (w 0xac00585250b96 0x32e13280cb01be 0x1f8c1048271041d 0x2c6c34886cf0d6a))) (q (q (w 0x1dc3c887e703ba 0x5a067c5cb0a4a 0x99413084f91422 0x14941c583a5093e) (w 0xac06580df0016 0x2c06f80cb019e 0x118c144402b8056 0x354c239801c8197)) (q (w 0xce40248b4d0dfa 0x1934130828f0666 0xeec36985fd0142 0x13fc24f808501b6) (w 0x149406f838b1052 0x9c015800b04ca 0x1f44005402b8056 0x2e06f802b0c0e)))) (q (q (q (w 0x16c08489790dd1 0xf64240402b8502 0x2b6a034c0690316 0xfd429a801f0a42) (w 0x14d45f88155003f 0xeac2e483f5035a 0x22743d6805b0696 0x6ec1e285428143)) (q (w 0xddc19c8b39051e 0x18c32780cf873e 0xb4c45085e3093e 0x216408e80a10fca) (w 0xda2050c9870502 0x1322075c10912f2 0x18840bc80ed81ca 0x1a4c19a8733074e))) (q (q (w 0xc0df40f389ea 0x221c35a80f310e2 0x1ca4153807b047e 0x18140ce82db05c6) (w 0x7c29a85fd0bfe 0x13d444e87ad07ea 0x8e415680eb0fca 0x256c06740eb8502)) (q (w 0x178c24f80630c9e 0x261c05080eb1142 0x116a050c00b01be 0x99405040cf813e) (w 0x17b415e87e48143 0xddc19c8b39051e 0x178c031864f073e 0xc3c4508265093e))))))) (q (q (q (q (q (q (w 0x149400580fb130e 0x7b41bc40eb8142 0x199407c84bf028e 0x13340a984430bfe) (w 0xd94349801f098a 0xfd4529889d0f5a 0x3ce2e4852509e2 0x13c4079844f0fc9)) (q (w 0x3ce292828107ea 0x268429f84f9114d 0x1f9459c80ef051e 0x10644ad839f06ee) (w 0x3cc450849f00c6 0x284292800b01be 0x28613280eb10b2 0xd92075c26f033d))) (q (q (w 0x24a079c6910d26 0x159415a87a704a2 0x161c29082950b5e 0x42463c853514a2) (w 0x89442c89830e1e 0x13c43c082070446 0x3cc3d685c907ea 0x24e06f86070502)) (q (w 0xae015834b10b1 0x1232049c0931142 0x21ac14583330c3a 0x127c042869d02be) (w 0x228427f80710bc6 0x37c049852501d2 0x2c050889d0f5a 0x9bc489409390e2)))) (q (q (q (w 0x106c2e480950782 0x133c06f87ad1142 0x108401540e989d6 0x214647817c8057) (w 0xac03688591942 0x37c07484ff00e2 0x24c00883930142 0x1142015c00b04ca)) (q (w 0x57a036c2ab0532 0x8941524093810a 0x1e0463c870f0b0e 0x172427a86070a6a) (w 0x258a079c7ad07ea 0x14fc0ef83a910d6 0x13e42f1849f002e 0xccc32340f984c2))) (q (q (w 0xea41d8895b1672 0x79c1db815e8207 0xc5c08186f303be 0x3e445385e3093e) (w 0x1f9443880f31142 0x37c00580a10056 0x1f94303838704ca 0x3e606f80a10056)) (q (w 0x42e0ef837d0de5 0xce404f806f0c39 0x21ac0af848d0666 0x178c24f81030216) (w 0x28400588a701d2 0x14fa037c0f90056 0x178c24f84f90206 0x1bc13080f31142))))) (q (q (q (q (w 0x1f94050800b01be 0x221a015c2650056 0x37c36886b504e2 0xae01580f90142) (w 0x8e41ca82ad05f9 0x714290822c80df 0x35145db86d30d9a 0x17c53940a199a6)) (q (w 0x3a643e88bd00bf 0x25443b88b100bd 0x18c06780e909d6 0x2fb405085fd0c0a) (w 0x17e1428cd3181a 0x16c03d806b026d 0x8fc42b406b8592 0x17c42d885501a6))) (q (q (w 0xd7a074c06f00d6 0xddc00e846900fe 0x1724067895b073e 0x1fe02d80e90b7a) (w 0x1b4c42f85fd0919 0x17e164838b00be 0x36c42f896f11a9 0x14941c5805f0b7a)) (q (w 0xc8c679405f80fe 0x13ac058888d14ca 0x106446a87b910ee 0xe2c02f8239072a) (w 0x17e140807f0a4a 0x33202bc05b00ad 0x2842fe80cf012a 0x67a03fc01109d6)))) (q (q (q (w 0x106c03f85bd1222 0x1bc016898b00ae 0x4427586910502 0x18c06680ce80ff) (w 0x1fc292838b1512 0x2fb40b9405f80be 0x1fe5398cd3181a 0xb8c1d285fd003d)) (q (w 0x8fc0f3807b02b2 0x2c416487e304da 0x1fc3ef82390502 0x1f9c3c887e103a6) (w 0x17f4031407f80ee 0x14941c586d3074a 0x18e0ee84eb00fe 0x30340ae82130759))) (q (q (w 0x146c2908cd30dbe 0x1e443f387df0c1a 0x187c0e040a180ee 0x178c24f8c4b0c9e) (w 0x11d404a83a511b6 0x8e419f838f0966 0x1a4427582c90142 0x1e440ee80630602)) (q (w 0x17e132807700be 0xea41d880b11121 0x150403688770f72 0xa0402d806b00ae) (w 0x133c00884fb04c2 0x76c24640578166 0x7a424a4063893e 0x150428c838a80d7)))))) (q (q (q (q (q (w 0x98427d805b00ae 0x1ee4058888c80af 0x15c292838b10ee 0xb24031806b00da) (w 0x4427d82610502 0xac02f8265099e 0xcda02bc0df0016 0x1fc0f384e70072)) (q (w 0x7341d040398502 0x169c12e803907ae 0x187c04f85bd0ace 0xaac0368451014e) (w 0x1a4c05882650fc6 0x1e443f382810fc2 0x18c19b403980ee 0x3442a1407f89ce))) (q (q (w 0x12941c585190a4a 0xd0c46480a5074a 0x28411c838f0676 0xe4164826500fe) (w 0x37c02f826100ae 0x27a01cc02b0016 0x214044815f0092 0x22c43294057893e)) (q (w 0x127c049405f8f72 0x23dc3c0809f00be 0x99430380c30446 0x1fbc16f841480bf) (w 0xda41a7873f040e 0x223413482270856 0x22c405180f10212 0x1dc46a88770f72)))) (q (q (q (w 0x17c1ca805705da 0x3aa02bc28104ca 0x7202fc41b019a 0x1bf4132805f087e) (w 0x15c1c982ed0686 0x15e015800b01be 0xaf202fca851119 0x1b402f8063063e)) (q (w 0x37c176826500d6 0x2c02b84fb04c2 0x84410b40578072 0x105405482df059e) (w 0x1d143f782fb0742 0x6e439f834f0322 0x10ac6068bed07ae 0x1f8405181d3044e))) (q (q (w 0xbb430387910fce 0x312c0af405f80ee 0x18e180826f013e 0x1464292810b0149) (w 0x18c02486d3006e 0xe3c1a18265093e 0x77458d805f067e 0xbb41d286070fbe)) (q (w 0xe403b800b028a 0x2e015805701be 0x99424f89590a7d 0x2c13084f90c0e) (w 0xe402b82ed074a 0x1702005c02b01be 0x8fa015c25b0826 0x23201bc2e703c6))))) (q (q (q (q (w 0x41405f403986de 0x17e084848a80af 0x9b4171807b047d 0xdcc02b83b480c7) (w 0xb601680c280d7 0x6a40d180810699 0x181c4fd800a80db 0x9cc3da407f81be)) (q (w 0x12a411e88430ba2 0x4c40968af509d6 0x2ec0ba88a7022a 0x42402d8067195e) (w 0x19e28a833f09fe 0x2364388749114d 0x2a023c2ff008d 0x2040f04093956e))) (q (q (w 0x217204ac1a90346 0x188c50140a18f96 0x65c14140a58d1a 0x29e4d0837f075a) (w 0x3fa049c5250125 0x27a42a685530232 0x62a054c9010e66 0xc4cb88870cd6)) (q (w 0x8e4156836907b2 0x2a634680a88167 0xf6415880d10129 0x2ee156838505b6) (w 0x10cc45086c500d1 0x17f41bb839f003e 0x146c05488870176 0x8e43d6889d0a32)))) (q (q (q (w 0x37c0e986af130e 0x1bc251832109ea 0x1fc00580291046 0x14345e9401f8126) (w 0xf32034c54d0152 0x1a444380bb0752 0xb6c17182a70106 0x128c00f86cb0bfa)) (q (w 0x261c11c889d055a 0x13d406f81d30d5e 0xa4411806f0642 0xe3c005809300fe) (w 0x24c03f88230166 0x44200fc00b0052 0x7c014885900fe 0x130c1ab401f8016))) (q (q (w 0xdc2037c5cb175a 0xa42059c245021a 0x154c034811904a6 0x24c03f89e90de2) (w 0x1adc63f87ad113a 0x172c0e98029110e 0xc8427a80df003e 0x39452440698016)) (q (w 0x118c10a40bb895e 0x2d6c0de40bf893e 0x23c5a880ad0956 0x37c2e5868d04aa) (w 0x23e00586b709ea 0x16140478bed0759 0x2fc2b38b9707b6 0x1adc03f85fd0bfe)))))))) (q (q (q (q (q (q (q (w 0x24c06882e5110e 0x74c0e480bb1142 0x172c27a868d18fe 0x7c44e87ad0642) (w 0x23e005802901be 0x15943368d570b11 0x9dc2e880ca819f 0x14c0bd40cb8a2a)) (q (w 0x130c49b8b5b02a2 0x32c2b38587172e 0x23c1688b89019e 0x34417280bb1142) (w 0x74c35b8c7f0392 0x21640018093055a 0x1fc44e87ad00a2 0x13d43468281110e))) (q (q (w 0x37c00f85cb0642 0x2c014806910e2 0x2c94056896880a3 0x1eec4538251081e) (w 0x1454231862f0c5a 0x14e3d6889d0d1a 0x2c00f80510461 0x280c01e84a280a3)) (q (w 0xb6c05f8207077a 0x2ec45082b104da 0x1eb463f81d30392 0x172c3468051063a) (w 0x227419084f501be 0x3440058029003e 0x1f4a01ec07f0126 0x61c36288590682)))) (q (q (q (w 0xe7c168843300de 0x79c01e85fd06ee 0x37c028807f04da 0x2c0148093003e) (w 0x1641c684ae807b 0x161408d405989ea 0x31fc0e980590bfa 0x1eb419085cb09ea)) (q (w 0xa406f801f113a 0x3b41ed40598016 0x172c27a8c7f060a 0x1fc0d7805880d3) (w 0x74c034858507ea 0x22743d6832109ea 0x37c005801f0052 0x9b41ec809480b3))) (q (q (w 0xe1452681a4811f 0xb8a056c3410466 0x210c0ca83bb048a 0x10cc0bf8431077e) (w 0x2b404783b10752 0x21641a0805910e2 0x9b42fe8585143a 0xf4049805100fe)) (q (w 0x172c27a81d300d2 0xa444e87ad0642 0x16606f800b003e 0x1b0c2198083018d) (w 0x2164047818b0d8a 0x164168851900de 0xfbc1fa88a1093e 0x1440e9803d00d2))))) (q (q (q (q (w 0x24c03f832109ea 0x1eb444e80df003e 0x48201ec00b0052 0x87c2c18585172e) (w 0x154c1548bd280a3 0x16603f800b0de2 0x8cc03a804f1085 0x21c41c8836900ce)) (q (w 0x1abc140802900b2 0x37c2ff800b003e 0x5dc0d4807b0102 0x42403f82ad0346) (w 0x19e049803d00b6 0x13fc24f80dd02dd 0x2d0443888a10722 0x16c0d1806716e2))) (q (q (w 0x24c084807f055a 0xa4443828d007a 0x37c00f85cb0016 0x1534320805880cf) (w 0x228202cc00b0aa6 0xec02988a705d6 0x17fc550805910e2 0xa3401e80930212)) (q (w 0x22743d686af00a2 0x172c005868d0052 0x29a029c0df003e 0x2d046628b970e2e) (w 0xea459c80530ace 0x14403385190762 0x1eb444e85cb0126 0x7c550803d0286)))) (q (q (q (w 0x37c2ff86af0d1a 0x2c014888710b2 0x1df422c805880a3 0x14427384eb011a) (w 0x7c550889d110e 0x37c2ff86af0d1a 0x2c01488590212 0x1322028c03d0126)) (q (w 0x161418283db0a96 0x14e2e5821f0b06 0x22841f7824519d9 0x2d044d48843032a) (w 0x2ce4232817f0862 0x2b404783b10752 0x1eb444e85cb00a6 0x1a3400f8aa100b6))) (q (q (w 0xab406f85fd0d5e 0xf4049810900fe 0xa442c80510682 0xb0c0ea40538016) (w 0xe7403f800b01c6 0x159c662802a80b3 0x2284453808d00b2 0x14c27384f109d6)) (q (w 0x2164156810900a2 0x22742e5809300fe 0x7c01e80290f5a 0xae06f800b0d1a) (w 0x1d1c4a28331085d 0x22742ff802b043a 0x7c55080290f5a 0x27ec00586af01be)))))) (q (q (q (q (q (w 0x94444400b8016 0x962bf800a803f 0x2a014c5e10015 0x1a1c005402b8802) (w 0x146120800a807b 0x2a029c5df0015 0xa74005405985f2 0x1a62b9800a80cf)) (q (w 0x2a037c5750015 0x166c005407b8b2e 0x20e2ca800a80ff 0x2a046c5930015) (w 0x941ff408f8c2a 0x29e202800a8127 0x2a056c5dd0015 0x92c00540bb846e))) (q (q (w 0x31e2cc800a817f 0x2a067c60f0015 0x940f940db8272 0x37e55d800a81bb) (w 0x2a071c9950015 0x100c00540e998a2 0x3b6590800a81d7 0x2a078c4070015)) (q (w 0x278400540f3952a 0x3fe66b800a81f3 0x2a081c1f90015 0x10d4005410b9a0a) (w 0x4660c6800a821b 0xfc208dc2c70015 0x80c005411f804a 0x49615d800a8243)))) (q (q (q (w 0x2a091c1230015 0x174c005400f801e 0x35e06b800a8253 0x2a025c04b0015) (w 0xbc005406180c2 0x4ae165800a805f 0x2a098c4b90015 0xd1c005413582d2)) (q (w 0x4e627e800a826f 0x2a0a0c2d90015 0x94242400d801a 0x51e13f800a804b) (w 0x2a0a7c30b0015 0x75c005415182e2 0x556243800a82a7 0x2a0acc2ef0015))) (q (q (w 0x8d4005407380e6 0x57e1e7800a82bb 0x2a0b4c40d0015 0xd740054171856e) (w 0x5d6123800a82e7 0x2a0bcc3f90015 0x924005417b8362 0x2d605a800a82fb)) (q (w 0x2a026c04d0015 0x1e4005417f83ea 0x60626b800a80f3 0x2a0c5c2930015) (w 0x268c005418d858a 0x14541c780728017 0x36c5f382e280e7 0xf402880608323))))) (q (q (q (q (w 0x24e3aa809280c3 0x3da046c3ef0119 0x21c444e87ad065a 0x656150885881ef) (w 0x12c04f82650171 0x53c1f440b98656 0x19ac025809f04ca 0x281c1d940b98172)) (q (w 0x3f44c8414f8982 0x1641fe40fd87ee 0x2e20cdc09f04ca 0x404413419d801e) (w 0xdcc136806d0912 0x55401c886280db 0x215c03683a90762 0x30c0ca805b01a6))) (q (q (w 0x53c42a885b10b2 0x1b60cd819c8073 0x99400e895b07f9 0xecc03b8145013e) (w 0x1dc0a2805b033a 0x53c01c806d0766 0x1640c840398ea6 0x464006829a80db)) (q (w 0x3c13280b9093e 0xe4006c04b013e 0x18663e80608073 0xe204fca0710e1) (w 0x41423d406180c2 0x40650388228173 0xe6c5ba80e307b1 0x35c01c4119807a)))) (q (q (q (w 0x227411d811881af 0xe5c443415588f2 0xd040c8ca07113a 0x6420cdc03d06e2) (w 0x554084819b04d2 0x55606b803900c2 0xe5c1a286dd06d9 0xe6c44e83d91086)) (q (w 0x2b8a0c8c03d08f2 0x2e428c895b011a 0x23601e8843114e 0x12d41d880970025) (w 0x23405c81890b62 0x210c1a2803d0096 0x1b74009ca07001e 0x281c44e8397110e))) (q (q (w 0x2ec05f819100b6 0x18401c80d702aa 0x3ac3f14039813e 0xe63a9803880c3) (w 0x25e1a2810502f1 0x11ac5ba80570231 0xe6c01e8175055a 0x35e02b83d8813f)) (q (w 0x1ea01cc0390019 0x90a053c0a702fa 0x1c409b410588f2 0x9b401b41198316) (w 0x4de0a7800c806f 0x4941c78129027d 0xf428a826f00e6 0x9a40094073867e))))))) (q (q (q (q (q (q (w 0x14642fe800101f2 0x5642318ab713f6 0x19c06580d1007a 0x118c03981010096) (w 0x7bc12882f68027 0x1454025800f00ce 0x59c2e786af0d1a 0xc8403981010026)) (q (w 0x1bda007c1370072 0x9dc0b7838109fe 0x210c02d80e7025a 0x1efc13480bb140e) (w 0xe4401781090916 0x4dc01e800f0232 0x32007c00d0072 0xdaa006c00f0ea6))) (q (q (w 0xf402e898901fe 0x4e138818e801f 0xe61c8803d1312 0x37a025c3090621) (w 0xf9a02ec6790cd6 0x2b407c807b014e 0xfb2039c17500b2 0xf4340806f0166)) (q (w 0x209432940cb812e 0xac23e40e78f32 0x3fe2fe807a8057 0x24e38580930855) (w 0x1b2019c0330225 0x152036c17b00a6 0x94501405583a2 0x10406c87b88203)))) (q (q (q (w 0x4ba01fc00d007e 0x2baa020c4fb0976 0x13ec2a085810a1e 0x65206cc2610632) (w 0xab406541198766 0x111c4a5406780ce 0xebc0708121018e 0xd04362818706e2)) (q (w 0x2c7c43880a9110e 0x13d4028889d007a 0x492054c3a90a0a 0x17f425180f901ae) (w 0x227436e89fb072e 0x414029806708f2 0xd0406b83708253 0xe5c047888701f2))) (q (q (w 0x2c7c05488710866 0x2274190825f0252 0x50402884790d5e 0x4140298067007a) (w 0x120c1dc82048153 0x35c134806f04ce 0x2a63a980a88253 0x221c159845502bd)) (q (w 0x35c03f840917ce 0x32c05980730006 0xab404b833f02f2 0xf40ba8059013e) (w 0x17409083ae8007 0x4f4046405d81be 0xebc15c838301a2 0x17459c80690d86))))) (q (q (q (q (w 0xcfc01e81890306 0x724616405d815a 0x9345f68bdf075a 0x32402e888703f6) (w 0xdb403c80f3017e 0x97c27a803d0216 0x764251833f0d5e 0x9c3d683210006)) (q (w 0x41423c889d0152 0x31f407c405d801a 0x414056805d01ae 0x2e41de80d080bb) (w 0x724616893680d3 0x32403480010856 0x764251833f01e6 0x2adc28c889d0f5a))) (q (q (w 0x59c0f7825509ea 0x41400185c500ba 0x9c23c83210d5e 0x1f1a034c00d0152) (w 0x10442d1866701aa 0x8ac3b280ab07c6 0x29243908a330096 0x96412a806901c2)) (q (w 0x1a5402e816703de 0x7642e286af09ea 0x1eb419081050006 0x11e444e80a9004e) (w 0x2924049404b801a 0x24dc25680e50992 0x9340fd81c9185a 0x12c13486dd0856)))) (q (q (q (w 0xc8427a81050006 0x9c35787ad113a 0x52400680a908f2 0x2162013c32109ea) (w 0x43403383ef1236 0x12e3f284f500a6 0x5cc205837d0775 0x99402c80ad093e)) (q (w 0xc088885880bb 0x13d405740038096 0xc3f2810d07de 0x5a4138839a8097) (w 0x17b45c98859110e 0xc3f280270096 0x21ac068822e8007 0x1bca025c265063e))) (q (q (w 0xce414781e501a2 0x5fc32780cf0866 0x99424f804b0ca2 0xea4219404b804e) (w 0x55a025c04b031a 0xb5419a837b11a6 0xdc430f88710dba 0x1a0406b8023024a)) (q (w 0x3e42b286790cfe 0x1a3c013808301d2 0x8e0068051007a 0xce431b80d109c5) (w 0x1a6013895b04ca 0x11444388ac502ad 0x10cc193806907f6 0x1141e88023011e)))))) (q (q (q (q (q (w 0x504028804b02ce 0x1f940298119007a 0x8e006802704ca 0xaa034c28f0375) (w 0x2dc0348b390762 0x191c19983390652 0x127c056826502e6 0x150c19c80d08057)) (q (w 0x10cc193828f07f6 0xac4ad808f019e 0xae0138265093e 0x1a6199831b07f5) (w 0x10ca046c3a90625 0x129424c813b1266 0x1a404685430de6 0x1141e8834301a2))) (q (q (w 0x21c4180802b02ce 0x2274011882303b2 0x9943f280030f5a 0x21aa011c00d004e) (w 0x9c13287e5018a 0x17f407a402b893e 0x1f9442c802b0ca2 0x2b4292802704ca)) (q (w 0x1f4435402b893e 0x155c24f8265091a 0x1440c68433051e 0x13d4015803d0282) (w 0xae3f280ef004e 0xc0413084f90121 0x7644d0887102ae 0x227424f802b1046)))) (q (q (q (w 0x9c13284f50f5a 0x3429287e501de 0x16a417881848057 0x52c21181cb0b4a) (w 0x65c2728115029a 0x182c30184a70cc2 0x154266837f098e 0x55c293831904c2)) (q (w 0x59c02285c31342 0x8c07785250056 0x2274013800309ea 0x3434787e50f5a) (w 0x49409480668007 0xf419f836b0282 0xccc045402380a2 0x2b432383a90762))) (q (q (w 0x99402c849f00ba 0xce439b402b804e 0x2f416e826d0666 0x46c5f3806d0c92) (w 0x5ec08682c900a6 0x128202ac26500b2 0x943f1820b04e2 0x10bc35886cd088a)) (q (w 0x1b7c02a87db1116 0xcdc306851b0a42 0x1e443f380270056 0xc03b8195028a) (w 0x960ca8399001a 0x182015cb2b0fb5 0x9408b8b9301c2 0x128a02ac00300ee))))) (q (q (q (q (w 0xab43f3843701a6 0xf40ba806b0fc6 0xc03b8025004e 0xcfc05a80d080c3) (w 0x27c02b85190002 0x18408586cf0fb6 0xab403587e30d6a 0xf4013817500aa)) (q (w 0x60018077004a 0x14401e81410095 0x8a014c029004a 0x1bc02b4023871e) (w 0xd0413483710206 0x8c25180d30fc6 0x1f9c01e80530052 0x94028800300ee))) (q (q (w 0x14c1f780fe8047 0x8c292859d0da6 0x4015802500a2 0x5ca000c00300ee) (w 0x5c29f895b0182 0xcdc1308265093e 0x9c00084e71636 0x6a001c1430003)) (q (w 0xc214875d0442 0x2164016881c8037 0xabc40f40238002 0x21f4208811e804b) (w 0x32013c00d10e6 0x9ec14f4029925a 0x340bd80650062 0x115c023402b8002)))) (q (q (q (w 0x345f3840905ba 0x281c08e85448063 0x12437e816d09b2 0x1c427f8089009a) (w 0x46c32582650062 0x43401583e7017a 0x164029817b0592 0x21c2015c00d0002)) (q (w 0x3442c882315f6 0x16c13680948063 0x21c45b88ae7110e 0x408e88591046) (w 0x11e0158a07001a 0xf7442e809d104d 0x29a025c8430ea2 0x1222026c059015a))) (q (q (w 0x9b402d860d0a32 0x20a41578ae709e2 0x207440f8799104a 0x114202ac001009a) (w 0xa442b88650556 0x99442d885f01a6 0x3457d805782b6 0x1ac40b2886e80c3)) (q (w 0x1484244842f04da 0x222c306805b0a32 0x21cc43b84f113d6 0x15403088550f4a) (w 0x12c00c804d0062 0x11e000802b008e 0x191a025ca070061 0xdca02ac49f015a))))))))) (q (q (q (q (q (q (w 0x1e64058882115ce 0x1a6018881d103e 0x1640ad805500c1 0x21244a1405584ca) (w 0x28419786b51356 0x15442a83990366 0x24025803100d2 0x34347802b008e)) (q (w 0x54c00283e68013 0x14c164810d0726 0x1ad41d140058002 0x9b40bb8887065e) (w 0x16c04084890342 0x402688a1036a 0x27ec28d81008057 0x3444e868f156e))) (q (q (w 0x10440938abc8063 0x1044a188a7199a 0x228401b83d1110e 0xeac00e89eb008a) (w 0x2d437e803104ca 0xac4218c2f03d6 0x1a3c44e811d10b2 0x34001800906ea)) (q (w 0x8b40b2401d8002 0x18c290893712fa 0xeec30686df1116 0x36c056833b036e) (w 0xf743a8845d00b2 0x1e2c1f3845f08a6 0xae6698399000a 0x25f44f28519006d)))) (q (q (q (w 0xac103893506a6 0x244138a070732 0x8fa015c001003a 0xde02c8063064a) (w 0x10600084fb038d 0x2fb4023c6b5023d 0x3442d868f10ae 0x219420882710097)) (q (w 0x11402082d710be 0x2082030c001001a 0x1834138851b008e 0x20a441784f10822) (w 0xb5c3478799104a 0x400680450082 0x12a4197843c808f 0x3434788d5111a))) (q (q (w 0x111417a889280c7 0x64c11680698d9a 0x183438089370a42 0x7c03184f11116) (w 0x2fb40d980370086 0xb5c347839919a6 0x11c035c001001a 0x114503804100c2)) (q (w 0xac00c817d009a 0x3400e8009000a 0x174208885e8033 0x1b3c020851910ca) (w 0x12c35a8b93081e 0x20742e2827110ae 0x5ca015c00d140e 0x41328059039e))))) (q (q (q (q (w 0x13610d806a8097 0x12c02280470082 0x640ae8a070056 0x340048005003a) (w 0x14fc13080488013 0x99424f84ff0112 0x2200cc001001a 0x7600480c301ee)) (q (w 0x1763a883dd0ca5 0x89c00d810f0c4d 0x22c42e184f11a3e 0x194c1f083df089a) (w 0xa141408a070d1e 0x256c0b9401b801a 0x994042801910d6 0x281c00d80198002))) (q (q (w 0x1ae59580e68037 0x30c00e801b8036 0x4cc004401d8012 0x5ac032805c80db) (w 0xd0c55e86fd022a 0x6427580cd0822 0xb4008839302a6 0x340008a070d1e)) (q (w 0x8e5958022805b 0x74036802d00d6 0x66416e40098012 0xd420f811305b6) (w 0x5ec164810d02c6 0x76000800d00b2 0x21644388cef0011 0x18fc37e822e805b)))) (q (q (q (w 0x1ec135886b04ca 0xd45d38131156e 0xf2442185250066 0x24029839302a6) (w 0xb6000802d023a 0x12c01b81b51141 0x221c1ad82070062 0x208c59d80e11286)) (q (w 0x240708859005a 0x76029801c805b 0x215440e8a0700a9 0x76004801d005a) (w 0xcbc1cc81070141 0x4070893106aa 0x30a00ec009003a 0xb400e801b8036))) (q (q (w 0x14015802c803b 0x134410402b803a 0xe641ad8207006e 0x281c0028355065e) (w 0x281c02580450082 0xb400480e10056 0x194a002c00d003a 0xb5c26483df007e)) (q (w 0x4400c84a909d6 0x1ac008c001001a 0x740028023140e 0x1600480e1005a) (w 0x2608680bd0235 0x6642a80571039 0x7640f88250139 0x427d831907e5)))))) (q (q (q (q (q (w 0x183435883488057 0x13c401380fd1116 0x154439887710fa 0x176c3478bed003a) (w 0x9940048019050a 0x12c022802b000e 0x340028243140e 0x10ba00cc2430036)) (q (w 0x148449b822d00d2 0x13c4445860d0dbe 0x11c138801f00c6 0x32434781b30086) (w 0xb5c00382650012 0x3402580450082 0x281c02580610002 0x1e00c8243000a))) (q (q (w 0x16c19d82a302d5 0xe4c07080fb0686 0x281c03580010022 0x6409680070046) (w 0x1600080050486 0x32003c3910001 0x5bc0004009808a 0x660b080008023)) (q (w 0x3200dc12d0001 0x3334006401d84fa 0x8e024800c803f 0x9e000859f0019) (w 0x2015c02f0001 0x13fc000402d8256 0xc609c8000805f 0xce00081470019)))) (q (q (q (w 0x201aca630001 0xec000403782a2 0xfe5b8800c8077 0x2001c0030599) (w 0x82c0064041857a 0x1163df80008087 0x2023c04f0001 0x424000404980b6)) (q (w 0x13e2448000809b 0x2006c0a50019 0xe4000400f801e 0x15602f80008073) (w 0x229a000c0d90001 0x13942738a5307aa 0x14640e18a35002e 0xb04027802108c2))) (q (q (w 0x77c18386430c8a 0xb8407882e305e6 0x245f383ef07ce 0x164039806700fe) (w 0x32c04b807901d6 0xab41b886830cee 0x140ba804d007a 0x43401983e6802f)) (q (w 0x13e0028031026a 0xe14159801d0245 0x3ac24e8035000e 0x760ba803d0682) (w 0x744438b93002d 0x76002804f00b2 0x2ee42ce846701b9 0x64000403597da))))) (q (q (q (q (w 0x223446a80eb093a 0x13c4132804b0012 0x259c358803509d6 0x149450386d31726) (w 0x5c0028175007a 0x13dc0204001803a 0xf9c18f886b002a 0x31c01b81710c7a)) (q (w 0xcc00580ed0106 0xc402880530302 0x992004c005007a 0x129405b864d07a6) (w 0x187c043809b0132 0x10c010895b0762 0x3cc43881830172 0xd04134802d00aa))) (q (q (w 0x140268001007a 0xfc443400b8092 0x7a005c00b002b 0x14845ef800d1962) (w 0xbc55b88a100ea 0x9c02380110602 0x2ec45388430036 0x1c01580450076)) (q (w 0x208c024800b10e2 0x401e889d0f5a 0x2e002804d0012 0xc1e58451105d) (w 0x2e438c83af0a32 0x1e2c21580c90306 0xb40008351104a 0x13413480790682)))) (q (q (q (w 0x2cac02482ab000a 0x240008a0704ca 0x2401240038016 0x2c00080031656) (w 0xcfc595800e8007 0x140058003000e 0x10e2001c0090002 0xfbc056849f005e)) (q (w 0x13ac0148a531142 0x52005c023114e 0x187c00584510556 0x38a005c2650086) (w 0xac01c88430026 0x2adc0058871000e 0x400288230a4a 0x2002c0030012))) (q (w 0x143cc88250146 0x2001c0090006 0x180051656 0x0) (w 0x0 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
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
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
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
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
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
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  intro h28 h30 h42 h48 h56 h58 h60 h62 h64 h95 h96 h106 h120 h126 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u31 := (R u95 Z1553 95)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2481022 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),Z3963,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u65 Z849 65),Z1750,Z2760⟩,⟨⟨Z290,Z4044,Z290,Z290⟩,Z970,(R u37 (R u7 Z1962 7) 37),(R u121 Z2943 121)⟩,⟨⟨Z467,Z4153,Z467,Z467⟩,(R u95 (R u71 Z1172 71) 95),(R (R Z2273 u106 106) u124 124),Z3327⟩,⟨Z629,(R u95 Z1372 95),Z2547,Z3821⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3983,(R u1 Z44 1),(R u1 Z44 1)⟩,Z881,Z1818,Z2817⟩,⟨⟨(R u71 Z330 71),(R Z4067 u96 96),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1020,Z2055,(R u121 Z3036 121)⟩,⟨Z505,Z1220,(R u62 (R u42 Z2346 42) 62),Z3430⟩,⟨Z700,(R (R (R Z1469 u30 30) u31 31) u157 157),Z2607,Z3903⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4003,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z905,Z1869,(R u120 Z2902 120)⟩,⟨⟨(R u71 Z368 71),(R Z4089 u48 48),(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1075 u69 69),(R u42 Z2130 42),(R u121 Z3144 121)⟩,⟨Z545,(R u121 Z1268 121),Z2414,Z3519⟩,⟨(R u95 (R u71 Z745 71) 95),(R u95 Z1592 95),Z2651,Z3919⟩⟩,⟨⟨⟨Z179,Z4023,Z179,Z179⟩,Z940,(R u101 Z1901 101),(R u57 Z2926 57)⟩,⟨⟨Z440,Z4117,Z440,Z440⟩,Z1127,Z2220,(R u95 Z3246 95)⟩,⟨Z584,Z1330,Z2486,Z3663⟩,⟨Z791,(R u37 (R u1 Z1672 1) 37),Z2689,Z3943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3967,(R u65 Z22 65),(R u65 Z22 65)⟩,Z865,(R Z1760 u106 106),Z2772⟩,⟨⟨(R Z298 u69 69),Z4051,(R Z298 u69 69),(R Z298 u69 69)⟩,Z983,(R u101 (R u71 Z1988 71) 101),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩,⟨Z478,Z1183,(R u37 Z2281 37),Z3380⟩,⟨Z644,(R u95 Z1384 95),(R (R Z2563 u58 58) u178 178),Z3825⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3987,(R u65 Z64 65),(R u65 Z64 65)⟩,Z885,(R Z1842 u164 164),(R u120 Z2833 120)⟩,⟨⟨(R u7 Z336 7),(R (R Z4072 u48 48) u96 96),(R u7 Z336 7),(R u7 Z336 7)⟩,Z1028,(R u57 (R u42 Z2067 42) 57),(R u121 Z3040 121)⟩,⟨Z515,(R Z1229 u96 96),Z2359,Z3446⟩,⟨Z704,(R (R Z1473 u31 31) u157 157),(R Z2618 u179 179),Z3907⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4007,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z909,(R u37 Z1879 37),(R u120 Z2907 120)⟩,⟨⟨Z387,Z4093,Z387,Z387⟩,Z1089,(R (R (R u42 Z2141 42) u58 58) u170 170),(R u62 Z3166 62)⟩,⟨Z557,(R u121 Z1276 121),Z2421,Z3545⟩,⟨Z758,(R u95 Z1598 95),(R u60 Z2661 60),(R Z3925 u48 48)⟩⟩,⟨⟨⟨Z183,Z4028,Z183,Z183⟩,Z947,(R u37 Z1913 37),(R u121 Z2930 121)⟩,⟨⟨(R u42 Z447 42),Z4121,(R u42 Z447 42),(R u42 Z447 42)⟩,(R u7 Z1135 7),(R u42 Z2225 42),(R u95 Z3257 95)⟩,⟨Z592,Z1335,(R u57 Z2493 57),Z3670⟩,⟨Z802,(R u101 (R u65 Z1698 65) 101),(R u37 Z2706 37),Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3972,(R u65 Z31 65),(R u65 Z31 65)⟩,Z871,Z1773,(R u120 Z2783 120)⟩,⟨⟨(R u7 Z315 7),Z4055,(R u7 Z315 7),(R u7 Z315 7)⟩,(R (R Z996 u28 28) u148 148),Z2011,(R u60 (R u57 Z3002 57) 60)⟩,⟨(R Z490 u106 106),Z1194,(R u101 Z2307 101),Z3386⟩,⟨Z656,Z1423,Z2586,Z3895⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3992 u48 48),(R u65 Z68 65),(R u65 Z68 65)⟩,Z894,Z1848,(R u120 Z2841 120)⟩,⟨⟨(R u7 Z342 7),Z4079,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1051,(R u57 Z2080 57),(R u62 (R u57 Z3110 57) 62)⟩,⟨Z525,(R u57 Z1244 57),Z2382,Z3472⟩,⟨(R u7 Z714 7),Z1531,Z2642,Z3911⟩⟩,⟨⟨⟨Z157,Z4012,Z157,Z157⟩,Z917,(R u101 Z1889 101),(R u120 Z2911 120)⟩,⟨⟨(R u1 Z396 1),Z4103,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1105,Z2188,(R (R u62 (R (R Z3183 u30 30) u58 58) 62) u190 190)⟩,⟨(R (R Z572 u28 28) u140 140),Z1288,Z2463,Z3613⟩,⟨Z769,(R (R u95 Z1603 95) u96 96),(R u120 Z2674 120),Z3929⟩⟩,⟨⟨⟨Z187,(R Z4035 u96 96),Z187,Z187⟩,Z954,(R u101 Z1934 101),(R u121 Z2934 121)⟩,⟨⟨Z454,Z4131,Z454,Z454⟩,(R u7 Z1148 7),(R u60 (R u42 Z2237 42) 60),Z3317⟩,⟨Z596,Z1339,(R u121 Z2516 121),Z3752⟩,⟨(R u1 Z819 1),(R u42 Z1723 42),(R u37 Z2719 37),Z3952⟩⟩⟩,⟨⟨⟨⟨Z35,Z3979,Z35,Z35⟩,Z877,Z1799,(R u120 Z2795 120)⟩,⟨⟨(R u71 Z320 71),Z4060,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1014,(R u120 Z2051 120),(R u57 Z3012 57)⟩,⟨Z496,(R Z1206 u56 56),Z2329,Z3415⟩,⟨Z695,(R (R Z1443 u96 96) u124 124),Z2591,Z3899⟩⟩,⟨⟨⟨Z87,Z3999,Z87,Z87⟩,Z901,Z1865,(R u120 Z2896 120)⟩,⟨⟨(R u71 Z364 71),Z4083,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1064,(R Z2112 u106 106),(R u57 Z3123 57)⟩,⟨Z535,(R u57 Z1251 57),(R Z2406 u48 48),Z3500⟩,⟨(R u71 Z736 71),(R (R Z1549 u96 96) u126 126),Z2646,Z3915⟩⟩,⟨⟨⟨Z161,(R Z4019 u96 96),Z161,Z161⟩,Z924,(R u101 Z1895 101),(R u57 Z2922 57)⟩,⟨⟨(R u65 Z415 65),Z4108,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1123,Z2214,(R (R (R Z3233 u31 31) u64 64) u191 191)⟩,⟨Z578,(R (R (R Z1313 u30 30) u58 58) u154 154),Z2482,Z3644⟩,⟨(R Z780 u48 48),(R (R (R (R Z1631 u28 28) u31 31) u64 64) u160 160),(R u120 Z2680 120),Z3939⟩⟩,⟨⟨⟨Z285,Z4039,Z285,Z285⟩,Z964,(R u101 Z1939 101),(R u121 Z2939 121)⟩,⟨⟨(R u42 Z458 42),Z4146,(R u42 Z458 42),(R u42 Z458 42)⟩,(R u71 Z1165 71),Z2254,Z3322⟩,⟨(R Z621 u5 5),(R (R (R Z1363 u28 28) u31 31) u155 155),(R u121 Z2529 121),Z3757⟩,⟨(R u1 Z830 1),Z1728,(R u101 Z2742 101),Z3959⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3964,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u65 Z856 65),Z1751,(R u62 Z2762 62)⟩,⟨⟨Z293,Z4045,Z293,Z293⟩,Z971,(R u37 (R u7 Z1971 7) 37),(R u121 Z2944 121)⟩,⟨⟨Z469,Z4157,Z469,Z469⟩,(R u71 Z1174 71),(R (R Z2275 u106 106) u124 124),Z3328⟩,⟨Z631,(R u95 Z1374 95),Z2548,Z3822⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3984 u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,Z882,Z1822,Z2824⟩,⟨⟨(R u71 Z332 71),(R Z4068 u96 96),(R u71 Z332 71),(R u71 Z332 71)⟩,Z1021,(R u120 Z2056 120),(R u121 Z3037 121)⟩,⟨Z509,(R u120 Z1221 120),(R u42 Z2347 42),Z3441⟩,⟨Z701,(R (R (R Z1470 u30 30) u31 31) u157 157),Z2610,Z3904⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4004,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z906,Z1870,(R u120 Z2903 120)⟩,⟨⟨(R u71 Z369 71),(R Z4090 u48 48),(R u71 Z369 71),(R u71 Z369 71)⟩,Z1076,(R u42 Z2135 42),(R u121 Z3149 121)⟩,⟨Z546,(R u121 Z1270 121),Z2415,Z3522⟩,⟨(R u71 Z746 71),(R u95 Z1594 95),(R u60 Z2655 60),Z3920⟩⟩,⟨⟨⟨Z180,Z4024,Z180,Z180⟩,Z943,(R u101 (R Z1904 u69 69) 101),(R u57 Z2927 57)⟩,⟨⟨Z443,(R Z4118 u48 48),Z443,Z443⟩,Z1128,Z2221,(R u95 Z3247 95)⟩,⟨Z586,Z1331,Z2487,Z3665⟩,⟨Z795,(R u37 (R u1 Z1677 1) 37),(R u120 Z2692 120),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3968,(R u65 Z23 65),(R u65 Z23 65)⟩,Z866,(R Z1762 u106 106),(R u62 Z2773 62)⟩,⟨⟨(R u7 Z305 7),Z4052,(R u7 Z305 7),(R u7 Z305 7)⟩,(R (R Z992 u28 28) u148 148),(R u101 (R u71 Z1997 71) 101),Z2999⟩,⟨Z480,Z1184,(R u37 Z2285 37),Z3382⟩,⟨(R Z647 u69 69),(R u95 Z1385 95),(R (R Z2565 u58 58) u178 178),Z3854⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3988,(R u65 Z65 65),(R u65 Z65 65)⟩,Z887,(R Z1843 u164 164),(R u120 Z2834 120)⟩,⟨⟨(R u7 Z339 7),(R Z4073 u96 96),(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1046 u5 5),(R u57 (R u42 Z2070 42) 57),(R u121 Z3041 121)⟩,⟨Z519,Z1235,Z2370,Z3449⟩,⟨Z705,(R u95 Z1487 95),(R Z2619 u179 179),Z3908⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4009,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z910,(R u37 Z1880 37),(R u120 Z2908 120)⟩,⟨⟨(R u1 Z389 1),Z4094,(R u1 Z389 1),(R u1 Z389 1)⟩,(R (R Z1097 u30 30) u150 150),(R (R (R u42 Z2142 42) u58 58) u170 170),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩,⟨(R (R Z569 u28 28) u140 140),(R u121 Z1277 121),Z2424,Z3546⟩,⟨Z759,(R (R u95 Z1600 95) u96 96),(R u60 Z2662 60),(R Z3926 u48 48)⟩⟩,⟨⟨⟨Z184,Z4029,Z184,Z184⟩,Z948,(R u37 Z1915 37),(R u121 Z2931 121)⟩,⟨⟨(R u42 Z450 42),Z4122,(R u42 Z450 42),(R u42 Z450 42)⟩,(R u7 Z1139 7),(R u60 (R u42 Z2226 42) 60),Z3258⟩,⟨Z593,Z1336,(R u57 Z2497 57),Z3689⟩,⟨Z811,(R u101 (R u65 Z1703 65) 101),(R u37 Z2710 37),Z3948⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3973 u48 48),(R u65 Z32 65),(R u65 Z32 65)⟩,Z873,Z1787,Z2786⟩,⟨⟨(R u7 Z316 7),Z4057,(R u7 Z316 7),(R u7 Z316 7)⟩,Z997,(R (R Z2035 u48 48) u56 56),(R u60 (R u57 Z3003 57) 60)⟩,⟨(R Z491 u106 106),Z1196,(R u101 Z2311 101),Z3388⟩,⟨Z683,Z1428,Z2588,Z3896⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3993,(R u65 Z69 65),(R u65 Z69 65)⟩,Z895,Z1853,Z2843⟩,⟨⟨(R u7 Z343 7),Z4080,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1054,(R u121 Z2102 121),(R u62 (R u57 Z3111 57) 62)⟩,⟨Z526,(R u57 Z1245 57),Z2394,Z3475⟩,⟨(R u7 Z716 7),Z1532,Z2643,Z3912⟩⟩,⟨⟨⟨Z158,Z4016,Z158,Z158⟩,Z919,(R u101 Z1890 101),(R u57 Z2919 57)⟩,⟨⟨(R u1 Z398 1),Z4104,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1108,(R Z2191 u171 171),(R (R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64) u190 190)⟩,⟨Z573,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2466,Z3632⟩,⟨Z770,(R (R u95 Z1604 95) u96 96),Z2676,Z3930⟩⟩,⟨⟨⟨Z189,Z4036,Z189,Z189⟩,Z956,(R u101 Z1936 101),(R u121 Z2936 121)⟩,⟨⟨(R u42 Z455 42),(R Z4140 u48 48),(R u42 Z455 42),(R u42 Z455 42)⟩,(R u71 Z1158 71),(R u42 Z2238 42),Z3318⟩,⟨Z597,Z1340,(R u121 Z2519 121),Z3753⟩,⟨(R u1 Z821 1),Z1724,(R Z2722 u181 181),(R Z3953 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3980,(R u1 Z37 1),(R u1 Z37 1)⟩,Z878,Z1813,Z2798⟩,⟨⟨(R u71 Z321 71),Z4064,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1017,Z2052,(R u57 Z3013 57)⟩,⟨Z497,Z1209,(R u62 (R u42 Z2335 42) 62),Z3417⟩,⟨Z696,(R (R Z1445 u96 96) u124 124),Z2592,Z3900⟩⟩,⟨⟨⟨Z88,Z4000,Z88,Z88⟩,Z902,Z1866,(R u120 Z2897 120)⟩,⟨⟨(R u71 Z365 71),Z4084,(R u71 Z365 71),(R u71 Z365 71)⟩,(R Z1070 u69 69),(R u42 Z2122 42),(R u57 Z3124 57)⟩,⟨Z538,(R u57 Z1253 57),Z2409,Z3501⟩,⟨(R u95 (R u71 Z739 71) 95),(R (R Z1550 u96 96) u126 126),Z2647,Z3916⟩⟩,⟨⟨⟨Z162,Z4020,Z162,Z162⟩,Z926,(R u101 Z1896 101),(R u57 Z2923 57)⟩,⟨⟨(R u65 Z418 65),Z4109,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1124,Z2217,(R (R (R Z3234 u31 31) u64 64) u191 191)⟩,⟨Z579,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z2483,Z3645⟩,⟨(R Z782 u48 48),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2683,Z3940⟩⟩,⟨⟨⟨Z287,Z4040,Z287,Z287⟩,Z966,(R u101 Z1940 101),(R u121 Z2940 121)⟩,⟨⟨(R u42 Z459 42),(R Z4147 u48 48),(R u42 Z459 42),(R u42 Z459 42)⟩,(R u71 Z1167 71),Z2256,Z3323⟩,⟨(R Z623 u5 5),(R (R (R Z1364 u28 28) u31 31) u155 155),(R u121 Z2532 121),Z3810⟩,⟨(R Z833 u145 145),(R u42 Z1729 42),Z2748,Z3960⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z3965 u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,Z859,Z1754,(R u62 Z2770 62)⟩,⟨⟨(R Z295 u69 69),Z4049,(R Z295 u69 69),(R Z295 u69 69)⟩,Z973,(R u37 (R u7 Z1973 7) 37),(R u121 Z2945 121)⟩,⟨⟨Z472,Z4161,Z472,Z472⟩,(R u95 (R u71 Z1175 71) 95),Z2276,Z3352⟩,⟨Z632,(R u95 Z1378 95),Z2560,Z3823⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3985,(R u65 Z62 65),(R u65 Z62 65)⟩,Z883,(R Z1839 u164 164),(R Z2829 u56 56)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4069 u96 96),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1022,(R u120 Z2057 120),(R u121 Z3038 121)⟩,⟨Z512,(R u120 Z1224 120),(R u62 (R u42 Z2348 42) 62),Z3443⟩,⟨Z702,(R (R (R Z1471 u30 30) u31 31) u157 157),(R Z2615 u179 179),Z3905⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4005,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z907,(R u37 Z1873 37),(R u120 Z2904 120)⟩,⟨⟨(R u71 Z370 71),Z4091,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1080,(R (R (R u42 Z2138 42) u58 58) u170 170),(R u121 Z3150 121)⟩,⟨Z547,(R u121 Z1271 121),Z2418,Z3524⟩,⟨(R u95 (R u71 Z748 71) 95),(R u95 Z1595 95),(R u60 Z2656 60),Z3923⟩⟩,⟨⟨⟨Z181,Z4026,Z181,Z181⟩,Z944,(R u37 Z1910 37),(R u57 Z2928 57)⟩,⟨⟨(R u42 Z444 42),(R Z4119 u48 48),(R u42 Z444 42),(R u42 Z444 42)⟩,Z1129,Z2222,(R u95 Z3252 95)⟩,⟨Z588,Z1333,Z2488,Z3666⟩,⟨Z797,(R u37 (R u1 Z1678 1) 37),(R Z2697 u124 124),(R Z3945 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3969,(R u65 Z25 65),(R u65 Z25 65)⟩,Z868,(R Z1763 u106 106),(R Z2776 u56 56)⟩,⟨⟨(R u7 Z306 7),Z4053,(R u7 Z306 7),(R u7 Z306 7)⟩,(R (R Z994 u28 28) u148 148),(R u101 (R u71 Z1999 71) 101),(R u60 (R u57 Z3000 57) 60)⟩,⟨Z483,Z1187,(R u37 Z2291 37),Z3384⟩,⟨(R Z651 u69 69),Z1391,(R (R Z2566 u58 58) u178 178),Z3866⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3989,(R u65 Z66 65),(R u65 Z66 65)⟩,Z891,(R Z1844 u164 164),(R u120 Z2837 120)⟩,⟨⟨(R u7 Z340 7),(R Z4074 u96 96),(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1049 u5 5),(R u57 (R u42 Z2074 42) 57),Z3105⟩,⟨Z522,(R u57 Z1239 57),(R (R Z2376 u106 106) u126 126),Z3469⟩,⟨(R u7 Z707 7),(R u95 Z1488 95),(R Z2620 u179 179),(R Z3909 u96 96)⟩⟩,⟨⟨⟨Z141,(R Z4010 u48 48),Z141,Z141⟩,Z913,(R u37 Z1883 37),(R u120 Z2909 120)⟩,⟨⟨(R u1 Z392 1),Z4101,(R u1 Z392 1),(R u1 Z392 1)⟩,(R (R Z1098 u30 30) u150 150),(R (R (R u42 Z2143 42) u58 58) u170 170),(R (R (R u62 (R (R Z3180 u30 30) u58 58) 62) u64 64) u190 190)⟩,⟨(R (R Z570 u28 28) u140 140),(R u121 Z1279 121),Z2427,Z3548⟩,⟨Z761,(R (R u95 Z1601 95) u96 96),Z2663,Z3927⟩⟩,⟨⟨⟨Z185,Z4033,Z185,Z185⟩,Z950,(R u101 Z1932 101),(R u121 Z2932 121)⟩,⟨⟨Z452,Z4123,Z452,Z452⟩,(R u7 Z1141 7),(R u42 Z2227 42),(R u120 Z3298 120)⟩,⟨Z594,Z1337,(R u57 Z2499 57),Z3690⟩,⟨(R u1 Z814 1),(R u101 (R u65 Z1704 65) 101),(R u37 Z2712 37),Z3949⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3974,(R u65 Z33 65),(R u65 Z33 65)⟩,Z875,Z1788,(R u120 Z2791 120)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R Z4058 u48 48),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1000,(R u120 Z2049 120),(R u57 Z3010 57)⟩,⟨Z493,Z1199,(R u101 Z2317 101),Z3390⟩,⟨Z687,Z1434,Z2589,Z3897⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3994,(R u65 Z70 65),(R u65 Z70 65)⟩,Z897,Z1854,Z2858⟩,⟨⟨(R u71 Z361 71),Z4081,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1056,(R u121 Z2106 121),(R u62 (R u57 Z3112 57) 62)⟩,⟨Z529,(R u57 Z1248 57),Z2401,Z3488⟩,⟨(R u7 Z723 7),Z1534,Z2644,Z3913⟩⟩,⟨⟨⟨Z159,Z4017,Z159,Z159⟩,Z921,(R u101 Z1891 101),(R u57 Z2920 57)⟩,⟨⟨(R u1 Z401 1),Z4106,(R u1 Z401 1),(R u1 Z401 1)⟩,Z1114,(R Z2193 u171 171),Z3211⟩,⟨Z574,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z2472,Z3635⟩,⟨Z772,(R (R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64) u160 160),Z2677,Z3937⟩⟩,⟨⟨⟨Z190,Z4037,Z190,Z190⟩,Z958,(R u101 Z1937 101),(R u121 Z2937 121)⟩,⟨⟨(R u42 Z456 42),Z4141,(R u42 Z456 42),(R u42 Z456 42)⟩,(R u71 Z1161 71),(R u60 (R u42 Z2239 42) 60),Z3319⟩,⟨Z598,Z1341,(R u121 Z2523 121),Z3754⟩,⟨(R u1 Z823 1),(R u42 Z1726 42),(R u101 Z2729 101),Z3954⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3981,(R u1 Z38 1),(R u1 Z38 1)⟩,Z879,Z1814,(R Z2804 u126 126)⟩,⟨⟨(R u71 Z327 71),(R Z4065 u96 96),(R u71 Z327 71),(R u71 Z327 71)⟩,Z1018,(R u120 Z2053 120),(R u57 Z3014 57)⟩,⟨Z499,(R u120 Z1212 120),(R u42 Z2336 42),Z3424⟩,⟨Z697,Z1447,Z2593,Z3901⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4001,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z903,Z1867,(R u120 Z2900 120)⟩,⟨⟨(R u71 Z366 71),Z4087,(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1072 u69 69),(R u42 Z2124 42),(R u121 Z3142 121)⟩,⟨Z540,(R u57 Z1254 57),Z2411,Z3506⟩,⟨(R u71 Z740 71),(R u95 Z1590 95),(R u60 Z2649 60),Z3917⟩⟩,⟨⟨⟨Z163,Z4021,Z163,Z163⟩,Z935,(R u101 Z1898 101),(R u57 Z2924 57)⟩,⟨⟨(R u65 Z424 65),Z4113,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1125,Z2218,(R (R (R Z3235 u31 31) u64 64) u191 191)⟩,⟨Z580,Z1326,Z2484,Z3651⟩,⟨Z785,Z1659,(R u120 Z2685 120),Z3941⟩⟩,⟨⟨⟨Z288,Z4042,Z288,Z288⟩,Z968,Z1957,(R u121 Z2941 121)⟩,⟨⟨(R u42 Z460 42),(R Z4148 u48 48),(R u42 Z460 42),(R u42 Z460 42)⟩,(R u95 (R u71 Z1169 71) 95),Z2258,Z3324⟩,⟨Z626,(R (R Z1365 u28 28) u155 155),Z2537,Z3816⟩,⟨(R u65 Z840 65),(R u42 Z1732 42),Z2753,Z3961⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3966,(R u65 Z21 65),(R u65 Z21 65)⟩,Z864,(R Z1759 u106 106),(R u62 Z2771 62)⟩,⟨⟨(R Z296 u69 69),(R Z4050 u96 96),(R Z296 u69 69),(R Z296 u69 69)⟩,Z976,(R u37 (R u7 Z1974 7) 37),(R u121 Z2981 121)⟩,⟨Z477,Z1182,(R u37 Z2278 37),Z3359⟩,⟨Z635,Z1381,(R (R Z2562 u58 58) u178 178),Z3824⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3986,(R u65 Z63 65),(R u65 Z63 65)⟩,Z884,(R Z1840 u164 164),(R Z2830 u56 56)⟩,⟨⟨Z334,(R Z4071 u96 96),Z334,Z334⟩,Z1023,Z2064,(R u121 Z3039 121)⟩,⟨Z514,(R u120 Z1227 120),(R u62 Z2349 62),Z3445⟩,⟨Z703,(R (R Z1472 u30 30) u157 157),(R Z2616 u179 179),Z3906⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4006,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z908,(R u37 Z1875 37),(R u120 Z2906 120)⟩,⟨⟨Z386,Z4092,Z386,Z386⟩,Z1083,(R (R (R u42 Z2140 42) u58 58) u170 170),(R Z3155 u126 126)⟩,⟨Z551,(R u121 Z1274 121),Z2420,Z3525⟩,⟨(R u95 (R u71 Z751 71) 95),(R u95 Z1597 95),Z2657,Z3924⟩⟩,⟨⟨⟨Z182,(R Z4027 u48 48),Z182,Z182⟩,Z945,(R u37 Z1911 37),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨⟨Z446,Z4120,Z446,Z446⟩,(R u7 Z1132 7),Z2223,(R u95 Z3253 95)⟩,⟨Z591,Z1334,(R u57 Z2490 57),Z3668⟩,⟨Z799,(R u101 (R u65 Z1692 65) 101),(R u37 Z2703 37),Z3946⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3970,(R u65 Z26 65),(R u65 Z26 65)⟩,Z869,Z1765,(R u120 Z2780 120)⟩,⟨⟨(R u7 Z311 7),Z4054,(R u7 Z311 7),(R u7 Z311 7)⟩,(R (R Z995 u28 28) u148 148),(R u101 (R u71 Z2000 71) 101),(R u60 (R u57 Z3001 57) 60)⟩,⟨(R Z488 u106 106),Z1193,(R u101 Z2304 101),Z3385⟩,⟨Z652,Z1422,(R (R Z2567 u58 58) u178 178),Z3868⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3991,(R u65 Z67 65),(R u65 Z67 65)⟩,Z892,Z1845,(R u120 Z2839 120)⟩,⟨⟨(R u7 Z341 7),(R Z4078 u96 96),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1050,(R u57 Z2076 57),(R u62 (R u57 Z3106 57) 62)⟩,⟨Z523,(R u57 Z1242 57),(R (R Z2380 u106 106) u126 126),Z3470⟩,⟨(R u7 Z710 7),Z1498,Z2641,(R Z3910 u96 96)⟩⟩,⟨⟨⟨Z155,Z4011,Z155,Z155⟩,Z914,(R u37 (R Z1888 u5 5) 37),(R u120 Z2910 120)⟩,⟨⟨(R u1 Z395 1),Z4102,(R u1 Z395 1),(R u1 Z395 1)⟩,(R (R Z1100 u30 30) u150 150),Z2170,(R (R (R u62 (R (R Z3181 u30 30) u58 58) 62) u64 64) u190 190)⟩,⟨(R (R Z571 u28 28) u140 140),(R u121 Z1280 121),Z2462,Z3551⟩,⟨Z764,(R (R u95 Z1602 95) u96 96),(R u60 Z2667 60),Z3928⟩⟩,⟨⟨⟨Z186,Z4034,Z186,Z186⟩,Z952,(R u101 Z1933 101),(R u121 Z2933 121)⟩,⟨⟨(R u42 Z453 42),Z4130,(R u42 Z453 42),(R u42 Z453 42)⟩,(R u7 Z1145 7),(R u60 Z2231 60),(R (R (R Z3313 u96 96) u124 124) u126 126)⟩,⟨Z595,Z1338,(R u57 Z2503 57),Z3691⟩,⟨(R u1 Z817 1),Z1712,(R u37 Z2716 37),Z3950⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3975,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z876,Z1791,(R u120 Z2792 120)⟩,⟨⟨(R u71 Z319 71),Z4059,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1003,Z2050,(R u57 Z3011 57)⟩,⟨Z494,(R Z1205 u56 56),Z2325,Z3412⟩,⟨Z689,(R (R Z1442 u96 96) u124 124),Z2590,Z3898⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3998,(R u65 Z71 65),(R u65 Z71 65)⟩,Z899,Z1855,(R u120 Z2888 120)⟩,⟨⟨(R u71 Z363 71),Z4082,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1058,(R u121 Z2109 121),(R u57 Z3118 57)⟩,⟨Z531,(R u57 Z1250 57),(R Z2404 u48 48),Z3495⟩,⟨(R u71 Z733 71),Z1543,Z2645,Z3914⟩⟩,⟨⟨⟨Z160,Z4018,Z160,Z160⟩,Z922,(R u101 Z1892 101),(R u57 Z2921 57)⟩,⟨⟨(R Z410 u137 137),(R Z4107 u48 48),(R Z410 u137 137),(R Z410 u137 137)⟩,Z1121,(R Z2194 u171 171),(R (R Z3232 u64 64) u191 191)⟩,⟨Z576,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2478,Z3641⟩,⟨Z775,(R (R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64) u160 160),(R u120 Z2679 120),Z3938⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4038,(R Z269 u5 5),(R Z269 u5 5)⟩,Z961,(R u101 Z1938 101),(R u121 Z2938 121)⟩,⟨⟨Z457,Z4142,Z457,Z457⟩,(R u95 (R u71 Z1163 71) 95),(R u60 Z2243 60),Z3321⟩,⟨Z599,(R (R (R Z1362 u28 28) u31 31) u155 155),(R u121 Z2525 121),Z3756⟩,⟨(R u1 Z828 1),(R u42 Z1727 42),(R u101 Z2732 101),Z3955⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3982,(R u1 Z43 1),(R u1 Z43 1)⟩,Z880,Z1817,Z2806⟩,⟨⟨(R u71 Z328 71),(R Z4066 u96 96),(R u71 Z328 71),(R u71 Z328 71)⟩,Z1019,(R u120 Z2054 120),(R u57 Z3015 57)⟩,⟨Z503,(R u120 Z1215 120),(R u62 Z2339 62),Z3425⟩,⟨Z699,(R (R (R Z1468 u30 30) u31 31) u157 157),Z2594,Z3902⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4002 u96 96),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z904,Z1868,(R u120 Z2901 120)⟩,⟨⟨(R u71 Z367 71),Z4088,(R u71 Z367 71),(R u71 Z367 71)⟩,(R Z1073 u69 69),(R u42 Z2126 42),(R u121 Z3143 121)⟩,⟨Z541,(R u121 Z1265 121),Z2412,Z3517⟩,⟨(R u71 Z742 71),(R u95 Z1591 95),Z2650,Z3918⟩⟩,⟨⟨⟨Z178,Z4022,Z178,Z178⟩,Z938,(R u101 Z1899 101),(R u57 Z2925 57)⟩,⟨⟨Z436,Z4116,Z436,Z436⟩,Z1126,Z2219,(R (R (R Z3236 u31 31) u64 64) u191 191)⟩,⟨Z581,Z1328,Z2485,Z3661⟩,⟨Z788,(R u37 (R u1 Z1666 1) 37),(R u120 Z2686 120),Z3942⟩⟩,⟨⟨⟨Z289,(R Z4043 u48 48),Z289,Z289⟩,Z969,Z1958,(R u121 Z2942 121)⟩,⟨⟨Z461,(R Z4152 u48 48),Z461,Z461⟩,(R u71 Z1171 71),Z2267,Z3325⟩,⟨Z628,(R (R (R Z1366 u28 28) u31 31) u155 155),Z2541,Z3820⟩,⟨(R u65 Z843 65),Z1735,(R u62 Z2758 62),Z3962⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
