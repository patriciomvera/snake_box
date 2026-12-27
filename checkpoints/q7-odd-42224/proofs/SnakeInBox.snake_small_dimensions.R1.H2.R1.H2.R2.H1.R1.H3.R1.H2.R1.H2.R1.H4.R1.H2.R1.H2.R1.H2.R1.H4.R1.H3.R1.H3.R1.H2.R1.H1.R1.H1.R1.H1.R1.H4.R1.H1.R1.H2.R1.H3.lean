import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s2486805 : Store4 := (node (node (node (node (node (lf 286725) (lf 97318457409680) (lf 68725718605909) (lf 3285391)) (node (lf 1237139) (lf 35738356211759) (lf 6913024035) (lf 14228185172)) (node (lf 6375612447) (lf 5973270597) (lf 139104127639781) (lf 116560447045686)) (node (lf 6912532515) (lf 679955) (lf 974951) (lf 139652204838996))) (node (node (lf 73735) (lf 65424633159703) (lf 123709890977949) (lf 3277089)) (node (lf 30238247673875) (lf 106115691372719) (lf 15906709733) (lf 102264782405656)) (node (lf 18144022470681) (lf 1794253) (lf 69826438291503) (lf 136351925076026)) (node (lf 1400875) (lf 6376071191) (lf 2056315) (lf 1400875))) (node (node (lf 9664798854) (lf 105565532897432) (lf 8523620447) (lf 3277149)) (node (lf 48380659310614) (lf 4362584096) (lf 1071984270166769830) (lf 105563585773596)) (node (lf 87046201075363972919820304) (lf 7315496973) (lf 974931) (lf 14228676692)) (node (lf 1941677) (lf 8120901657) (lf 17114816731) (lf 1941677))) (node (node (lf 927837191354318982) (lf 12550774941) (lf 3579091739248066953248) (lf 10470088732)) (node (lf 50031738740763) (lf 1613893) (lf 7315742821) (lf 13087637548)) (node (lf 6644129827) (lf 1827023) (lf 1859763) (lf 15034081376)) (node (lf 1450033) (lf 136354006204568) (lf 69826975227967) (lf 1450033)))) (node (node (node (lf 9518817198302440767492) (lf 483379) (lf 68725987057749) (lf 3195149)) (node (lf 12013723795) (lf 69823350956063) (lf 15369789603) (lf 15301927012)) (node (lf 6375596055) (lf 5436383241) (lf 139104127590573) (lf 136351656640566)) (node (lf 56628540203047) (lf 14698569875) (lf 8121139288) (lf 138553498501216))) (node (node (lf 1122439) (lf 101717107957927) (lf 139103322218709) (lf 3195179)) (node (lf 3691192343) (lf 140200686117023) (lf 61029808365607) (lf 10201194520)) (node (lf 53330676293663) (lf 1794243) (lf 1076488969238724782) (lf 13087801408)) (node (lf 58827831877675) (lf 531473140044840982) (lf 8389615675) (lf 58827831877675))) (node (node (lf 42334217674757) (lf 34638576050203) (lf 8523603999) (lf 3342687)) (node (lf 12416393367) (lf 12953575585) (lf 16644907238) (lf 13892812828)) (node (lf 123708011454623) (lf 15906513101) (lf 1007667) (lf 15302418532)) (node (lf 4228243499) (lf 8120901717) (lf 2072701) (lf 4228243499))) (node (node (lf 5435957261) (lf 16980123821) (lf 123710025212121) (lf 12214919222)) (node (lf 981871590655615122) (lf 5704818693) (lf 59930565189677) (lf 123156845821996)) (node (lf 1859747) (lf 6510223437) (lf 16712114405) (lf 15436734566)) (node (lf 4362477613) (lf 6241869851) (lf 572024230268092478) (lf 4362477613)))) (node (node (node (lf 1597587) (lf 12550856883) (lf 68725987057693) (lf 3244303)) (node (lf 14295474323) (lf 69823216705583) (lf 59930162520133) (lf 16644104312)) (node (lf 14966595743) (lf 48383209799688) (lf 1957999) (lf 12482797626)) (node (lf 819750800901554310) (lf 414379549934633028) (lf 991320) (lf 138553766936676))) (node (node (lf 1122313) (lf 855785096552530070) (lf 139103322218653) (lf 3277119)) (node (lf 3691241495) (lf 140200551833775) (lf 531481387455791142) (lf 125354526933016)) (node (lf 35736342732817) (lf 1679437) (lf 7382859856) (lf 123158187999296)) (node (lf 837765199746654370) (lf 729173) (lf 8255266875) (lf 837765199746654370))) (node (node (lf 1187975) (lf 549471593488007194) (lf 1008928926708908190) (lf 3342703)) (node (lf 14564139161) (lf 565315) (lf 7315742763) (lf 126454307012636)) (node (lf 123705863938193) (lf 15906480269) (lf 549504032302579762) (lf 16644595832)) (node (lf 16040468655) (lf 6510288921) (lf 8389607516) (lf 16040468655))) (node (node (lf 5436088337) (lf 138551351525532) (lf 1013431976714698912) (lf 12886007872)) (node (lf 51129505521691) (lf 55530505150469) (lf 7315693613) (lf 138550008840236)) (node (lf 12013887651) (lf 6510223377) (lf 16443547861) (lf 16913129596)) (node (lf 4362477613) (lf 14967070931) (lf 140204511707326) (lf 4362477613)))) (node (node (node (lf 4630585349) (lf 12550824083) (lf 68725718491165) (lf 3227927)) (node (lf 14228357266) (lf 96114251527134608856825886) (lf 7248584772) (lf 17046757502)) (node (lf 14966579351) (lf 876621) (lf 8523735143) (lf 116560715481146)) (node (lf 393254) (lf 50583441154116) (lf 136905574121656) (lf 139653412798566))) (node (node (lf 1677860873) (lf 106115288719513) (lf 8265136760400524181660) (lf 3244363)) (node (lf 100615985488019) (lf 1581121) (lf 128108608413863) (lf 139648178307096)) (node (lf 53328528744465) (lf 6241755205) (lf 7382630448) (lf 138551351017536)) (node (lf 59376849494058) (lf 8120967257) (lf 16980599019) (lf 59376849494058))) (node (node (lf 1433735) (lf 9224227823600260169882) (lf 53332555800609) (lf 3277179)) (node (lf 32437673631771) (lf 1614019) (lf 16040943843) (lf 100067101294636)) (node (lf 123708011454617) (lf 778319) (lf 2056419) (lf 17047249022)) (node (lf 12819226791) (lf 123709622493337) (lf 16980599005) (lf 12819226791))) (node (node (lf 14027202705) (lf 35738356244535) (lf 6913040483) (lf 1695751)) (node (lf 1319069) (lf 1630279) (lf 68726792429645) (lf 12214362166)) (node (lf 1867948) (lf 696403) (lf 8121147447) (lf 125358553464916)) (node (lf 4362477585) (lf 1810525) (lf 3187075) (lf 4362477585))))) (node (node (node (node (lf 548869) (lf 105564995944592) (lf 51133398294557) (lf 3293443)) (node (lf 1269907) (lf 35738356211743) (lf 106993846205060452603936802) (lf 15033171975)) (node (lf 2080595991) (lf 4765294601) (lf 130307900350637) (lf 123157516910646)) (node (lf 3691372583) (lf 6107586579) (lf 7986798647) (lf 125359358771296))) (node (node (lf 188423) (lf 531458844581576742) (lf 139103053766869) (lf 3326241)) (node (lf 1677910035) (lf 106115691372703) (lf 15638241477) (lf 105563317338136)) (node (lf 35736342749213) (lf 1925325) (lf 110621361574202983892762670) (lf 138550948364346)) (node (lf 32438747504683) (lf 7986536471) (lf 8523849851) (lf 32438747504683))) (node (node (lf 24740957921293) (lf 136351858475160) (lf 6510338079) (lf 3211615)) (node (lf 48380189523976) (lf 35738289045536) (lf 1071983720075411622) (lf 10469531676)) (node (lf 123705863954589) (lf 3984911095072614285324) (lf 974899) (lf 15033172035)) (node (lf 3288719399) (lf 6510288981) (lf 17114816699) (lf 3288719399))) (node (node (lf 1187857) (lf 16980074669) (lf 436900847076180000) (lf 11543085063)) (node (lf 10404368998033204142098) (lf 5704884293) (lf 8389501035) (lf 11543371820)) (node (lf 441380254091886627) (lf 1958095) (lf 1728691) (lf 15301640271)) (node (lf 4362477615) (lf 1794139) (lf 572024230805094494) (lf 4362477615)))) (node (node (node (lf 1204359) (lf 3959873587) (lf 53332555767837) (lf 3244301)) (node (lf 14161240211) (lf 34638576148527) (lf 15772475619) (lf 15435874311)) (node (lf 6375858207) (lf 5973254153) (lf 130307497500845) (lf 138550679928886)) (node (lf 88859811120685952352403462) (lf 981901281160872082) (lf 991350) (lf 139653010145376))) (node (node (lf 1237127) (lf 105015777091751) (lf 123709890928797) (lf 3244331)) (node (lf 30238650327059) (lf 140200551866551) (lf 61029808136231) (lf 13892780056)) (node (lf 18143888220177) (lf 1925315) (lf 1144045712696787118) (lf 12885549120)) (node (lf 58827831861283) (lf 531476438982377494) (lf 8523833451) (lf 58827831861283))) (node (node (lf 42334217805837) (lf 279255615845777434) (lf 105785658228184424664121374) (lf 3228003)) (node (lf 14563877015) (lf 12953526449) (lf 16644907236) (lf 116558702215196)) (node (lf 106113677893785) (lf 14832738501) (lf 811091) (lf 15435874371)) (node (lf 4228243495) (lf 5973385241) (lf 68727732019293) (lf 4228243495))) (node (node (lf 2214731785) (lf 16980123805) (lf 123710025179297) (lf 12482723847)) (node (lf 981886983818403986) (lf 6778560517) (lf 68726792478765) (lf 125355869110316)) (node (lf 11476983971) (lf 794705) (lf 16712114389) (lf 16643981391)) (node (lf 3288702993) (lf 8255168603) (lf 572022031244836926) (lf 3288702993)))) (node (node (node (lf 1597603) (lf 12282388643) (lf 68725718556749) (lf 3260687)) (node (lf 14295474329) (lf 69823216705567) (lf 59380406698052) (lf 16912449543)) (node (lf 10671579287) (lf 48383880904712) (lf 7449960551) (lf 13087752250)) (node (lf 1035923583015338118) (lf 50583441154130) (lf 136905641238713) (lf 139653278580836))) (node (node (lf 1140924421) (lf 828762948696850582) (lf 139103053717709) (lf 3350935)) (node (lf 84022336846697872777953286) (lf 140200551833759) (lf 531485236082032678) (lf 126454038577176)) (node (lf 53328528777233) (lf 5436448837) (lf 7382859824) (lf 125357211287616)) (node (lf 1053937981860438178) (lf 8120901717) (lf 8255135803) (lf 1053937981860438178))) (node (node (lf 1302673) (lf 12819325107) (lf 1144036915530023070) (lf 3252619)) (node (lf 119309428007049) (lf 581699) (lf 7449960491) (lf 136349911810076)) (node (lf 123708011454621) (lf 8707854109071898083468) (lf 2056437) (lf 16912449603)) (node (lf 11745452199) (lf 66526963769369) (lf 68727664902236) (lf 11745452199))) (node (node (lf 11879456905) (lf 138550948757660) (lf 1013431976446263456) (lf 1597447)) (node (lf 51129505521677) (lf 125908377247941) (lf 8389501005) (lf 139649520484396)) (node (lf 15369347235) (lf 123709085556881) (lf 8523817079) (lf 17046683727)) (node (lf 4362477585) (lf 14967070875) (lf 140204511576254) (lf 4362477585)))) (node (node (node (lf 4630618117) (lf 837769598262853778) (lf 105180088500219139439820828) (lf 3195163)) (node (lf 14228357272) (lf 96114251522628260181950494) (lf 130307766132963) (lf 85772107743256)) (node (lf 14966841503) (lf 12175328519692063703106) (lf 7449927727) (lf 123157785346106)) (node (lf 311304) (lf 14832804051) (lf 136905573990584) (lf 138555109113976))) (node (node (lf 1677860873) (lf 136902151184567) (lf 1826911) (lf 3260747)) (node (lf 711652314142883974) (lf 35738356162593) (lf 1071984270166999238) (lf 94568469331996)) (node (lf 53330676293657) (lf 7315497029) (lf 7248412720) (lf 139650862661696)) (node (lf 59376849494028) (lf 6510288921) (lf 16980599003) (lf 59376849494028))) (node (node (lf 1433759) (lf 12953542829) (lf 53332555735073) (lf 10200743943)) (node (lf 32437539397651) (lf 1630403) (lf 16040943787) (lf 102266124582956)) (node (lf 123708011454609) (lf 909391) (lf 2056403) (lf 14227767375)) (node (lf 16040452263) (lf 136903762026649) (lf 16980484317) (lf 16040452263))) (node (node (lf 7674638256168252833928) (lf 35738356244527) (lf 7181475939) (lf 1105999)) (node (lf 2214846491) (lf 843847) (lf 68726792429613) (lf 13087719478)) (node (lf 1368103) (lf 6107603027) (lf 8523800679) (lf 126458065109076)) (node (lf 106114751783085) (lf 53332555817045) (lf 3195139) (lf 106114751783085))))) (node (node (node (node (lf 286727) (lf 1466419) (lf 68725718605853) (lf 3350935)) (node (lf 1466515) (lf 69823350956087) (lf 15504023779) (lf 15033491552)) (node (lf 4228112411) (lf 5436399625) (lf 139104127639725) (lf 125356540198966)) (node (lf 6912598055) (lf 14698586323) (lf 974903) (lf 126458870415456))) (node (node (lf 319495) (lf 531458844581576726) (lf 139103053766813) (lf 3211559)) (node (lf 30238650343447) (lf 140200686117047) (lf 9003074085041039229124) (lf 10201096216)) (node (lf 53328528793629) (lf 1794255) (lf 140203773485287) (lf 139650460008506)) (node (lf 32438613270563) (lf 531476438982475846) (lf 8389615723) (lf 32438613270563))) (node (node (lf 24740957888517) (lf 136352328261784) (lf 69825498701855) (lf 3277151)) (node (lf 396334361072549896) (lf 4362469408) (lf 136904835916005) (lf 13087506460)) (node (lf 106113677910169) (lf 14027432133) (lf 1007715) (lf 15033983072)) (node (lf 4228259887) (lf 66526963769429) (lf 16846250171) (lf 4228259887))) (node (node (lf 1140957193) (lf 16980074653) (lf 436900846807679008) (lf 11543830572)) (node (lf 120409073885339) (lf 6778626117) (lf 7315742765) (lf 13892943916)) (node (lf 1368227) (lf 1712209) (lf 1126034062429536434) (lf 15302516836)) (node (lf 401455) (lf 6376104027) (lf 572024230805094462) (lf 401455)))) (node (node (node (lf 1335431) (lf 3959840803) (lf 68725987057741) (lf 3162383)) (node (lf 10537345171) (lf 34638576148511) (lf 15504007331) (lf 15436144742)) (node (lf 10805829783) (lf 48383880904772) (lf 139104127393965) (lf 139650191573046)) (node (lf 127005875298467) (lf 1744981) (lf 8121139288) (lf 126459138850916))) (node (node (lf 1368199) (lf 105015642742935) (lf 139103322218701) (lf 3309867)) (node (lf 2080563219) (lf 140200551866543) (lf 531485236082262086) (lf 116558433779736)) (node (lf 35736342732825) (lf 1925339) (lf 7449976881) (lf 13893107776)) (node (lf 10994736874783114616866) (lf 1777753) (lf 8523833435) (lf 10994736874783114616866))) (node (node (lf 9887797112474236461060) (lf 549473243359494186) (lf 140202833862875) (lf 3211631)) (node (lf 119307817394327) (lf 12953526433) (lf 1925227) (lf 123155772080156)) (node (lf 123705863938201) (lf 15906480325) (lf 811059) (lf 15436636262)) (node (lf 7449600047) (lf 66526426865689) (lf 68727664902236) (lf 7449600047))) (node (node (lf 5435957257) (lf 16979959965) (lf 1013431976714764496) (lf 12483354682)) (node (lf 1286173) (lf 55531042086981) (lf 8389501029) (lf 126455380754476)) (node (lf 12013854883) (lf 6510223377) (lf 16980549861) (lf 16644694136)) (node (lf 401453) (lf 4501428942933745877018) (lf 140204578824415) (lf 401453)))) (node (node (node (lf 106663500726406) (lf 12282388627) (lf 51132995575837) (lf 3293455)) (node (lf 10470228114) (lf 69823216672815) (lf 7248584802) (lf 16912539772)) (node (lf 14966579355) (lf 48383880888328) (lf 8523735147) (lf 12482895930)) (node (lf 3288653833) (lf 48384216547396) (lf 136904835801273) (lf 136354877866086))) (node (node (lf 1677795333) (lf 855785096552431766) (lf 139103053717661) (lf 3162443)) (node (lf 100615582834835) (lf 7084410014100092207262) (lf 128108608643239) (lf 136349643374616)) (node (lf 53330676293661) (lf 6241787981) (lf 60480387940400) (lf 126456722931776)) (node (lf 1417261) (lf 5973385241) (lf 114248139091603012690067514) (lf 1417261))) (node (node (lf 1433745) (lf 12819325099) (lf 1843297) (lf 3187075)) (node (lf 7969822190145161576584) (lf 680003) (lf 4501501009324950700074) (lf 138548935098396)) (node (lf 106113677861009) (lf 663631) (lf 2007267) (lf 16913031292)) (node (lf 12819226795) (lf 8120901657) (lf 8389492828) (lf 12819226795))) (node (node (lf 14026940553) (lf 138551351410844) (lf 1013430876934635680) (lf 1105987)) (node (lf 50579682598938) (lf 116561924366530) (lf 8389500973) (lf 102266795671606)) (node (lf 1409186) (lf 114912791199888) (lf 8121147495) (lf 17047347326)) (node (lf 532529) (lf 14698569883) (lf 140203706269886) (lf 532529)))) (node (node (node (lf 37384200716293) (lf 1499191) (lf 123709890978005) (lf 3326235)) (node (lf 1237015) (lf 106115691405495) (lf 128108474425541) (lf 94568200896536)) (node (lf 8191210140627843104918) (lf 1695949) (lf 8523735087) (lf 125356808634426)) (node (lf 3221536776) (lf 14295916741) (lf 1121530463204868280) (lf 139654620758136))) (node (node (lf 139273) (lf 136901614297241) (lf 6510338139) (lf 3293515)) (node (lf 819742003734659206) (lf 35738289045536) (lf 1071984270166999206) (lf 100066027552796)) (node (lf 53330676293649) (lf 5167947789) (lf 1007735) (lf 1695811)) (node (lf 1417387) (lf 991321) (lf 16980598971) (lf 1417387))) (node (node (lf 1695903) (lf 12953542813) (lf 53332287299617) (lf 10201653272)) (node (lf 50029725442067) (lf 1728707) (lf 9224444023324234498218) (lf 105564659515436)) (node (lf 8264866511433774596240) (lf 1712335) (lf 2056371) (lf 14228774996)) (node (lf 16040583343) (lf 136904298930329) (lf 1139548161054703836) (lf 16040583343))) (node (node (lf 1812127763) (lf 35738356244511) (lf 6778806307) (lf 1695879)) (node (lf 2214846487) (lf 113263053914246) (lf 59930162339885) (lf 12214460470)) (node (lf 3154436131) (lf 5704933395) (lf 1040503) (lf 136353669906516)) (node (lf 106114751766673) (lf 68725987057755) (lf 3227907) (lf 106114751766673))))) (node (node (node (node (lf 548899) (lf 450611) (lf 53332555767885) (lf 3178765)) (node (lf 10403111059) (lf 69823350956079) (lf 15772459235) (lf 15301640199)) (node (lf 4228112407) (lf 5973352517) (lf 139104127590605) (lf 126456051843126)) (node (lf 6912663591) (lf 14295916691) (lf 2039929) (lf 136354475212896))) (node (node (lf 581639) (lf 531454995955236886) (lf 123709890928845) (lf 3227943)) (node (lf 2080579607) (lf 140200686117039) (lf 1892455) (lf 13087473688)) (node (lf 35736342749209) (lf 1925327) (lf 140203773452463) (lf 12885450816)) (node (lf 58826892337187) (lf 531476438982475798) (lf 8389615707) (lf 58826892337187))) (node (node (lf 42333143932933) (lf 1531963) (lf 8523604059) (lf 3318163)) (node (lf 48380659310600) (lf 12953575609) (lf 15638249700) (lf 10469629980)) (node (lf 123705863954585) (lf 14832771277) (lf 1007699) (lf 15301640259)) (node (lf 7449485359) (lf 53332287332377) (lf 16846119099) (lf 7449485359))) (node (node (lf 2214731789) (lf 12953428125) (lf 436899747296051232) (lf 12214255623)) (node (lf 837756402579759250) (lf 6778691653) (lf 68726792478821) (lf 116559775957036)) (node (lf 1466531) (lf 663629) (lf 16980582645) (lf 15435874383)) (node (lf 4362477615) (lf 6241869907) (lf 572024230804963390) (lf 4362477615)))) (node (node (node (lf 1335443) (lf 3959840787) (lf 53332555702301) (lf 3211535)) (node (lf 14295441555) (lf 69823216705591) (lf 1876069) (lf 16643981319)) (node (lf 12819112095) (lf 43985163288584) (lf 1067481769849749676) (lf 105565599039546)) (node (lf 127005875364007) (lf 48933972369477) (lf 8121139288) (lf 136354743648356))) (node (node (lf 1630343) (lf 855785096552530086) (lf 123709890863261) (lf 3211583)) (node (lf 3691175955) (lf 140200551866527) (lf 531485236082262054) (lf 123155503644696)) (node (lf 53328528777241) (lf 1053962173398220994) (lf 7315529777) (lf 116561118134336)) (node (lf 10994736881380318601250) (lf 6510288981) (lf 8523833403) (lf 10994736881380318601250))) (node (node (lf 9961593105864873607174) (lf 549473243359494170) (lf 140202833862815) (lf 3285391)) (node (lf 12416458905) (lf 869299194036617376) (lf 7449976939) (lf 125354795368476)) (node (lf 106113677893777) (lf 15906611405) (lf 679987) (lf 16643981379)) (node (lf 11879702695) (lf 8120967257) (lf 8389607532) (lf 11879702695))) (node (node (lf 3288604689) (lf 105565599924380) (lf 1013431976714764448) (lf 12885426183)) (node (lf 18143888236557) (lf 46734412128261) (lf 7315693645) (lf 136350985551916)) (node (lf 15235080355) (lf 663569) (lf 16980549845) (lf 16912449615)) (node (lf 35737416605713) (lf 14967087323) (lf 140204511707358) (lf 35737416605713)))) (node (node (node (lf 872488965) (lf 12550824099) (lf 68725718556701) (lf 3326223)) (node (lf 14228324498) (lf 69823216672799) (lf 6778798148) (lf 17046683655)) (node (lf 12819095703) (lf 630851) (lf 7449960495) (lf 13893058618)) (node (lf 3221536776) (lf 50583239802948) (lf 136905574121688) (lf 138553901154406))) (node (node (lf 73733) (lf 855784546461073558) (lf 139103053652125) (lf 3195211)) (node (lf 100615985504407) (lf 9371810785588751483038) (lf 131407277777063) (lf 138548666662936)) (node (lf 35736342700049) (lf 7315529805) (lf 60480387940400) (lf 136352327729216)) (node (lf 26391299309580) (lf 794713) (lf 17114833147) (lf 26391299309580))) (node (node (lf 1302663) (lf 12819325083) (lf 53332690051105) (lf 3219847)) (node (lf 1269787) (lf 811075) (lf 16040960235) (lf 139648446742556)) (node (lf 123705863905425) (lf 647239) (lf 2007219) (lf 17046683715)) (node (lf 16040452267) (lf 136904298930389) (lf 16980599021) (lf 16040452267))) (node (node (lf 14027071633) (lf 1564735) (lf 1859683) (lf 1597575)) (node (lf 50579682598924) (lf 125358017388738) (lf 7315497005) (lf 105565330604086)) (node (lf 1867938) (lf 1728595) (lf 991351) (lf 123159530176596)) (node (lf 401425) (lf 9224371956933029675162) (lf 1148555359906676926) (lf 401425)))) (node (node (node (lf 1105927) (lf 34638307581975) (lf 139103322218715) (lf 3178785)) (node (lf 17044108140563) (lf 140200686117051) (lf 130307766132933) (lf 100065759117336)) (node (lf 1318945) (lf 1679555) (lf 69826438324327) (lf 126456320278586)) (node (lf 393224) (lf 9003002018649834406084) (lf 136904768684216) (lf 139654889193596))) (node (node (lf 204809) (lf 136902151184537) (lf 69825498701915) (lf 3342667)) (node (lf 1253401) (lf 4362584112) (lf 1044962122311188646) (lf 102265050841116)) (node (lf 87046200935750735069642768) (lf 7315628109) (lf 974947) (lf 14227767363)) (node (lf 1417357) (lf 729113) (lf 17114816747) (lf 1417357))) (node (node (lf 1695919) (lf 16980123835) (lf 436900847076180048) (lf 10469212167)) (node (lf 50031738724379) (lf 1859779) (lf 1941613) (lf 11543273516)) (node (lf 1335331) (lf 1695943) (lf 1859795) (lf 15033172047)) (node (lf 8781505959783715651750) (lf 123159866671256) (lf 2089087) (lf 8781505959783715651750))) (node (node (lf 369322658980085779) (lf 69823350956091) (lf 7181492323) (lf 14227767303)) (node (lf 4228128799) (lf 5436399685) (lf 68726792233005) (lf 13893025846)) (node (lf 3691307043) (lf 745555) (lf 8523800631) (lf 138552693194836)) (node (lf 105564995961004) (lf 53332555816989) (lf 3252619) (lf 105564995961004))))))
set_option maxRecDepth 524288 in
private def p2486805 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xdfc21e83a491ab168c2f348d18e62235446888db0b221cda46dc56b0e5e236620488d789da175246ac3af07721cbc2b5873691a702a406148d18e621ccc2b4883b0e6d233e2468564919b161438648cb8b52232620885d08c7f18fc18d48c786f222f2462c42307ed230e1b6831291830de41d88898917f11fc24087ae917b10241c948bb814a02842ff48b982f608ca45bc2fb096122d60fe81fb00c122c61e888a090430f5c2cd47b787a221fa307c4ed0b9d09162db87590eea19043c08553048a1e2c2dc87b7104216ec2ad860f073e22a41a2846d0222114a307c5b7048a1e2c32088b10f0115e6307804e848b16dc2bc86b9048a21b61e8886c9167082c453c279112b02a42c282248af316dc3ac8775104219043c085790e761fbc3ce85b90f6e225445348ab88f212b244ac15911551fbe11f87be8af316f42db8725048a19043c082b90fde1e4c2bc879d112a1efa3f7c5b70eb219043c086990b7a024c04787ef04dd15e62db87750b721d6432087810f6e156c2a985910b160eb429f839f05c2125a122c5b70eb21dd441086410f0216e43db811f0af21ae4455878b048a1efc41d879c8af316dc32087810eb21dd441085b90f6e047c2bc878b115222c61eb879d075a228a2bcc12f0276219436b4245823e16dc3ba85b90eb219043c087b7104215e438688b10d72091411d88530f3909162db87590eea208432087810b721edc08f85790e1a22c435c873b02761e2c45483d7048922a62ad8553115122c611e88ab115f1e74453c83b0f1515e608f85b70eea16e43ac86410f021edc410821d114e1ae4455878b115e1b5c09a873b047e15e43ce48af8b6e19040498780915b156c2a980d1073d22ae2ad855307b222a2453c11f0b6e1dd42dc87590c821e043db88210ab6154c05f88a70dae04bc3c5824307ae22a623a8345073d229e1358240914b154c2cc48a38aee163a450c36b08cd227e29f84968c7318e418d489d83ea226e01f819e91330b9c1ca489788160e4a449c4570181223e17384988c83175c320488982f60662320c5b70c821e4c44486d704da223a444c5b70b7a1c94431879d112619043c988890e7608242d082e7112e04b435c823d0e1a09e424b824f0a9603c41cb489785ce125c2a5839507961ae444ac23d03ea2024386487588160f0c43a48938b6e19043c98269111d22461e3887e911f1bcc446c2e7111713c424c48898aa6221e2cd887d875a21de17387f490eb0b9c1cc487383e20b12320c5b710ea1e2c43986d710c61e74135826d0e761bcc0f48877078619043fa48778aba131443c81990f3204ec0bd81870d721c3415f823d04ee08ba43ac5b710e61b5c431879d10ee2192439c5b710c61e7443e873b110a1e2c13486f310e613143cc81ed10e922162058883878622061bc839290ff04bc436487d8b6e218c3ce88770f1621ee09a887983ea0b1243bc873098a1e640fa8875833e066401f81870d7221ac38648738aa6165c3208871875a1fd2437c3cb10db00fc063486b8aa621a611e886787ba166a432c26b0e7519062ac855305c20b9c320486387921642430c2e7092d217e2ba87ec8c8312943c9463b8c82180618d86010c7521760c1828b04451ed62b68559090e1ed42ee485b8ba621662a2849490af14e4186851105f2130a3e5c1470f9521561b5831290a70f542c8485189ea1eaa2bcc5790fe5213e0118025044d213624a85450b9d212e0c381989093061c0cd45f980e206640cf81cb009e18342fc861f007e04fa14dc04f053618c6309864f0c61211e2b9858c908b02dc0304843870a0e7a420c5770b1520fe2b9858a907b151c1c946358bf218d418d483b879e164241cc5a30b9d17ae1bc83a68bd317ac29e85e8906f16bc12645498a8615242f348358a8a125a419c57f051e089231bc637063520c61058279049d0abe15682af00c120be147873a905b0f142c6482b8b7a170c3cf48298882179a413c2650f3520961558230904706dc0dd84d1035d20862dc85bb065d207e2bc858c903b0a74118481b8ace165a40cc0930da5205e2bc858a902b1214252481389be20461fc85dc901f0acc118480d869a0d2c2ee480b8b6e17722cec5690b39202613c82bc900f170c12c48058b4613ec2e748038b521742400c3970a8e17423ffc4f503751ff60ac83dd01a91fee15285f08ff311e424b47f7854208d23fac37907291fce1dc858c8c37195c30d47f1801e02623f7c173002918a632b86288e831d0400a47ed876616323f5c6810eba0182389c7130cda00523f4c73302b21e0a3f3c5b70bdd1f9626285968fc7045407447e1851e179a3efc04f0636183c32b8636822f08bc119811701751f7626285988fb70a1415f47d987b616723ebc40b026a118a3eac12d05891f4e21d85e28fa30e142b247cf86ca14d23e6c4170ba11f2e0ab80608c2f081c3e24605809e181430b47c98292056c03047c7875a163a3e2c583030e088a3e1c13b05811f0611e87bf87b61ef62b5859a8f770e242b247b981ee03d402280db01b217fe004804f0bf6195c30745fd801217fc2fe47b7884610cc19747b5883e10b419747b380a6015415a47b188f212523d7c009063617f432986388f5b10a42ee47ab8b52173a3d4c71d0e321e9e173839086570cac00a47a58312146c25747a387721dda3d0c1f1057d) (q (ReplayFast.packedGroup 6 0x253c3518269111a1a724a7c1f5129d25362b3894d0d4609a411d869d0b361f740f686b307be25642c085af0a3225541b287d308e125362b381f51299256e0f684f111d1256635c8641054a17742f882cf0a02255e0e8852892ab146429c495388f221824a8c3fb080e18fa4a7c2bf04ee09fc35c86410bba17c426f8948929b251c35c86410bba137c284893704ee252e2f889498a2214ca4a3c27f057d25161b5893c928709fc499494188760d94238493f8a2a184249ec4850a7614e426f8511094a12ec17082f9061920a62be8828927715ec28c85e481eb03d43bf86b711270ed4318467d81520de41e3867c900f05ec0cd467d8cfa224c1c946318152246207ac63101ea1c3c38c86a1032a09a436d81ed100e00fc1e580c2900f087c121c03f032d0656103889481eb18c410e820b01ea1cdc3a7877d0d6a1a3c3b5880704ee0a3414582690dde09ac12186d3059e0ed41bc80a9127e06541ca83930182100c095860503c206dc268833b0c7d201e40386b49273137c27885dd117715b43c7438384d21bba124c0390272031a07ac6310ace03d4403828f048a177426f89390cfe1cfc3ad872f04d21b9c13586cb114e07b4146828b0c0a180c10581bb0372012c0228249034a06a431f85fd11760e0c03f4939851e159c12285dd04ee24ec134826b127224f20cac585076a02a449f8227018606540dd493989be0a3c13b81ed037624e449fc3b506f202a41c980f3018124e649c86d6927b24e4379493b92721cea453c1eb008606ea403c20b11291ee61be83928ea3004c008865281eb1a8c2b382690d3a1ab407a8277051e1ae432085dd0be2137c28881ed0a6503d6134869d04161ab4354865b0d4a1f143a886b304d61a6c45380f508161abc354865b0d4a07b440383ad0b0a0de436286a7072a067c058893a81eb03d407b80d901be010c02586050f7218fc0d285b10499229e134869d04161f143598751114e1abc354865b0d4a07b440383ad0b0a0de436286a7072a067c07e893b815e05fc174803d0bfd229e105856704d21a743a886a90cb61a9409981250c0a229c32085dd09be07b40dc81bb035203bc025824f0b6618fa453c57f0b5e20a2318c2070c621adc45387228c6324d438c86a10c621b6c0f482bf04ee0a143928641127317cc21d867c8c631c54335826d0d7e04b416082c5050a0a0c31849378f421a7249ac279126707d415f493186d21f7a004c0090c5a06b2497c3650a7524b600880130c6524ae00980110e2524a601f8854924f004c0088646924b00fc1e888548d03004c340491b8306246a491c8950cfa09dc21d85f292430a2c3a8491f8026004432b491d834617fa48dc17f1175246601f80c2922b07b429d48c583e214ea403c4750a560d9435887fd89e214ea3acc05304011d562bf82228ea3082c0c181a3044614f4126474d8a4a12ea3a4c411026a03d23a2c1e709c61f7a324c6050c911d06292848b09b90f061e086588e530f3c1ea86ae8df715c424385648dc3084415588068d8b081c11246a7840e088a340c0110cc117e607f85f88cfb161446240158d0a0052339c6950ce5196632e86588caf1a4432b46558cd21952329c6710ca5198634087408c971a3432546478cc2191a31ec6890c7918de34c86368c67199431946778b761ff2197c67d065d189e00f862685b70d7c16d432f8cee0cba009c013065d0046008832e802b1d1400a46738eaa005232cc6a70029195e3a880148cab1bec00a46538e520052325c74d0029191e36280148c7b1d2400a46378eb20052319c6e10029189e339801486530ca400a42dd85ba005218fc31f00290b6616c801485bf0b7c00a46238c66188a30ec6330c390c6e323831a809f191c02740098c8e0022241c6530905186632986268c2b194c30c46118cae18da2fdc6570bf5182632b86088c1b195430645b58cb216d2241c64b09050c6e31e831a809f1854027460d8c1a013a301c611009d002630180088bf30d542fc42ff876e0bfa318c1f50c6122ee01188ba917f0b5c45f48c5876a2452454c42711511ed616f87b4906715d42c547a58b061e923fec38511891f9610588328f4708fc3fe418b804a062a059c0230165120e16b84828a470d6c291444b86b2112a295c5690fc90bd616c82f4808300a402040bb805602ea05ec02b0179064e01681928a530d8c2944191805a06421d9c3b30f450e2e16e838a85ef0b6417b445386c614aa228c36108a50bf61b0845085b70b6c17e47dd8ad21f7246ec1d711b9245e15282ce922b0de405483a68c27184c02745fb8bf60022489c43b0bed24462d185cc921f105c401490d8792211a485c0e304a124260bd8226920f15742f94905805600b411b48e18e2e23820b6c16d0ac9112622484470fbd187e30f804e85ff117c17f83a492071444261461f8c1a195430f49018a4a17c247fc5110a7123f61b0835d08e523ee0c3864f8a3212ca04cc00b013118c60f281f7053218c402746138c9e184a1e6c3c5079a1aba47cc71b08821c9247bc83d0ba123d604e823485430a8c150806091e70d8c1b086ff0ed217d413b87c491e313ec42d48ef85620acc0304347868e0dd61ae837491db13d42ea48eb86f20ea2474c36b0a75239e24284ba91cb15041c948e38b461742470c66d00c1237e2c6853d0ba1237626d81b291b7) (ReplayFast.packedGroup 6 0x25f443386a0945324ac2b38820925704b4387892b0a12131436d871f03e2066444d818714521a82495c12d038205e2096c5670e2e2884096871907ae10a42ee85bb0b72166c49588a9019e03e404a8a2b801e05da514c23d0de9289e0888450825b159c510870f144e1774320871d0ace221c0bc826d0d7e04b4350823d143a1bd2513ca2107f21ea61bc838d07621ea2512c2e7072e152c24b4a238ace1662510c70f14321a840fa83dd0a561c7c2b3859b047a287e42586f4943b07d43ed4a1b840e0a143e24a19913a1c3a50bc135058928560c38226942716dc2b24a11825e03024fdc9fb0bdd283e0b9832a941b121425f4a0b8e360eb447c84629413096412e80e8940f0a0c502c129058107660ec89f983b617c24f0c1d313c11f462b587d093c305ac0d949df8476166a4cbc8c10f2125064cb897b0f2213143cb803f10de047c1e5858106f20bec4f28313074a0fe44a0481d842220724e6c4a7098d265e05f878911221ada422c239054208bc118818f108913a6274899692df029c05185fe8a2f1a8438c896f0e1e145c39289cd09ea1b6c2d187cd140927362d18a010e3a131438f89cd0e3615ec28c85e3128214c24e6c5a313c1145e38c86a112de1c3c38a87110cd6273438d88c10e3a131438f858113f21b6c27a851713bd27e638f87170cda27e430e86f493bf174c4f58417140a1b6a4e6c7190d42281c4e6854713bd281e27a86db1122281613386be939b278438c496f8e321c54388866b130e273438e84c50e3e25bc29e85178a8a169c28b496f807e281439283cb0e2a19ac4b74a058e2a1c442ef858105f6173c27984e313e20de41e586110c8623ac1d280a70895280e4f6846e939b13b44e6451785f60f2c01f8311062623ac25884ad05d20b8c1b780a3014e060428b4a018b46183a4ffc187033927f62d182850afe179a4fdc511095927e611d82a5122e22d40fd844f0bea17cc2df852893ef15f422085e293eb0f0c1cc899505c61f7a4f9c23b12f2155c118461d807e2122268c4fb0929038e127807d049a093c26880e30c3a18fa096c12d10dd27c620085d093df13144a749ed88760e924f5c4f50b9d253e24284bf0976149c4a749e98dd2099c36647f5876a1fd24f3c1f50fa927961da888093c70a3c4af49e1881217324efc3c711792776105828f0f89276e146828b0c05276620b88e2937f1d7c4df49cd83ea273429940fb84fa0b0407d824e937703f4061485d84162172052c20b014a26ea4ebc54b0961275631c847d0bf9274e32f86c30fbd242e2a7837d121527460f18287057d273e3148578939b18ec2e785d5058a0afc2d285a70826049c0e687de9397082c3e249c98d2e1d5c3ef49bf8d061d0c3ef463b83e626fa20dc63b0835271e1528230938b040c12749c3882613cc2e649c188fa12524dfc137058900ee01d80c6937b05fc0cc49bb851a0892176c4e105da13bc30849b78ee2004c008867281eb03d44db88530d5926e613486e68d031d7434049b790c603d20f5c1eb033d22e60cd809d117126d601c812b018d26ce13b85f0936307b40fa86dc935f0f342c649ad826a0b0228bc5fb0bfa15e428b8638935709fc3d049a992ba082c37c49a786aa0d6c29c42df85ba0b7c2b249a58396066201ac035033d0da61b4840708bd268e1c98339072926861bd80df080626741f6499f83c609ec15f49938b5e04044c980c0933b0dec1f28392932716bc0848992820303fc08085e68283187c0a0499986b60d642f1495d85aa0b5c2a8493f83da24fc27284f70c2124fe29d853306d224fa148c5af052214742f242ed89c212641768610920705ec481460984fe257207ac0f50c121e6c38587230d6e1dfc4cc889d0e71266635b823b13321e7c15282cf03c2226c35b49998476226c0f082cf04ee25743cb87dd12ef25ec3c848718c32062a304c8710c121c8249cc3e108e9182635a877d0ed61a3c4cc873703ea0b140938137025a1b4c15f826d04fe09ec37786410af218241da837912ee24e40dd49998d6a266444d499b8a3215ec2f1499983da0e0a270c4e1132f11ec24a499586f60fec1c949938526179a438c8710d5a2634397899184d2263e4c286e6931b2274356498b84ee14442f849898faa1b2a4c3c1f512e921c607a887092ff036c128494d914e06ec0dc804b008a027a31ac1bb037201340d486350c0d21c64a6889d10e2261c4c481ed12fd262644d894c930f21c44c384c5113607840f686dd0db61b64376823b059e09dc152895d0de5261e2b38983130b07b444d409f841206940d181a90c7218fc2fe860506fa036c04f807e93071b7436c8979847616623a8c72d0ea121c6438897904d226064bd873292f3159c26285090bba09a4122866f0e561cd401f83cb12dd21c62b3887104d225e439948718ace14242ee8559094a165c170887092ff25ec375497d83d2226a4bdc3cb10ed25e643e859692ef0e5400d833d009923d60bd88f492eb04ec1624973850e0a24301497184fe0b024b7c51905f616041bc831306220e941d484ad06ce0ba422380a3117d25b62d7827f105125ae26b852892d3020405d4967827604b436649658dfe004c008865492c70dac29c496183b2064a4afc5af105125762d7893a92b312ec25f81db08a5255625d81db129f05940c8494d8d421a7c4a686b10ace))) (q (ReplayFast.packedGroup 6 0x17ca549c213031a08ca548c04101a92a3e20b89e491a3234439c42db805e0b6a493c5a311911b263648926951b0fe41c94a8b842212142628569097e256425d818d0b8a136c2b2825901160b72544c2fb0afa110425685450bc52a1e3b685010a0e247a542c5bd0b8e26da10dc01304350e261c4808307ed2a0e008809484370044197821b05bd139e2d284e70b9d2a061ca854b0925275623d89d494ff02dc11a4491880a124221fc3ff087e117a53ec527054e17c253dc11905f929e630c86028f5b15bc3d64a77890a29d62b684a494e70434420872094e3169427585ce904315ac4104a6f823e0b3a536c409078e23da535c3b511a5190e14288d4825b190c225410d825a0efc01f810d11a61bd2534c3fd081a1842062c139018929960c1817f0bfd298e2158153073e11d41a282f694ab0f2c2c180a9148f0bec4754a4388021f7a51dc1f511d11f662b587d894170dac1db845e929f17442e7833f07fa18e2336c2c10afe168c2e8845711a919ae1fe84918b4e1742096c6a10cd628ec248871d025a282c38f412d821a04b4391866d0a56131416d83dd07b6253c52387189417043437a823f0e1e172e0c38a3c8923043437a8207025a1c8c50583db11ae290c170810d0dea04b439183f9073e0ddc2c28491092a172c2a84491825a1c8c2a284910b9d290e0968a310e45282e0968a0b0e4528ee09687230ad615a45318718946313b424c466b8cd61a8250cc2bf058a281c140813d0fbd19ae086812d0e4619b416d866b0e3e280c38e87bf1417298438c4a03898a28c24fdc4c50b39241e0f98a3a8f530ba417188be8cd704b4391810d0dea061c33585850ba20bec35fc545096119ae17d812d0e460fe433587190812105c38d86bf07ba05341d8859b08ea15a41b2871d0e2b0b9c186466b825a19ac04982708cd719ac3df87188cd71c5417d810d0dea16141bc83b10cd61c6c0ac87a907f2280a3d4c7a90e3a21562b4859a8cd70ec41bc812d0e461154204839105c619aa38ac3ad07ba1c6c1ed8a550e3119ae38d82fb021a1bd40c385850cd61c4438a84b1096611fc17d836b10aa146c01e845f11eb110c21e87de8f53123c3d4487d887627ea28bc2a50ff612dc117410d9432043438785170e3215ac2cd87bf07ae23d4350410d8a2e1c642b589df0fde0f5c350871b021a1b6c13387b70d7d043608685170e3215ac4ef83d70e3608ec096872310fa1c9415282cf03c2203e1b584f50a7505763fd85f50aba0464407410d82ba1b6c43e8725054a043243ec12d0e46053e2d189ea821b08ec086815d0a2e1c642b589df07ae04b438b866d04e6053c030887d0aba170411782fd03b617d243ec23b0fde0764164c9690469057608f85170e3215ac4ef83d70e3608ec3f78979025a1c8c16482670d7e104443e810d02ba015450587fb0be60bf41968969120e08d2505c55d0b7e170411782fd0bea241e25b8528821b0434088890690fb0f5c5054517825a1c8c53283ad11ee04b43918a6510fa1c7452183dd0d422274387856912f20e341fc84170d7e054c28b4a4390fa1c742b48a65075a0e3409687230cd61c4438a871b07be10241b5823d0fba166438f82fb14920c3401e82e3148e290c38781f50baa138c2e885a10b4e292c29c87df0a2204a41244a67813a23aa43ec87d14cb299450cc23d0d4208ec50c4a65825a1c8c2cd856914c71c74530c4ed111d297e20488e294bb137c41c4a5b888e266a52cc28705121f7a52bc4e314ad1d160f387450fbe295e2d285ce94ab04b4463872294a7147428a87de94a305ec2594a4f807a0dbc5244a4d86d6117a525c51b0a71292617d8312948f1c6c20488e30e4929161fc85d09487129c521812d0e46277c1d683dd07b61c6c4638718920f241c1184a438ad2131a520c213031a08da51fc93b0a8a12b2306c2f50949181e3068607009928de1b584648b5716ac51b4a3d83ea066251dc13d058928e60fa8962946f16b43ef4a35874a28ce2a584ac92630dc4498454f81520eec44a854f074d28c62428a2f92aa12fa516c379074923e605480c0849317bc21d8464825b04b438d82490e1e07d447c86f5057e1f6c13b8725048a17c4514c51112c524fe08487de91f323e4350823d0f7e1c642b3859b025a1c6c1b583ad043a04b438d82490e1e07d429c866b0e221c5416282bf025204d409e81cd0d7e0a6c2bc826d08821b6c22f83fb127d23e6124870f025a23d64c3871a849304b438d836b14521a84096871b04d61afc09783bb04921c6c47c8464849328a4350812d0e3609ac35f812f04d21b6c1dd81ed04921bd411d82a5018223d40cc4a29825a1c6c50f83ad07b61c641bc826b112e1afa510c2a70a51287e11f892b8ace166a45bc2fb0959193e17d864e8c6311e445b4249825a1c6c31882490c3a1c7a124c7110e2a131438e836b007e0f440618249062a066c175891a8c63159c2cc823f0d42165c1d689790c621bd2449c40b1101221e05483aa825b04b438e892b0e32159c4498886825b224c09685670fba09a438f86db03da226c35083dd13be287a449c92b0e3204b411f823b0d42224c37a492b825a09a436d87ef130a1a82096c567025a24ac38c897d87ae165a495c12d0ace165c1ee86a1144225ec38e486783ba14a2096c12d14521c642b3892b0e1e230438e85090db6) (q (ReplayFast.packedGroup 6 0x1ccc39c84950b6e2cf626f87ac96771ce4360826d136124a6398823b0e050e8e1e8803f12520e8c0614b398b021b424c5c53913160afa59bc5850e092cd62c08784966716043c64b318b021bb2597c5850b021c1a596c3d7165716143814b298b021e5a591c57d164608ec46648c98a7a2322593c97b0f252c963b28792950716043cc405d80ba2a0a10dc05d043502e602e80b8908b0174422401180ba004245ac05d1169004e02e801291df017447742af80ba0aba3dac05d0f691f2e02e87ca8f9301743e4406180ba0182591c57d113a1cea590c5850db11e9e20487a6963f161437b4a098a0a282258ec5850e1523ce47986d294c7298c04a44b5896a1bba58dc2630ddd2c661358094901b108c219891e85ef0e7c40682f6962f098c36c4b1584c61bb2589c60f0ef12c2e1e5889891fb15ac2cb438391fa0e0a57fc7650e092b163b2873295872b1432b4a99894a0b8418a4a7983da067a4e9c26b0f2d25a647e89b892b3102447248b99172030a47ec53f09e21252479c2670ddd239e12787208eeb1d943c14771898a25623b6c26113a51da63858701086a1af23b2c53d0c1d1d8621a842308661b223aec21104651cb617d83bf015228ca38bc279057d1bfe17d8ad08b130f542c446ab89e62b821b1c4f30ba90d8633c85f680bb0174420876c86bf13cc20c85d486bb29e40c5432784ba1c8218ec1991382062a102c3f911c5021e276884c80bf11043eb405d86c6021c396805d0d5623f418e876080bb081402e803f0dfe0eb4469405d810e1cb411d80bf00be09dc02e8327042a02ec11a817b007e066a193c0bf00ba25a41184205810e1cb419389df0ace15ac3b8875d14da08143b043278dfe0c9605483bf123105ae0b58190863b08fc2208325064e0c741b583b70f7e1d7422f840b08121b24135877080bf0d8c02f8761010e1cb42c38af712be1cf43b8405f810e1cb447e86ab00be081444a86fe840b021c39688fd0d560d8c56f875d076a0de4102871706ba0e4c01f83f9018e047c07a435d864a0c9c1ae8361063a243c57f8802840b0c94193831d04be1dc42d187cd04ba1b2202fc6ab0b0e017c02e82050412081c39086ff15860a7411d8adf04621d7405d800f03260d7c4bd87648e7b097c3904363810e1cb43ba8a990b6e1dc447386ff040e1684307876506be23ca043c36106c6021c3ba85f50cf309dc4994087810e24ca25ac2630e41021e25a84a716161bfc0fa8587064a017c193831d04ee09fc39082110cf21dc40438ad9045e08f435582650faa1b2233cc4b50a3207d429c836f096a146441c84e309e6168c143857b0e7a19e422485e2896b1da41af876514021da458586ff03ea161c1928327063a1dc42b3893304ee09fc3908211150a099436487d50d5608f43e08599045e08c425a80b515650d7e262835e961707d415c821d0fb62c2c3ba48fd87ba23f2588c12f018d2c3e1bc8441161b0bec1d24b0b80be01741b083630bea2a642e182b4961309e44d64b0783d225d2582c13d0c092c0e0f0819e91cf0d841b188e691fb056447e4087842216f4192805f00ba096413280e9010e003c0c9823691cf0a942fa41ef83de1f7a1afc35f06c6239a580c1e903712bfe1fc86c902a611c23aac20b0ea92bf657e8799107e1e5257ec8330a321e72064c18d148203241174ac384762b0a57dc54d0a7e088a57cc78f09da1e6a57bc5a310512bd616d84c295e71cc439d8abb0e692bc6382878d14361cca577c53d0b9d230e01e88c28eab0a3c3aa4aed8812200a574c40915d12bae11f83dd0b3d2ba627d8ae78b52174a572c3d3108d2b8e3c982850e0913e627c8ae1881a175256fc56b07ae277a56ec2390461187e30f813e95b709dc13c85f30b861c822a4c5490f892856103858314292ae6130872092ef25dc3bf49f58ad225e2485c2450ade108c2ee40c580720312101c37b121507fe0ff805504051d160fc874485ab0b544fa49598ad22562485c54712152ade1688ab894cb15f455b4a5386b6294a498c355126123d61ac88f494b70094532454f8b0a153a4b7c02312dd11261ac8448934316cc4d04a338b0228ca05cc00b0171284e1d788c68b5b16b452d49c98ee627224e9c6c713a527c62d389f0925b159c50947418b7e1d023a6c48b0e991b96372892c923f1db448f4a858b8a2a12390c10d0e412b660b5819295af105c1c94ad581020352569c2790d892b461b5830c959f07b40cc49cb84f2272a2ffc03d006e17fa566c1f703312b2e05e80d4959300dc4244a098eea004c0088636822709640898a08958f0bec519ca3307512b1604886d295870a74108822e9583084c10a8656957f0e0c3cd4abd8b4610341fe8a530bc5045e553811692b3121425d89590646135c3064abb8a322a221b6c36d08c92ae617282eb0f5d2ade22088290a8e0e9255ac5c3055617c226ac51303521352559c38b0ac92ac627887b0955f25043bf4aad842a02ea555c36b0a612aa62f885ef02360bf2553c02b005a08ca35fc5810d7d275e4eb83a8952f021c54b45218af60a1c29085e4954b099434d4aa38e5e07c43734aa18e6a07c43764a9f842608543394a9d84ba043254dc2090aa12446130869c854313b448840b9842a0a8405c806095330d8c1b085ee817302e411842d585aa0b441cb4a97822602ea54ac44d0b82) (ReplayFast.packedGroup 6 0x164a477caa711de08bc118818f016e01823bac5e116ba2514591823d0fb2164e54187750b262a0a4a2c945047a16624a2c0c10d5e07d41db8944964703045914b5d8182159c2cc823d0d5e2d6e2db8b5983ea0dac4c545e18bc223325abc4090a820b9c1e1839096ab09b43794b5184da1b62466c57d11992d0e35c857f0d3d2c8e59186b69683297c35b45e18bc22cc62be879c965b1df4430c53f10c12bfe471841110312a6609a8970896b04d4162897103d212d253ec26504da1c844d586ee8bc3178457f8b2d14fa0f742cd856915312cb62f080c115fe24ac1ee8a4096471d9435845e195fe178447387dd0f822c4629f857d0f2621843c04aff818208f45204a838a7e1dfc430879094fb0304520c57d0d7124e60fa82c5026a241604986d68bc3030435786b90d4607d44b185e11265239e2be8a8291cb1d943cd47c98a4a247a33bc5250916130a235c5770ced0f862198a7a87070ce418642218556084411b40c18aee03041c182210eca1e3a060c577044219dc1c188e701822bfc23587c90b7e08842e0891f0d220e3405f8585076a27943848b1107f21b4c0a983e10ab211bc23a844f0bda0dcc16d88e509851f2611087c9054a201e2c287088f930884348846b071a02fc54a85f30be2113c2c083b50f2a2c4453e85250da61f24030891f085e0dcc49c446b84421df42b885850e120a9454a846b0aba156c2df891f1302109c1cf83ad007e2902235c2210b0a1c241528a950b021e543be85710ff629f42f98525089e247c4c08427100e11ac3e4839f0ac62412403c77d0b0a1c242b88b23075a00fc061809d100e2b0411b4b23884e11d41cf83730ac624140304b118a822b5a472c18f00c10e0e06088e70aee2394110879b0f1e08841c14aff844215f42bb879c91cb15dc47248f38ada10b447948e5844215f43ce879b01ae1df413586d3079608842be879d0ada1a3c3a7876b11ca0fe4201880b09be142412f86ef0e422b160f6894c94f7004400980149483030c04e89b9900e08da172c01302e9030617280c093030bcc197801100260b624bbc0110026192a4b4c571086623ce283880a877712242b240c184421e1c47380c10f3608843c3803f077614f458889eb11e503062be82210f3a239c2c28709054a16043ca83bb04d209ac369812f01820274520817491cf15dc473482584222092473c2211173227439b46778b021e5212bc53f0f5a137c24a40d78b6e14f42a187ad150e2a54226867704ee035c12b88e68e53170c108856485cb02fc394859084430b94110856b0ad226e228bc5530aae145a172c22105ca159c2b4856b0aae16144bb803f077e22e457f45938eca284c3bc42e5844215a417282b904762d0411085670eca2c72172c2210ad2159c56282210b26155416d84bf03ea05ec12142218442166c2be82e5150622745908b2f054a0eb401f80c3013a08c411a855d14f50b962be822105ca16643ee8981113a166c1d680bf12d22c8c2c2803f165a25dc5a8897b16ae157445c4b2d95fe2c72562cac50e712c8e11082e50fba20843c187650f1125a62be822105ca16643ee8981113a166c05f8541048a2d5c5918b0b12d21cba591cb2d10422d5439849818f1620844c042e585ca227459082210b360eb401f8b111672099c53c8b3090db00ac4364a7b842629be0ec819290db00b411a42e5844216642cd83ad113a1f741728455017e2c8c53d853f092a13b401f819f03c21ce458e82a514de21b253dc733166e2d5c152855d0b8208c411784b714f617d2172c57d048a02fc5a18b570a7e125426f880b07f214fc24b82e505a200fc0cf819b038600941b581f709c223d422f4b578e662cdc5aac2a50ff62d162f984b7155b08d4117811915592d0e2be8b258e7609a401f8a790de526064c08792964708843ee8a998afa2c943cf49b9953225524c0c97b0f010e8e04e817b04ee08d2110c221164602fc4c08241057225ec5a04221930226e41d683a30e0200fc1104b23817e260412082b916462d0a59dc7850b061c0a591c98116460b6c4f74aef8b0a1c024c0caef04762cec44e898095df2d1424289b90b2a0eb42a08b3b072a0b842528b5509be2bba5aac4850b2a15041d6839505c2129411d889d0e72142459fc9b1113521c6438860a96770e8c11d889d0e5d26e659f80bf04822cec1d189b916a7161457f4b518a7a2c4a4dcc03f13720f2c4bd87050443030c110819a93731dfc0cf81ed13712cee15c8b3a969f1e5c2c1870a969b1c042c1877a967f0e8c11d889d0e5e260459dc52b16852a664bd8b3292ab16043bd49298efe1b9c13686ca902320441c943a3913a2c8c29f83a3007e24a45a0849509da22741d18b430b2a0b6c591803f12522d040cd817b097e156429f849509be1d344aa8b2d163a1edc3b085dc92ab2c8c44e83a3007e24a40cf823b167e1edc59d492996860f5c2ca83ad0a7a12144aa892915322cb2494c53d043a24a454cc36b0b9e137c54c49559686165416d8485097e1d341eb83ad12aa087411d822912521ce41b585b715321f445a5c5070ea12d2638582690db12d1e3c685830e090e8e1d18b45913a2d0e590823b165d2c862c087348747165c262889d164602fc29e803f1682183c1d18b2096831ccc11d8b369643067c0f68b3f04822c741348b20967f14fc10e823b1252)))) (q (q (ReplayFast.packedGroup 6 0x1ddc17d88190f1225841d689d90d9a17ac4fa48198f0e20644b0c9430e4120663c282fb07b61ddc11e83ad0bd6098c37440b38f8e1dd456c80b30f3a1e7c1ed8818929f0984379461584221d744b082308bd708443d0827714ce08c2059c5eb075a087405f861507b61dec3bf875b0e7e0bec4938a890d96147c05986e704c22a9a30ac77d15fe1e6a059c4410b461e8414483a507560e040598615129d17ae57585eb154d2c4652f87968bd70eb411e838d14be017e2f5805e95d7297c3cd4ad98f8e1dd41d68ad90f3a1e6411e83db0f0211ae17d846b03d223ac0cc83a30f4111ae442846a95b31f1c3ba8ad915d62bbc25a83db117a1b9c1318aa695df1b4c1ed86ca95d70eb422087d7161e1b4256cc7c704ca2a9e4b687209507074c56c4a7d84c21b9a537c2650e1d2906035861e80df16bc1048971133e03ec30f827f00de0afa1b6c023004e0eaa099c13306d925ce0f98972941b048c098860293eb098437449f384c21c6a4f7c1f3007a067a4e2c44114592556011802711d523960f48198919b024c46647758f8e1dd447283db075a2554398872f11261b024aac3db12aa1e2c3c0898b910a1b5a4aac3db047a0eb44aa877706f222643ee878292ab0f6c4aa8a5f124e1b2a4aac3ad07b60b6c02f89430ee20434131895480bf1dfc02f86d492ab25544ad895990f61aea4aac6eb117a1b3a472c3db05b608f41d685f90e761cc43978a5f0e7209b436e877112b61cca2fcc5f90f161e04472879f11b21f743c948e584da1bcc3b8895b0f2517e62fc890111ca1e22480c26511dd17e64808a5f0bf21b9c13088e6920317ac477c943021917ae108826504c217ac37848e792da0432472c7770ee229843c145eb8efe07a422082bf04ee08c404e85ea919b023433045f9836a21ac3bc84c50bf205d23bac7870e6e1e743ba88c98da6249c25a879a8eeb024c3ba877c917b04d4439489f8fae1df2435c4fb10992186369813512e21c844ec879b100f098c43986ee8eeb297c53e879a81c7271407145f9891a17e22f0c4330aef004c2f0451789be14244d8853a86bb00941ae40c18aee0302235cb550dad030628b80c108d51d9646587208a7b16fc48040c18182145c40340d789ee012c0dd40c181ae1d9406085170d6a08e429e47658a2e2cc229ec2a50a7a02d429fcac10cae0634117453d84722b04118451781ae145c29e853f047e0f742cd8569098e2baa29fc0d70a2e1d941d68b350a7e2ca428b853d0fde25644aa453f8eca145c29e88e7165e08fc2db853f04260a942db85f3056208fc3ba80cd14de08d23bac2a5059e09a40e8852904020cb402982fc8ecb14f411f851711ce1fbc495859b0aae154c2b4853f168e2d3459d8b57169d14fe1528add0ff608bc2f980b703b60bf419685288a7b03043ba85178a7e14f443588bd0a2e21845a983dd047e0a943b2855d0b8223bc1178053096e0bf42fa48618a7a227c3f7886b1505145e29e853f0fde21ac28b8860917b227c29e823f0a7e21ac2cc8aeb0aaa0b6c25d8511117a2c7459b84ed15562caa45ec23f0b3e0a9406589f2913f14f411f853f0fde21ac511892b113e218659b886115dd227e2db82a50ecb1fec25b80cb046914f6060886b0d6214fc29e889f0eca1ada28bc23b0b36145c2cf489f84760a9451185b7168a0ac2435c0c1098a1f744fa823f0a7914fe0608a41119a1f0429f87dd1621206650987808a7f08fc11d8b4281af035c29f88068f97142c281891e8f9320643be45e1802219622c9c28103ce0afa29fc0d70a7e17822a0c011002618f229fc541165e14fc16d83db15de27bc4308b368a7f164c59782db0cee14fc58e8765166e188e2628a0c8a7f2cbc58f85df0a7e159c2db852b166e2d6c44f82e715de125426f87ad1016242c1f045938b262c7a2a0c0c10a7b161434f42b18b6e17c212bc88d0ef9035e2a087370bc2035c3c788e501ae1e3c2db82b10f0e095c59642b190d6035e45e80d70efa0ac43cd853d0f9a07d4060874f0ed60b1449985d11386295c07f84010c7e188c09f854380d6067a158c8bd0f0e11ac06086b50d2216dc47981f50f920aac15887210f9616dc47987c904ee15b429e8543049a0684464841f089a202c23887e709be240e1b288d18a2214d2464ca870e82247a3e4ca950f9217c206bc8bd0f0e035c464879a917b11ac24282db11792326347874f0ed607d4060853d033e0b1401e81991266173c52b81cb01fe13cc30987df0c42124409f48bd83ea06644818a3890d707d450b878f10c21b4c06086b501261df22fcc18d097d15062a080c10bf21dd411e83dd0f82166c4aa856911a117e606085f90d4608f43e087dd0e5e230439945f98bc2150446488bd047a1f743e0886b1506115429e81f50eca0b1415f898b0d0e1de43e685f8917b232445e8b229193232411e894587ba24aa464c0c1117a1ac4060853f0b6e218424a8b3d0d5922f6262848505b612fc2c9c17b147915062f0859316422cd45ad8b29166a15044648955076e22f2464cb3501821dd44648093167123464308b328eeb160435945938eea13142c9873301821a8c3e088610e5d164e3ba84c511a22c8c3e0859291a31dd426285e111a21f045ad878310c21dda468c5b701822d6435747758eea0304351823d0b32159c46847758bc22d743ba85690ad6) (q (ReplayFast.packedGroup 6 0x29b409d88730de225c458e45a58b460b1409b88e31386295c521454980be2d04357433986721ddc02f86ad027603dc2a489710219152613182651546262219cc0f700be0ce435785a504c609b438d827f0a91169637481f11356043413287d50d9915264b382c0867303dc19c813b12e204341318265160e0e7435d4463888a294a19cc0f700be0ce413f810d04ca1a6c1e9c1350816240219cc33900be09b4131869b15321a821e6c437084a15da19cc05f126d03de02f80f70d5a1ddc572877c81ef03dc02f8339135e1e1a19ccb4114da0f1c2c6879a81ef017c07b86b50f0e1df409d89710e420ce4205834184ca1b4a19cc05f01ee1ad43c3877d078e04ec220846281ef017c07b89af0eed03de02f80f70b1907ce19c8a6481ef0f4c1e686ac80bf15241b4875d0f3e017c3c587d70e761c3441386f3100617442ea87250b4a169c0f9834104c21b5c09a80f683e7281c3b987570d2e07ca413c7730eae1a5c5388827081a0ff43f9482794e21dcc3ab86970ba217542d384ff0fe707a450c41f383e628623aec3690f021e2c1e187f283e707cc3ae47f386d215243c5879f118e1e023ebc41112091d760f189c88a930da43c5854912721cea2a4c36900be1e2c3c0873b110a1b5c5aa870d0f02221436b85490f4117ae01e8a5a8a9309e447343a1850a1b1446a83a10b19145e28c8a3e878b1fb43bb43b389e20dac462439d88820ebc3eb436986d2017c3818a1d0e610da628b839d11920da21cec39d0a2e017c37b8369078a0a3c38785490fe60eca2a4c51715e50f1637b8b0f011e194c3f9895f0e1d0e761b483850a2e152402f86f7078a0a3c387839d15e61d742f587328cdb110450543c580be145c22086f70cda0f123aec4c514ee14045a5466d8abe1a9c2f4817b0eb9152641385178a2e017c2a48a4d050a017c28b8549149a26b433686d4949b1c2c49386bc8a2f145c1b48a4d11de024c13182850f4226b435d4a4d86d2017c52688af01261af409a8873162d1fce24687f2949b024c4d686bc8fe7085c56c454981260da228bc36900be024c5888285135a12d642086d286d312d43978aa7096a017c37b8369051e1c3c3978265110a1b021b4c4b506d22bdc39c43c58a921cd21b4c3c5096a017c22087f30e5e0f0c37b866f0e4e185c1b587350a2e0dac1e182e7062a1b1452683690bd200f407e8a688a2f1ccc2628a0305f20c3428b82e114ed1fce25a87f30e5d2c3e30b87348fe70f0c51b44b5896a2c3c3f94901878622823f9c4b5078a017c3f989270e151fce09a897110e62c5c08644b5888224043f983c50d960a1452f84b50f421b540868b1f84c61aea480c4410fe6240458f47bb84321eea58fc643050a1e8437883c5096a2c76130810c920324041e24a6987f6294a4a7c2db14051fce1e2805f0e021af402f894f04ca04344d58b50863b13c4558831c896b16bc2f343c5896a0f1409a8a69050a0b021e2c7f30d960f1436947f3963a1fcc58f4b1d963a0a1459183cf04da2c82591cb1d050a09b42c68b218f421bba58ec05f0e020f1438443e188460f82318c1870c612c4641d8708960b04a45824b0f850a26b2534c05f0e1220b43804a65867e12624c5c0710c3d258617386ea929f297c38548af850a09fc37a446b94d215e202fc05f0f8211aa44fc8c311e9017e02f88ae910716a454d45f9929e1c92235c05f0f021e2c4c5805f0f021e2c1d7846b00be1cec3c0889f047a0b6c2fc446b80be1e0439d889f047a1e2c44184090f3e0ebc235879891cf0994392489f80be2992402c08d0c6d1d762888af48767023c32942b786f20ebc1d340b3877a1632037c02b005a015c02c886d0eba0ada02fc05f0e62227c3c483b3047a02cc47389fb0f06166c2b5877712c21a0c3af80bf01da2014374826100de1c6a57fc0670c3d25864ec86cc91cf017c3c283b311ce15a42b5878312a61dda473c3b3047a02cc2cd47fd890e137202fc05f113e1ff4464c7390126249c36047fd80be227c39c8a5f0e5d17ae131836b0dba26c43fe405f87661f0402f459d911208ba268cabb0da1017e05983b3047a13444fd889f00be1de43bf88e7124e1b2c4028a7c80bf0ecc44f8a5f047a25b408683af00bd134605983b3113e08f44b0859d11921dec3bc877f0bd611e4493810d09a22bae53e86ca92e7297c3c8496181660ecc11e89608bd709fc1db88c90bd61dea4b0c855098d23265888a5f12a61e4244fc3b3047a02cc495486184ca1b421d9c3b30b161e1a1d9c3b3104f1cdc1e7858d0e6d12d639b882d0e5d0fd61fa838a876720ec1d9809311910ece41d877d15d620ec1d98795096a1b4c0468ac10cae032413b87a10dde09844b043b3876620cc3c3452193a22834160897305890ece58e83b30a4220cc58745218766024c41d8afe87670ecc41987210efa09fc2d7868f0ed608244d5897110c204a409e808d0bca14840278657106e147c316815f03590f161e2884687670ecc3be83af0882227c41386d287670ecc4234b1f95d61df258ec8330e6d2c3e390827f012626b43694aff8da604d440389270f352b662de856f0ac9209e52f8826954f297c39c4a658f1620b43ce48198892266a3bac08f0cad17ae17d8a6481671dd41d687c701661cdc39d87310e6a0f6c587872e81671f1c3ba80b30f0e1e2c3c2823d07b6) (ReplayFast.packedGroup 6 0xa2606081370e7e1d6c33f85df0572017c11e89450efe0a243bc83c70ef6250c28c89330e32053c28f8aea8513030409b823d0bbe0ae402f894514021dfa142c3dd0182017a0e3c285038e1adc1448a1d0d3d0a264a186a103ea0a243578a1715490a2606081370d5a15ac21485970512250c35082110b7a177424d85070a021f442bb42898d62250c350826504c61a6c183869c838f24cc13f86a10d521a9432d81c7095e1a6a0e3c28903ea147c24888390576071a28fc1f51072138c279853909220dbc52c4285818204dc35683d70d5e0a142ca851f0d6e25b435082650d36098c45e869c8a3f030409b86ad07ae1abc22088d5018204dc35683d70f861abc32d86a50d52168c16d83ad0a3e1acc24284bb0a2227da28fc51f081a238a28fc2fb1512236c28f88c314b10a1606081370d5a1ed43e986b705b60a141eb86af08820b6c55d85e90d66144424284c509750a162ef82b904ee09fc14286a10d3e08442de806f045e08c454b825915162a0a3e9c0c1026e1ab41eb86af0882235406081370d5a0f5c357844113fa1a7c493869b04ee09fc350821104c208bc34e817b11c91f0e35786b112da1a84493869b10d624423dac0c1026e1ab41eb86af0d6225b43508441075a280435b87b5146e1e8409a86c48f6b07d413b82850d3e1676108859c8ebb12640cf83090a751c4622483a48dc703b404d43f58e2216bc4d4408b81160fd216fc01305bd00ee060803a858704d4161403b807624ca362c265163d1a9e060888281ef008407b44d589ca1352304c3af0c1118c60608a9a85ef15bc17b462786aa262a28bc57b0a2d03de03280f68c330b5c4ea45b18b022b1a26ac5b109a918262be89c48b4b1614318452181822b4a19cc5810671032610980c887c30304416434181821b120e9c0c10d4d05ae21483e081e7074c0b5403b816609fc01d81370e420d0401d83b101e6115e0fc82bb82620b12079c13705120a1c13f845705760de4390876b0d1e1d3c4d18393080603cc3ef8b1b09ca06ea22bc27f100e1c8201dc03b026e162c3cd403b926604dc01d858b0e9e1a3c3b584568077162c0fa8289050e09fc09b803b08aa1a3c3b5872113b21b4c43c861f00ce09843ff86ee863b008452042f585ea1692183c1e9033200943ed89a713a2148430c831c826f227401d81370ace177c1c6875d0c4e0c1c1ee8869143a1bf433386f90e0e1464304810d04ca1af413186d90f420a2414381f500760b142998539023e04c427b83650b561f4c2394307871a177c01d86270dc61acc0fa85670a3218240868211060e1db626f8532860f16f40fa87b50bba15941fc837707260e5c18385388ebb1d742b3886903ea1f6c3828943021a223458b475d8d62250c086888d04c61a72371c69f14361aca2f3c3590bcd1b1e13086ec8c87098435e45a594ba1292231cafb096107be11e859a826f227409b81ef0d6e24cc13b827f050a0434385823d042208bc118818d016a19ca09bc4631266168c2e88401082609fc0868289050e279c0fa814f14ae169416281370ed9124e16882d70925189e16d877088c7168c4cc84628bcf190c37e4463926607bc13b827f050a0434231865b0cce08f41088231045e02d40c68626895f053c4884463807611544f7846286c7104c1b1446393b2118a0f7c1ef095e1e5c50d870b047a152644e86b6895f07bc2f3823d095e1a2c3b3874b0d661d7422bc1f508ad12be0f785e7047a07d44a3810d095e152230dc021004a0672257c933050e0a24257814f04c216960fa86df0cc61b8c2d245498a32196c354854883df07bc30d87970c77286c385461b83de179e2f38615943a1c1a2f3c1f51436199c37e86f912660a1c14485a514361bf433385190a9307d44ec803b08aa0b1423180710a7107be44e81ee895f279c0fa865f0d8e1b0c4998457850e0a242d241ef88ae07d44a381ef0219118e0fa89d112660b14144861e83df08440f7826108c61bc20f7c797071a07bc3f8861488af115c35989d90da20234325821308c61bb413088ee88c707a43d082770b39115e0fa8947021a08444998277046207be04e81ee888b0d9c22443c787ba27ea1cec3dd125627ec3cb433f85a60b5c256433986f20ec45864203810609620f7c3b1148d00ee2ef838d057200ea07bc0170c0d00ee02f80f70d461cc439783c70076231c39c41c789e6294a0d5c1cb095d04e628687508077017c07b86a30e5e1cc401d840b0d820fe42e4826501ea047c437403b81ee1cc401d805f0e5e1a8c1e381c701da29bc1e387b907320e4c33787270e560a44149836b05d2119c09c857905aa186c2fd81ab0405071e360812f1141049e21b84250ea100ee07b872f0e62017c35181c708161b0420383c7132a29bc33787270b5e179c09384570075071e1e389950cde1c9c39583930a8e179c2f284450a3a1454498846702720b52093c5e508c6179a07bc05f01ee0ce409386ad0eee1dfc3e1827f021a0a1c144875b0e7e19fc4ba892711c61b2c20683fd14fa29c40f74127867203dc2a4839d0f12049c31d88e3082e1b342008839067e09fc0868287051226fc53889f4824f168c2f282c1057e20e447181c7026e049c19f84cf080226fa3aec5a30bca0b044e8863b1072238c0938579067e133c2008610873b03dc19c854914da1d741ce86d48ebb))) (q (ReplayFast.packedGroup 6 0x9dc4a482b09247024443fc77b04d62214368464b91da1bb2048c3b7012103463f78794812324b438f80910f1a0344461879681a3024441d87950c961b4443f89270d66131c068487f90fe1fbc359464b81261acc4c38922812320ec3ca856b125a1c7c49886b3126e1b44048864b128625163cb826b113a1cd24a1c5a913d605cc37649378d66249c49b88cb0f2d24de359812f146e10ec2208799048a202c2f985ef0a022882498c83b0f2a024c36887ef10f61cd2496c92d0dda24dc3cb89310d662c1c2e2873504ba1b4249bc9310d6624b449b86ec9273097c39a493784be2c1c39a4931925a1bb404986d10b8a1e5c12f88bd0e6924b613086d1125a098c3cb84110c96235c0b9878c925b0984368808f0d66096c493c9e70e69248e1358734923b06a40dc491394da1aca488c20904a1241611f87d891f30de41c848bb8812117a454ca5706c627c450c403583da00d23f0c5af0fc1219e2d489eb0dd900ce2808976803b00cc00e484980a601cc56548398a021f9e0b3897689d7174427585ce8e8b09943cb45ff8e7213d441c873a8bcb12dc26345e183da06ea2e2c41111d916ae2d7824f106e036406d891c80d31254270853508fa01a4296c9cf035d144e12d87208577295c248835f0fbe1d1415d413982721b7227ec32f0026004416c82dd073d0cf627e81bb067a1262285c51b030a12ca281c50b0a061d421f2c9b1033104e62828138852b0bec0c3820701821f1411384b110920a5c14a80af090217fa1e4c05d0e5d034651180d110350e6e0fb81e50fbd0da609d88ba84e317142b24095801e025212ac0ff063907e60fc81e70c3d059e0b38867152906c62b683ad0792147c3564177884617820b4c51307c9059e22687e6810b09540ea81b080bb0174041c0c1122101760b4873300ba1cec04286a3113624144d886c1012a06f40e087b701061cc44578821094609042d586e104e1021602e873b02d21ccc489808f01260f6c3298597091205cc0b384a1073609d202ec1690e660174042808f0126194c0b98274810b017439c85a302d21ccc060866f0e561c9c351889b120a20e44718a5703ee079436084f30a5a10143ef85e50216178a02ec1690e66244c0bb86a3120a1b0404a87b7010a1cc402e83d70852147a0bbc5df02d21ccc48980c107b60da445484a10b2d05a648980c1091e05e451581c111f2244c2478179038205dc0b481670e760e6c043873887370914496839b0bb923e62ef892700be030449188a987ae10a42ee88f90b7216ec06788a90ea1249e04a826d1247280439c4913818215ac488c58b0e6d241604980910d46194c44d81731361240604786dd02e6194a47cc9450b6e017a2f4c321065a143a2d5c56707ae10a43d6855b073d07162f185e9038a16aa477c12f1161239e155829d0f3e032439c48dd82120d0246ac6fb04b1190e2e186430dc1232610a83288407086410148c789da1de2462c721118716a43074749820a1d2245dc36b07a223fc124438187020ea2169c2d305a22b42457c56b12f90fc61f884509107220c2b388ba91071e6c2b4879090f323cc280821a8deb081c10486f4905b0d241ba482788760ce240cc1090895201e155822e8fff0d8c4f887448fe310b4286880a8fc710c413747db81161b823ebc2071245119e38d82790e050dc61b884668fa7144448944db84f21c2a0ebc4db03ae14a216fc32f05bd05be0b7800f15651f2e1bd839285bf004416f442f8daa10bc3c447c3876a255226cc4db09b21b8404587288f6b1d3c347876b123e0cc43ef476d876a23e238cc7cb0ddd1bee1f987e28c8723742f8463b89b627822a3c7cd0a8e2b5a106c20d034a20da30ac8470191179e00586588a9f20fc064453f8882153a28fc55b0b7216ec38c449b8d7a1874368405d8ace0f5c3d685970a0e140424d87d100b913fe0fa8967058913ae1fe849c895f028c061449d89fe13ac31f43e588fe12b2064c89d01910f1e1ad84ac873b09843664289873e024416c42878482166a102c3e506fe0e92064c06f0192287438440c9926601bc06086b5040a07d4047865704ee0324143868f0e9e177c3ca8afd05f614e4144836706de151423f8818860f14fc3ca42898a3212b213fc37907620e4a102c06f00761df20e3c5af0c6101be1838289038e12bc03782b90bbe0a14295861480df03042ef82b900be15ac142823d0fb20e741e382051266177c15c806f04fe1c8424e814f0dd912be0e382890182177c15c805f095e14640fa89430e4216f43b687ac895f071c14483070bbe0ae414284af0c761a5406085df0572017c2b5823d0fb214640fa894705f61c8410885e70de2127420e8427150a147c4db45e781821e8413b8a51045d147e37d8387141d12be0e384af0182179c28c81f5143a24cc30d814f0df222bc36c851f0c8512be11e84ae893b023c10887b5093a05cc16e449d873e12742b247b58ab617142e3871993020e7a257c0c11266250c13b8721042208bc0bd864e860f0c1c0e382890bbe1f045718932860f071c14484af0f820c1a2f5c0370bd50c1e4a1872103ea1f6c38582650d7a098c18386d8895f071c1448a01095e1e340fa87190fb61c1238cc23d126609dc13f8721042208c411780b5031a18f2257c56b0572177c14284a703de2bc2144c1c7018204dc1448a1d0e01) (q (ReplayFast.packedGroup 6 0x52c2f38469077e0a844bd8a630fd511a6420869107821a3400684c50d12002c1d685950542208443b8660854301f4006814b0bce1a642bf805900ae014433a867b003e002c00a80a90882278c29f88e1052e097c34a82a1018a2af20a5c8410d221a64014800d0056002c3d1801506d611041db814b07b619844ad845f0c66102413486948297003400588410d2200ac01487a3002a08fc06a892b02961a5432385a309da10442e643c187820ee432e443f80b20c8c229802f005a003426080310772179c1e0c61d00f90ee634c88410d2200a4006802b00161e8c55d801485df169403e40d1883e10b4197409186de14e203ec669001a002c177807d0c6e0a9421f886c80fb0bbc334800d01221a4403e8239078101f603e865d0772228a03ec00d001602fc03e4091812203442d782ef0cd200b4006802b00162b7c11d8015046a09dc414409185de040404842ef90820bba212c26d0c650bbe006800b0ca619a43488425047a0bba212c00d0016194c334802b005a19e411a410184d6026204bc97b0d11024634a81010ce219a4016802b08d208d413b82a50d32024434886710cd200ac0168235054a1a6413b80d10b52016402b8051001a002c04b87eb15be20a400a4097805200ac005838d1426025c3d1868481230304014800d0056002c212809101aa2bdc34283d90fda1982048c00d0016056404843b9805200ac1d683b901aa056434244698cd2003421fc00b047208ec03e8690884b00341e0c00b00f90406080800d05df22742f341018d2a0344334802d001a00ac00588410d2208f4119855710d2005402c805700a2003400588cb15da191c04987ea81a319a402c805700a22384015802d04421a64006800b042208dc14e854f0ca5024657b801480fb0f04451403380761982018c07d0e6a00cc048878501820404068877b10821e5413483790dda07b41d8819f072a00c41818a670f45034603e873501a200ca080c03302021dec03e873501a3210406841018f2e0bbc38f807d0e6a243c08086d085df01f439a825d04b61b44376841711d9071608c8a90813f0fe4476407d908201f43c6809f0e3e1e540e289350e0d01f603e8797013e230c38f409f80fa1e5c15c809f0dda2a8427a884101921e642e1894b013e1bb413b87a0813f098404f412f8df61b8204fc07d0f2e04bc38380870f1a027c0e2c03301221e142b48868825f1b44097893282cf0ec42a3412f85020a0c03e87970ece1d2c34582ba80fb01f40978b1482630e1417b412f825e2104048878500fa16f43ca80c9115e1e643d684c701221e144798838825f01f42de803301221e143bd803b02621e542b388690e0e07a40cc817f033e00dc1d880910f0a159c3cc87670e961a2c43b878d11e604bc4bb84cd0a0217741fc87b90f960e6417187ae8263218c3bd407d908201f2097c32d02cd01f638f807d036a0ae401980910f0a1e5406483dd0ace21a43cc8245103604c409784c682631f8c405412f81221e14280816710f101f62a7879901221e14376807d0a0a14343f3407d908202443c2854f0f3216dc3d6877b0dda082401980c10ece1d2c34587950ace21a440587f10e0e0fe420f843104f207d44bb86d1099a1484111885d057a05fc09181310af218a41bc81ad072e093412585b300fa1f7c1778a5a8203097413388670e3d027e4208794806700cc3ca80c10b1a1acc01983d50f2900ce04f86b301221e1401f80330ef62b7c0e2870680671acc01f812f0d66027c1e5803f057200cc3cb809101821d9c345823b084a105c368843f0f32168c43780c30202027440e871f052205040fb819e887f02443c2815304761acc48b81e11135109601988f70f2d071607886b2825f1acc535870681e30efc46940338066027e39a889d0d6500ce048878500661dec56f8707064a1aca019c6b3013e1e6432080330fae1c1a019c09f0f3202443c2856713be25e41528113098e2a5423488f30066202a04fc6b307961d9c3a5868b007e097c38f83790b5e0e4c063826b04d21b443fa89a30dda100c09580f105d2027c48841138b6e0a942f9409b816a044a048c09107f21094097879711da1bb412d873510f6026a097c425127220ec3ca812f0d6610940e28707047a159c2cd83ad01220fe4450813510c10716212843f0e6a07d450b86d10e8a192c3bd843f0e6a1d9c3a5868b0389192e21f87350c9619b43cb842501220fe42ea84f50d8d19b621f8735012210d4325c87b0da110fe212825f084a02441fc87970baa13d412d86ec884b02441fc871f084a200c3cb44258e3e109439a887f10761e5409786b3084a1fbc39a442583ea10943838279087e285c368443f84da1e8437644258182115441d8795025e1acc06482450572017c04887c10ef622143688a39084a1444554440f80d60c4a097c40f0da204bc21f440f928a103c39a813b087f02441fc88b0881f02441fc840f11de1b42207c09107f2099c32541c5940e1ffc454413386d610fc3368441081e1194099812514a6071429c446b84fa09ec235880281370984368409181221dec04d83e10f29026e04888970d66026c44e873513a602443bd8913112f02443bd889714261e5a491c3c311ed225e22a80c1112e248c02f489781221dec1bc83af0ace202c26f89230e6a249c376826d112e1b42493c1f50f42) (ReplayFast.packedGroup 6 0x1e2403080ef0f161abc12287310eee159c3eb870307be277a077c77701de23043c140ef8e62161c077873c81e309fc3bb40ef8eee03c41fc87310ace040435783cb04d21ba41cc82e301dd04063bb823f02960fe4341875f07620de42d782090182154419c83910f72111c3d440f18e62159c341874304be043407885dd04d209ac26f86e90d9a040424581ed0bc2012c02181b9034606a422483388203159c12f810d0bba14042838a7b07c609ac36682690dd2137c08086af047e288a080c6830e861d7c56240f18e62159c2dd85b914f609a419886e901df1cc406086830e862614357823f0296166c17d83ad067205a42858a4f089101863c480610b0e032439882690dd2025e3f7806880c31e2403086af012e09b413484ff0e61025e3c4806100fb1ba4034c9850d5d01863c580bf0fde0f6c3e087310e060184374807d048e0994366881b0d061d7c04b827705060a04158851100d21e0c2e5848a80d307a42788b0100d206ea04bc1e9040e1a0c3af87c5097e1e0c27881d3068226f458088a709c20af40c180fd0a5901f60f48703040e0304341875f021a119c3e284bf0f06067c278803d10b2093c42e83410376202408180ef0c3d018613686cd0f821fbc39880c104c6119c08681b50e06081c1ed86830e861d7c0fa8617097e1e0c0cf8037007a074c42e84e1101205fc50681230bfa15e406d8629035a092a02fc93305060a0415d40598ad625e2005c00b1191015e005828880a3002c2644033801622d2018c00b05b100be0058328805b002c16e402980160c7a00fc00b055d00560058060801b002c44e865905720c7c194832b0bbe0ee402f80330ade11541ec816b09f9002e028800d0016188c01480150202210403e802f005a0dac02b867300b2194c00f86370fde1964179861d0c7a14a4276832f00620a7c46240318b8217c42888530803f00340058029002a015c33980590ca6014404b807d0b0a188c33a867b003e168c55d844100621fbc27686590b9a178c054853f07fa103428a851d018a0a5c3ef40d193c61cf202bc00d0016015c32980510c461fbc58c4057801a002c014801506d6014404b88410192015c31b8245049202662888a38812f00340058029076e005202cc05103ea0b1402bc00d001600a400a81350276191c049865880a3014402c80570fd6025c006800b0ca600340058029002a0d8401882e7146221d44468647084a19ca04bc00d001600a400a805100b2015c3f583c300a2016402b87eb001a002c1bc8029002a0e4c04c840904d619ca014c623001a002c01483dd0cb2014402c805707ae025c3f5402b83da212a014c00d0016188c015802901a21e8c078865885df0efc06140d1801a002c32980d106c200c2068c00d0016194c080805106ea21040648637005e00b41778529065e113423683f901a2235c339462390821a42018c0310d110ee62b980c880630ee401844a7894e255a0ebc4a703ad179e253896a8937129c24d44d1894e13422d9ca2f006116964a780308b2b1dc4018458d940600c22afca930061151e2538b388a7b14f4018452b902a00c2294c6770061149e57a80308a4b129c541452193f600c2264c8450061131e3a08030898b1d3401844c3927a00c2260c8cf006112fe2958030831f063c01844b9897200c20c6c18d006112de25b8030897b149c01844bb8a4a00c2246c48d0061122e26280308327129c0c94485894e14a2234c4c3006110fe25e8030886f12fc01843c1897600c21a7c48b00610d3624280308543129c264414b8fba00c2080c101001a0a84420869107ba179c00583d70cc2025e179809682030a840a58349069e003400581010ca611d4236843b07820d3421b8660869b01f42c2814b069a0d3c4208691001a15ac1cf80cf06ee179c05483bf074d10de150800d0016052c44e83b106f219740a686470726105c44c86950a0e1a221e0c2a110821a442cf88211256166c34a856908d2131a150c00d00160054150807d01520f4448c43b990821a44017802d0c450bce420869100fa0874017861d14061a32150c00d00160054420869100fa0874017865d0772198421b83c10d120bcc50182a087830de40a583c10d2a14344468664886f003400586530296137c51d43b9801a002c00a80930c8e0ee443d8652877321043f7869085430ee4018414b801a002c0808653113a1974080814b10821a4421f84370d2a11a42b5808705421a22234c8410d2201f410e802f001a002c3308a0314c21a2221bc00d001621040808653019218dc19186910ace16dc2ee852b086e034421986890c8e005443a8660887f003400581010ca600c41b0c1f5109601f20a5c84106460c84348807d043a016401783dd02961a2450180310a5210fc006800b00ae0bf4420865301920d8431b443f801a002c4208653019218dc03e85c313961c4a0a5c00d0016210434883dd002a0f6c33083ad05ce0dac006800b0ca607d4016849708ee11e442b868c8203052c078865d05e61a244208691005600a43d1800d001600543f7866111b2040434a43c1875e1e9a179c8410d2200ac01487a3047e0c8c190807d00b2015c3ee80310a520bf42fa82770c2d0a8626282f3102903c601f80f100f9052e19188410d22016402b8051005e00b4006800b08a610fc1e0868d098613142aa855f0d12))))) (q (q (q (ReplayFast.packedGroup 6 0x32065c1770b7216ec4c083df0842109c065417784d616e42dd898107be10842b687610a3e0eb4060858f0da5032e0bb80ed019615b416c842505ba147a065c1b1048a16f4065883f0e41032e2dc85bb130209142b6883b101a147c45680cb0eea157c4f18708884f03b405f842584d202540ba4421848a122c55d856d05b2054c28f441f932205dc35682a1048a15b420ec23f0b360f9e55d81b282ef09142dc856d07ce1fbc0bb851f1576054a1f3c1b10b7216ec4c082450b7a15742b682690bb2147c45683ad019605d40b282330b221c244ee8720836316e435a8177036216421efc5bb0b72156453a85070a120b921eec69d07b3227436e43d78292005203bc39d00ee0dca1e3c48b0b310f162c08b0c818b0f4406243bd8556190a1dcc57f0fc10e9e22a843885fb115417e403b88e600ea1d2c47100750e76237803a86e711b401d436188ea00ea0abc1570075056e0ad803a8287050c01d4147828e00ea0a4c14900750d6e210803a86b3107c01d4357883a00ea0acc15900750d561b9803a865f113c01d432b889a00ea194c42700750c7e216803a85f310ac01d414d829a00ea0a8c15100750bce218803a85bb0f6401d42d9885200ea0d9c3dd0075054e1eb803a826f054c01d406180c21dac1de806111461daa030c1370d52018444e872a80c3018411d81370d521bf41ac835701820efc443406180c2052c3b181370d520d5c4bd875b1042249401d413780c20d5c1aa813703661dbc511848b12561d8c3df83ad0e2a1d6a0d9c13700c20bcc29082d8826f018409b876f05e6021c25f8762826f08fc395806106b604dc0d9875b05f207d42c380c90ee616dc1ad83550f5a137c29a41b380c212fc3b1835706aa0b9c1d8830c826f0d5c1aa83ad07b61d6c07887150ec50186030872b03ea269a030c8330ed606cc09b80c1047e1fbc3ad82dd0b3615a4030876285bb0d641aa83ad07ba0b7217cca3900750bce1ac8355075a0f6c1ee875b05bb22ec01d41b38d520efc0d942d9810e1d8a09bc13705b20efc35442d985ba1dbc1ab80c106b620cc3b5856710d20b6216ec137076e00ea030c47900c10b6637e8187096506ce1ab8355007e0c4a09bc35906b60d5c034c0c1146901861ab83c680bf122c0438792809f021c3cf403b809e1cc403482dd00c2013c398803b0b52183c3c185cf10821e1c02f87ef0d5d017e01f873100be226c2978103877e292202fc4df007615c41a6848b0a56241417086af007e226c0cd852f02f60c3c17c8436809f018402f871b020607d416286830e861d7c499827d04f616a4104860f018203b401d838d00d206d452b85d10b9e13cc20d83e907ce15444888161035a18ac3168483009e01c456684a90a71040e030805f0e361d7c3a186830d9a03be4cf81370575017e02f81f50ebe1a0c12380ef0b0e03240d986cd12660b1422b80ff134a0a6a02fc75f0e861a0c030805f0d9a01a449a89f2807701a4030875f0e861a0c179871b05b21cc401d805f073900ee16c873100c2040c3c380c10eee227435781f500761e2c179871b0ebe1d0c381823d104a02744f8836314ae18043228329063e0b12194c2d912661cc218fc37901fe112c1d883a685b30bcc38d825b00d100ee179871b0eee01a401d82d885e701842d487770f9a0bcc0fa80610eee0ca41b1831e865301843bb840110050c7e03087770b521f34179875f0e861a0c52b82090b5218fc07d899f058a150c30242f380d206d44f4873085bb096c38d42d984b61cc20e4c0b5104906ce1308068831f064c117418d8a2211a2034c0ef0dd201a40a7806080fb157456e406980d21c0c03e81c90f06018437484f5047a02fc3af8683031a1ddc3f787d90e62122c0f888e5030a067c49988730f5600f414d812304a906361c6878b03921e0c03086e909ea01f40348703047a173c16d856900c216a438d8211100e05ec16c834d091613140c7818d0e5206cc3ed42d985f61afa15ec211100d07260e486e8855f02a44848436812f066c0bd843680d31ba404b8068839321ac0304097812e205c3c34097817e018437484f5012e1d7c3a1868303da06e40dd81c9055e0af4141805f15fe21ca15ec731047e212c0a542af80c21ba427a884d0f050a5e16d8594812f210437487a10e621ba414b878300c213ec3c3849905ce025c3bb4297840e1e1c2b487c50916166411f806885130d342b2424b882e1752124c0b7152105ae10685aa82771234109856480c30184077413784fa048c160410381820f12080c56d0a02202a077c8410f0d018603087770f12159c06080ef026e22743c586af02021ba408187830a12098c078880b07f204ec11e892b075a220209dc70308ce185a081c0c1026e040c3c5410180c21ddc0778789020222343c141018eee227435780f103d2040411e884b0e0504062b380c1026e1e2c09d880b07f207a449583ad06f21f2c080413b83e2141c2808a7b07c6227435780c1026e172c381823d12560eb41bc810185f61a0c3af83a50752142c0cf8109089600f432440f1869a052c24582db047a16ca077c0610eee1e2439880ef0f16040413486e902061e0c2b3823f1256052c17d877706f20eb406086830e861d7c13586cd01e20fe420a84031016137c1d283a902d2142c453893e8207159c1738a2507f2202c26f84988203) (q (ReplayFast.packedGroup 6 0xf0c1b5848b0de210243318abb05f61bcc22f843b0af2161436c818709810c3617d83c308660c322c2c2a50be617d42ae85bf090a076c117457987ba1b9c1e1836b0de2102422f843d08861b7c33185790db9079e1e1836b08120bec22f843d061a175417184e303ce11322bcc9b105f60f0c1b58409061a175445082e309c604f4525846c8abf1bbc29886eb0ad2166437783dd0dce1a7411f823d0dba169436c80c90c2e1bcc29fc82715b514c604386f0898323e4219c2e905c616144eb88db096202bc14d442392c20e42098c4230b7604c21eec69d07ba1bbc3e086d907b615ac26086f10a621b7406482450a7e157c0b886f31016242c21986e50b9602122afc6ef01921bcc2b589690abe202c21a89588abf140424f86e50a87108c421453f87ba0e8c25081708a631fbc37744c18d3a1bbc26087ef0db9130634e86ef0f821b641ed80870dd611ce2e584be87bb1bbc1ed88fc83cf0dac0f383b70a2a22820e1c2d905ed05c637586ef0bb6137c36f83dd02e21a7424c89c1007e0bac44d819b038607dc23982ee82e31bac0b8849887bb1bbc37580c109be0f7424c849512c2152c37387bf07b6033c4d8819f11d20c0c18589ed073905c611f87bf12c21b9a042c5db0b720cb429e84bb098e17bc08d808502e2003c260842105b20e2a070c2a50ff603842fa43d78a620f5c167453182b60b3a28bc8510e41128e4d1899d093b113c096446781be03642364425836607ba151c2a314fd08b611682ce88430fbc17e433b86760cdc186441f82ae051c00a402d870e00b213ac1b504e90fc616e837506e5043e087801487cf06a40d1846c87cb054c3cf824505b215bc24783e507ce0bdc2ee83490de60e1450441e783ce292a1f3c79f0ace123c12283e702a60b641f285dd05ee0d241ba805307e201da1f3c4f1111e1e021f2c15305b20bdc1b08373070a289a1d1c56f05b217721a9c5191466145c1d184b2869706d4137415182a20052166c49d15c10a561ac831f0d010a2e18f85dc8493036c06f852e846713c40f6875c844f0cb41d341bf84fa28120a4c14902b600520c0c3d5108d05d63f280e30f55059610380c1044d057e11a82130325050617d806881c3170417e40658366167a00cc8590412067c0dc81bb09320cf400c81a301ee019413e846701c2093a093c053049103be0c288f4803b007428481270d4608f42d280ef0ded049e00e8509130a1b72035c0c10412029433e88950eda29ac145806b028103be0c383e4803b0174006856d0bba0fe413f872e801b00742c3824501920034077872f024e107c2454127801a00742c3824501921cbc452823f04d2263c35640ef803a161c12280c90bae16dc2ac856d01de057c0938a750b2e0b8414287f50d45049e00e8587048a03242de810d0b7216ec0bb85d70ada122c2518127037e0d4c1b284250d4600fc08141278b7216ec0bb8587019216f40868127063e1b0444884250d45057e13480ee822f06cc2cd40ef82ea175c2ac856d02be00c425280ef003a122c12285bd021a16842ae856d04d6045c11f823b02ca196c35282950d3d045e2cd8165059a166c10480c112ba07b428c8963018206cc32d829505f6294408b4165807e066c0bd81810a6208ca0afc165003a09142de810d0aba15b40af8232859b0f9c34e42338b0e032436e82cd0d3a00fc1e580c3013a0d2c11d823286971b644ee85a482bf16e42dd82e502be03ba166c23f029627742104117822e1a7a0afc5d7001a0074122826b02ca057c2de810d0b4215742ac856d0b9214c41e3848b047e29d41a582cc8a630824060895d13ba108410481ed1136186c0cf869b0d3e00f401b823b045e09dc29844218b0e03241f383de81df00742c38245019216f408685b70ada26c444d86a3050a108425f401d81de0074006872f0e6e243412240ef8a9e0912030c06101dd05ae030816a89d70184275413380c204ca235c06108d50a56030829486bb01841ae41f980c207e21cdc061073514c603085aa84ab018412a42bb80c20aea24ec061093914be03087ae8a5b01842f5431d80c20c7228fc0610fe503de03080f68a3b018430c451580c22c1227fc0610c3d13260308ab6898b01844a8447980c2181a23ac0611431038e03080e285ab018416a447380c225ba238c06113b50506030814088df01844a6446d80c21f7a20dc06108350bb603082ec88cf018431a431b80c20c6a22ac0610c01113e0308610889b018431f444b80c21812223c0610c2510e603085788863018448d442980c218e21cac0610c050a6e03088be82ab018414d401d801a09142dd85b90b7a1684135826905ca0cc421487210efa1bbc369820902aa1c24147824f01b600720aac00d085209ac369877d04d21bbc2dc85bb05ca17642db855d072a0554216c9850d6905560288155110a014c1aa845107490e5600684290efa175c2ac856d06f20ec41ca82e105421292166c2cd01e910ae17d8608885320fc1224175801e05d200ec0610d1e1d3c127824d041a036406f81a303521ed43d7804305d20072213c2cd06c110962db8285084327741efc1ef0b3608fc37b41b195ba02d418340cb80b61d62006c1b10ada0034219851f075a164412280c901961cda0d8c2450b0e0324065805c801b16e42dd82450022004c00680cb0ca505de3a880110026) (ReplayFast.packedGroup 6 0x1dc42086b480ef159c0a886a30a9e1ae4122809502e2050c07c85dd0a0a14342bb832b0be617bc1ce807703ba043a07cc0f90d620fe416c8a250d59050e07c86b102a61ab41bc82e7075a0544351854f048a159c54685dd09be2a0207cc1510d46153c04a8171048a14241d186ad0ace16aa04ac1510d46153c12286b90ace050c35682d902a60e8c2cb809512d2040424f85430aed02560a886a30a9e09140a186ad0746054c25082d9036a1ae435885e915620bdc1c382db0482131c2bb834906c20dcc07c86fb04de02541de414382a21a8c2a786b9048a159c16d818d0d360bcc13285dd111a1ac408085070aee0cac2f985ef03ba12140a1814b069a122c1d2843706ea08ac3d9418d871a1b8a0a8c567031a054c35685750d6200340a885ab8bba169e1fc827e82a3169c2ba86b104be1a84104818d02a61ab4060826b0d3609a40b883ad09be141c280857707c61784025804502a1169e2ba86b104d205c411d869f005616920a8c3790cb61a940a582fb067213541d48109093a054414783530d3d15d61e2818d02a62234356418d84d205c42b389df0d3e07b401584bf0d6213c4567819f092a12640bd830908ee063429a438f871e1542256c6150d7103be25980ef095913ae43d86a2894723ac08484a288d715d445543178f26032439942cd86b20c7c48f426184da05c20b9c17302e100861308170802f29c41664003800607a415f81cd12c5000e0f48907000620ec0644003857e0b140948021087218a40018515142e29c400b8155062e0b3627585a7059a11d218bc4390c52001c18b84791045005e06085a9041216aa001c0210006000400b882314e211aa2d5c95d08d516560f689628b07061c2adc269159e05c2217c55b063e10ba2adc9b705e61b2226ac47f09a9119622180ff08c9103e038840e8a27082c1478836874f256c1e243238b0612cc258851113662bea186c18706190466191832d020209ac1d340898b020bec2d5405b84760a942c285ed00b60bf4196848503b21fdc11780890175016e152805b0232057e0af89c687830d3424583c081df11fc07744c78a7a08ac294425b84b605c20e2c053028a071215ac171051e144a0eac5050976131c2f781d5065e0ad2298c4f104c7098c0b8426784ce05c2295c269156205c2250c56b02a6166a1e2c26902e10dfe1bf855107d60f12053c2fb078a0eac1bf80a708d905de1d185b90b7605dc12241ab839a06aa0a8c5af049e0834124414382860542244c42704d61cba0c6c2db0319109e135805c87e705ec0b243dd86de14ea08ac3f3022a0bf20c4c7a503120a0457d43718506089209ec13d06e10eee24482170ac90a260068288873f084c1dd4171908205c21b4c9a502a90a262b6828884e30d3c13842af8916130a0b8c3dd06d21bc40b8839f055e29b4373439f86d214c2061c43101850abe1cf82af07ba00fc0b8836b07a22922157c6ef0ad603041ee848b069a260c16d8207055d0f66245852a873f22741ee436987ba0e7c36e80c9048a1bcc0b889b106d10e7e13586bb07ba1edc0b8c6ef07b2128416d8171029608ec2c641718dde16f41cf86ef0b661bc425084bf02e10e7e37783d90b661bc42b383dd0b2a156c00685b90b761bac372831f12f61b9c0a9839f0b360d1421345958dde16cc378856707ba17741d183f913ca1b9a250c6ef0b661bc42b38595075a054c37383790942204437785b30de216540a986e7001a1bac4b087f889431bbc2ca81530dce128446086ea89431bbc2e683d90b661bc42b382b90942260a2e6c6ef0b2a054c3738a5507b916561ec86ef0b661bc42b389df0b2916ce2d986ef0b9a0f742ec86eb12f61ef437345d98b9a16cc42a86ee8b9b16cc37783d907ba0eb40a986e70b9a052c17d803f0c3a1b642c083790dbe198c475809d014e207436d86a7072611fc20984010736067a2e6c6ef0b7b054c373837907ba2c2c37545b38dde0f6411d86d907ba14fc04386ea8b2b1b6430e83dc8a7f18742d244c18ad6054c2cb44338ad610ae0a989de87b30f641ee412d877e0bec10283a9078a113c053812c88470f0c1b589630fa6117a1eec3dd0dce14fc21183c30981108e21586d90d3a108c36e85b30a7e1bbc21983dd0dce102c2ca86c501e2272c36d44c187ba2204373442387ba1b9c34e86ef08660de411f85b312560eb421586d90a7e13042ca8422898308fc078826b12560eb437386bb08160bec0c38663098116ce215853f0866032436e86d904be278c36d442b8a7e1bbc219856707ba1b9c34e81ef075a0dac21580c908821b7422f840b04d61aea215c3dd0dce1a74377823d086614fc215814b0ace07bc4b08379075a0e442cac4330de61bbc2b383f902e2202a215c42b0de619042ca45ab90fa0ce22cac3390876044c2f780990db914fe37784330ace0f7437385950de6190429f86eb12a605c42ee808506b20c7c372453f87ba1b9c34e86ef036610cc379892b047e1b742b384250db214fc07845958d3a1bbc0d984330192287c36e455f891e2732219c4330a6314c437544338d3a1bbc21981b30ad2157c36e858f847e166a2bcc1870c9d157e377869d086606cc25f856907ba1b9c06486f3084a1b6429fc53f0c2d10ce34e86ef0a621bac2af848b086608fc11e86dd0b961b62219c3dd0dce1bbc29886eb0abe))) (q (ReplayFast.packedGroup 6 0x8f41178213100905c60b888410f3905c60a8801f0e76099c432879f09ea1cec3d58a9c82bb07b440741518e1a21043ce81510f3e057439d83c5047624ac4c286b903660f6c442878082bb1e740fa82b90f3e159c3ea86b9050a07ba0a8c70d10821e7406087570d2e021c3c9856902a2104420b878102a605c40fa806108ae24cc16289e701fe1ae40aa823d02b905c64ef873a82a31c34420879d010e1e4c06087570d2e17540a882b903ea018422b8933058a279c07f86b902aa08f4142815d83960734290819d0a720c14259415190821e7427a873b04b6200c086413781fe055208cc41710b504261db86fe81af07b406b40f584c2007a077c137003d038616d83710b19030e0f2818a80d3081420d83350705016e084849c803f12d40a886d5003e1b5c02d858701921b0406185190b2a0f1202dc1510daa161c00f86d701921b04061857b0ace016c0d989df0af21af202dc69b02a21b542c380f5003f030c0a886d5003e24ac02d81b30d3622740ae86c080b7054436a801f1256030c2c3806915de016c2064069803e054436a8a23018627341c680ef0d82046417d806901c2160c35e406982a21b5400f892b075a16dc0618511090a0a9c03440ef871a0dac0a886d5003e24ac1d685b70186159c361865f03ea151c17d833905ee10ec2f7851103ba293c07785e7090a0cc411385dc8187054436a8567003e052c2cd86cf01861b2c0f386d712f61a6c0d9817116b61b020f3c58701921b040b8c1510daa159c00f814b0d9e030c365859b12f61a6c1d381b28187007c0a886d50b0e1efc34d80c301eb1b5c0648985078a1b02061c01f02961b3c3df80c30942054436a85670b3203d420640c38d7a1a6c00f86c312f61b2c06184a082a317240a883d10d9d05460a881e70dae05c42b4801f09a2045a0f3c01f02e215a408b836b02a2161c32f859b075a2bbc204845f0876079c2c2830d0d79079e2c381710ad2007c2cd8aef022e0544361865f03ce1b020b8c69b08621a6c0a88569003e05c42cd815d00b71a6c00f849b00b603820aec3ad0182007c25086cb09360bec47582a5013a05720b8c69b02a215a400f86d70b36030400f83ad09360bec1a941518296007e18a823f0d8207d411e86bd003e05440b886cf04a614c447442538e2e04320b8c315047e1b0411e80850d79054618a823f0d8208f435e83d10d9e02162e585a4803f0c5411f86c1047a1af40d9801f07a211cc367401f862a161c11f86c101921b5c11e86bd0b92159c2db801f0bba0d6421780850b9614f2042c315047e1b0411e86bd0b0e032436b85670b6e007c2ee83590b9210bc04282630b9605c2042c5cb0109007e2c38315047e1b0406486d70b6e06cc2ed801f065617cc2f7839d03ba107a00fc315047e007c1a58346803f161c18a823f0d82032436b85b70bb606cc0fa823d0d7a0544364834906c2212c0ab841f003e12f42f841518b0e0c5411f86c101921b5c2db81f5047a1af426b82b11096094c16d81510a510c5634d8315047610c644e86c0881b1a6c4c386c087a3021c36a43158d3612b435e840d0481030e1e8836b007e0c540cd819f05d607dc061440d807e1b3c218840d0da912b625685a4894726141e2443194f20f121a3c34704e61b22206c4ed1136066c0fb8499007e1b0c177c2eb08620bba1fec40911d909c6196838b04e10dc630e870c816302c41b840178a2a005a16bc9730f25085606081bf133e241c40187ab089610341fe844d099e11fc45b418f83d2000c0cf40cf819e0d820afc3b106f20bec060863105ae11fc251833882bb271c11a815d0aba27e20aec2a502bd003e0078215031d01a62f9843b00d10386152815d01c10046009801089d715b4283831f10150756275869a802300440ea44c78e16187435b44ad89361a6a0eac89d0cb105c60ea8170836b06d42f44085836a0212065c1b501950f560da8aa285cb06d417243cd8a0605c21e3c1b5167d0ef60da863a83ff06d40ff4387836a27821bac1b5136100ce019817083f707ec0b843478a0a05c2161c1b50a1d08060da820084e714340b84179836a05e2137c1b504e507f62848170838307040b841bd837a05c20f5c1fd02e100e601c81ea84db0f5440f426983ba1212115cab902e108a60d9803b068e0e720a8c17b01e607640e9819104ee09e456d800f11aa1c82089c10b11b9026613c882e803301dc0a886b50132159c00c823b06d60f1c3588269031a05c207ac5b702260a943fd84b715590066351807702a21ad404c822910f607d42a785670d4a1a6c13286a10456137c07a83cd0a021414358801902e103d62e480f504da047c43981708457091435c85dd04da02141e6422984de054435a854f048a1ae404c807710f61a6c11584350d6204041a6848b12d215dc16d87d1045210da137c1f500ee054435a809902961ac450b822b83ea1a9434d826504da1a840b884f1003102660a886b5045608ec351854f0d7201dc1378099056109be0a886b5047619e4351422b82a21ad42b380770b360eb411586b1001a09bc35181f5095a0dd4158827705861a6c13687a102e10dd604c807686e7076c0c942f791fe0ac2137c07715761ae402d87fa8457054435a85670abe16620c6c4f11229054641d80768287072c0aa410f8416154207cc32b022502561aa836080ef) (q (ReplayFast.packedGroup 6 0x11b208dc22d0efa22743568779023602c4125877e8163030439f81dd0e02081c0fa83410162074c0cf80af0a59046e3be854f009e094c3bf814b0b6e0ac42f7811b084207042ee42538ef2092e463884c845b22743568779045a1dfc463822d109a1dfa116c2770efa153c02785b70ace17cc130843b003e08b409a82630e4209e438081ef075a28da116c77d03ba1c0413c82630e41037606e807e84530ccc19b8498841f0e5423685fd0352083c4bf4219857a0e1c370421788ea078c23641c581e61372025c1bb0372012c1f341278352049a06ac3a30a0e140406a41c38a921ce20d6c701151e1a7a06fc5a50d5a04643584041849a093c0d680df008106360d281a90a5d05de4318700827f0b6414a41318b1201da093c24d049e068c23340d585b20b742b784fc80e30d6414a8863123d015e35b81f10d4a0afc16280ff09ea295c2ea836313e2092c22a84090c4204fc038853a8063086410b80d50cae155c018856300ae218c33040d58432085c01882110caa03b405f825d0ca607d406a80870c7a164c49982c50b4a09544ff40318432085c12e8653042e08640938657119a157409881f500621024499813984ee108a098c21704320352093c21707c2233206ac2650ce5015e17c82dd00ad033e0648736817b2b54424408d8ace161c06481b30b360f7c11f857f040e1c9c173888d04c61c842d7828f04c2007c24b885d0a26093c44784e108fa06b406f84ef00830c6c3164031808223040184075829a007a018c04100620a140d9826b008200c40d9838d009e01d401881b305ae010203acabb052d015612d82670e42243c00f4031808202f402785a30b920e342c380c90262015418b8569091617fc3e6801f00ea0f341ec8173011a00c203ac34d06420bd202ac131009e02f406785a300820e3411f8159052e166c2aa855702720144093805505b605dc228832d07de114c1b0846900ea01e411680d482ef29141ce413982b2168c2c387050f9a007c09c843b073a0fe4476826682730ee41934131809e04c42c380c90e6608fc4e6859e826301041d8813082670c9c00f41318ad2163c0278587019215ec17d80e10dee08f41a940e18af623ea067c04f0082297c05ec0bd0b0e220c02780c9019e0c5c00e859a819f287c05ec587110601041c6804f01921ce43c882970af6277c2bc870a8083071404980bd019e013c0e283db0b0e032439c8041003e1d4c34980c1076e04ca067c1c50f7e038424780c1038a0f6c0278587019208f411f87270cde1bdc0c68131019e137c09c848906ea007c2eb81c3159e067c06b88a7111613841bb818306060c2c38840cf85b20e8c0bb88ad068a033a0c6c04f0b0e0324070823f047a1bdc1b58229031a098a070c1c507b6038411f892b038a0f6c05e80e1008208fc027879115761482114c9e30e1d071605e814b009e161c064872f047e1dfc0e282970b3606cc1e2895b0ef107162c380c90e5e030455d82fb0366277c47d87008297159c2b5877e817b013c05e83db03662aec14b87791402013a05ec04f0b0e032405e872f009e161c064814b14021cca0a5c04f0b0e03242e485ff1201038602785870192017205ec0e10182013c2d18041017a12fc58940bd847e167c4e6856913be15e43804041847e1f040ac808f0082035405e8053038a08a2020c04100a601d41b0803b06ae1142070c04f01c2013c12985870e420324397823f1576052c46387aa84a7161c064872f029e096a070c8e308220792062c02d00ad026621a88bd003d017e2cb849f0a85013e420879d01321e0402f80e1075a0f6c35c80c50f3e013c05482531422007a129c04f084e09944598724818b013c3ab869701520dac1038165112a031452b866b0d56072c232846c81c321043ce80990f0215ac027821d04a6038415c828681c3094c35c88410f3a013c10e8b250f3e021c070879284a702643c081e500be02643c0887b10821e743f7873a80bf21043ce80990f0215ac0a9859704a6013c17787ef0e76172c02f42ef81321e0412986b905de1ae430e804e85df21043ce8153009e1d5c25f8793007e067c0fb819b05de28c2129c8410f3a1e7c129873b0fde0f144c286b884a721043ce8153009e11cc3c9884107ca1e7204cc8410f3a094c35c82f7036602643cf85670b3608fc39d8335062a1e4a19ac8410f3a06cc2b3859b047e1cec02785cb01e10c560fa804f0eae1a5c1738497106a11f423d819f111e223401b84ef0a620984392801f049220c204cc2530d7221043ce82f70366026439d823f0b3615a453087928583099c00f409985ee094c02787570d2e02640fcc5930576048c14182c08133007c027809903f20a0c07e834081330ae402782c5058207c404c85f883f3013c2c9801f05721a5c0fc8627057e14ec04c84f50bf10c3618e819e85ef284c3cf826b0e7607d450b801f04c221043ce804f043a22342e585a50f2509ae1358885003d094e129801f113a1cec59388410f3a013c10e85a5030e2b3c1334253913a1cec54784a30f3d089e2768118840b008400f41e784ba007a0f2c093003d07762b38424839b099400f417184d6007a0a8c1b31255013e0b8804f113a1ae2027c151039a013c3c9801f02e62012027c151039a007c130804e839b05440b8870d003e07a406087a104ee06642c5817b0f3a) (ReplayFast.packedGroup 6 0x67421286a3079623dc39c419d94261ce20cbc2fb02d2142c44f418f879600fc4dd886e81e3090c52b8539030a0dbc236409781e21a8c046873309160d3416d803f012d03c604680f10e65023604683c310ed02360468a610e7106261a781350a4d02364bd86a30ace023412282e7092e152c4478813072d05be027826902a102c617d8169016104562a9811502a103b6076827482c303b41a540e981da03a2073c0ed01cd03ae07680ea803f0bcc00f415f86b6007a027c5ef009d05462f9804e829b17c4027414b8bea013a09cc32f009d04d625d804e825f0ab4027412d8552013a08dc2a7009d0456159804e820312f402740fb853e013a07cc2a5009d0396155804e81c7170402740d58b7e013a062c5c3009d029e1b680a68163160409640ad8afa0d4a035c89d00d5027e2c0837e8133087429f409381460e02045c20b0295022600680d4810b0f1403340718b8e1eea018c5b9006101be11c82a280cf04fc397405f847e054202bc2d900e100c628087fc802f164c44e81f10f4206ec162828300ce005c27f4027840e030413c85a9100620c43d5822507d213cc0714021882e200416881f88023009c042889d0b0e01bc0278057004e017c0088021047a07240188807055615a404483db01260d34138872901160862049c5c30a4a0964072811502de0dcc2fb408980ae00442b481ee8023015c049805f0022009c01080018162022410380c1109e0002044c3fd0e15017e00880890d261d4c16d805700be07d401383b706d628e44748511099e0f0419c8a490a360bec221843d007a0cec23640898b0e1c84044802715da02c2044c09300ad017e049813e8007000c0cb402780be015c0d984bf0ad2109400880270b961c2a013c89d0b0e01bc02784250b86009c123808901320812013c027004a0c8c333409983ea22742c3806f009e03044998457058a09dc07f85f10a2214e404c818709660c140ce409982aa0bec2854089857209d427a81f10366053404f892f06c1017e2c3856900ae109439081b3097e017c4e586f880bf15a42c380570366109400884bf00be024c00f87210b961c2c333806080bf161c39080b100be272c385405f8b0e1c8444e806f0b52057a02bc1f500ae0b6c245834d111210da02bc587113a1a9400886b70cb6015c3908061003e08242d489eb00be07d40608089016203ec4cf82c5063a189c0ce8539095612a4187838f062502262b4815305f205cc0624057913a161c037804f00be0ae40fa80110d6e022402b84f5027e128412089491569022644e858700de013c02f82b900221adc2b480890132054c0974099913a07d42c3806f009e1a9432d811b0d3e06240c38617058a067414182bb04a902262b4834d097e054c2d28729011606f4370405f80be2274008818f0d6d017e44e82b903aa00842c38721113a004435b85a90ba20dac0fa86a50cb615a4162821508b20aba008c89d0b0e004402f865b00ee006434f800104c609843908b09003d017e44e858700de013c2b4805f03ba06cc04c8089003d026627585b705e605340808265073a0cac10d408980be22742c3806f03ba013c00880f1016216dc2b4808903fa16aa044c02303ea22742c3806f009e03044258acf01ae067c37c8185007a00dc19c83b105f602244ce816911d602b414d405f80be021643d801e80bf22742c3806f009e00441db80b10b6e030413282610e4207c44aa82d30f4204a409c4011913a161c037804f0b6e15a40b0801104c207f400f85dd07f204d407c4011913a161c037804f00220f6c25f87c100be05844b4838d0b92172c4b2887b0ed20402008c05f113a161c037804f02c225a400880990201017e44e858700de15a4485805f07b60064042869e82c316dc2b480770746054c02f80d48093139c5038048825f170c2b5859b048200841558ab50be6075c101812e827b0cac02740f9876e2282024c4f90cd6085a00dc0ed0696013c00285c90c8203e4446827f0f1e220c1fc8a870bb90016076826e80031e8413c81f1027e001c09e82c505020a0c48380170896074c064800105020a0c48381f1142e0b14225843903a618a441180050092006c1cc839708ba0dec0e0851e800b10e4314882303b211e418c81ae80030a04141820703e2285c060800103b2069c0b08379075e15441c8800505fd07660dc81b709ee11e20e9c4c508b60706272853709a606e209ec7a104f21c840f88a17003e09941fe87528047008c01281650ccd001e1f0813e800b001c00283eb0b6a111c22a84070279052e13c8222825306fc48381f1057e09ec22583fb080e13142728128827f02c4420877c816302c44c6411b8b862ad40eb84d90dc2121454b81d9044102c608d80b101e215a421285cb0e01046e058856903ea046c245836b076e130a08dc11b10f624a400f85870e7e19fc10a822a82370ae42a7811b009e1dfc1ea87a104ee28a41584129858a04a4483899f123a11b208dc4f505720f5447440b1823602c44c286ac81631de4420877d027e052c2a7804f023613c40e082b104ee02c20a5c11b07661de209fc779010e1dfa08dc8410efa2274356854f009e046c129877f029616dc130801f03a6137c2ee887b036604fc40d89cd0975074e288877d15560706288854f009e06cc40d89cd03ea12f425d841f027e1f3c1b040ad815a)))) (q (q (ReplayFast.packedGroup 6 0x3a204dc11b037901f6435808a80d301943cd806900fa026c57c808b0f62022c3a7885b080a10644e084e1089e189401f889b0186066a051c139023901f6032808d0d6a056404d870901f208e40968033027202dc03e81ae813701a4032879b011613b404587b114621254270885b138211dc202868f0116132c16d84c9086e02bc1f9406580ca0234219809b0e161fbc19280be81370194034808b10d60234219809b0116008c2768a31092a138442d89c10a9a152c12d84050e42132405180db00fd026e046808b08661fbc15c869f0d4a196c10384ed10b612642028419092a1384175854b0a3a113c057807f0c5e0d040b280db020a060c14c406580d201943cd877d082e0672032c0bd00d2022c08480690162037c04584fb011a046435687010472109403280f90aae154c117814d0462075400284b703ae026a06fc985043a022c27d808d0f62037c0ac823f0366045c2a988f1000a0fe407d8361037a01e416740b180d202c405ec9970efd02c6046808b017a02c4084c4ed044e28c442d84e11382101433f83bf007e12bc26440b1844e1ab438081590472109409680b1006502f610e808b0046081c04684ed092a216c24c849309c227040f9825b0a96101439082eb09920924057807e80d30424045806910d61e6a034c08d017a04243f7808b130a01a209fc101029901a6060838d0d6e1a942788068817b042404580bd022b22343bf40bd811613ec06080bd0e7e01a642d81ed0932067c185830309d201a205ec4fb111d01ce03980bc82130b04046406b81821f0c03540b182720452046c08b010602340438108811b2104041808b027e0244058808c81bb15bc2b5879a816307d406e81a10f8202c43cd41a183ea1c2c058c2450746137c49980b10a6503760fa80c1043a172c10382bf05020a0c0118199033e138422b844b043e194429185330a7213bc1848835092e25742a5846d01ba14b20ceca25011504fe033812f9182022a04bc0c5012e03940e98258811b21040464109913a02fe03b86b6811b023407e80bf113a01da05fc0fd0116227404386b6811b02fc431808c817f03f405f81f5033e066449982c50396095207ec01d0e6d025e0628096816309dc0ce4091810e022e0458791016204243c780fd01210426045879101620244208810911de1ac2084c09101161e44058841102121fbc491877882131ccc048887b016103f620883cf11bd0246048854f0e6604bc35880fd021202c40458791047612845478778825f024409f808b0f2202c4048854f0e66168c0d04109821204bc04841098e0a071c084826d0d610426382808b0f22024408480b104b61c7440183f90b461f343bc82dd05721fa41ce81d988760ee20e3c09102121e3c15a81c7032a1ac20e3c08b0f2202442d180b103431fbc3e68778827f20fc3c7410981161e44060873307420322048c13f02f2024408484330ef20de4058808b0f22105c11d80f905720e4c1d683b513be1ac42ab87e915ba04b405b803281231c140d0810901161e4404884f503da27ac42885a10e3a2524100409181161e4405887050212071c3588a5709221d1c1af844f0c9a113434380c1151e1de426089cd04b61c7442e80a50a460e6c048844a838f02c404587910fde096c3bc890f0e39042639981c7027e2274358808b0f2202c411e81b3084a1f042cf85570aa61de420b8933100609dc38e814d02a208c41178139027a02d408484b6838f1ccc058808b0f221d1c34381f90e09068640b878e827f21043c7412f8116053c3c840fd90a61e3a058c17901fa227435881e501fa02c40458791027e102410288030e3902c607e889d0d62079407e80b110c604fa07ec2c10e6502c63c782050e3a0b0439980c9113a1ac40d9808b0f221d1c33c80270e0a07bc11e85570aa6167c11785e50299022e0ec87330162153c045824506d607c43d08277033a14e2058c84103b21ccc04581f1113a1ac4343878f03ba1c14058871d04f224841a0819f101200f407e816109fd02c62e481d90e66153c44e86b10f1e07743828883011607fc0d981f1048a172c567817b031202c42ee84df058606e41a481a106c2107c097810103bd022e42080f503b21ccc43d878f0b920764399854f1106091444e86b1018210940d9870503ea098c38e808b139620240bd811f031202c42ee839d04e604f42a040b186b20c7c2a04093877e0bec060809306f20e4c20184150162071c14d82e90fe9080607d814c83b30f140f681d911361ac20ecc0c10b1617243c78883047e1fbc08b826b0ef1075609e81ae83a70ef411741c981f20532084c1d70211071626d8722838304d406a81c508d106f60a682cf02020802028ca9f00a104b607c82ce823704b408d8014835f03e40a8416d891a05b20d3c8850ef9063e2aa843681070074041416f85f60efc188410b827a05ba078c5a30a32266c49d810b073603c2084c0e904b1025e072814c811b0794033401d879202343998569031e007404b81170d460f2c1e38379001a07f440840978786025c06087270cde0ce408482e3032d0676288814c831f063c37b8097030e030430b827705f60ce407084b3029710ec288814a831f02343998569033a109435183cb0e72025c06087270cde21bc0c781a70826100417d833902d2142c20784490939069e04687330ad2) (q (ReplayFast.packedGroup 6 0x4e4172801506520252044c029107605743cd407183ca008a014c841005100be023838500e20224017408f827a0d5c1ce405980b2033c06f80b280b303240118239107e1e6c02c808f060e020614e851680b320fc014c0d30047008c06e8029011a0162014c0910047210435a89850046029406d80f90d6a03540208069123e2b04043803f005202044dc40d58d6a021c06a402d810e00b2011c0230e9e15cc2c486a480470294011801901d2128c06740e9814a008c0c08018804721043cd814f10821ad41df88410d6a1e6c067868f0182021c12d872100462b0a073c8410859037e2b9806e81bb004400e40a5814a210438440a5902e029206dc8b90d6903563db8ac281930324420879a8193032441f814f01a7021c3ba40c9907e1c24052c3250d6902262e380a480030224000403180620002008c0110001030e0fe8000817b1c6400040b1873e0002052c3bb00010286144800081330264000400d801a000204ec34d000102462d28000811b122c00040098012220a045c60d0001021e0b98000810b2a1c000407d8012120a03dc501000101e6283800080ef12940004063890e0002028c56d000101262b48000808f15c4000404181c60752011c29110061eac248841909c6008a004c48f000321040bc800100de0f14000884100de022c020812f0012014402384ed0091014602087b70011010600080510081017e38087090fde1a7a023c77f0d6e1fbc3cd400982f20024097805f025e094c004c00100120106420806e804726d44c9846c801300243f781791082024455f40098116021c0bc8841157e037421582c1017e0304420817900022d24103802300c61c841fa808b09c200042d780c102f20a3c3f287550a262174050817f0012010427782f103e608a4023834280e707dc1ee406f819203f2031c17904b5017e042877e80a305e4160403581960b3a012c23f022d004e12f839d03b21c82003c5af021d000601280070002004c01a841104b6200c5394025804a014202bc34f026a10fa028c05700a20004009879b0fde1adc3db803480af00d402880570efd014600383c5000100d600382c10001001e00380259076004a003c013000e017c01280350b8a00e63db86b6806b022c00080130fde21d42e2877e804b0914003808b0182014400984f103da216406b88a7037606e4022803914e608240d281a9034625745678495004a152c01a80b104920d740c581070c4a01fc2fd405f800e017c3cd8013082223c4045405f811607b427882450d1e1d3c0038013114e00e45398209016209dc0a6851106d614d201cc25f000100d627884950a962b3c0c184e903da26f410381bb008a035c45388590162092413b828d02a2083c21d83ff07d9001e000813301160144003805f118607b427880c10d6e27040dd81b9067a067c56780350072068c07b804d014a21c202fc0070116000402f87ef03ce1c8427887ab0229017e0008133000e1e6c045801315d21f2202bc08b10ea004a024c41110b5001e0b8800182f2000404180f510f6004a000c001113a020a000c0830002024400986b710f60792000c0830026001c000808300ce004c04580c1010e070c34987530f3608f40fa8049021a06644998907133e06fc0bd8277087208d4176809d087a0ada024c79b047a239c2ce40018116004c04180070092004c0338083000224ca024c79b0e121d3c34789070091000602b81f50002285c1024057821a2bb40e240519562022a009c05100be0304098808d02b2022c028808d002601bc0968245035e04e40e481d1002a01e402f85870a22018c2c883ad06c2015c034846b06021fe202fc08d00a2091403781af02720724031825f02e20f14009805f059205ec0ed83d703c2066202fc245035e04e40e48159025a074400a807900be0b7416c836080bf017c00d406f811a014412280630116097c1e2806f00e60e8c16c856f036a01dc0a48ab1027d01de122807c80e701cc046805100de161c12f817114e601ec1e24073811a01441228063002601dc0ac82cf017a0b741d182d900e620b41b040bd811a004c031805100ee0564167806f011609141e280d30a56026a037c051011a0f1403780bd00c72104046811b00c603e413b805104be05c41e280c3011a03e413b801300a2022c250805f00ee06544bd870081a7014403b808d02b6004c0bb8073075a207a061c08b14e61d3c34786f5016101f6558859100d20eb410d834906c1004e028808d002608e403b898500f901ee04588530e9e1a3c3be81ed09e20ed44d0846e8037006c3be401380fa0144009806f930a01da009c05100de09140a8808b00a202340378245029a097c165813d027202f4060815900be01f455880690202015c00a84cb05b601ec0c7819100260d543e3836080f7177410d835106aa01ec069836080af0c7c02b40bd811a0564028805f00fa0914045870903da212c0348151029a0b3409c813d0202247c00a835506c20b7412b407d80a20f14046406f858e0232032c0e306ae0e141c480e707ed0146028885300c90146045823300fa023404880bf0e16056407c8239059e07ac01981fb00a202dc037819304262b72058c4f110b2093406b812680fb205c032406981aa04d40a6406580d2019403e879a812f056411c80f9059e001406580c50422207404b81d5016a) (ReplayFast.packedGroup 6 0x79c428810c802b001c0098049083a008c00a8017029e02fa00bc985002b008c00a82c1002e02fc4ec86ac802f001c00982c1002a0f1402480170efe25044bc84c6802f004c00a82c101820124547867f00621c044ef83ad004100560038013004601242c3838d08560054019805e802b001c0098023009210ac1e284c7000e030401f80990cce1be417d83bf02d216b4524836701e1004e003802710821d3c060802f006a00f4150801505f61e6c00b82c103ce079427a87210efa13541d8801315cd00f601a802f1082009c01e802b0e1100f601e83c50f36034c0b3877c807b001c060874f02e21e6c16084f503ca1df417d83b103ce1c842d484d50ba6004e200841308aa19140098a2c806b001c013802f10821d3c34786b5006a01041508037130a02f412d8721041200f4049877c807b001c01f80c10e9e1a3c02382fb077e031c090812b02d2142c081816f08960d9c170844d00ee11dc04f4037930a0b0201ac8410d6a1c240178007077e0bec05480c1068209dc2d8814b075500be0038841004e00bc01a8239007a010c01b800d00a200043ba83850161010e0a7879a807b034c0038239006f1df417d83b1015900d642080070e1200ce17d80e0805f210435a802f09461e6a017c841000e14642d186b5007e03043a7868f0bc60bec1df802f020500c600385190e5900560038159047204b40208051001a00a401681c900160054253402d85ba00b2002c00d10560012010c007007e146419f82fb02060084017ca4f02d2142c222402780462104013800d078a0edc0158709035e072421d8511004100ae0158006804f21043cd80270b8a1e6c013825b0ec9009e3cd82c103ce145a011cabb000d00860a080068037051401a401782b208e407c8097008204b412d81fb03d600cc05c8016801715642b0806305bd001e0058007011a01244bc80dc802b135c045400b8122001e00388410016005400680210046007c01380cf003600a4072806902a204f448f40279082008400a8023000e002c00f81ed001a01443a7868f04be1c8400d8209004e177426f80850bc2229c1f1804502d60a4c02540279082002c2d3877c803f07b4006805102e2007c06780db00ea177426f8085027a013c48183a48047008442080230e6e22f4010884100461cdc0f4800b0efa1d3c34780270e421e8413d827d11d2241c09484e505a9009e0e6801480472104010801500161df43a7868f03da097c39082090046102c1e189a1107a1ee41c9839901ae152c174818d037206dc12884e50086036412482d502fa058a011c1710029008600a800d00a2002c420877d018616aa00ac841000e1a3c10e879b002a0084067873709ea214443987a1159e01cc07f8142804321043cd8015000e020442080150042039a00ac8410f36001c005877d0d1e087400a8023019e1cdc0fa82c5126603fc013841708ae200c1b44027908207d4162889d040a1c844cf830c804721043cd800b00aa1df200bc0eb002d00860448006802f02dc0514013903223aa003c0230026001c0148841002e00bc48f40178046001c0098359027a0294006804f0202107c1d283650a2201442ee80c309be00c2009c00b10821df400987370f361c2434780211082004c39b879b0e121d3c34780270e42081427a80168027002c420877d0f36059c00988410e12081c003800b0efa1d3c34782c109ea07b456789bd033e06ec0bd8183006e00f40c4891f066203dc026860b0bfa0df4055807f020a0d02009c0230026056400380e3027a057c02783a50a220d9416084f5006307b429a40139082002c3be86b5151e210435a800b0efa1c240f3806b0e41001e42087090e9e1a3c01180cf00620f140b88029040e001c48f825f099a1c8414785af03da156c0bf824f033e035c01b8248800f21040678031078a002c3be87090e9e0f8c12f872106f20ec44d1828f0afe004c003403190821e6c2d1800b0efa1c243a7820700621c8414787cd10061004209817480632104005877d019e059c0f3402f80b2062425c813500ae03cc0184029801a014403c828a8047005441d870900161df43a783c306d6008c20583d30e6e0f140f681990f72067c2968113024a1182011c83b0e1200540e6872102e21cdc13c87a101e9004e289820d0352004a00ac00b10761df4509879a802701f4214400b8046002c3f780dc8017008c00a80130016000442080130052014c39b887b00e100a61b583b7088200a41fc845e8053210400a800d0026011c00580850bb9004e00a8023013a00a416e802f0046005401482d905ba210438480cf02b2004a014c841002a003402380610052021416d8059101a1772014c061002a0dac01482db03da242c1c28015108200340118047013a137c3ba816d11a211a2030c841002a033c068870880a700540058029001a008c11c81af05fa0444029809a8017003402383850276002c050402f8002023c09e802f028e019403a4059813a01ec0e0402d811e000200ac095002a008c07681e4802b025400a8059005a020c03888410d1e1d3c3cd80610e4100b6023809d042203140168564812b005402c80f900462104044c239158206c200ac0150052008c00281e4802b02240148059002a020c420868f0e9e1e6c38484f503f2005a00ac09d00460b7401780c502b203ec0348151027e))) (q (ReplayFast.packedGroup 5 0x7d4001821d01821a3c4998457058a03fc00a80308007210400b80f50f36081439085a90412009c01180371082001400e8023004e000406080170e9e00b4015855100760ea4017805a8003004c42080250e42005c000874f0d1e241c01c8019037e267c01a40019082005c00080f500050096420801700020734001c8410026001400b8007043a1a3c3cd80410e4201141028003004a1e844398907026d011642080050026005c003868f008208744d68a17120e078c3a48154800f004c4208017000e1c22001c01303d2000a002c8410009006e00d88ec808703fc00a401982520062020caed00310016002806e800300040d3403f800a058201ec27f0031001e2e580068077001c19c80188073135400340378726006201ac2d5003100ce487801880631f3400c402f88fe001a016c413003100ae2008018804f0de400c4025830a001a008c0b50021008e1d88018804300041c5401d85f6001a00dc4170033000400280668003006c002884100de0064000401b800a0044003801710821cdc3a7868f00de1e6c0f2877503f207d422b8933058a021c09184f5159e1eac0c28154800300a4008801905b20004016813d02ae0fc200cc005002e20ec39b8019117a004400b883b01a500660f28010802f001406e4015800e15142d481ab02a900460038833000a004c00880da8027004c0038005003a1cdc42f80668027001402e400f800e0cb408540058026012400780050046005c2158979002a02fc4c283c5155d00560098049002e003c0028023085600540b386ac802b004c00a8049002e277c1d6823b007e031c08f8b030259005e0038013000a008c00b80bf0946131a00bc0070026001401180c105f6005c352865b0d3e00ac0c3825b021a118c50a84b1159a02bc2408471159217f200bc0070026003c002802305f6030401f861d077e1be4063812b0a1605a40818367035a029c0a9843b000e00141df803f018e047c01d8365020500160078015002e00940028007002a008407c801304760064012801b0092277c0d781c905fa0cb424284a703b60b3c0668234804b004c00780190fde005c1e288850efd00660108017001e00e43db80188043003c00980210fde009401588850e01009600980210fde0edc00b800f078a224c3bf4021800e005c26380210789005e009800f082223b412d88cb0219003e00982c1002e008c01080070026005c01180ef0582005411d80f9025a032c16481cf001e064c05d82130461008e0248024802f004c00b80230fde0edc0b886930ea61dfc003837901820ce44d181968047005c01b81710d6d00860f6802b11361a7a00bc0130582) (q (ReplayFast.packedGroup 2 0x240038a3d02f603140728211046e0044007800b0042159200ac003003600364208013000a005c003800303d2000410e80c10d1e007c3cd84f50a7624cc439819f00da010c2e740039082005c00180150e4200cc004879b001a030c2ee83f9007900564208017002a098c3cd40159082004c0028017000e) (ReplayFast.packedGroup 0 0x1800d007e004c4208005002e00543cd80010052))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2486805 : (runProg 6 (evenMask 217) (s2486805,get4 s2486805 0) p2486805).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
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
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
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
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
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
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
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
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h26 h28 h36 h43 h56 h58 h64 h74 h82 h94 h100 h107 h123 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u18 := (R u82 Z864 82)
  have u84 := (R u20 Z970 20)
  have u90 := (R u26 Z1288 26)
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u56 (R u36 (R u20 Z2666 20) 36) 56)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u154 := (R (R (R (R u26 (R (R Z1314 u10 10) u18 18) 26) u28 28) u30 30) u58 58)
  have u206 := (R u154 Z3563 154)
  have u207 := (R u154 Z3564 154)
  have u209 := (R u154 Z3566 154)
  have u212 := (R u154 Z3568 154)
  have u215 := (R u154 Z3570 154)
  have u216 := (R u215 Z3620 215)
  have u164 := (R Z3660 u216 216)
  have u166 := (R Z3679 u216 216)
  have u170 := (R Z3715 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u176 := (R Z3764 u216 216)
  have u178 := (R Z3783 u216 216)
  have u179 := (R Z3792 u216 216)
  have u181 := (R Z3809 u216 216)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3832 u216 216)
  have u185 := (R Z3841 u216 216)
  have u210 := (R u209 Z3861 209)
  have u188 := (R Z3864 u216 216)
  have u208 := (R u207 Z3875 207)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u130 := (R Z3334 u211 211)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3454 u210 210)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3509 u208 208)
  have u150 := (R Z3530 u210 210)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have good : Claims4 f s2486805 := ⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z1231 u84 84) u120 120),Z2335,Z3324⟩,⟨(R u74 (R u65 Z415 65) 74),Z1558,(R u57 Z2503 57),Z3922⟩,⟨(R u7 Z714 7),(R u36 Z1820 36),Z2784,Z4041⟩,⟨(R u20 Z921 20),(R u57 (R u43 Z2080 43) 57),(R u57 (R u43 Z3013 43) 57),Z4139⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1361,Z2359,Z3472⟩,⟨Z496,Z1584,(R u82 Z2580 82),Z3944⟩,⟨Z759,(R u101 Z1891 101),Z2824,Z4062⟩,⟨Z1023,(R u43 Z2177 43),Z3105,Z1023⟩⟩,⟨⟨(R (R (R Z190 u66 66) u84 84) u100 100),(R (R Z1441 u84 84) u90 90),(R u43 Z2388 43),Z3746⟩,⟨(R (R (R Z569 u10 10) u28 28) u140 140),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z2645 u123 123),Z3965⟩,⟨Z782,(R u37 Z1915 37),(R u57 Z2921 57),Z4086⟩,⟨(R u94 (R u82 Z1120 82) 94),(R u43 Z2233 43),(R u121 Z3143 121),(R u94 (R u82 Z1120 82) 94)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u94 Z1534 94),(R Z2457 u176 176),Z3898⟩,⟨Z615,Z1712,(R u56 Z2754 56),Z4004⟩,⟨(R u1 Z830 1),(R u101 (R u71 Z1999 71) 101),(R u121 Z2943 121),Z4119⟩,⟨Z1182,(R (R Z2273 u100 100) u107 107),Z3229,Z1182⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u57 (R u26 Z1242 26) 57),Z2341,Z3373⟩,⟨(R u65 Z427 65),Z1563,(R u121 Z2523 121),Z3928⟩,⟨(R u7 Z723 7),(R u36 Z1831 36),Z2797,Z4047⟩,⟨Z935,(R u121 Z2109 121),(R (R (R (R Z3073 u52 52) u58 58) u64 64) u188 188),Z4151⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1369,Z2367,Z3519⟩,⟨(R u43 Z503 43),Z1589,Z2607,Z3949⟩,⟨Z768,(R u101 Z1898 101),(R Z2855 u120 120),Z4066⟩,⟨Z1032,(R (R u43 Z2194 43) u171 171),(R u57 Z3112 57),Z1032⟩⟩,⟨⟨Z266,Z1461,(R u43 Z2401 43),Z3757⟩,⟨(R u74 Z575 74),(R u94 Z1635 94),(R (R (R Z2698 u84 84) u100 100) u120 120),Z3970⟩,⟨Z794,(R u101 Z1934 101),(R u57 Z2925 57),Z4092⟩,⟨(R u7 Z1143 7),(R u36 Z2237 36),Z3158,(R u7 Z1143 7)⟩⟩,⟨⟨(R u7 Z338 7),(R u94 Z1541 94),Z2462,Z3906⟩,⟨(R Z647 u69 69),(R u36 Z1727 36),Z2760,Z4010⟩,⟨(R u82 (R u65 Z847 65) 82),(R u56 Z2025 56),(R u121 Z2974 121),Z4123⟩,⟨(R u20 Z1193 20),(R u37 Z2285 37),(R (R Z3235 u64 64) u191 191),(R u20 Z1193 20)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u121 Z1274 121),Z2345,Z3385⟩,⟨(R u74 Z473 74),Z1568,Z2547,Z3934⟩,⟨(R u71 Z740 71),(R (R (R u36 Z1842 36) u52 52) u164 164),Z2806,Z4051⟩,⟨(R Z964 u84 84),(R (R Z2138 u58 58) u170 170),(R (R (R (R (R Z3078 u28 28) u52 52) u58 58) u64 64) u188 188),Z4156⟩⟩,⟨⟨Z141,(R Z1390 u123 123),Z2371,Z3610⟩,⟨(R u43 Z512 43),Z1597,(R (R Z2618 u52 52) u179 179),Z3954⟩,⟨Z772,Z1905,(R (R (R u56 (R Z2880 u52 52) 56) u64 64) u184 184),Z4072⟩,⟨(R Z1070 u69 69),(R u43 (R u36 Z2225 36) 43),(R u57 Z3123 57),(R Z1070 u69 69)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z1472 u30 30) u157 157),(R Z2430 u107 107),Z3825⟩,⟨(R u74 Z588 74),(R u37 (R u1 Z1666 1) 37),(R u37 Z2710 37),Z3975⟩,⟨Z799,(R u101 Z1941 101),(R (R (R u57 Z2929 57) u58 58) u185 185),Z4098⟩,⟨(R u71 Z1165 71),(R u36 Z2241 36),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190),(R u71 Z1165 71)⟩⟩,⟨⟨(R u7 Z343 7),(R u94 (R Z1549 u90 90) 94),(R Z2485 u128 128),Z3910⟩,⟨Z656,Z1731,(R u56 Z2766 56),Z4015⟩,⟨(R u65 Z854 65),(R u56 Z2031 56),(R u121 Z2980 121),Z4129⟩,⟨(R u56 Z1197 56),(R u101 Z2313 101),(R (R Z3259 u123 123) u128 128),(R u56 Z1197 56)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u121 Z1280 121),Z2349,Z3425⟩,⟨(R (R u74 (R Z491 u66 66) 74) u90 90),Z1577,(R (R (R (R Z2567 u18 18) u52 52) u58 58) u178 178),Z3938⟩,⟨(R u71 Z749 71),(R u37 Z1876 37),(R u56 Z2811 56),Z4056⟩,⟨(R (R (R (R u20 (R Z992 u18 18) 20) u28 28) u52 52) u148 148),(R (R (R Z2143 u10 10) u58 58) u170 170),(R (R Z3100 u123 123) u128 128),Z4161⟩⟩,⟨⟨(R u20 Z158 20),Z1426,Z2377,Z3665⟩,⟨Z531,Z1606,Z2630,Z3959⟩,⟨Z776,(R u37 Z1910 37),(R (R (R u56 (R Z2884 u52 52) 56) u64 64) u184 184),Z4077⟩,⟨(R (R (R Z1098 u18 18) u30 30) u150 150),(R u43 Z2229 43),(R u121 Z3136 121),(R (R (R Z1098 u18 18) u30 30) u150 150)⟩⟩,⟨⟨(R u71 Z328 71),Z1499,Z2448,Z3870⟩,⟨Z602,(R u101 (R u65 Z1692 65) 101),(R u101 Z2738 101),Z4000⟩,⟨Z803,(R u37 (R u7 Z1973 7) 37),(R u121 Z2939 121),Z4102⟩,⟨(R u71 Z1172 71),Z2262,(R u94 Z3194 94),(R u71 Z1172 71)⟩⟩,⟨⟨(R u71 Z370 71),Z1554,(R u57 Z2490 57),Z3918⟩,⟨(R u94 (R u74 Z690 74) 94),Z1765,Z2770,Z4036⟩,⟨(R (R (R u82 (R Z916 u66 66) 82) u84 84) u90 90),(R u57 (R u43 Z2067 43) 57),(R u57 Z3003 57),Z4134⟩,⟨(R u56 Z1202 56),Z2329,Z3318,(R u56 Z1202 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z1234 u84 84) u120 120),Z2336,Z3325⟩,⟨(R u74 (R u65 Z418 65) 74),Z1559,Z2511,Z3925⟩,⟨(R u7 Z716 7),(R u36 Z1822 36),Z2786,Z4043⟩,⟨(R u20 Z922 20),(R u57 Z2083 57),(R u57 Z3014 57),Z4147⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z1363 u28 28) u155 155),Z2361,Z3475⟩,⟨(R u43 Z497 43),Z1585,(R u82 Z2583 82),Z3945⟩,⟨Z761,(R u101 Z1892 101),Z2832,Z4063⟩,⟨Z1025,(R u43 Z2190 43),(R u57 Z3106 57),Z1025⟩⟩,⟨⟨Z261,(R (R Z1444 u84 84) u90 90),(R u43 Z2389 43),Z3752⟩,⟨(R (R (R Z570 u10 10) u28 28) u140 140),(R (R (R Z1631 u28 28) u64 64) u160 160),(R Z2646 u123 123),Z3966⟩,⟨Z788,(R Z1931 u166 166),(R u57 Z2922 57),Z4089⟩,⟨(R u7 Z1135 7),(R u36 Z2234 36),(R u121 Z3144 121),(R u7 Z1135 7)⟩⟩,⟨⟨Z334,(R u94 Z1535 94),(R (R Z2458 u64 64) u176 176),Z3901⟩,⟨(R Z621 u5 5),(R u36 Z1723 36),(R u56 Z2755 56),Z4006⟩,⟨(R (R Z833 u18 18) u145 145),(R u101 (R u71 Z2000 71) 101),(R u121 Z2944 121),Z4120⟩,⟨(R u20 Z1187 20),Z2276,(R (R Z3232 u64 64) u191 191),(R u20 Z1187 20)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u57 Z1248 57),Z2342,Z3375⟩,⟨(R u65 Z431 65),Z1564,(R u121 Z2525 121),Z3929⟩,⟨(R u7 Z725 7),(R u36 Z1833 36),Z2798,Z4048⟩,⟨Z943,(R Z2112 u107 107),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u64 64) u188 188),Z4152⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1372,Z2368,Z3521⟩,⟨Z505,Z1592,Z2613,Z3950⟩,⟨Z769,(R u101 Z1899 101),(R Z2856 u120 120),Z4068⟩,⟨Z1041,(R (R u43 Z2195 43) u171 171),(R u57 Z3116 57),Z1041⟩⟩,⟨⟨Z267,(R (R Z1468 u30 30) u157 157),Z2406,Z3769⟩,⟨(R u74 Z576 74),(R u94 Z1643 94),(R (R (R Z2699 u84 84) u100 100) u120 120),Z3971⟩,⟨Z796,(R u101 Z1936 101),(R u57 Z2926 57),Z4093⟩,⟨(R u7 Z1146 7),(R u36 Z2238 36),Z3166,(R u7 Z1146 7)⟩⟩,⟨⟨(R u7 Z339 7),(R u94 Z1542 94),Z2468,Z3907⟩,⟨(R Z650 u69 69),(R u36 Z1728 36),Z2762,Z4011⟩,⟨(R u65 Z849 65),(R u56 (R u36 Z2028 36) 56),(R u121 Z2975 121),Z4126⟩,⟨(R u20 Z1194 20),(R u37 Z2290 37),(R (R Z3236 u64 64) u191 191),(R u20 Z1194 20)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u121 Z1276 121),Z2346,Z3386⟩,⟨(R u74 Z479 74),Z1569,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3935⟩,⟨(R u71 Z742 71),(R (R (R u36 Z1843 36) u52 52) u164 164),(R u56 Z2807 56),Z4052⟩,⟨(R Z966 u84 84),(R (R (R Z2140 u10 10) u58 58) u170 170),Z3093,Z4157⟩⟩,⟨⟨(R u36 Z154 36),(R Z1391 u123 123),Z2372,Z3613⟩,⟨Z514,Z1598,(R (R Z2619 u52 52) u179 179),Z3955⟩,⟨Z773,(R u37 Z1906 37),(R (R (R u56 (R Z2881 u52 52) 56) u64 64) u184 184),Z4073⟩,⟨(R Z1072 u69 69),(R u43 Z2226 43),(R u57 Z3124 57),(R Z1072 u69 69)⟩⟩,⟨⟨(R u71 Z320 71),(R u94 Z1474 94),(R Z2434 u107 107),Z3854⟩,⟨Z592,(R u37 (R u1 Z1672 1) 37),(R u37 Z2716 37),Z3977⟩,⟨Z800,Z1957,(R u121 Z2931 121),Z4099⟩,⟨(R u71 Z1167 71),Z2242,(R (R (R Z3183 u30 30) u58 58) u190 190),(R u71 Z1167 71)⟩⟩,⟨⟨(R u71 Z366 71),(R u94 (R Z1551 u90 90) 94),(R Z2486 u128 128),Z3912⟩,⟨Z667,Z1755,(R u56 Z2767 56),Z4016⟩,⟨(R u82 Z897 82),Z2052,(R u57 Z3000 57),Z4130⟩,⟨(R u20 Z1199 20),(R u101 Z2317 101),(R (R Z3260 u123 123) u128 128),(R u20 Z1199 20)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z1282 u90 90),Z2351,Z3443⟩,⟨(R (R u74 (R Z492 u66 66) 74) u90 90),Z1579,Z2568,Z3939⟩,⟨(R u71 Z751 71),(R u37 (R Z1888 u5 5) 37),(R u56 Z2813 56),Z4058⟩,⟨(R (R (R (R u20 (R Z994 u18 18) 20) u28 28) u52 52) u148 148),(R u74 Z2150 74),(R (R Z3101 u123 123) u128 128),Z4165⟩⟩,⟨⟨(R u36 Z159 36),Z1427,Z2382,Z3666⟩,⟨(R Z541 u107 107),Z1614,(R Z2641 u123 123),Z3961⟩,⟨Z777,(R u37 Z1911 37),(R (R (R u56 (R Z2885 u52 52) 56) u64 64) u184 184),Z4078⟩,⟨(R (R (R Z1102 u18 18) u30 30) u150 150),(R u43 Z2230 43),(R u121 Z3137 121),(R (R (R Z1102 u18 18) u30 30) u150 150)⟩⟩,⟨⟨(R u71 Z330 71),(R u94 Z1528 94),Z2450,Z3895⟩,⟨Z605,(R u101 (R u65 Z1698 65) 101),(R u101 Z2742 101),Z4001⟩,⟨Z804,(R u37 (R u7 Z1974 7) 37),(R u121 Z2940 121),Z4114⟩,⟨(R u71 Z1174 71),Z2265,(R u94 Z3204 94),(R u71 Z1174 71)⟩⟩,⟨⟨Z386,Z1555,(R u57 Z2493 57),Z3919⟩,⟨(R u7 Z707 7),(R u43 (R u36 Z1773 36) 43),Z2771,Z4037⟩,⟨Z917,(R u57 Z2070 57),(R u57 Z3010 57),Z4135⟩,⟨Z1210,Z2330,Z3319,Z1210⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z1235,Z2339,Z3328⟩,⟨(R u74 (R u65 Z421 65) 74),Z1560,(R u121 Z2516 121),Z3926⟩,⟨(R u7 Z719 7),(R u36 Z1825 36),Z2788,Z4044⟩,⟨(R u20 Z924 20),(R u121 Z2096 121),(R u57 (R u43 Z3015 43) 57),Z4148⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z1364 u28 28) u155 155),Z2365,Z3500⟩,⟨Z499,Z1586,Z2588,Z3946⟩,⟨Z762,(R u101 Z1895 101),Z2843,Z4064⟩,⟨Z1028,(R (R u43 Z2191 43) u171 171),(R u57 Z3110 57),Z1028⟩⟩,⟨⟨Z264,(R (R Z1446 u84 84) u90 90),Z2392,Z3754⟩,⟨(R (R Z571 u28 28) u140 140),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2675,Z3967⟩,⟨Z790,(R u101 Z1932 101),(R u57 Z2923 57),Z4090⟩,⟨(R u7 Z1137 7),Z2235,(R u121 Z3149 121),(R u7 Z1137 7)⟩⟩,⟨⟨(R u7 Z335 7),(R u94 Z1536 94),(R (R Z2460 u64 64) u176 176),Z3902⟩,⟨Z635,(R u36 Z1724 36),(R u56 Z2757 56),Z4007⟩,⟨(R u82 (R u65 Z840 65) 82),Z2011,(R (R u121 Z2945 121) u123 123),Z4121⟩,⟨(R u56 (R u20 Z1189 20) 56),(R u37 Z2278 37),(R (R Z3233 u64 64) u191 191),(R u56 (R u20 Z1189 20) 56)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u57 Z1253 57),Z2343,Z3382⟩,⟨(R u74 Z467 74),Z1565,(R u121 Z2529 121),Z3930⟩,⟨(R u71 Z736 71),(R (R (R u36 Z1839 36) u52 52) u164 164),Z2799,Z4049⟩,⟨Z958,Z2117,(R (R (R (R Z3075 u28 28) u58 58) u64 64) u188 188),Z4153⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1384,Z2369,Z3524⟩,⟨(R u43 Z506 43),Z1594,(R (R Z2615 u52 52) u179 179),Z3951⟩,⟨Z770,(R u101 Z1901 101),(R u56 Z2863 56),Z4069⟩,⟨(R Z1046 u5 5),Z2223,(R u57 Z3117 57),(R Z1046 u5 5)⟩⟩,⟨⟨(R Z269 u5 5),(R (R Z1469 u30 30) u157 157),Z2411,Z3820⟩,⟨Z579,(R u94 Z1644 94),Z2700,Z3973⟩,⟨Z797,(R u101 Z1937 101),(R u57 Z2927 57),Z4094⟩,⟨(R u7 Z1149 7),Z2239,(R (R (R Z3179 u58 58) u64 64) u190 190),(R u7 Z1149 7)⟩⟩,⟨⟨(R u7 Z341 7),(R u94 Z1546 94),(R Z2482 u128 128),Z3908⟩,⟨Z652,Z1729,(R u56 Z2764 56),Z4012⟩,⟨(R u65 Z851 65),(R u36 Z2029 36),(R u121 Z2977 121),Z4127⟩,⟨(R u56 (R u20 Z1195 20) 56),(R Z2299 u173 173),Z3251,(R u56 (R u20 Z1195 20) 56)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),(R u121 Z1277 121),Z2347,Z3388⟩,⟨(R (R u74 (R Z487 u66 66) 74) u90 90),Z1571,(R (R (R (R Z2563 u18 18) u52 52) u58 58) u178 178),Z3936⟩,⟨(R u71 Z746 71),(R (R (R u36 Z1844 36) u52 52) u164 164),(R u56 Z2808 56),Z4054⟩,⟨(R u20 Z976 20),(R (R (R Z2141 u10 10) u58 58) u170 170),Z3098,Z4159⟩⟩,⟨⟨(R u20 Z155 20),(R Z1392 u123 123),Z2374,Z3661⟩,⟨Z522,Z1600,Z2624,Z3957⟩,⟨Z774,(R u37 Z1907 37),(R (R u56 (R Z2882 u52 52) 56) u184 184),Z4074⟩,⟨Z1076,(R u43 Z2227 43),Z3129,Z1076⟩⟩,⟨⟨(R u71 Z321 71),(R u94 Z1475 94),Z2435,Z3866⟩,⟨Z597,(R u37 (R u1 Z1677 1) 37),(R Z2722 u181 181),Z3978⟩,⟨Z801,(R u37 (R u7 Z1962 7) 37),(R u121 Z2932 121),Z4100⟩,⟨(R u71 Z1169 71),(R u36 Z2243 36),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190),(R u71 Z1169 71)⟩⟩,⟨⟨(R u71 Z367 71),(R u94 (R Z1552 u90 90) 94),(R Z2487 u128 128),Z3913⟩,⟨(R (R (R Z675 u10 10) u30 30) u142 142),(R (R Z1760 u66 66) u100 100),(R u56 Z2768 56),Z4034⟩,⟨(R (R (R u82 (R Z911 u66 66) 82) u84 84) u90 90),(R (R Z2060 u100 100) u120 120),(R u57 Z3001 57),Z4131⟩,⟨(R u56 (R u20 Z1200 20) 56),(R u101 Z2320 101),(R (R Z3262 u123 123) u128 128),(R u56 (R u20 Z1200 20) 56)⟩⟩⟩,⟨⟨⟨(R (R (R Z61 u10 10) u18 18) u130 130),Z1341,Z2356,Z3449⟩,⟨Z493,Z1580,Z2570,Z3941⟩,⟨Z754,(R u101 Z1889 101),(R u56 Z2815 56),Z4059⟩,⟨(R (R (R (R u20 Z995 20) u28 28) u52 52) u148 148),(R u74 Z2152 74),(R Z3102 u123 123),Z4166⟩⟩,⟨⟨(R u36 (R u20 Z160 20) 36),Z1430,(R u43 Z2383 43),Z3668⟩,⟨(R Z545 u107 107),(R (R (R Z1627 u28 28) u30 30) u160 160),(R Z2642 u123 123),Z3963⟩,⟨Z778,(R u37 Z1912 37),(R u57 Z2919 57),Z4082⟩,⟨(R u94 (R u82 Z1107 82) 94),(R u43 (R u36 Z2231 36) 43),(R u121 Z3138 121),(R u94 (R u82 Z1107 82) 94)⟩⟩,⟨⟨(R u71 Z331 71),(R u94 Z1529 94),Z2453,Z3896⟩,⟨Z606,(R u101 (R u65 Z1703 65) 101),Z2748,Z4002⟩,⟨Z806,(R u101 (R u71 Z1988 71) 101),(R u121 Z2941 121),Z4115⟩,⟨(R u71 Z1175 71),Z2268,(R Z3205 u128 128),(R u71 Z1175 71)⟩⟩,⟨⟨(R u1 Z398 1),Z1556,(R u57 Z2497 57),Z3920⟩,⟨(R u7 Z710 7),(R (R Z1813 u100 100) u107 107),Z2772,Z4039⟩,⟨(R u20 Z918 20),(R u57 Z2074 57),(R u57 (R u43 Z3011 43) 57),Z4137⟩,⟨Z1222,Z2332,Z3321,Z1222⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u57 (R u26 Z1239 26) 57),Z2340,Z3372⟩,⟨(R u65 Z424 65),Z1562,(R u121 Z2519 121),Z3927⟩,⟨(R u7 Z722 7),(R u36 Z1829 36),Z2796,Z4045⟩,⟨(R u20 Z926 20),(R u121 Z2100 121),Z3052,Z4150⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z1365 u28 28) u155 155),Z2366,Z3501⟩,⟨(R u43 Z500 43),Z1588,Z2594,Z3947⟩,⟨Z764,(R u101 Z1896 101),Z2850,Z4065⟩,⟨Z1030,(R (R u43 Z2193 43) u171 171),(R u57 Z3111 57),Z1030⟩⟩,⟨⟨Z265,Z1447,(R u43 Z2394 43),Z3756⟩,⟨(R (R (R Z572 u10 10) u28 28) u140 140),(R u94 Z1633 94),(R (R (R Z2696 u84 84) u100 100) u120 120),Z3969⟩,⟨Z791,(R u101 Z1933 101),(R u57 Z2924 57),Z4091⟩,⟨(R u7 Z1139 7),Z2236,(R u121 Z3150 121),(R u7 Z1139 7)⟩⟩,⟨⟨(R u7 Z336 7),(R u94 Z1540 94),(R (R Z2461 u64 64) u176 176),Z3905⟩,⟨(R Z646 u69 69),(R u36 Z1726 36),Z2758,Z4008⟩,⟨(R u82 (R u65 Z845 65) 82),(R u56 (R u36 Z2023 36) 56),(R u121 Z2973 121),Z4122⟩,⟨(R u56 Z1191 56),(R u37 Z2281 37),(R (R Z3234 u64 64) u191 191),(R u56 Z1191 56)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u57 Z1254 57),Z2344,Z3384⟩,⟨(R u74 Z470 74),Z1566,Z2541,Z3933⟩,⟨(R u71 Z739 71),(R (R (R u36 Z1841 36) u52 52) u164 164),(R Z2802 u120 120),Z4050⟩,⟨Z961,Z2119,(R (R (R (R Z3076 u28 28) u52 52) u58 58) u188 188),Z4155⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R Z1389 u123 123),Z2370,Z3608⟩,⟨(R u43 Z509 43),Z1595,(R (R Z2616 u52 52) u179 179),Z3953⟩,⟨Z771,(R u101 (R Z1904 u69 69) 101),(R u56 Z2875 56),Z4070⟩,⟨(R Z1049 u5 5),(R u43 Z2224 43),(R u57 Z3118 57),(R Z1049 u5 5)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R (R Z1470 u30 30) u157 157),Z2418,Z3823⟩,⟨(R u74 Z584 74),(R Z1657 u128 128),(R u37 Z2703 37),Z3974⟩,⟨Z798,(R u101 Z1939 101),(R u57 Z2928 57),Z4097⟩,⟨(R u71 Z1161 71),(R u36 Z2240 36),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190),(R u71 Z1161 71)⟩⟩,⟨⟨(R u7 Z342 7),(R u94 (R Z1547 u90 90) 94),(R Z2484 u128 128),Z3909⟩,⟨Z654,Z1730,(R u56 Z2765 56),Z4014⟩,⟨(R u65 Z853 65),(R u56 (R u36 Z2030 36) 56),(R u121 Z2978 121),Z4128⟩,⟨Z1196,(R u101 Z2304 101),(R (R Z3258 u123 123) u128 128),Z1196⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u121 Z1279 121),Z2348,Z3390⟩,⟨(R (R u74 (R Z490 u66 66) 74) u90 90),Z1572,(R (R (R (R Z2565 u18 18) u52 52) u58 58) u178 178),Z3937⟩,⟨(R u71 Z748 71),(R u37 Z1874 37),(R u56 Z2810 56),Z4055⟩,⟨(R (R (R u20 (R Z991 u18 18) 20) u28 28) u148 148),(R (R (R Z2142 u10 10) u58 58) u170 170),(R (R Z3099 u123 123) u128 128),Z4160⟩⟩,⟨⟨(R u36 (R u20 Z157 20) 36),(R Z1393 u123 123),Z2375,Z3663⟩,⟨Z525,Z1603,Z2627,Z3958⟩,⟨Z775,(R u37 Z1908 37),(R (R (R u56 Z2883 56) u64 64) u184 184),Z4076⟩,⟨(R (R (R Z1097 u18 18) u30 30) u150 150),(R u43 (R u36 Z2228 36) 43),(R u121 Z3132 121),(R (R (R Z1097 u18 18) u30 30) u150 150)⟩⟩,⟨⟨(R u71 Z327 71),(R u94 Z1476 94),Z2439,Z3868⟩,⟨Z599,(R u37 (R u1 Z1678 1) 37),(R u101 Z2729 101),Z3979⟩,⟨Z802,(R u37 (R u7 Z1971 7) 37),(R u121 Z2934 121),Z4101⟩,⟨(R u71 Z1171 71),Z2261,(R u94 Z3193 94),(R u71 Z1171 71)⟩⟩,⟨⟨(R u71 Z369 71),Z1553,Z2488,Z3914⟩,⟨(R (R (R Z678 u10 10) u30 30) u142 142),(R (R Z1761 u66 66) u100 100),(R u56 Z2769 56),Z4035⟩,⟨(R (R (R u82 (R Z914 u66 66) 82) u84 84) u90 90),Z2064,(R u57 (R u43 Z3002 43) 57),Z4133⟩,⟨(R u56 (R u20 Z1201 20) 56),Z2325,(R Z3263 u123 123),(R u56 (R u20 Z1201 20) 56)⟩⟩⟩,⟨⟨⟨Z88,Z1358,Z2358,Z3469⟩,⟨Z494,Z1583,Z2579,Z3943⟩,⟨Z758,(R u101 Z1890 101),Z2817,Z4060⟩,⟨(R (R (R (R u20 (R Z996 u18 18) 20) u28 28) u52 52) u148 148),Z2164,(R (R Z3103 u123 123) u128 128),Z4167⟩⟩,⟨⟨(R u36 (R u20 Z161 20) 36),Z1439,Z2385,Z3670⟩,⟨Z546,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z2644 u123 123),Z3964⟩,⟨Z780,(R u37 Z1913 37),(R u57 Z2920 57),Z4085⟩,⟨(R u94 (R u82 Z1119 82) 94),(R u43 (R u36 Z2232 36) 43),(R u121 Z3142 121),(R u94 (R u82 Z1119 82) 94)⟩⟩,⟨⟨(R u71 Z332 71),(R u94 Z1530 94),(R (R Z2456 u64 64) u176 176),Z3897⟩,⟨Z609,(R u101 (R u65 Z1704 65) 101),Z2753,Z4003⟩,⟨Z811,(R u101 (R u71 Z1997 71) 101),(R u121 Z2942 121),Z4118⟩,⟨Z1177,(R (R Z2271 u100 100) u107 107),Z3211,Z1177⟩⟩,⟨⟨(R (R Z410 u10 10) u137 137),Z1557,(R u57 Z2499 57),Z3921⟩,⟨(R u7 Z713 7),(R u36 Z1819 36),Z2773,Z4040⟩,⟨(R u20 Z919 20),(R u57 (R u43 Z2076 43) 57),(R u57 Z3012 57),Z4138⟩,⟨(R (R Z1230 u84 84) u120 120),Z2333,Z3322,(R (R Z1230 u84 84) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2486805 ok2486805)
