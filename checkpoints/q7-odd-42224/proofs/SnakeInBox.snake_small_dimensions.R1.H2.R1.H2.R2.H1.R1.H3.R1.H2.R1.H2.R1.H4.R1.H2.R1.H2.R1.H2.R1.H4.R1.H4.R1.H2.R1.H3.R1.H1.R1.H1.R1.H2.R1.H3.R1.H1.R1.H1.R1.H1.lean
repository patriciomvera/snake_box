import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s2295020 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 11543969816) (lf 155653) (lf 155653)) (lf 53330676293661) (lf 292768064666468384) (lf 7047028777)) (node (node (lf 1155085) (lf 102266795671606) (lf 1155085) (lf 1155085)) (lf 96218610196643) (lf 1679555) (lf 508966138500743216)) (node (node (lf 46730922074117) (lf 13422755912) (lf 46730922074117) (lf 46730922074117)) (lf 1433647) (lf 51682885648406) (lf 3260675)) (node (lf 120407194837147) (lf 252231819058266134) (lf 6510215200) (lf 3260743))) (node (node (node (lf 4630585349) (lf 92369446043676) (lf 4630585349) (lf 4630585349)) (lf 123705863938201) (lf 46734412161093) (lf 4501501009324950700074)) (node (node (lf 647185) (lf 109963645616186) (lf 647185) (lf 647185)) (lf 26940786663433) (lf 14832738501) (lf 1007699)) (node (node (lf 47830836387863) (lf 14362001492) (lf 47830836387863) (lf 47830836387863)) (lf 1450033) (lf 123159866687640) (lf 3260687)) (node (lf 270233571774644236) (lf 66524816023577) (lf 9445746397715736690848) (lf 3318163))) (node (node (node (lf 73735) (lf 139648446742556) (lf 73735) (lf 73735)) (lf 3422871587) (lf 98531217821735768159698950) (lf 131957302050988)) (node (node (lf 927837191354318982) (lf 117660629778496) (lf 927837191354318982) (lf 927837191354318982)) (lf 1044928033423917192) (lf 1712209) (lf 999532)) (node (node (lf 118209782210711) (lf 15436021862) (lf 118209782210711) (lf 118209782210711)) (lf 132504104607919) (lf 123160135041180) (lf 3211553)) (node (lf 990879889489035404) (lf 4094124061) (lf 1892455) (lf 1409031))) (node (node (node (lf 79791760533807327459983364) (lf 139649252048936) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 95119098552453) (lf 128106595147913) (lf 132507192090799)) (node (node (lf 1204243) (lf 15033983072) (lf 1204243) (lf 1204243)) (lf 129205167022243) (lf 132506252353681) (lf 17181958366)) (node (lf 119307817394327) (lf 3691405347) (lf 123710025195735) (lf 3309873)) (node (lf 10671579287) (lf 69823216705567) (lf 1071984270166769830) (lf 688135)))) (node (node (node (node (lf 1204357) (lf 10201096216) (lf 1204357) (lf 1204357)) (lf 53330676293649) (lf 17181450416) (lf 132506789404873)) (node (node (lf 95118293082253) (lf 109963377180726) (lf 95118293082253) (lf 95118293082253)) (lf 127005338443943) (lf 1925327) (lf 141303419363537)) (node (node (lf 10268876947) (lf 14362001487) (lf 10268876947) (lf 10268876947)) (lf 7449485359) (lf 122609976533143) (lf 3350935)) (node (lf 102815008776339) (lf 1499286) (lf 141302345490649) (lf 3244363))) (node (node (node (lf 4630814725) (lf 105563585773596) (lf 4630814725) (lf 4630814725)) (lf 106113677861009) (lf 4899512325) (lf 130857723322538)) (node (node (lf 647199) (lf 117660227125306) (lf 647199) (lf 647199)) (lf 3837174991453258285064) (lf 14832738445) (lf 679987)) (node (node (lf 84022336846697872777953286) (lf 983124) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 35737416572945) (lf 6376087635) (lf 3195157)) (node (lf 121506840682651) (lf 34638710399019) (lf 811043) (lf 3285391))) (node (node (node (lf 1122439) (lf 105564391079976) (lf 1122439) (lf 1122439)) (lf 11208532131) (lf 8486466157489704943750) (lf 69826572574827)) (node (node (lf 5435957257) (lf 12885884992) (lf 5435957257) (lf 5435957257)) (lf 32438747488291) (lf 62128917192777) (lf 884796)) (node (node (lf 1253401) (lf 17046683768) (lf 1253401) (lf 1253401)) (lf 106114751766673) (lf 53332690034719) (lf 3326241)) (node (lf 4228128799) (lf 35738356244527) (lf 495453140528414790) (lf 12482723847))) (node (node (node (lf 110510650499205) (lf 1409091) (lf 110510650499205) (lf 110510650499205)) (lf 1368103) (lf 8560262142083443769540) (lf 140203773485287)) (node (node (lf 3422740499) (lf 16107724912) (lf 3422740499) (lf 3422740499)) (lf 97318390292621) (lf 5704933395) (lf 141304358904001)) (node (lf 7969714099905612644488) (lf 11289668611578869858322) (lf 140202833862815) (lf 3244349)) (node (lf 1318945) (lf 96114251522628260181950494) (lf 8121032807) (lf 15033171975)))) (node (node (node (node (lf 1335431) (lf 13892780056) (lf 1335431) (lf 1335431)) (lf 88521357631641) (lf 1597507) (lf 131957033582792)) (node (node (lf 112710479093893) (lf 123157516910646) (lf 112710479093893) (lf 112710479093893)) (lf 127005875298467) (lf 1053962173398220994) (lf 141303419314353)) (node (node (lf 10268876933) (lf 15435874383) (lf 10268876933) (lf 10268876933)) (lf 7449468967) (lf 118761685827734) (lf 3293449)) (node (lf 981886983952621714) (lf 35737953558569) (lf 141302345474257) (lf 3178833))) (node (node (node (lf 10000375941) (lf 10469629980) (lf 10000375941) (lf 10000375941)) (lf 8264866511433774596240) (lf 112713432342661) (lf 893035)) (node (node (lf 1302673) (lf 12483231802) (lf 1302673) (lf 1302673)) (lf 92919941079177) (lf 663631) (lf 1007707)) (node (node (lf 100615582834835) (lf 131955757547606) (lf 100615582834835) (lf 100615582834835)) (lf 11215908654132681310224) (lf 14832853147) (lf 3227927)) (node (lf 88521223348365) (lf 4501284810151336230938) (lf 7315677253) (lf 3187075))) (node (node (node (lf 1122313) (lf 11274936360) (lf 1122313) (lf 1122313)) (lf 1351717) (lf 44535120437257) (lf 69826438324327)) (node (node (lf 9731940489) (lf 1695811) (lf 9731940489) (lf 9731940489)) (lf 96218878664867) (lf 101553901283135817486237712) (lf 69826438225983)) (node (lf 18143619751945) (lf 132504104607913) (lf 69825364451415) (lf 3211559)) (node (lf 6375596059) (lf 35738356211743) (lf 495452590436827174) (lf 1597447))) (node (node (node (lf 92919001391241) (lf 1695916) (lf 92919001391241) (lf 92919001391241)) (lf 30239724216359) (lf 8560262142083443769480) (lf 1974385)) (node (node (lf 10403111059) (lf 17047249022) (lf 10403111059) (lf 10403111059)) (lf 97318390243469) (lf 5704925252) (lf 141304291786944)) (node (lf 972865490711117960) (lf 34638441930803) (lf 140202699579551) (lf 3211583)) (node (lf 35736342749209) (lf 35738356260897) (lf 66527500755017) (lf 16107044871)))) (node (node (node (node (lf 873787397950718084) (lf 126454038577176) (lf 873787397950718084) (lf 873787397950718084)) (lf 123705863954585) (lf 811075) (lf 7449976939)) (node (node (lf 918828891648401540) (lf 139650191573046) (lf 918828891648401540) (lf 918828891648401540)) (lf 8486322021408760414342) (lf 7315497029) (lf 9445818464107209818288)) (node (node (lf 17044108140563) (lf 983119) (lf 17044108140563) (lf 17044108140563)) (lf 11745452199) (lf 123709622509721) (lf 3326221)) (node (lf 33537319477269) (lf 66524279136297) (lf 9445746397716005191888) (lf 3342673))) (node (node (node (lf 13221666949) (lf 123155772080156) (lf 13221666949) (lf 13221666949)) (lf 8265006124671490523280) (lf 1630279) (lf 893005)) (node (node (lf 1433735) (lf 109964048269376) (lf 1433735) (lf 1433735)) (lf 128104447385737) (lf 1712335) (lf 8523833403)) (node (node (lf 118209782161559) (lf 131956428636256) (lf 118209782161559) (lf 118209782161559)) (lf 106114751783085) (lf 123709890863261) (lf 3244315)) (node (lf 8117288054694580748428) (lf 12550750362) (lf 59380608024644) (lf 10469212167))) (node (node (node (lf 22541666230281) (lf 123156577386536) (lf 22541666230281) (lf 22541666230281)) (lf 95119098552483) (lf 468418346611146760) (lf 110621361578709332567638062)) (node (node (lf 11879456905) (lf 1597524) (lf 11879456905) (lf 11879456905)) (lf 129204227498147) (lf 132505178579089) (lf 69826371108926)) (node (lf 252219172996694024) (lf 8855301943827497320616) (lf 105784551419033653416149022) (lf 3309867)) (node (lf 3468267126628559306774) (lf 34638576148527) (lf 130857454854342) (lf 13422878792))) (node (node (node (lf 6198790635083801870468) (lf 15436447846) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 56628540137507) (lf 745551) (lf 62129722499121)) (node (node (lf 46730922074131) (lf 117661166649416) (lf 46730922074131) (lf 46730922074131)) (lf 8707655931444491223180) (lf 1761367) (lf 3187075)) (node (lf 10404369013426501156891) (lf 30239992635415) (lf 53332689952801) (lf 3350935)) (node (lf 35736342732825) (lf 35738221944865) (lf 7584161865) (lf 17046683655))))) (node (node (node (node (node (lf 548899) (lf 100065759117336) (lf 548899) (lf 548899)) (lf 35736342700049) (lf 292768064398032928) (lf 66528037642313)) (node (node (lf 1207006482650996740) (lf 105565330604086) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 100616656707747) (lf 1794253) (lf 141303419363565)) (node (node (lf 46731190509573) (lf 139651399532616) (lf 46731190509573) (lf 46731190509573)) (lf 3288719403) (lf 47834259308566) (lf 3285391)) (node (lf 102814874558611) (lf 279253966913847318) (lf 123710025212113) (lf 3342663))) (node (node (node (lf 1409392645) (lf 11544002588) (lf 1409392645) (lf 1409392645)) (lf 106113677893777) (lf 5167980613) (lf 16040960235)) (node (node (lf 253959) (lf 12482895930) (lf 253959) (lf 253959)) (lf 57728185999399) (lf 15906480325) (lf 1007667)) (node (node (lf 47832447000599) (lf 15033172052) (lf 47832447000599) (lf 47832447000599)) (lf 35737416622121) (lf 119311374549144) (lf 3293455)) (node (lf 270233571774595084) (lf 66524279021593) (lf 9445746396616225063072) (lf 3342687))) (node (node (node (lf 188423) (lf 11544100904) (lf 188423) (lf 188423)) (lf 6644097059) (lf 127008023060679) (lf 131957301805228)) (node (node (lf 1187857) (lf 123158187999296) (lf 1187857) (lf 1187857)) (lf 1044931881915957384) (lf 53331750395977) (lf 8188166204)) (node (node (lf 6715326495144419672198) (lf 139653412798566) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 106114751766697) (lf 1826911) (lf 3244321)) (node (lf 1302559) (lf 4362575901) (lf 61029942616135) (lf 1409159))) (node (node (node (lf 79791760605864921497911300) (lf 12215222326) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 11342749829) (lf 119310502109321) (lf 140203907735783)) (node (node (lf 1543675923) (lf 15435874371) (lf 1543675923) (lf 1543675923)) (lf 1053937981860438178) (lf 8265082710607389065360) (lf 140754603065566)) (node (lf 88520954912905) (lf 3691405331) (lf 140202833862875) (lf 3326257)) (node (lf 14966579355) (lf 69823216672815) (lf 130857387475110) (lf 1106004)))) (node (node (node (node (lf 1335429) (lf 13087473688) (lf 1335429) (lf 1335429)) (lf 87045020344130017658339344) (lf 17181450400) (lf 132506789404841)) (node (node (lf 112710479126669) (lf 13893025846) (lf 112710479126669) (lf 112710479126669)) (lf 127005875314855) (lf 1794243) (lf 141303419363505)) (node (node (lf 10537312403) (lf 14362992726) (lf 10537312403) (lf 10537312403)) (lf 4228243499) (lf 122060287959238) (lf 3178761)) (node (lf 120409073901723) (lf 12282282134) (lf 123710025113761) (lf 3260747))) (node (node (node (lf 10000343173) (lf 10469531676) (lf 10000343173) (lf 10000343173)) (lf 123705863905425) (lf 5704884293) (lf 1941613)) (node (node (lf 647215) (lf 123157785346106) (lf 647215) (lf 647215)) (lf 3837174995301750325256) (lf 15906480269) (lf 67076786634802)) (node (node (lf 84023517438318590189256710) (lf 17046683732) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 62126769446953) (lf 6376087579) (lf 3227925)) (node (lf 86322065875085) (lf 34638710399003) (lf 7181492323) (lf 3309935))) (node (node (node (lf 1237127) (lf 11274838056) (lf 1237127) (lf 1237127)) (lf 11476967587) (lf 1646665) (lf 69826572574823)) (node (node (lf 3288604689) (lf 139650862661696) (lf 3288604689) (lf 3288604689)) (lf 1342104577880973346) (lf 53331750363153) (lf 2089087)) (node (lf 18143619768341) (lf 132504104607917) (lf 69825498701911) (lf 3178789)) (node (lf 6375612447) (lf 35738356244511) (lf 495453140528414758) (lf 12483354682))) (node (node (node (lf 92919001325701) (lf 1597612) (lf 92919001325701) (lf 92919001325701)) (lf 25841275035683) (lf 7969930299079227113608) (lf 140203773452463)) (node (node (lf 3025491222364862709779) (lf 983107) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 95119232770189) (lf 6107619411) (lf 141304358772929)) (node (lf 972865490711134356) (lf 1351829) (lf 140202699612375) (lf 3277117)) (node (lf 18144022470681) (lf 1581121) (lf 7047274569) (lf 15033491552)))) (node (node (node (node (lf 1335443) (lf 10201235480) (lf 1335443) (lf 1335443)) (lf 106113677910173) (lf 565315) (lf 131957033582760)) (node (node (lf 112711552835717) (lf 126456051843126) (lf 112711552835717) (lf 112711552835717)) (lf 127005875364007) (lf 1679437) (lf 9445818464107210014928)) (node (node (lf 10537312389) (lf 15436734566) (lf 10537312389) (lf 10537312389)) (lf 7449600047) (lf 999917878962077846) (lf 3326217)) (node (lf 1286173) (lf 35737953558553) (lf 141302345474209) (lf 3211601))) (node (node (node (lf 11074117765) (lf 13892812828) (lf 11074117765) (lf 11074117765)) (lf 8265006124671624773784) (lf 112163609419970) (lf 925805)) (node (node (lf 1433745) (lf 139650460008506) (lf 1433745) (lf 1433745)) (lf 128104447402149) (lf 647239) (lf 1007675)) (node (node (lf 118207768879251) (lf 14362280022) (lf 118207768879251) (lf 118207768879251)) (lf 11216124826914795094032) (lf 14967070875) (lf 3277079)) (node (lf 121506840682637) (lf 4501284809600976371738) (lf 7315677221) (lf 3219847))) (node (node (node (lf 22541666164741) (lf 13892911144) (lf 22541666164741) (lf 22541666164741)) (lf 2751766563) (lf 468418346611163204) (lf 69826438324271)) (node (node (lf 10805715085) (lf 1597519) (lf 10805715085) (lf 10805715085)) (lf 102816082665643) (lf 123709085556937) (lf 69827176546398)) (node (lf 144128933447761928) (lf 132503030800529) (lf 52232909938719) (lf 3227943)) (node (lf 4228112407) (lf 69823350956087) (lf 131407277777095) (lf 1105987))) (node (node (node (lf 110511187435657) (lf 1409108) (lf 110511187435657) (lf 110511187435657)) (lf 56628003282983) (lf 8560262142083443753096) (lf 62129856946257)) (node (node (lf 84672462880915) (lf 13422420040) (lf 84672462880915) (lf 84672462880915)) (lf 130303739076749) (lf 5704925204) (lf 141304291655872)) (node (lf 1269787) (lf 34638441930775) (lf 9371954918371161129118) (lf 3244351)) (node (lf 53328528793625) (lf 35738356228145) (lf 66527500754985) (lf 16107233392)))) (node (node (node (node (lf 1089541) (lf 131951596797976) (lf 1089541) (lf 1089541)) (lf 123708011454623) (lf 1614019) (lf 7449960547)) (node (node (lf 139271) (lf 105565599039546) (lf 139271) (lf 139271)) (lf 8486322024707295297670) (lf 14027432133) (lf 9445818464106941382832)) (node (node (lf 30238247673875) (lf 1695864) (lf 30238247673875) (lf 30238247673875)) (lf 16040452267) (lf 119311441666201) (lf 3162383)) (node (lf 2213753419977885646860) (lf 66524279136281) (lf 8302034753247350751392) (lf 3211615))) (node (node (node (lf 13221798021) (lf 126454307012636) (lf 13221798021) (lf 13221798021)) (lf 1335331) (lf 56630687899719) (lf 132507057873069)) (node (node (lf 1433759) (lf 12885549120) (lf 1433759) (lf 1433759)) (lf 792726454291169416) (lf 1695943) (lf 8255266875)) (node (node (lf 100615985488019) (lf 15033368672) (lf 100615985488019) (lf 100615985488019)) (lf 132503030849709) (lf 123160135155916) (lf 3277083)) (node (lf 990879889489084564) (lf 12550750362) (lf 59380608024612) (lf 10470088732))) (node (node (node (lf 40133852274697) (lf 126455112319016) (lf 40133852274697) (lf 40133852274697)) (lf 11342749859) (lf 114912455614601) (lf 110621361574202983892762670)) (node (node (lf 11879587985) (lf 14362001475) (lf 11879587985) (lf 11879587985)) (lf 129205167038635) (lf 132506252353737) (lf 141304358887647)) (node (lf 252219172996677640) (lf 8855234388183685070992) (lf 105785658228184424664121374) (lf 3326251)) (node (lf 10805829787) (lf 34638576148511) (lf 130857454854310) (lf 1695751))) (node (node (node (lf 7379382255801213173892) (lf 16107536496) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 56628540203047) (lf 876623) (lf 508967238281003088)) (node (node (lf 46731190509587) (lf 123158724870216) (lf 46731190509587) (lf 46731190509587)) (lf 1062946280693907596) (lf 47834326425623) (lf 3195139)) (node (lf 10404369013426501148690) (lf 34638307581975) (lf 6510329936) (lf 3227973)) (node (lf 53328528777241) (lf 2398355985748246003744) (lf 7584161833) (lf 17046757502))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 102264782405656) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 53328528744465) (lf 292766964886405152) (lf 66528037642281)) (node (node (lf 86321394720901) (lf 12214362166) (lf 86321394720901) (lf 86321394720901)) (lf 127004935774371) (lf 1925325) (lf 132507192107217)) (node (node (lf 10182728842672787832836) (lf 688207) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 3288719399) (lf 51682885550102) (lf 3293443)) (node (lf 120407060603027) (lf 12282282134) (lf 141302345490653) (lf 3162443))) (node (node (node (lf 2483200005) (lf 100066027552796) (lf 2483200005) (lf 2483200005)) (lf 123705863938193) (lf 5704851525) (lf 15906726059)) (node (node (lf 385031) (lf 13893058618) (lf 385031) (lf 385031)) (lf 26940786647049) (lf 13758931085) (lf 811091)) (node (node (lf 47832446984211) (lf 15435874388) (lf 47832446984211) (lf 47832446984211)) (lf 62125695688745) (lf 123159866572952) (lf 3326223)) (node (lf 88521223397525) (lf 1531963) (lf 843875) (lf 3211631))) (node (node (node (lf 319495) (lf 100066832859176) (lf 319495) (lf 319495)) (lf 3422904355) (lf 7896134315035445444742) (lf 1957999)) (node (node (lf 2214731785) (lf 126456722931776) (lf 2214731785) (lf 2214731785)) (lf 1044931881915941000) (lf 62128917192781) (lf 999484)) (node (node (lf 7895918115861830975622) (lf 16107110512) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 97318390276241) (lf 53332690034775) (lf 3277089)) (node (lf 2214846491) (lf 1423172670715281436) (lf 61029808365639) (lf 12214255623))) (node (node (node (lf 84122371432581) (lf 12483657786) (lf 84122371432581) (lf 84122371432581)) (lf 11611185285) (lf 128107668971721) (lf 132507192058031)) (node (node (lf 3422724115) (lf 15436636262) (lf 3422724115) (lf 3422724115)) (lf 1053944579064422562) (lf 5839167571) (lf 17114710238)) (node (lf 119307817394313) (lf 3959840803) (lf 140202833862871) (lf 3277107)) (node (lf 14966579351) (lf 69823216672799) (lf 1908841) (lf 14362001415)))) (node (node (node (node (lf 1597573) (lf 109961363914776) (lf 1597573) (lf 1597573)) (lf 87046200935750735069642768) (lf 140750441808032) (lf 128108608430249)) (node (node (lf 112711552868493) (lf 12214501430) (lf 112711552868493) (lf 112711552868493)) (lf 100617059360931) (lf 1925315) (lf 141303419347177)) (node (node (lf 86321931657349) (lf 15033172047) (lf 86321931657349) (lf 86321931657349)) (lf 7449468971) (lf 999917878962077846) (lf 3211529)) (node (lf 120409073868947) (lf 12282282134) (lf 141302345490593) (lf 3293515))) (node (node (node (lf 11074084997) (lf 13087506460) (lf 11074084997) (lf 11074084997)) (lf 123708011454617) (lf 5704818693) (lf 7584194667)) (node (node (lf 9961593105864873607174) (lf 126456320278586) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3837174995301750308872) (lf 8707854109071898083468) (lf 1040507)) (node (node (lf 84023517546408279781031942) (lf 123159664394326) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 62125695639569) (lf 549490837693284378) (lf 3277077)) (node (lf 121506572230805) (lf 33539064487963) (lf 6913024035) (lf 3342703))) (node (node (node (lf 1368199) (lf 13087604776) (lf 1368199) (lf 1368199)) (lf 11476983971) (lf 44535120453701) (lf 62129856897071)) (node (node (lf 5436088337) (lf 13422362691) (lf 5436088337) (lf 5436088337)) (lf 1342130966160039970) (lf 62128917192721) (lf 69827243663423)) (node (lf 13745439023113) (lf 132503030833297) (lf 53332690001951) (lf 3227941)) (node (lf 2080595991) (lf 69823350956091) (lf 468430992672604198) (lf 12885426183))) (node (node (node (lf 110511187370117) (lf 13423181896) (lf 110511187370117) (lf 110511187370117)) (lf 30239321546787) (lf 8560226109437932765320) (lf 8855513644349823500462)) (node (node (lf 10134659219) (lf 1597560) (lf 10134659219) (lf 10134659219)) (lf 130303739125925) (lf 5839151123) (lf 141303419248833)) (node (lf 972861642219094152) (lf 1343636) (lf 122610245099679) (lf 3309885)) (node (lf 35736342749213) (lf 35738356260921) (lf 7047274537) (lf 15435874311)))) (node (node (node (node (lf 1597587) (lf 117657945423896) (lf 1597587) (lf 1597587)) (lf 123705863954589) (lf 581699) (lf 128108541313192)) (node (node (lf 112711552966797) (lf 131953610063926) (lf 112711552966797) (lf 112711552966797)) (lf 6715398561535624495238) (lf 5436448837) (lf 9445818464107210014896)) (node (node (lf 702645114753925252) (lf 16107044943) (lf 702645114753925252) (lf 702645114753925252)) (lf 11879702695) (lf 122060220711062) (lf 3178765)) (node (lf 33537319477275) (lf 66524816023607) (lf 141302345441441) (lf 3244369))) (node (node (node (lf 13221601413) (lf 10469670940) (lf 13221601413) (lf 13221601413)) (lf 8265006124671624773776) (lf 109964384813188) (lf 7584194637)) (node (node (lf 1695889) (lf 12885450816) (lf 1695889) (lf 1695889)) (lf 128104447402121) (lf 778319) (lf 8523833451)) (node (node (lf 100615985504407) (lf 139652339056726) (lf 100615985504407) (lf 100615985504407)) (lf 11216124835161333678096) (lf 122060556427418) (lf 3326231)) (node (lf 121506572181645) (lf 1532074) (lf 7315726405) (lf 10200743943))) (node (node (node (lf 40133852209157) (lf 11274977320) (lf 40133852209157) (lf 40133852209157)) (lf 2751766533) (lf 468414498119122952) (lf 69826438291503)) (node (node (lf 11879456909) (lf 1695939) (lf 11879456909) (lf 11879456909)) (lf 129204361732267) (lf 132506252353741) (lf 69827176546366)) (node (lf 252219172996694036) (lf 132504104607889) (lf 69825364451359) (lf 3195179)) (node (lf 6375596055) (lf 69823350956079) (lf 128108608413863) (lf 1597575))) (node (node (node (lf 110512261177481) (lf 14362706006) (lf 110512261177481) (lf 110512261177481)) (lf 56628540153895) (lf 647245) (lf 62129856946225)) (node (node (lf 1220629) (lf 13893173320) (lf 1220629) (lf 1220629)) (lf 792728653582860428) (lf 46734747664404) (lf 141303352131776)) (node (lf 10404224882845128286226) (lf 34638307680295) (lf 9371954918370892693662) (lf 3277119)) (node (lf 53330676293663) (lf 35738356228129) (lf 57731273269289) (lf 983047)))) (node (node (node (node (lf 1409359877) (lf 10201530392) (lf 1409359877) (lf 1409359877)) (lf 88521223381137) (lf 1630403) (lf 8255299691)) (node (node (lf 253969) (lf 12482797626) (lf 253969) (lf 253969)) (lf 1384489) (lf 14832771277) (lf 9445818463007429755056)) (node (node (lf 47830433718291) (lf 17046683727) (lf 47830433718291) (lf 47830433718291)) (lf 16040452263) (lf 123709622395033) (lf 3211535)) (node (lf 144131132739452940) (lf 35737953443865) (lf 9445746397716005191840) (lf 3244383))) (node (node (node (lf 7231862348606289805445) (lf 131951865233436) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 2617548835) (lf 98530627489893313900199942) (lf 132507057627309)) (node (node (lf 1695903) (lf 13893107776) (lf 1695903) (lf 1695903)) (lf 1044931881915957412) (lf 1827023) (lf 8255135803)) (node (node (lf 118208171532435) (lf 139653010145376) (lf 118208171532435) (lf 118208171532435)) (lf 106114751783081) (lf 123160135155868) (lf 3326235)) (node (lf 990879889489084556) (lf 35738222026781) (lf 57181181870116) (lf 11274616839))) (node (node (node (lf 40134926016521) (lf 131952670539816) (lf 40134926016521) (lf 40134926016521)) (lf 11611185315) (lf 128107668906183) (lf 132507192090855)) (node (node (lf 14027071633) (lf 14362894422) (lf 14027071633) (lf 14027071633)) (lf 102816082649251) (lf 123709085524113) (lf 140754603065566)) (node (lf 88520954929301) (lf 8855301943827363070096) (lf 105785658228184424395685918) (lf 3178801)) (node (lf 10805829783) (lf 69823216705591) (lf 1071984270166769830) (lf 1105999))) (node (node (node (lf 7379454313395251101828) (lf 1409144) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 88858040197222780681601030) (lf 12175328519692063703106) (lf 508967238281003056)) (node (node (lf 15944596496389) (lf 126457259802696) (lf 15944596496389) (lf 15944596496389)) (lf 1062944631225090188) (lf 52232641372183) (lf 3227907)) (node (lf 87421711769747) (lf 279253966913945638) (lf 6510329888) (lf 3211591)) (node (lf 35736342732817) (lf 292768064666533936) (lf 8121032777) (lf 85772107743256))))) (node (node (node (node (node (lf 1106053) (lf 105563317338136) (lf 1106053) (lf 1106053)) (lf 53330676293657) (lf 12953452704) (lf 66527500509225)) (node (node (lf 95117487743109) (lf 13087719478) (lf 95117487743109) (lf 95117487743109)) (lf 100617059377319) (lf 1794255) (lf 141303419363561)) (node (node (lf 86321931657363) (lf 1695828) (lf 86321931657363) (lf 86321931657363)) (lf 4228259887) (lf 122610110881943) (lf 3326211)) (node (lf 120409073885339) (lf 1499302) (lf 123710025212065) (lf 3195211))) (node (node (node (lf 4630683653) (lf 102265050841116) (lf 4630683653) (lf 4630683653)) (lf 123708011454621) (lf 46734143692805) (lf 16040943787)) (node (node (lf 385055) (lf 12482936890) (lf 385055) (lf 385055)) (lf 3837174995301750325284) (lf 15906611405) (lf 811059)) (node (node (lf 47832447049751) (lf 16107044948) (lf 47832447049751) (lf 47832447049751)) (lf 62126769446959) (lf 1794139) (lf 3178773)) (node (lf 88521223397517) (lf 34638710399027) (lf 876643) (lf 3244399))) (node (node (node (lf 581639) (lf 102265856147496) (lf 581639) (lf 581639)) (lf 3615787041520735256611) (lf 8486430125394151096454) (lf 62129856929895)) (node (node (lf 3288473609) (lf 131954281152576) (lf 3288473609) (lf 3288473609)) (lf 1400875) (lf 53331750395921) (lf 8188166204)) (node (node (lf 7896026205551422750854) (lf 139654083887216) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 132503030833321) (lf 69825498701915) (lf 3293473)) (node (lf 2214846487) (lf 35738356244535) (lf 61029808136231) (lf 12214919222))) (node (node (node (lf 92918464454789) (lf 12886310976) (lf 92918464454789) (lf 92918464454789)) (lf 774711505958748292) (lf 128107668906121) (lf 140203907735727)) (node (node (lf 1812127763) (lf 16107044931) (lf 1812127763) (lf 1812127763)) (lf 97318390292645) (lf 6107603027) (lf 141304358904033)) (node (lf 720660063086346376) (lf 3959840787) (lf 123710025162911) (lf 3195197)) (node (lf 999887088878043286) (lf 96114251527134608856825886) (lf 7584161895) (lf 14362402902)))) (node (node (node (node (lf 1204359) (lf 10201194520) (lf 1204359) (lf 1204359)) (lf 87046201075363972919820304) (lf 140750441808032) (lf 132506789159081)) (node (node (lf 95118293049477) (lf 117659958689846) (lf 95118293049477) (lf 95118293049477)) (lf 127005338427555) (lf 1925339) (lf 132507057856689)) (node (node (lf 10537345173) (lf 15034081376) (lf 10537345173) (lf 10537345173)) (lf 4228243495) (lf 122060287959190) (lf 3227913)) (node (lf 981871590655615122) (lf 12282282134) (lf 141302345474265) (lf 3342667))) (node (node (node (lf 13221568645) (lf 109961632350236) (lf 13221568645) (lf 13221568645)) (lf 123708011454609) (lf 97926090784102505085681668) (lf 7584194667)) (node (node (lf 1187975) (lf 131953878499386) (lf 1187975) (lf 1187975)) (lf 97318121824421) (lf 1695823) (lf 1007723)) (node (node (lf 87421443301523) (lf 126458199326806) (lf 87421443301523) (lf 87421443301523)) (lf 62126769446929) (lf 14967087323) (lf 3211543)) (node (lf 121506572230797) (lf 4501284810151336230954) (lf 7181459491) (lf 3252619))) (node (node (node (lf 1630343) (lf 109962437656616) (lf 1630343) (lf 1630343)) (lf 93469629776035) (lf 57729259986953) (lf 69826572574767)) (node (node (lf 5436219409) (lf 13423370312) (lf 5436219409) (lf 5436219409)) (lf 1342130966965370923) (lf 101553310987325458780586000) (lf 69827243532351)) (node (lf 18143619768329) (lf 106114751733905) (lf 69825498701855) (lf 3309861)) (node (lf 4228112411) (lf 35738356211759) (lf 495453140528185382) (lf 12886007872))) (node (node (node (lf 110512261111941) (lf 1409103) (lf 110512261111941) (lf 110512261111941)) (lf 56627600613411) (lf 8560262138234951729288) (lf 9372022478413690945710)) (node (node (lf 10403094675) (lf 17046683715) (lf 10403094675) (lf 10403094675)) (lf 130303739125901) (lf 46734814781461) (lf 141304291786976)) (node (lf 972865490711134344) (lf 1499191) (lf 140202699612319) (lf 3326269)) (node (lf 53328528793629) (lf 35738356260913) (lf 66528037642343) (lf 15436144742)))) (node (node (node (node (lf 1597603) (lf 123155503644696) (lf 1597603) (lf 1597603)) (lf 106113677910169) (lf 680003) (lf 1925227)) (node (node (lf 918820095555379332) (lf 12214796342) (lf 918820095555379332) (lf 918820095555379332)) (lf 8486285992611741450374) (lf 7315529805) (lf 8892402629997261095088)) (node (node (lf 1237015) (lf 16107823216) (lf 1237015) (lf 1237015)) (lf 16040468655) (lf 123709622509769) (lf 3195149)) (node (lf 33537051025429) (lf 31339772715033) (lf 141302345375905) (lf 3293521))) (node (node (node (lf 11074183301) (lf 117658213859356) (lf 11074183301) (lf 11074183301)) (lf 8265006124671624741008) (lf 112163408068740) (lf 7584194637)) (node (node (lf 1302663) (lf 13087801408) (lf 1302663) (lf 1302663)) (lf 97318121808009) (lf 909391) (lf 8523833435)) (node (node (lf 118208171548823) (lf 126458870415456) (lf 118208171548823) (lf 118208171548823)) (lf 97318524526761) (lf 123709890977949) (lf 3195163)) (node (lf 720662262378037388) (lf 1532058) (lf 7315431461) (lf 10201653272))) (node (node (node (lf 40134925950981) (lf 117659019165736) (lf 40134925950981) (lf 40134925950981)) (lf 1315073083908046852) (lf 468418346611163144) (lf 110620845065368920025317422)) (node (node (lf 10805715081) (lf 688195) (lf 10805715081) (lf 10805715081)) (lf 102815948431523) (lf 123709085556881) (lf 69827176415294)) (node (lf 252215324504653832) (lf 7084346957107568115856) (lf 69825364418591) (lf 3260715)) (node (lf 6375858207) (lf 69823350956063) (lf 131407143297191) (lf 13422362631))) (node (node (node (lf 110512261243017) (lf 15033794656) (lf 110512261243017) (lf 110512261243017)) (lf 30239724199971) (lf 876621) (lf 62129856716849)) (node (node (lf 15944596496403) (lf 13422461000) (lf 15944596496403) (lf 15944596496403)) (lf 1062946280693907620) (lf 5704810516) (lf 3162371)) (node (lf 10404368998033204142098) (lf 34638307680279) (lf 1843297) (lf 3326271)) (node (lf 18143888220177) (lf 35738356162593) (lf 8121098345) (lf 1106040)))) (node (node (node (node (lf 2483101701) (lf 139648178307096) (lf 2483101701) (lf 2483101701)) (lf 106113677893785) (lf 1613893) (lf 7449960491)) (node (node (lf 385041) (lf 13087752250) (lf 385041) (lf 385041)) (lf 22542605918217) (lf 15906513101) (lf 1007715)) (node (node (lf 30238650343447) (lf 17047347326) (lf 30238650343447) (lf 30238650343447)) (lf 1071953480082866342) (lf 123159866687688) (lf 3244303)) (node (lf 270233571774644244) (lf 66524816023593) (lf 9445746397716005126304) (lf 3277151))) (node (node (node (lf 1105927) (lf 10469965852) (lf 1105927) (lf 1105927)) (lf 2886000675) (lf 98531217785703672605851654) (lf 131957302051020)) (node (node (lf 1695919) (lf 12885590080) (lf 1695919) (lf 1695919)) (lf 8560081976655523119240) (lf 1958095) (lf 8255283261)) (node (node (lf 118209782145171) (lf 131956831289446) (lf 118209782145171) (lf 118209782145171)) (lf 132503030849705) (lf 121510666272924) (lf 3178785)) (node (lf 990878240020267148) (lf 4362575931) (lf 59380607778852) (lf 11275395112))) (node (node (node (lf 40134926082057) (lf 11275272232) (lf 40134926082057) (lf 40134926082057)) (lf 11611218085) (lf 119310502125705) (lf 140203907735787)) (node (node (lf 7674638256168252833928) (lf 15033172035) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 129205167055019) (lf 132505178546321) (lf 17181958382)) (node (lf 119307280507029) (lf 3959873587) (lf 105785658223678075989245982) (lf 3211569)) (node (lf 14966595743) (lf 69823216705583) (lf 127558852591782) (lf 1695879))) (node (node (node (lf 7379454317793297612932) (lf 17047060606) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 88859811120685952352403462) (lf 1695949) (lf 508967238012370992)) (node (node (lf 46731190542357) (lf 131954818023496) (lf 46731190542357) (lf 46731190542357)) (lf 1062946280693858444) (lf 51682885648454) (lf 3252619)) (node (lf 102815008792731) (lf 279253966913945622) (lf 53332622835744) (lf 3227975)) (node (lf 53328528777233) (lf 292768064666533920) (lf 8121032745) (lf 92369177608216))))))
set_option maxRecDepth 524288 in
private def p2295020 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b02566c4a70a752b2e29883b6959322ac459854b1151260e26f8982958f02240db498f8c7a1a6221bc41b086d227e44f898f104d2b1602580490f7605a43db4ac38c12198c34d4ac183d2103229fc1930a7d2afe32f863b0d312af6060833908192aee221850a95731a9427785bc956f04cc28749c987120e1c09a89c8956b04c40b34ab38a06045c0b34ab18c8a1b52557c4a1093a11a2556c84d131e2082555c7bf0c0e1f624aec34f12b92aa63628aa78d4213c2552c4e50a052a8e247853a95431324340454180a20aa229ec541090614f254fc6ad0d892a763e580c09537045c2a1850e9533189c1714a9785ae093a54ac18303752a4e14486650bb52a4633186090bb52a3e275854509fd2a3635686d6951727844f3821d03811bde3d886f700091dee3d7877a9513048c0ab4a8780ee0b0a542c1170a051c3e3d7870e9507231c31988c9117e17dc27286c109e61a7c53fc0f50b7629f6128836c94af198c2ec415382a62522392c0d70056058c03d415382a61c9406b87fb02c60db4016887f04be01f2392c1c3017607a43fc88ef123a1fec48f8a5714fa01dc108898d042e2184420893d11960f0c2028329064602b439286c90d8a16043bc86b10d5e125c3c7c78f08f929f60a9894894af25240ee8a5707360e6440f807710c10ad6265845682a7054c53e82b48b171acc1b5c3bf0d890ad60a982b501ae07a4028881f0ff601ec03c8a7f02b6056408b881f0712226409189350b161fec478891f150224ac07f884106da089c4f8836a8b171fec06b891f022e207c1c48899024624d454180c1060207a43fc88ef123a232c11b8517150214444e0892b0b1a162c21c89430b4a17a408085c90b9a191413c837b14e2100c190832f0d36251a541c1df1503143c22f851494ff1fec06b8079103e247c1cd88990712077406082b9850e0e1a0a9c1e900a2207c07a815b02a60e6c08b8a56856b035c0f48051103e1fec15c80f50056056c0a980790736045c15a838511310ae63fd80d7057229f403c42b985720db253ec02d06d929ee21284f494f301dc2374a778b5616b44b44a7580a2299a539c6a109e529c608f811b12dd259e1df896694df09a41c54a41884a2902536c6a909e529ae2a1851494d309bc2e64a6784d20aaa532c12306fd298e1a4833901812986198896392c602b252fc3a108091c7638e80ac94bb16942e44a5b83c6064252cc13902d9295e1c4889894ab02b43c887b10e35294e145838694a308042024a4f89ca13ca526c0ff1465292e2648580949309a421c85de948f04fc1c547898f1211f2522c1f907fd290e27284f0948316942dc4a3f884a17e42df4a3d80a20ab251dc20702a928860788a20947316f435284f4946f10944d84a35884a13da519c1fb1463017c0ad4a2f82720e22516c095038128ae307869c8f170a0c1c3470388fa1c0c3c54a298b4a289e13485cc944b025417f4a23863209341724a2183c2064250fc05f02ad287616d82fc931b08644c64a1b84ea0df250cc043008a0e0250bc5bb0d3e1b0a50ac5ed04ea0a9a509c2750bea0aa2508c0ef0a62063a507c0ad07d2283639087a90ee9282e31986c29413036c0604a07826e143a2ebc5d7057d281632e85d8940704d4060433f867e0302500c66313ff110c2ec49fd86aa0d0406047858272143a18bc0db062e030237cc6f90f0a11f24fdc5a50b7527e63d986fa888b1124306844493ef0edc29986e484731ab43614233846602c411c49f5818e031420149f38c32186c2dc49f183c614cc2b949ef89ca14024f6c4550192114a4f5c5a50b9527a635186d693cf02244f049e587ba0dfa0b4c51d02d1278e35186c493c3277c4c480c093bf0b4c1da49dd888614524edc281049d27663c3847c93af0e5420249d584d2093a4e9c5650dc127461ee88ca82d308840b449cf8a961b5a4e6c1db076d272e14082dd049d272614380c0938f0b5c17b49c5867e0b0a4e1c25f068e0b123c0c7a90f0127062218510937f1acc36249bd8b4a17a42de49bb8836107423749b985ea0bdc2558096936f0d0c4dac25f058926ce143838492bb0cf4060436b92ba0dac079449b88e211bc24d84369363139427a49af8886177a39bc7b30e6d26b61a1825f057526ae4d58343068e231a4d5c86706a221ea3aac7b30ea9236646c80189353136c23849a78fc6241c06049a5919e1f644ae49a3913e1f2c00c47578f521d5a4d0c51d045a05ba4cfc51b126526760f1818e93370f7436b4999815a11f438e87b30f0d265e100857c932b0e74201499383c203c40a1499183f210124c7c5390a6e12424c6c22b0181262e05680630e361ec4385498982fe0eda4c3c5cb0d4e0e024c2c08905fd1c2605687090e49260e04480de9303093414d497f869610324bec21b045e03024bdc41f09e925e617f82fb04960b924bbc20707fd25d6270859e92e708041ff49718012004c133496f800a02b437d87b30e391bfe00286fd8dfe1bf24b6c11706fd25ae2158969800a11f437e87af0f11259e35986c292cb13841a9869a92c71c6c3d8875c92c3097c30a495f844a0854060495d84b6098c00c495b9142229c4acc42509e11236246801892af1a9c1be49558246140a093c1270a9a0f444a9c5010d520dfa4a8c5450af9253e2fb85e9127d25362fb889492971f1c3e783950fed) (ReplayFast.packedGroup 6 0xf8635c81d507c12ebe0e481cb0dad2eb639f820e975712dc25a86d29753105c20c86aa974b0d945d24ba78d72153c1f04ba584a616a45d1cab90d552e8631685bf08561ca25cdc85317352e7e32285da973b09941b64b9b801a005c00a87a897331d4c13f4b978c961b4a5cac57f0cee1b62316c62d0b4e16ea5c9c4e709e52e46324862d0cf90f861f086d6971f10ac4cc4b8d811201e246ac00d11a91c5637c871497172e1c4974b8984d2045c1c74b59917a2d625c3c4e516e92d060068b40970b010c0208156970710e432285d897030f541eb870496ff134437c879096fb03b40a24b7b884a11625bcc20703f220e25bbc88b002e003400a882c96eb03fc2794b738d72273a5b8c4250b792dbe32586d496db1c143b2843e96d709d42f68b6696d309d45b3c5a50b992d96300842514712d0e0068b429673003459c4b638a8e153c4cc4b6180b208140ad4b5f872e056c0aa805914e12d7602982a881d713a408d80ea968f00345a34b5b89d213ca5acc017002a00343f14b578226042c4264b55962e22a2587c173161d2d4e05687ab0cad2d4608981c0969f13144cc4b4d887214325a5c61f000a1d641664b49838206f40858190968f005400b87a0968b0f741af839713ca2cdc1be4b43802e00544d14b41802e00543d848d5802e235259fc6d50c8a178a59bc271166d2cf62a1857c96772c5c2a186e096630f645984b39802e00544264b3784da29c259ac42709ed2cce058835a96630d7c138837c965f08040cf4b2d8bfe2162595c1e101e2051a594c3270c5e2662593c6690c512c96208877f12dd2c8e2038a63164304d41c44b1f8686101a56dcaeb002929de2ce859b09b61bc24ecc07309be037a177c2ef05da00f24c0c187076d23c646e83b691db019c06f48e186720d2447048e98b521aaa472c63310b92386060817f077123760c6848a91b3241c16b82db001a235600a87d091a7152c54648cf85a60b5c3c680c0916f1bfc31c8788910f1ba456d40198fe60062435c7eb110d202e3db880a909b1fdc435482d8f8e21323f1c7cf10591f463f188d88f771f9c3e847b38fde1eca3d8c7bb0f611ebe3fd87ae8f531efc3d447a18f861e823cbc7d90f2d111625d844489231f7c248477f8fba1dfa3bcc03f0ef11076027841c88231f4c20847d5809a2602224c4bb0891111e25d84468f1b1f7c3c644418966110221fc4b3087d10f6259843c88831054220443f882a10fa21ec415087912463ea8490802f005c248400d801a124200ac015092100664748018910f238400c480b90160062435c8ed003121364438018905b22dc00c47d191ba00623d9c8e500311ec641680188f5f23c400c47a9909a00623d0c86b00311e5e46780188f1b235400c477f91a600623bcc7d10031122e2458018883b107400c441188220062240c4810031106e20d80188e0f1de438347778ef21dda3b7c7790edd1d8e3bc87628eb71de43ad47498ef21d2239ec7790e791cd63bc87348e331de438c47138ef21c4a23ec7a108f902b63d080ac800b1e8400247478f421d1a3b3c7a10f2d1c463d087108e031ea438047538f5e1d4a3a6c7af0e991cc63d787308e571ebc39547658f5e1dfa394c7b313b11bee3d986fa8e471ecc3b3471f8f661ca238bc7b30e2d1c6e3d8871a88fb1e3423e43698eca0da2056c72301591c6e38d80ac8e0b1c7c05640058e0a0012380c70100091c1e383800494e3010c5384787896e1e1a50fc41914ed26ee1d18a1e893726ec24d498b8082262a556c8531559227e452889e93f717a44fd4445883a11124f2c35f13c909fe022827e84fb011413e4129808604a232cc4b70cb1134625884d08caf12dc32b465b896e196a2afc4b50abd156625a85588ab712d42ad442f882610ba031c04100c5018602080608883011c220443f808e10fa21ec0470879133e25884ce8abb12d42ae412d808604b2095c04302552a4e3058a92862f12fc18b407d809201f203cc04900f101ee024807a89c712e42714145809605120a3c04b028d050e025814293030c644c04297809a0a5a336c4bf0cd90a5602682948537013414d4573897a15ca219c41b086510d620d84348aeb12f42ba4449883a1122337c4bf0cdd0a660268298888f1074223407f809201fa54cc31b15311c960248724942306b450849f1897a27c24c9c04b13252c7632589ea963714544854b1994e61b1258bc4e50246140253cc44314f11c8639080ac962b04ac4fcc00513f21cba589c6450dc91bee37d80049623019c15d4b0f81ea06ea586c61308e52c2e06482ac96130b6417b4b078c8a172a582c5430dc92c0e09f8388960314740b54aff869a0cec0604afd85ae0ed24c1c6610c511ce603989828dfb05dc00286fd0e711e1e23e86570f0e1ecc3d24afb8a3a136c2cd4af98a86142a57bc14107112bd625384a905f52bce203859308112bc609c850c95df0304576c04b009a0e1254ec8a51539164634a85910d2d2bae16d83b495d3197c36f4ae78d5a1b02572c49d094e1a62571c0d900792b6e56d840c95c3063c1db4adf8aae15444cc4add957213c256dc98913f92b6637486630d291cfe39f80ac95af15ec22684fe95ab1f9c2a1850c95a702b4105873f8e361ec439f45138886144a568c11702d528361f38a0d01591c863d4872089fb13f42e64acf8c56)) (q (ReplayFast.packedGroup 6 0x308c3c48c010a46300c02c84f702b616dc5d0c0cb0559148e1d18c2311761e3c3b1878910ce1f344cc83351816148c07c8ba08a47231c45d83a318460f844658c410a46230a600cc23180203e408086ff16f70d9412985a916f5300661184f309ee315435486a509d216dc37f8b7b84d60b241234b49854e2c3e1348386957f042c089877e93771e242d486fe8a471f3c45e85231306130426d8b7b1171260e2cf8abf06763032291c9830b3e167426084db0a4622e402f89bb08ae045c21c85149307158c2b48b59012a2d221d5c3ab100a229c4c18b0f180222bc3748a9f116530063198c0097630dec1554b0f98020fac1d18633115e1bb437488ab11661afc451889d0c6218e458780ff149a07ec0fb8b9316fe1602587c8a3113a209c1e2876b0e062e4c5878bb097231ba457388b28597169c5c88649064a0b2c310498398c20eac44d8805114e260c1d18c3d1146227431986310c7222bc54f86c5155222cc35886e70e5222ac3c98207180d319619183d507f9260e630862b0756226c40288a707460f0c41388650c6618c431c88af18c603d40e081bb01120db4175825d18ba317c0be89831539318e43288a3113a1f245f484f309ee315435486a509ce13a42db878f0eb61c1c11d8bed18be07040dd817d01122a741808c17059e07c4123815b02aa0a840e9840298c30eac45388051803228c44e87c917de1b0434f86a10d5e1ac42dc84f3004e10ac600411983e2046262fcbed1346023c0e04bc18c122f0262ec8a517da07040dd808f012a268c0c28b4297830a442ed46bb8d821a8435786b109e213cc013849501f22f0214fc29f07050eae35d88130756315a62dc70718ab10b412a8a3887571acc617881b0dda1ba440b881f153e1b041e083ab10021ff43188c551002203c3da880909ee13cc24c84e90f1e10b4383823b17c22fe262cc35f189d315e2c5880698a70b5431446bb985e1aec6298c4298ab03d45fc4c53924e21cc628c34b080d311e1af8a1a98871acc1b588be94ef18c436146bb8d661aec53b86c497930f7436a4a7798621acc1e08bc914ee311c6214c4f87ba0eca621c0f518861bb441c8bf910ed311e3598c3107822f2453b810101f20e8c6128c46989b1d8419a4c4781ea308c1e083eb0d6618e462186e9174a311c1d58c4b8f1e1d8c3838041008a026c0528c49866a0aaa1d5c6b30a8e2ec41d58a8c988f21045fc887e988703d441e887b17f330ac0e04a778746308c5c284f309ee1aa427384e9093229dc6128b610f1e1cf4620842d174e1c1c4cc817707be0b241d94bc98c6230c25e0c78917de1bfa53bc3eb07462e145de8bc10dda1bac48a89470e5229dc3c44bc187462ef45c283eb121a24e439487890dd229dc49e46bb8d66162c35d86c494ef0f845e046bb8f9a22d445d88c70d660f044338829186218c431c86bb11861b9c4658bc901ea03e40808ba503761c1c0b9878f09ce13c429684250a86154445c8bf914ed2f261d184f309ee139c274842d0f1e2f2438380591812032c0ad46bb8c561f3c45e87cd116a22ec46383a30aee1bcc3658c4101ea03e408081c10376022404780951886030418086bb00b208142c080cf18120ab438385b70f1e311627384f08d77310408080f907461aec0f9857d0b0207542a481590e52017c3c984d0988706040be8b590fc6197c16c862898830e8c5c98a4f16c228d439487930f3613442c0857b03e6157a5e0cbc9013e01640ad80cb18120aac60586ff06ce13a435585a517812f26394879b0f1e1d241d183e1182e083c1ef815502b61b5c029855909ca04745e44c3f8ff223bc4cc4c3d865230ee101840498732b9c4954c3783e6047c0ac4c35880e2bdc5314c339072042c089886a98631acc3604c2f8d6630b631986c098570db41788406985318dc3604c27839207141d94c25896212d42bd4c23882e104c2784c2194321f1260fc3dd06f9307625884b70cf52fbe2d48bee98370efc60cc6b31415305e5c28bbd1331305643787c110d22662609c0f512f530461be8b3706fd2e265c48158981f10f42e64b7b80be2dea606c5690ac603040448b489817014c12a82ac98130ab411e82aa980f10ac2128bd28d7b07ec0aa46bb8e121c1437f85a904a62e942de86bb0d7a10ac3c74c05812a12b25c4cb890555300e07c810117432e9437f463587b60dfa316c62d174218d43944c0181f225a208cc0f90232055252ac67d0d020c4452a84ce97ff191431448d5920e23520fbc05903ee056a5fec917002e003400a801897f7136c2cf4bf98a2e23025fbc11707112fd6103840497e70cac4334bf187ca0f8c38e4bef84a616ea5f6c10b0226268a5f5c1d302a92fa602c820302b52f9e1058580877b0ef44b94be584ba289400b4be3854e007c1554be18216044c4054bdf855a05442014bdd80be0aa25edcba906be22125ecc5ad0b992f5e021804102b12f562a4857c97a713442c04bd1896212dc33f4bcf892a13da5e6c32b08052f2e192830f06260a9c2db867c97931e3c38388e986ca23a25e3c4b1096a15fa5e2c49909ed2f0e262857a97831d443cd827f0d720f7453286d7177f2e4c2ac4bbd882e104c27a4bbb86420a9a5dcc32307920ff25dbc79b0ab10f8635c8baf07c205525dac3290406100a5d9c1f103aa05525d8c4e70a8e14b24fcc9f90259) (ReplayFast.packedGroup 6 0x282a504c1db1411178630684430bc1348625d84bd0a29050e00a8017083a1eec2b285150a1614640a14b098c762c2268fca730d813476374840894ef1abc53b4d1b89ea1a942dc4d198d4e16ea68bc5470af926ee2d389ba871b04d41c64d158cc6341a689c425155134460cc85808cd719ac36f4d0f82e207740b64d0d86120c142e54b9184462e42685c65d13fd34261a882bc9a0719742ed4cff868e289267ec5f711611f2e45887cb0bee22ba5c8c21301811f2e45887cb0bfe211a3e5c7cb113621941a3886504be0f0c41385e511620af41b68bed050a17a445647cb99fa179445885e90bfe22b4423886506a21f2c67f88ab1722130468388b31a0627fc4544d078dd21b7a681c54b080e07a42bf4b9186a21a6c34b862b17211f2e1a886450cba199433188b30d5a1b4c2a18d031a0e1bb43418ac912f2110c20388a50f96034c06081dd0a29341e459869d1a0b18ac5734d038a86198c33288a50f961a2426d84df081a2b2406081dd13b934060dd81b70952026267fc6ed09b61a6a67ec8b10bfa228218bc40b0812332418b4cfb8aca33e637386dc99ef198c36f4c03980613fa67ac1810a6933ce50d82750d4e172a678c6670dbd33be1a3869496530f3c1e8871b0eba1b1436486b116520cca676c7030f3e157a675c32f165318dc594496f84e209b44b741e583ca050a64cc397193133a6103857c99cf31d438e4ce58d52140a671c63104a625a2670c12308762a9266fc6330cf933760ab8cdb81f2040437d4bb1872e2ec40ac4cd998ea0e0266bc4951331335635886c499a707a42034cd187fa101464883cf04122662667c329041210120a3c1e5028d33362a685451331332e3198680999307741c44cab842632aa663ccb10b7133161558c3d080a0ff418781f1141d330e1ea83d7133132fe3178cbe99830c9c5948999197f1abc3614cbd8c9e19244cc4cbb805600dc1604cb984c2023c17f82f50c4a0b9265bc1fb0af932d60ad815901f204b2094c0e3025132ce2f3864b14b92c762f38b1c99631a7c3604caf8d461b02656c54b0a9a283a655ca63081132a6288850b03ca03b40a14ca78cee2d3c35a86d4993f1ad464f4ca589ca13fa651c9e906f932861ea83270805327e35b8998993b045c2864c9b80a20c8415d4b4f899a2d3a64cc6a9182126561038994992f125c4cc4c9584021602649c26304b6268a648c3d1191f07d41ff4c8d87020df438081d30e6604aa645c31d0dbd322627284e90b9a321e37d877d0879320e18c8c82990b060c1db4c83849a0b8a19fc353067d320620f846a98ff10f463ec7650f1131ee0ee814298f3136c23940fd80a603f40ad4c778d461b52501c38707120a4c5014121824204744b74c7586c20d8c37d498f869a13644c74c738c6630b4212869f0b7131c63568c6f87a61b5a631c54b0da52e0e27f8b830da5108627b8b930842266262fc31d052931762dc8c5b8d4a13c21d5c83b02260eaa606c825022620b2603c4cd164f08142c0461b8c361aaa574c4e50a9613cc280814b0af92af61ee8b7293070d7c1ee8a1a88cb167c232859c8e7b0f6c1ec8704823317fc08c452391f6110c49643ab9076042c3d94179840e1604278849509a104662918805075605e439e811892c303fc58c473d90ca229c36488a3113a1f2445287cb0d8a1a8435786b1155213cc31c802701ea03fc07c878f104e1c1c0e081bb0476022462f817d1579046629188650a461f24453880507461cf4350896109e605e455480271146227435886af09321e3c07c8707047603d407f88270376070437c87910d5a22cc44d8c3d0112317c0be8633153a22bc1808119133222ac0f88c0692c305e4364473d8d8a05e62918805114e0eac0bc873d0d4213cc07a80ff01f2040441381c10376219441383eb113a1f2445287cb01120f1455e876902fa1bfc11d8c5e8e7b2194616897f115d1aee04481c082f3148c40288a7114622743e481790d421abc35886bf09e613c407c810117de25aa0bcc5230d7622bc44d88650786209c40283a3114e22943e583ab18de22ac36086310c7218ac63180f5038206ec0448c5718ba317c0be8a9d15fe0b5433082f70d32094426d8ab912b5046639e8523104e226c40283a3114e22743e483ab15d222044b0825d06da03d408c823b18b504661b1811902f203aa4b0c8a50f962fb462e81c106da18ec4c1865f05e20bac26d8695164e2582574cc0d15d231725aac5430aca2d52606c6e1002622943e585650ad230340a2828d071d31be44d88650786209c40283a3114a1f2c10385810d82130424b862b0c62318c07a81c10376022462b8c5d18be05f454e8aff0cc21a6262bc25d06d91aee291889b100a229c451889d0f920cac31986bb0d01148e1d5852318ae2004617897f1035310e0e381d50af907161e581c507fd148e1d58523188630bc63747558eaa1e9432b4c6f924e25fc4394c6d80a6055a621c523188531ae089810b0fa1148e1d5840b0a450d9e1b38c6989d21aaa633c31106120a9a630c6b307821b120e2c1c50761310618487869817169c2dc463586be047c31a4c038d4a1732291c6b3075630c431986c5077e0f04463882910ce18c431c85230a4e139c27884f3084a03d445c81c1037602540b98b590a5a150c5fd88c30a8e232c600c65f0db9148e3e688bb0746))) (q (q (ReplayFast.packedGroup 6 0x222c45e8de30bca245c698891f0d5a2c6c25d881116e6048c2f288bd1bc61a4444589171a62247c35684bb10222dcc485c1171a42242a5b9c8d10fb612bc1c083831b2e0f8c1f28d3b19ce31d4154802502ad12ee48b88bd1bc61a44244848708fe12ec4528ddf017a2dcc4858d210266101c10f8ae096e722f46ef8d3119a6247a27dc4fb0b992c6e48d8691111609a413a8dd3122512ee44584bb1a62247a25dc4bb097a0f744f28b73022e2c6a348c8bd0d2220446f2890f1896242c48b8d31123e2ba44834c4b8bca22f46f18691102212ec25e84f91aba241c4388b5b1bba1b0431c8631189603d41b6825d04ca1e32625c9170ea2179446884af172628d42798c4b0e5223d4352877d0c1210f453489129bcb245c25c8dd5097e3782348cdd5122e12e425f86911bc31bb46f046919baa245c25c84bf1bc2243c34886e9123e3794669890a9bcb12ec25e8de49bc7245c25d84bd07320e8c44588111bc61a4437486ed123e243c669890b1bcb04e428a4cd38a96334c2be4de39baa245c25c84bf1bc31a646efc34b10e1100619484009a631ba46984ddd897a12fc35686e5123d376e0d583ba9bb3038c1c04991874226426ebc36302360e026eac4bf097a1b94682891e983f0d7c60f4dd3897612fc2f14dd195fa004400580c102fe34026e7c849108a0e5442f4dc59b8a21726e6c86110b62174325867c9b972bfc31e82fa9b930e644644dc7849e0c8413482a69b8b17fc4a24dc3821e0db26e0c383029e0aaa6d7c5fb04aa10b46d74dbf86da36f607a8d1e9b77017c1554db985ae0a4412e824e9b6f21542ff89289967045c0aa4b9789ca255257cccb3172e10e457c4b9997322e0251eca3d01bd2a5e1428a969b6b0bec17a862b04a216ea6d9c633128936c642c832b1271179e2f385ed0bf624fa2f3c85d0bce216a6d7c6330b7d0ad64a4893b0dce251202ec05d05692a8e2428aa296b7040462a475181f22d6a13fc6fb0ea209fa4a6c88d112e367c4a688951b5b18cc53fccb114fe347a6d4c0f514f9369e16882f49b3f369c4408da911161f1c5c88193112e36bc6cf836d0216303416888629b3f36a410f87c711162e4411388911b3e226435c8301100607a4431825f108a0e8c6d64daf9b52087c3e3888b042627f44018db107462114431825f1b5d36c66d487c711162e4410989fd044e22444408d9f11321ae418081e910c636b46d7c36d03620bd26d6c7c5110a094412f88450bfe1b042be85810c6218e45b18b0b819e2c2a6d5c69b093e1a526d3cda904261f1c4458b9113fa218c16983b9030e069c6d382fa9b5331444314da78c7a18ec5bb4da58bfa368e2128d1a9b4305fc0db4d9f8dd21024205821313f9367604782fe9b3723c45344d998dae0c4c3694d97840a365602c81589b2709944314d91815a1eaa6c7c2d505f5363616982f4952b04241108a949b17038c0964d898e421ccc0964d878c721b226c2c05f02b11cfe39f820c9b0727a450d4a9784b22a5a645cc8b071d284e13a805f14360e0c50982ab06c20954194832314e12e7e1348b9e9b030b6c31d865d0c5134ce0c38534998b01c40b34ca78962329a52ac04514a9322620b8c8898ff17e463948f1882a31fa075c0f901d5190e00788f08c83013402785dc86bb1904242864286b30d64059835c99830cbc6604bd1873a3312594c3ef165110865de842094ab2f4452a4c898d4a3222608c39718212f2e2fd8bca99cf01046734429882610a2656c4b5195932f625b8cbc969f12c45a74ccd896a33324b7c04512dd326620b8c988243010c0904adf896a2b7a592c77916492d8e25a8b6298ff12d463f4cff801e34ca65cc00b197130fe48e8c3e979b0e7c5e6415381ae054a61ec63d19fd2fa61ce8c3c965f0e745f440eb86c603aa588c3c3165d29061a28b108bd717ac5204d0b8dd233c25f0c6091a152d1e0878be0968721c45a348a5914a2d0a59cc91b1671175602685d4888b013c2224449809e1122223c04f088d35fe0e081bb011e060c3d74d73923e00346b94d7d8a3a31e26bdc24d052d339e02c805319cd2dc62d285eb16e135e616d83ba9aef13042c0415382a608d26bac3470d2d311e1e38c468f471c243d1855a9ae7247c00b80150f5d35c60438009007600b417382ed076e037c25681a9031d23c6009800911e135be1a78d2a962309845884d6d8a2a11742874d6b851626be30689ae98ff152c2a38c7e9ad32bdc0604d67876e359631083889ac70d3c03382c49ac31024205833d1721357e07f8a349abb04fc28a4d5b899608242c04d59899615fa6abc183037d10a6211842912d135562a589cf0d4213fa6a9c43b16cf17ac5b34d5193e214526a7c6ad0da535361e088289a9707ec2c04d49868a019c694c26105891d4e07683888c4303c4694427d8c9618cc2f3867c847f169435689990e0a18c432886210ea6174411f827c9a8f0f5432a86d49a8b1ab45b74d4384b6098c3d74d4195321b9269fc4a3086d34f65c8840682f714ac0bd4d398c6634e269dcbf10e3a153c36b4d398b4a179c2dd4d378c662b9a69ac13b101534ce69780c09a6312fc25e86dc9a5f04ec1c44d2d80ee0b12695c075058934a60f081449a4f176c22e85e29a4b158c37045d58baa111a017c02f086d2a0e54188c096830af406c82c0906720cc5a04d238d5a) (ReplayFast.packedGroup 6 0xefc1e18e59159220dc43a810f15fa388470e836c9cc72bfc17f4e61876a0e1c6bdc3191af518a616d86289cbf36642be857b175e39760668ad29cb70ff41ff83290e7d39665468e5787e215f272ac415082e236c2a584fe9ca708440db4e51895e21d2727cc971505393602180470a09392625984e50a961b6432a857d03ea082439084f30e6604a26f9c0491be52b1e0078183158e030264bc38f049a0ed2541c38f076a0c6414b406594a62a0c0328c97107238a449e4e2384ca21aa64bca2f00ca388c7248861126a2104100839f123a23bc3fc8951078615f420286c50d9216042a6832906461abc64b4e49945e01941c481171c91392e71488209c932a7c1e18835095e20da723c20107860ffa722ce2910712e0e1e18d1280cb0194541c8cb145e230c460854b0d5a22fc28f84e5150618245c14065870e0a44032893d02c2390e4558e41877e2a7a0b0c10f06da3884435826510ed01961c3829100ca38fc087836d1c421ebc132887e80cb0e1c5178161089601941b583cd07122b2445488a71217045c4f7436b8d5a2a341b58ac880cb0a44134810f0b820db4710825100ca045c1da82c71c3a152c28089ef0a0a1aa420b84ed0fc21f4421f847f0036242a70ec7bb04ca21d20b0ca2f0a3d01960b0810f02ce2bb470e8e2101a201940e08481091614ea71fc58b116538f635686d49ab307fc6ac4e3b8a9632925b6c4b316d938e620a8d5511b538de0218047154a1f9263ec54b139e3554521857b0d6a1adc21f849518f938d651a8e2d01f6040c719c2530dfd38c604787d09c5f107428a4e2d884a2b7451a4427884e13c2715c1f50af91c9e0828ba50def1bdc3934e239c4620fc46489491c531ab4713c3c30d89389608481111099387e0878e1e9c472524356810f11921b1470fc3bf06da21f445882651c3d1b4e6cc87870da505860b083889c4304c47084e1f8fee2bf44f0884d043a02240c181b69c3b38744c480c09c3b0a4c1c749f1827e03cc4f88d5c9c3721fc70cc25d1c2f09943d74e1584b6098c4264e13805a00ec2364e11830603ca707c08b038137f600680171bf9383629b85391bd9382e39c89e09c1315c43704e078ad61b92702c4a10a75380e1148217018133be3058cee9c0321f431e863b167137fe2b586dc9bfb00544054dfb879e0c9c1fe4df9959634ca0a1c00d02851ce61a6821d0e7137de006880a9beb2bb44e44a0395da280a6f9c073018115862b08d72888b178c22285da8cd319a42f14df18bee17f447f4def830e37aa6f6c00d002a005c3dd4deb802a003400b886a9bd313442bd4a21944206da6f3c015002e00343d94cfb8cc633ea6efc4db1bbd379628b8aba9bc701442354de185220e1a6efc6630c121a4a6eec32b0809376e08b815894af182452b4a018c1228026eac0170f2d374e025804f0a21374633380c09b97111c2854317862e1b7a6cec621076d35a633185da9ac308ec00c41e583ca142a69ec9550abd02d605a8dd09a6302d46e5495d816a2572690c0b51a79282605a8a08828702d40a14cff816a33fa67cc0b51ad132ae05a8d60989702d46554b91816a2e42501c0b514050cfe05a833e97cb02d45f24c35816a30d2006c0b50019005605a801495b702d456d4a63816a298a470c0b511c1005e05a8016964702d45914887816a221a4e4c0b513912bbe05a8aee95ff02d457f4a8b816a2a2a4fec0b513f9279e05a89e6931b02d44c6497d816a25f24f0c0b513c1030605a80c092bf02d44af4b1d812a0bd457a803703811d8e19a87630f05247e2fd85ba92370a840ac49178e6204b2489c395078e0ff2487c39b14c9242e38387828e9f13944ac4005800a1d3c12b48f580f60aea45ec43b09fd21c6089808f037d204631b86c88fbf0c3c15340b59022247c35680b48d2318cc36440b5985a02d225fc275163912f60cc857c8973087c20344af8a9627ba244c19909e5121e387806088ff16a41234357849a0a5205fc1170a0902f63188728816b12bc25e8691097e12e46ea89170d261bb445e80b50d2e02fc1ab86e7123e2a7c243848908fe02f2348c4bf0972375448b86910d2d12f625f84b91baa245c2578693097a1a5a3c6c131071512f625e84bf10e20d2c37286f28977097c17b43bd878e0ef205ec3bf114a02f41e1890b153e247a257c4af121e12ec243848908fe23d41df83c310e2229405ec8331baa245c25c84bf017a0db4132825d0f1a060c1dd82e705d61a640db8593037d02f63ef80bd016a042c08988cf0f1a09746ed82fc9217245c25e84bf19f123d66ee86c4895f12bc47a490782160db247ac811123d234651a885381ea0db2408c4bd097e1b92257c57709760fac6ea8917097212fc36586f3095e1a623edc275070512be48d85e511ea121c244847f10e20d1c4298a9f077e0f0c4528833095e244c483881115d2242c6cb44af86421ab446887db095e100c1ea86c10c7218c45b1857c9227043c1b682e7076912be35688d10fb612bc1f88207151a273c36a85470af22b9c31c863116c61e246a38c6706221d94387844104aa16dc155845300c123d61cf88530d230d1c43844bb9236245c25d88530c16183c48988f5120e10943488a3496e709846ce4b1b84c200c417f488b84be0db2348cda9137912ee45e8dd5122e12e425f84bb1bc2243a25dc91b0d22)) (q (ReplayFast.packedGroup 6 0x27c138870b05562cfe5f180608003153c2a183d309f200041c18b35822e143a000cc230001109e2218513022e2cd2000c4b504e209b46e48d5b00021c741bf8c750d52109a59ac38306fe09a43518b3e940f399403288250f8e054c4478a9f0d5a1b041df8e590c5622044318543020e2bf4416863304ca023c44a83b185fe281c57f4107820e0ec20a9cb351186054c7224b3582a638444248829117e019444187cd116a22ec6a888c90d5a2a7c3608b3507ca0f8c21088b90a3623042a584bd149d108631c86310c0e10842a38e4a8843353c6ac84bd0c32108259ac6ad0d822a7c3e688b51176234c54686d51182151c2a786190a3622e459a8e5d03fe122435484e91c91397630385810986392e71a8788966b040c59a4e4992de0df2708c1531c96054c1b58e2902921ee441588351cca399c28d89cf939e20ba6e7caa70da9372602180450705349e45583bf1662396a2bcc8450af2215a0a9c15311860194448885907220f4c49187e911be24ec35686d50c8a043c1b682511b922cb428d892d09fa3a2449b82691a4d372649d892311f62d96303842515ba2d926c9c2650fa1054e03281531b9e35466a88dc9110535461c8839f112d054e03281531092354428f8a9f077e043c423884306da0ec457e82650f51354642283d310aa112c28d88571aa231f20a9c06502a6220c6c983dd1136043c1b68c85076a092c3f1826510cd38162be8e5d0af5364e0a988c9117e05246c988b90a36234c4604d9383261f3445a89cf8c0e3a320a9c06502a60f4c568810f06da32141da824b1b2620b20a9c06502a6273c469899e939f043c1b6851f0d5a1b141df88b110fa099457e884d076304cc708415382a6146c1d8888d124215e62a58c708763054c28d844b021e05241d8888f1d060db21d8c9cf18f9054e087851f02a62234356887306da099412e87d10266384407988a702e60d7c1df83b082a70524747810f02920db412881530fae23344798e050d5a1b045468329064634ec31886390a8e1ca20a9c10f06da09440a481930bfe3924132825d02a610447484153821e04cc0a984390af22a32748c7791d193a3e0c988890c0e22143e28e8d884a38b451a84f104a609542748e698e021cb408240019ab6310c38e87051cd21cc4000812a9d1710ac5214e8987a60df44f483d306fa255c15386a31a3216f419483230daa18642158ade98bf177c2ec824918bd13f613a85f31b061f6c4ab84fc99e709442de416187a609d450d8d830fb633cc1b0836303aa1954095872f0e66058437d4e6f819639ba743c4f10f120094274872b8e560412742c37d06fe04944b74c7d89f238e471d84b318f92d4e63789e90db21ad461084b716a53a0e2ff88db0fca24241288e0506520c8c43a8a8d04ca09742a787bb0e0a1c74070873102560dfc3538c751cdb10b42de4e058bfe100c15382ad03ea082413887050e1e018400e8c548af3109422984550af2100c1528e2c8a63023c0e081b7007a14c47024e6998461bec63a84e906fe038c2794e498bfe38b44364d55884a21b2366c6ab0d9a172a6a8c54b108a21541e98c6f0d460df471d85c70db1273e2a58e4d139e35544f486a114361404724888c8f0b17cc1e9878495a30f4c1e68880959310944de478584ea286c3ed8cf312ae17341b189e9008612dc32a84150a9e04ac397873318ea0586390832917c5054e6a880f280cb0584032892a82531184223406582c2232c49e8065159204a442082011cd201dc0a989031d0a15f42a18785126a139421d84f3154a03d45684e6982c228bc49a84e51cd2058456480651d0239b2094c36f0292064c51789351d0601dc48181291d0b294c4a1412989ca10ec28184ff09e613c40ea80e3004e04a4082871f0e5d3a0e08787fb02e2343c10e82b901812b260b08949127a232c3fc806506de21841cf8a2f126a13942798a4301ea3a0c0288e851082080456489969d0b0e7c2ff8e849d07107c0b68171022e07a42818581087211347414ac998c20f0c73c8a5115920ffa742c10f06da094470d82a9026229ba741c4c108d6240a4e4c07100922722740c109026205b205fc5f1087602fa710c04902d902fe05f8e209cff0cac13e4e7d82620e2273dc2c7049d2b5e2728ad7148539e61cf8cce9ca705fc7294e778b82398273ac13110990dae714883e82bf39940af836a9ce70e2409887ba9ce3152c2804e6f819e15fa0afc3cd115101960af8a2f126a24ac2728e6900ca057c1c481311cdb350c1b644ed89da038c2814e6b84b20aec19b8345018112be535899682bf019425783890262057c1b6825b04c621aa734c0f509e512be0328389022e04e4098815f1cd212bc1b6825b04c61f42734c36d04b6098c3dd4e679c5220da72fc10902221eea710c4ff0d4a29bc2e64e198daa351c3288b6280cb0584032892a95930c8c656406580ca05844308949119624f41cf87f906de28bc49a84e509e603d4564884104020f0c630857d07fe1014183832919592b2656486c50d6639844594ac9877e0db4459887f1c4238620b0c161117e058446187cd117605243568a2f0d8a23042a584e50afa122472f416195922a7c43b83bf078622ac41c8afd02c12b265648e65953e152c72c4a8b906a21cc576810f1515387654f83c31c3e20fa5fbc54b17ee27ba564ca9f145e) (ReplayFast.packedGroup 6 0x2652724c80f10121ed440e87ff0d5a2a7c3608a070daa31dc3c284510c3217fc38f863918ce1c4a1d8c785076138ee18d89789c73098c12d80189c6b042c71a43b3858e0eca71ac113003138ae410884315fa042c08987a89c47056c01084f69c3331d460840e981d21aaa702c6a90d4a091a6f4c76f0f1d373e3008e2c972b100c1978b949b0713dc0ad802100c532f670c88188e271c245b187991bd1114631b8cbc80c713dc2c0815b01922f3c22884d100c61c4c3cc4ca793c20d344c24ca180a6056a4b1c96306652e566508403130e153c5ca43b187621b5264dc15b1936100a5c7c08f10152d2635b85470dad281e35b85471cae1b5a032c3ef1691000600089490002232c0328899072a24f448e88ef0ff224ac5038861171e1b1455486c914ee344c358842b0c66240c668887f128e01dc307832113692e3e1e1884116a621fa503c001127a019444c892b11960e5448e88ef0ff2281c1e18e4719aa2aa46488a771cf20f3c5c74a0780021fe447788cb125621fc2ff858b116605244208e8d194e240a4b6c0e10306281c4b680f2994f2bf408783b7076a32140bf818705b60b4c3d78d731be609940478c7c993f2fbc2d486bf0d55327608481110f5d041e0838aa498fb10c401e41078efa10fa000c107118631f40004bbd87862ef263ece29177b20e4087888b10ed041e0008107117e38a441a857f96a621ca083c00100ca041c3568c9d193e22e4433807704be0db408481110fc62bf444d83c11416231c30789c2820f38a465381070afe1b6663e887c8aff0f4c1ca8e390afe399c087836d04be21d2083c6d918fa041a36cc4f9194e0f4c14e8149072a372414f810704be0db407a84f3177a1aa436c4d2786c6281a653c88319471ab46518e271049328e087836d04be218a64fc86704be234264ec829021e0db412f886698fb20fc5a9c25f1b85041e411810f06da098c12d8a9f139e041c3d04a5d8bd2297238fc5fd1c591b661e98c770f0a0df438f82011a2e100c36c85808aff0f4c2a5857f19451c7e1be871f06fd281e354836109e613c42168e688f0b153c71543b18806160418483b08db30c141d8457f87a60a7c6e4854b0afe281c0938e3b0db2082421d83110f0a2d4a63bc20908062f0e0678580940f0f4c2a58c7d1c761b644f485c706f91c7e14f871f09e61a8436786d50e660c44390471f853e038c095872f0e661c7c39081050622009c6e7429f896e12d436c41539c460db2000c0011246230c42c806511220e441e987e9121a054c0a4893b165a2a3414f892d0aae38a441c8d27125a21dc4918afd140e2f0c601cc8510d52f0e0878265011e01b401e841f1485281e496874f11f50a7e1c883d3151a150c0a4890d11be1fa40b08937084e23ec2128a070a16143c3538439022e16f414f845482c30e441e985f309fa05825b4c5f50876300a55dc4eb0a592a6e4de88c48d6b360c54d87da8aff152c1ca83d318de1a8c35086b50d6e0df409384ff0db215fc18885c7098f2d3c32b87870f5a131c3844a0786fe2a6c54649cf877e21924c3ccbd193e1b523c2c6d90dae193c5e18c9e8d9f1394274812a884301b401e41ff82222e7209bc1370a1907be3008e8c8333060c6bc80148003054c0328001117622d43e6888310921f3c45f88c91aa21e140cc83dd07ca0f8c44d81ef0a86151c2a586d10d9e23040ff88c5153e1b0431884210c72219c4cc88b90186144c09b84bf876a0b4c06041ff84ea17cc2e78987087232720f7c065110606641f183e5117e23243e688b5117615f42bd81ff015a1c6c38487050f561e443c185ff1c6a07bc21e8b690d5a1b046a786310ce6195a0f7ce3b148610fc21584bf09a1066645f88c900ca354444187cd116a22ec0f785430a8e152c46089cf118a109c45c86ad153e1b0436a86191cba066451a49cf84ea17cc3ed89571c9107be36b89e90afa15ec35086b50d6e0df40ff81ef09e209c466b47858002232445f80651092220c3e688b51176054c0a4878507ca0f8c2ff8e050a86152c36888c11d1a22e44e38abb1189271e13a89ea8f0b232445f80651aa2220c3e688b5029217fc54685430a96230472588c5084e3a3445c457998ee0df21d8c0cf015a329c3b08332852b09744e340019c5200020afc109022220b2000c1530292281c1e98001107e20843dc882b106a0e7c4698a8d1cce1e142a1883b084e273a000c065000215e40008a0707a601940a48d5102be234c490415f87a6057c469893282bf0f4c0af8c710a8e152c71c87e50f0a24bc71e85ff0d5a1b0432288751d1a18cc31c863115fa23e449887870c120c0414a85da8003281c1e9815300021ab454f86c1151a0efc3158543108e210c0838afd11ca1ea40038265011e0ec2000c10f140e0f4c0a98001151a150c55b8a9f077e22c443e8afd173a2132725c5a50bda09d43ed8e49822e143421c85cc9c23126c01d846e9ab70954736400180ca354427c810f140e0f4c0a9814900021f844828d5b1b6e2a342a1842711ee29f42a3854307a6384459a837e9c231a8c353836106c6346436a85bd0c3210a26adc785124900060328d51140e054c0a484f90f0a0f4c6388543096a151c000844b084e238c35686c10bfe356a000c547096a13e43c283d30bfe000446686ad0d82356e31986390daa18c43c386f91882)))) (q (q (q (ReplayFast.packedGroup 6 0x21ec714883d153e0efc4578afd1c6a277c14b8b6f06da291c74e4d9d92be3a325b7c1490b822a0e6ce8a828c9717042f38d230d5a170436586330c962dbc6e6464b8c66192c195867c8acf159c2e085e71cfe21743f8891511ce25140b088949cff1ab43258e9f1a45159e54f8e7f0acd3a861958cde9cff17045178e7e8acf0f0c1df85c10bce0ec47508931103621ec457883d09ca043c2b38aed13be263447f4ea18d5a192c74fccdf16df0fbc5b74e7f9cfe1ffa542ce271079159e21d8a850acd29262728123070629242814c0383e2300a74ec2650031375600a800d1ba93a6e21a8215000e00ec57f8a248e7f072c39f4e99837607040c1808f00313a5e29587869d2b104c20c85b89d27060c0dd8e918a6e14e40cc4e8f98ca0ffc0e58e5a9d1b0034744c539038139fe40d8e7f10313a1e307833f1a560a1c15e413b827605f40794d2b8c1e0cfc69580c09d07321463c4e7585060af2428c85106d539b64588c61107d38f608b84391549387e28e8077135205b409c844896cf0884087817086d70dac5b38e1f1c7939a622489a89c3f1ab465183951c3d399e4448395120138f61b58c5b90060e5440e4b6786d62bc61f58d5114de0e544224a6f9aa2217a2b3ca6f16cd111604f820c86d7159c0af8af118b60dac5178d750516111470ec6451c7935d61d8829d11fa147403b8e810d5a389c41d8e491b85178e2f184390a050dae0af856715e2316c1d886ad06d60e7c427885b15da35d40878e2710410dae0af856715e2316c1d8894115da0dac4808d75931a0a4c1c34d4584ca0974426498d8a3a26340b58171026a37ca1b5c10f06d5316e70e8c5b145e1ab4679828b15621112679c6ad1c4e20ec5a9887898b717f421286ad1c4e316c6794af18ace057c6a28d7515e21ab42e083b11c4e396428e80771d02399c4d48a2f0891399e41e8e391b8539664178b5310d926a630789a895e3170422584471aea0a74356856706de057c1d88e590be20a7c5468d471c4e150c5788e37047e399621289bd1cbb09446e1423f905620dc21285eb087615442ab863913da08fa72ccd750d5a159c70fce270db135d62b38d750bd217b442f4d758d5a0ec46ba8e271c3e0e7c42788210a3a08840878dc302d604c47244e1f920221f441f851d0442043c6e1816b04ca097473a440183fa10026bac5a50d5a389c679883f1c3e1b12679c425073e20846798dc295e3146457848bd89ca22f22b3ccef0ffe159c529881898e7180c6394785884a31722b3c81d19de1ffc0af83b11cb2206c5768d750f0a2034307838705060a1c2b389c31001159e28b806f00ea159c4054785884a26f4128878517061ff26bac3b10f16200412f8e5d101a183c26d89c31aea01bc1e1880b06da042c3fe4e5d8e9e20522b3c0c10ace18da6bac6ad0daa1b0c322862b1aea200272cc6ad02be2dba70acc8315c3123c5704c799c2a217a13ec02b007231e20afc3d3079a0fac13e8e591aa22b44431884504be2bf40af836c9cb339f472c836d1c8a044445889a3070e0e7c14188469cb339f41f9839f1c93392472bc25f04b6098c3d04e499086099412e87a89c8b39f4576836d021e04441c48387076e0ed409a824d0916063a1f9c87d04ca097473e884c84fb0f341e983ed07e62014401880119de2bb43ff825f06da0e241c382b90f160edc076828b03c2202c40c80c11a26352413e880d0c1e206a721c4a300793626619836c9807080c38e43b1876221dc1d88e451c52390c57e8c3306da09946014d778c7637aa5cfcc1f173e1b5248dc91b070533be1ce839f10392d5e5ab883e997b3a1c27b4ca790fa245c41f43b18d5a0ec412886c10b6e214c27b43b18d960fac1d84ca1808636225cac101194118de09f850e87630ec431b83ed153d18de31b885187420e744288a079c8222c2428c87d10be097c1b680f510a1245e57e8b5690a31fdc58c8d1f078618ac6d98ca7107d18de3798001103a20041cf83950ffe200c12f863704021ff43c2c36d0f162d1a31bc7ff1002097c1b680f51aee1ab468f871f0daa18ac319880d0c8a206c307869287630004379863707620f343c2820717ae1ab410383d507ae0f4c3608bab1cca308c48b478590022014714825f0ffa11461b68afd168d0ec614e8451040e2f5c35686d70a8e12d461183b088a320243da88010d5a2a7c360862b151a1b5463b8a070f0a1914228881b19de18e465e4637800218dc4288b9495d3017c30382ac90a3081c5eb83d507ae0f4c574884b10a21ab43608e65122f1d4468b85811cae18e431880c90f12245c0ac4ae99c52081c5eb8ae910fa0f34458883f0fee23ac48c820707aa0f5c7248e578d5a345c6c289991c9718c43604d858c721b02574c6ad040e0f541eb8a9f0d820fbc5d58ae90ea2308c68b8581092e392c6c280590bfe0ab26c2c3d507ae0f4c5c087090e621e640968d8509a1392e3178b4e9c93030c4f04b9587aa0f5c40788090f6a20743ff86ad153e1b041f883ef0b02125c31985ff0e3e18c415680c90e2518de00086f31c92081c5eb86371096214435686d70a8e0ec231bc637132a0c8410386ad0daa19147258b9511cd392e36b86d5132a0c8c194820717ae1b0430c8b63092e16025cac6c10c5635dc34c4637840e2f5c725884b10a21ab436086d70c6e151c5ca4e4b8656) (ReplayFast.packedGroup 6 0x1ff457e8b4710121ed431582ff12da2e3a11fc36b101e1ed454585770d5a389c35a88010ffa0efc4028afd168e0db41328c85101502fe714823f017d09f6184873e847f0dbc13e823f0dae284c42840bf9d3238a427e80bf1515057e0078007101502fe3fe880115fa2d1c1d28b01012a14e46028d571b2610c4562848080cb0f4c0af888d079a229c5db8a8b017e281c54a8a9f00ca28b20afca8b08a2057c4c6cad107a638a441285370a72218c5758b7682bf2edc4c683cd07a609f411f815f0dad26365458bb707a62a7c13e83c3047e263436b4bb7951611441e688051c521ff429c8b0110012a2e36583eb00020ec4409427d847e09f2228ca8b176e0f4c1e68451114e35d44464a958bd236dc529892488a31ab422583d308a22b444318e2715293b0e03b89c288a30f4c1e6823f04fa1144516815e976f204c27e83cd100a200471487fd16022bf404a8c05168e355c218880a96df2eac3948bb70da52a2e1e98a9f07862a2c4018ad1152a218a545c3c3079a2dbc76188131516229a761c3d3079a13f46c9823f04fa3a6e51688469b27201440087fd15fa2c045a38095180a18f474d81c0952b2094110810f152a2bf47674d7590e639f4722825d1b25057e5298846817f281c1e9839f02be0fb44098855111a28bc5298921124a169469185e9124e35d447b843b017e1b442e44ec186fa0dfc13d827914e129a621e8a68922f22c448b8ec09d4b006412e887a940f281c1d88928940f3a945034ec186da32146a24ea58d5a389c653c83f194e3a9443e4ce5824633945324e6989d61402732c6391985301626a863d1809387e57e8c6a9c170ca47584db98076106a6bac51d00ee28bc5298e6897330f545cc4cf38a6e2d9e29c800c96032bac4c08dfc90a321441b6498d94a6387a428c10f14a6208236bccf310b511466ba885a84fb13f413e8e29076215dc428898d0d5a2c0436b8dc304ba09945b38e7d0d5a2eac3bc845113452d9e1e68ed48daf1ab45d587b90dae209a580cbab139e21943e08eda958f22b41e683bf17723b0a4c6ce2907622b1c5178b0115da0a741d8898d04420db45b38afd1d26382c13287970e9e1eea5b3c36d10ea13945b38de104cd2d9e1b6802d16ce14746aa84f0931b0ec4411883709ca277c4c68959105d2c0608781090222208c6dc87b0958f21e441d8dc315fa043c11082651d261eca13ec81904fa294c3ff427d95da0ec44288e290ffa1ab440787b50aee200413e88050daf0f34228c3bf0d6909f657e8b4706da09944c489e113be202c1128ac6847f1b5c2288e6516020ec427e86ad1c5217047608a2f089209f42f48ec11756351c72c8e37047d3b0672088469ccb1b5c2288b0109fa1ab471486d7076217046a38bab1c3e28bc2248e3704fa39642f8823f9cca20dc11f88bc9c3f2084087822106da210c7498e4884fb387c28e860f04fa3b02580ced107860a741d88e77077e209c432810f0442370c132825d04a2268c56481311602228276cc82b15be20da768c6ad1c5221442f983b10aee3b4476c4edb879a1ad276ccbab0b4a1b6435a83cd1daf209c4328dc304ca097476ace7d13453b4614e8e768db3011c02285cc88a31b643ff8a9f07860efc22888048db3170414e8a9f077e398440246d78db21b5a747c53716711b6640e83b11c5220fc087822106da21f47498d448daf20747688e290db222c435c8e29077e0ec442886d710be24643fa85771d1d3b4e31c85b89da30f3445883d3103a225c1f9c3f31c893b3e0e0808f10593b3620984190bee16f2289c5170a253b2e28b84468d77257c35d4ec98ce213f2763cdf308d5193e724836c8af3071c5d786a306fd074632782710af107360e881cd13d20dfa762c4e70a593b0e14f87ed115a1ae436b873f87fe0ff4065873e9ae3120c6b84ec180ee126a75fc39f1bb929e63068a788e2730943894987853e261a6b8c0b11ae1131e25b84c6986b2bb461a49bb883226ea6bfcafd1afd271e2f689c69cd700447354a798a3629e275ec6e908152db60238b6c9bbf1b9c6ef4cc5845233121abc31906ad3aee03882ba9d7316a421285b90cf2116275bc041008a1ef41958eb58c0a0aaa759c67d0cfe125c2674141809605040604eb183fa1012757cc7506fd367628e8d9c89fb34dc27e8e29107a2a7c1df887b115e097c57e8e3506d93ab617b8a2505a60b6c248895e9d572ecc5c98c169d53080c19784029d4b2bf43fb8981076a321416982db109a257c7528b389d4f2ddc752c08f1d113a8e14e8389076e045c07881551c92214a74fccbf0f8221a460a8c3b998230ea74ec87d194e222a74cce41100939fe12f8a971b9b38941b64d9d80ee2d9a5b7cb6f100a209c5a989ce96df0a742288a2d9c8a284e73e8e4888a31ff4400825f08a1192e29c8a2c89fb13f469b885d10a238a441e88e7122a1fc435683b11b0a21ec50986d50dae2a7c1df88af15fa38d43258a4703d2100c19183290d8218c43c386570aaa3642325cafd0c95291e57e8e9894270f344578afd13022bac71a8c8513be0064003808f1b391ad674786d68c9714dc29c8e910d8200643158265011e287400645e79b661b022b3c1c1011e1ea2032ce4504a2019227ec5c110a20ec42f385670c9639fc42e891511ce251444a83d3142613f447f89310a2e1ad2325c5c10c96)) (q (ReplayFast.packedGroup 6 0x35542db806918ce037c755832117bd024650386ad07421b043a88d8510d21f045d583b107e226345c08cc30dfe31142d485b70afe3a8c42140338306061c0d38033011602443d080b50c530b741da4033968600cc3d085bd85c20ed225fc6d50caa0c44329838302462dba222c51710ea11140288a8888a3355427b44458a2e11b443a843919c900ce019836c853f341414f84fd088a208412f834705fe0bdc16982db076e024c2de800f03120634060808d1065024e0038087012603040c58832888b281c1d0829f0d5a36143dc882b106213f41d885ff16b60edc22285bd001e03840788189031a159c57f841f084a20bc26d845105fe0bec12882d305b6030441980c3095a1b0431885b10afe2a3436a85430c8a319c57286971db2164c2c7860901be04a42864451801e2b6c04684be888b1ab46c287b9105620c41d885771d92001c132844505fe2bfc0e18b9d01ea1d443608a4f09e6155c31884e708a116f657e87b08aff281c1d086ad1b0a17fc5ad856707de155c15682a709de01643558b8104821bfa2b3cc45137616f467185b88aaf281c1d08b2f07a60f5c1ea83f102aa293c650445186d62dba222c265084f00c41b6429f9a0a13f41d884271d221114724829f035a0db214fc3b1053e0ec47488e4915fa1ea41a382ff036a0db2222ca0707421d4461183b11d2214e457e86ad15ce2eac22281a9035e05fc1e684370ef210742ff8b5b1b0a18c42ab8a8d0daa150c32284510b6e1094633879704fa136c5ef832106520fe434c8adf0b1e1eec235850d00a2376a2abc3b11d2214e429b83ef15d6124457f82fb05fe233c12884e1147911161d88445053f044c047829f0799111650383a10d5a2eac573829d0ea2308c1d88e910a722bf40a484370ef210742ff8b5b1b0a111454686d50c8a11442db842518ce1e5c13e84db01ea2f7c19086990b26163c0db8b8d08d5111650383a10bfe2d6c20e875107620f5c1ea83ef07e226345c4805100be01643cb8b2509b611b41298609054e09bc3d9442795fa13f421383b7030e05fc0c183cd1c921ea461e834705ee261416d8491119d109e57e83b1088a0f4c1eb83d507e226042ab80f50ace05fc0c183cd105a2bb44c08567030605fc2134567877206fc0dd82eb05d23ab22abca0707421ab45d5829d15fa0ec4597815502b628c408b8051190a155c0bf83cd083a1e5c26d8a4f0f76328428b84e912f611aa2abcc8515fa21c41dc841d105a1e5c1c784db009a35ec20d860908d911163568a0707420ec40a48a8d0daa150c3228557170a0dac2228d330ace042c2bccd57012a06622b3c87115fa1ecc6c0856710e2279c0de8225042a233c57f82fa888b1ab436a864515fa0ec40c3817f03060f343d98d81088a159e2488641180a182421a444582fe0f340c186ad0daa19145468543053a2bfc22281a503560bec46784e101be1a5c2cd846700fd155e54685431a66040407c80f5140e0e8435686d50c8a2eac14e8afd076205242ab81bf10e206ec04a808903d2066421b807917ae100c20e8411064217fc6c28451084a1e5c26d846b0b2a1a622abcafd02fe060c1e68779140e0e84356818315fa05fc1e68d850bfe104420e810101f203d436a8a8d17560ec4222804908a2107c212879715ce136c23586310b6e145c63387bb15be016419482ac88a331144f989bb0f1238cc2de4445830605fc1e68427876a0b4c35d88ce879b001c04782651cc50dae3568a8d1a8e09f214fc215036d09f650383a10d5a2eac1d88577165e2ecc390879f149e2efa032c0bf00ca215471488350afe204a032ca07017e0e7c54588131c5220d411087e1120a01942bb86ad0d6a21cc1df88a7021e2bf474987d104ca370a11fc60f1d85058626d860f0d2d02fe1e68065017e058411f8a8b1c5209f450384fd077e0a7c2f485fd0aae1114421885b108e20846c08e2b04422bf45568e930acd0a7e13e83bf0d5a13f42bb829f151a1b542a1864506d611442ab8427088b01dc3078d9d1386208a1b5c645140e1ab46c283bf0b4a19441b584271cb214743078077135235f421c841f0b9a26f413482510581109e421884f108e208428e84db0442166c3148aac86d710945648c45184632f213ec57706d61ab46e4829f151a1b5413e83fc879b019405f8161047e328c4224161847e2a2c27e8e29079a281c1b585ff053e37240b085770af22a341df854308a2155c28e84450826238c2138a4311b511162bb8a0706d617fc2bc829f1b9205841df84510aae147435686d50c8a2a342a18d850dae1cfc2138445106e22a41108d811c1a2bea222c57706d60a7c6e48161151a1ab436a8d851c96111239fc57710762b1c110810f15fa3a4c57d87b30a6e14e400686298c7618a236bc51d0a860dac2bb882310f208842138afb10ea14dc29c84450c2e2d0a2abc82f114221b447e8221021e2bf47498d810f2e023c67981c088a31ab436a8d85151a10944f98c4518461b547648451088b0a7c1b58ec90aa2155c3818c410f0e1d14222840282c3281c0b0841516d515e66e4829f18ca0ffc2bc8e5a879b38a441286ad153e088436a8863077e1914440810f15fa3a4c416808f038214dc29c86c116ee18ac314423f900608fc1b58e291d922a7c1df880510021ffc12f881b068e1ab41e686c088a32dbc0538786879b) (ReplayFast.packedGroup 6 0xb6c2b289d30dca1b9c41e866d19aa32fc4088a530e5220843c9860517a2017c75940e9876a0edc4c08c8502fe13f457e82db0aae2bb44f0808901d230cc43580d983820994566853101b22612074c981190a0edc0bf8afd076a0b6c2ab8aed13c202242bf89d301d21b9c66f8e3500322d9c523457f8f7637b40898e8881d315944e986e50dce19b45298dc50c0a2ab471580e88aaf22440a18c0d0c9513f643b887510c6159437283d5070d0fd61da803f0f821ee43f48afd05b627844c08c850ef202240898e8c83cf000c1fa8207040607c4019836f079e33540f384f9162e38dc3d141e783d207e4103820303e2079c27e882b0f720a0227ec3b505b60edc4c0817f09fa124c0a18dea89fb0edc0bf8c8513020ed416d8afd09fa237c3f4828089fb33540a18539012a070407a8113182e1eec65f89d30dce38d20f3ccd50066079c4088e9e89ab1b9436f8113010a16140e044bf800607e4103827c888b24f443f884115fa0b6c4c08c851ae61ebc1ebc539012a2d421eac62719050dae1da836b070e09345ab439387420e4c44b436b86d60db2051c55b01461e7a1b5ce83107d090e121838085e70ad436f400380060bc671386a116e90a7e1f480a30ee9000e001839d07423a7442f400380060c1c202400380062c62140ccd514ee0a044cc409d8d623b12001c003013a075c2be827c853333544f1824712d109f6653893a813b0a0404e80030fea335453b88eb1331027600180c30139028e66a86c50d922aa461186af09321c0a04ec7f710fa278441f40038006028c04e81d303ae040407c8033080a27bc0ac857d050209f466a8aa90d8a278c61186c90d5e11f43c483b50ec21bfc16382990ce20cac4724299866616dc150847e850310ac554427d81ea1a4444581e790fe21dc43d8875030b1b9c4e94003830a03d41d28033080a2f5c5078cd500060db412883b5058e2aa461186c909321c7408080f91332336c63a896f0b5e091a001ccd50e361d2c08089631022330400182571d9905860b08820830b00cc20280c702b2335453b8aa918461b2424c809b020203e41d287290f1e1dc43ad870707d20b3c1bd836115521b14364869f0b6e091a0c0c841107220f441d8cfb106d0586642864e81d32084421898115d6070404a8b9a80f31ab45d54033953e0f0c019807901230efc41340798066273c27e83b1077e1f2c03c809104be0d1c07480111612227c0b081a703cd058612f8c3d068e2c2400b818102c203d40d582ff05ea18ac1688da3153a2284270817d80ea037a0b0c01104be070404480c105a2276a074c033139e024412f8160812301e41df8033139e281c27e83b10292211c0be801104ba024408c8215034e03a20bec033077e1f2c4238b5b00f21ab46c2889d0f922eac4e784fd076209f412882651346003c07080f1030a05f457f8567083e0a040d481a712be3014452863b1b1d0a0650383b109fa0efc01983a10d5a2eac44e87c91b0a1f2c5ad8567084a228426d8079139e052408c889f035e1b0430b863b0b620bec2bf82d50c4e2a3436a8a9d0b221a642a18c670186037c2c78adf08c21434454427d806605861df8bed06d9024650383a100660efc3e58b5b00f21ab46c2889d0f922eac4e784fd0762227c0d787510d8218ec2b385b105fe16dc2bf8321151a1b545ef8c6704f901e650383a100660efc3e586ad1756273c27e83b100f2004412e8091068e2c2444f836d02c206c40f3cda712bd05864e7825d09fa0d1c1b680f500221ab41df8149037a02240b08ad111022a3436a85430c8a0a6408b81e701820b44140831e8533281c1d081bf94da0dfa0b0c00b05060aec15e860f00f5024612e80110292211c62b8091023208540d880e992be2bfc6d3409196b6361444e87c9113e1d4436082d91612159c2db8dc680f30efc01989cf17da222c01983bf17da1ab46c2889d0f961f245d589cf09fa0ec40a4884716b603a44d1800f01c2159c20f84251142136c1b6825102c207a4112821512be01e457f8091151a1b542a186450d8218ac34b8699053e18242c98299037e0bac18f429f89b61a5c34c86090b2a11ac31b84488123281c1d08b5b0d5a2eac1f7857f054e0ab42d48059012105861288a07076213f41df86ad175622743e48d85108e1f2c5ad80e10ace109445084db083e273c0a48119036e0bcc04482f10d8201e42d8857f151a1b542a186450b221a64304858f115a11ac21c844916d618dc44040e9800e023c43881b7113e257c31d866118a500ce14f8823053e13f401983b681230f5c1ea871d17020f4c50383a119b62e6437f81550b4a13a40744033830605fc50383a107621ab401980f5022628440d284510f42136c00880911086392419f860f1d0e218c1e98c6f0daa150c322859b02c234fc2224091940e0ec41d0845109b6112c3568d8510d21f042bb8ec9165e024454686d506d6150c5d98b930c8a21e42cd8bc10a2e218c43a84bf16da3392048c6ad17561d442ab40338306061c1d8803301222d0c29c81c10b7a1e841d884d50d5a0db401d8acf095916f61d880110c52257a16fc6ab0b621b02048c17f0066060c2de87a10036001c30b86ad07620ed416f895f0182070406184e10ea21b04048864110860cfc4764641940e0e8435686d5151a030c00d8d8510d21f045d585ff0ace))) (q (q (ReplayFast.packedGroup 6 0xcc27c86e10dca1a0c34586450cc6199c32f88ad12f202542d288a50b96149c1bd82790abe28ec66d879a846f081c2c083a117ea33543628aa9019e1abc66b418d8b16058411b8003110222a458b854307da2c4c0c643ed962e0f5e2a186e70dc108de0b089d30aca1b9c3728645031a0efc35983c7141622520dcc3a119aa32fc4088c3b1331063600187c9115e228c44e8881079e0f440c6819f87de1f2c66f418d9022335465f8cc11332080c4eb417d8fee03040a4862116fa2dd441f895f0a72022c0dc41618006162c45840a98326217c054825f120d02ae19f817c8153217c63c878b01432d5c1b64003800602844868207178d0286019891d096612d4652890908f611e423a80ab015202842b286e5182a05841db883102e607e41e180ff033d05863ee8981190a0edc1da817f0636189c060895f15fa022455f8e8d0efd01a6299899c80370b74170801712be030429c8e0e8007006c00183c307e200cc1db83b502c21fec43f884115fa0b6c1698981190a05fc3d78d730182044c0478265097e251c52580691205058600183b5076e006c2bb83c307e20fac0b0882315fa0b6c169818d104a15f42a186e50dc21bd433186830d16024c3d880ef01e2222c727409384ca024c17f418d87a20f3c00183b50786058441182d3003615dc29e87b9076e0fc41f582370012003c0c4818d15b60304249808d01861c243cc857d0b02150c26086e50dc21bd4338868309a212b42258434846f0ed41e1882305a60b6c57e83b70aee0fc41f587b104ca024c2be85430dca1b8437a86830d160bfa0b0c01b00060f0c1f883ef07da08dc1eb8431076a0b6c57e83b702fe32144c0857707d6135427e800d097e1bd40b086e089fb2bf464289810aee20b420e8aed13c2120420d80890a76070406b80dd0c9e17fc5c4857d00be150c3cb86e50dc211b434386f489ab03d46068cb3071110c61da82db15fa0edc0bf8c85130210c44268d4516721fdc04789e1097e251463f890100d301a463e44bf8c7a0f32218c11310990f5e0018237003615dc1f883eb0afa0c662a1831887ab03d40898a4f0f750c661da82d305b62bf41db817f190a260437286e10c8a1bd433186830d160f343d989c71c9226145128491018108de1da801b046e218c0c5827d849a0e1a0c5c3b51532062a11bc003076e05fc0b983b500360fc41f683cf07a2079c11b8a99160a15f211bc8690f82004411d80c101861c7466d80eb1c461bea0f3c3b50636062e37281618a8633a200dc003078600cc1da801b0ff624f443f884115fa0b6c1698981190a1ebc6b9895f07ad006e00183b5076e0f0c1f7814900360584411882510720b6c169827d1aca15944e986e50dce1914336883d14a6164c4104161878632140b0887715fa11120b0cc8513020ed41db83c30292016c57e82db05a60364576827d13c2022407484f91ac903a6576895f130215fc0748565162503663e3895f09a9016e1da83b710c62bb402d84f90c420e3c18c895f07a9016e27e83b48037000c1da83b707860fc41f783ed006605241b783cf07a2264c06c882b0f72208c41c82db05a6058441b84e50246006c00780e10312030406187210f3e27bc2ad8c450b1e00840ac401b80060f0c06c83ed07de05241db836f1326208c41c83b505b60b4c0b088370246139457e87b910560f441e7817307e200cc3d880070036099404989ef01d6163c0aa8159018603d4028805b018200f4417818b086220ca0b0c56513a61b9441f86e70c8a19b441e8513105e180c66f40d982920edc1b78993076a0fac4c08c8502fe03640d281a703ce048c25f8afd05b60b4c11b8003076e03640d2814900660fb41b7899303ce048c25f83b505a60b6c57e84e5190a26041e883cf02e60f0c1f883ef04fa257c4f78007007e1f4c24880eb02aa0564080858f00b203240b08e49187a00642fb8cca897f0edc4c981e702fe0ed443b822513de150c6a0801105ba03020f3c3b7034e06940bf8c8513020ed41f581e715fa0b6c16984bf046f1fac4358deb046e282413280d71c86261225fc95f000e013c3dd856513a6165428641e790ee21d42b286e506362a64008895e81b3000c1db817f190a26041e883cf076a0f0c1f883ed03ce12fc57e82d30b5e1fac619886b0182023c06c45af80060ed41f683f1079e0f440f384bf05a60b6c09184e509f20edc0bf898102e600cc4f780eb1c6e140c0aa841501ea04042c780c30182192c248458f8e421c1438e879f0dfe31d42ad82430aaf1ac435544bf82460edc0b983b50f8221a44f7854301d6055407a81011a8208ec16e80b50dfe030c38241e7876e05fc642898102920dbc4c98173076a0f0c07581e715fa0b6c1fa84459866054a1fac1430a7202542bf81c10aca044c71741e797ae21dc43488750aca1b9418d862715322d0c008823b0a72030406184d70e0a1c742cd86ff19b6145c0ad805510d9000e019800303d207e410383b5088a00cc00181e903f2081c1db84bf07ee080c0f883a50292079c1fa8a0f06020c4c2ab84f90c42163c1c488248b27181466f45918dca27dc4ce458f876a260464283d515fa0b6c1c484d591223034753882c87ab0edc0bf8c85076a21dc4318aed071e325c06083d509aa1e822abc1e903f2081c01983f5076a080c1d280e916f220ac4118825106e) (ReplayFast.packedGroup 6 0x99472487790efe10442ff80eb16b62ed460886a306c234646c287070c6618c43c7801907ae027203fc3fb0326000c07a8e2b157e17fc5ad8bb50ad5016e2bb814900fe0dbc02d407f889e006c1f5814910c6174c2b0895f076a26041db86370dc20b840bf800b0dce005c060835906ba14e404584d70b36037c256846300fd006e2bb819307f602140a4801b15fa321412f814306de0e2415c898915d62bbc1b68117028a022407a84f902aa0fe407441438036097c0a1836c892315942e843f58a7214dc24841ad94aa10b4267837d18ea1e4a0a1cc8515fa064c606811301ea097c2bb800302920edc1da898102fe06944c982db0286012402684910576326c1608493187a0c840f882030bca38d41fa8633024628dc52a838282870b6c1698afd0902233c0a18345146e26143cb80b59a5618fa00dc14900360e244c48c850f1605142b286368037321422788630ba615844af81ad0c6e02d405883b51302006a31bcd410769174e2a18565162e21d20d6ce57022606b43d045bd8aca145437285d30ba106b607a844f035a11422cac87b05bb18cc68f41ad81ea0ed44c083b7049a0b8416e801702fe06b40d584d3018234ac5a0835d10f617942568633083e346a2c9c38306fe3abc18286a30ebe1b0433c83328b1f160427b8d1f02b6008433c80628ad732642794561876a0c6c372444f801e001c00887a087f702141e1883f10fa0efc48b42f384a2373a0dcc56b0a1d019e033826100790216019808503720e844a441b980660214477891d0ff206e42ca89468373021401982f310c206e41f6c87f01ea222a0dcc033010a0bcc43081b911de24743fc86b5128618dc420858f127a21fc12f8c3d149e24d468989031bca2f842b042f380660214477891d0ff2000c32541b9806602144a440a99b661b22042c08507420e4c1ce8961107e02a443e40a38a4a372a042c0850372163c27280330b7a07c422780a313de09ce0a584f281473354051408583721f9448488db010a165449840858372236c04289090fca1ad4497858f125a1b9c67b411d93761e2408e876502fb10fc55240858ca602140dc893309ca2dd44a28c19194e22c2042c6530dce33dc3fb823701661b9c13980ff107e05f4600808482fb06e41f688970ac605f214fc14b13dd05f63fb8237016202cc49984e50aee19c4019817d05e509ce0dc87f7046e02cc49986e704e630040428b87107d09ce0dc87f707da225c11b80b1016624cc272856304e605f632f8b3902fa0e22139c1b9126625042a18a371202158c3fb823709c2030c47589190dce164c42f829f13de000c1fd814f0bda26c42168c09055609cc09043ed83720fb4499458d99e203020dcc67f0372163c32841b98cfe15942c686bb0dae37946f8864f141618cc34f8e950b7210940dc46d7927e24443f688e30b291aee00185a50bd216f40f886d907fa335435d86331022307474a8cc08d7717a42d286d911ce245435a458d8b1a19fe27c81850cfe163c46f890d0fd21ad449b8d1311f6148c52b46b5800616942f485bd03e2080c1fe8d0d050119fe0c28653800625dc49d40858fee257c0428e8f12e9194646f890d0fd2165449c464f9a2623fa2c6c0030fea2464475858d1289192e2de81f104060a0419183fc88ff094c23f45d18ba21452320c5151ada111a31bc1f90b7918a628b850e8ba33b2c28745bd80060ffa2d7cb8712651656001858c8373000c1ff81f107fa240447987d711fe0c9c0dc429f86420a7c34c8b390c7621f22c9c60f12c916361ff83fd03e216322c7c00312ed16364088cd51981156e266858088f7189c18d866c88f3150c4f74475811613643f58afd069a34c431e8c85144a35c4435444f896a06320e4c1c917d510c62e885cb089e10f2121ccdb18ea090c355438f8022268a14fc3210d3218f443e408592be14e44ba4003800602140198e3e810b162c042419f8f16097c6c4418d896605866528908810b06341b781610742000c01983eb0f92228c04288ab040e067c3e5858119d2150c0eb86e10dca1bd43228663115a16942e58269061e0e3c5078117019205620cfc207053e0c1c0cf81d70af90a7e1038a5e833f00cc14f4085831a2bb40b08003010a10c41808313060e067c1e187cb139e209c1788cdf115d0bc637382370dbe3494044834d0cbe25e431e88a4833f2bb40cf88af19fa337a0cfc3a102921b9c11b89d30dc21b7c69280b109c222a42a186630cbe264465288ad113e229420288270876022c0f488a1023202ac4234085831a058400181c903a6075c17889ef104e22a44e985650dce1b944578645033e22bc1d08ebf108e294c3c58389057204fc0a0866d1926268c20286230c4e021419082f910c910c600188a30f9206340198aed06de05841d08149141e0fa406182030ee61cc411b88af065e10c43e58475115211e423d86e509fb191466f447b8a8616342c2856913de046406081171366211a23cc6e10a8615a44f780c1022e322a23ac4f90aca1b94322867f019232d2218c89d11461f240dc42378dce1b8436f85691ba106362c5818d02c20e8400183eb0f92228c44e888111560f3c1e882070b0233a42a1823707861f2c22684310dea1b82226c4c10292148445484e50246290c4aa8159083e113421c805108d62282218c827139e150c1e8889d0f92)) (q (ReplayFast.packedGroup 6 0x1e7c69e41ad8d5a0f0c7058cd51cca1b0a0cfc04b1c41062e4e78866830b1b1435988648303060442483a3100d06061d0839f0ffd05e635983af038a0ff4181896282eb09241c341438456380c00040bd887617c42e64093896e364432c408b882a105c281408599aa1e22019c9290007000c042803301160efc459408b80060214019808b07862102048c11302161eba045c033000621fc57e8c850f5e0994089836c80070214001839d07420e4c1e1836b077e22c203fc9790112030202dc56f19e9006e1af890e8007021400d800300430f0c048400380360fec04280030786208c01089df15d60edc57e805b104201fc5bc883908062f346748321107a150c37286e10cc61a0c727809301e21ec203fc00307f602141e18823076e016c4108bb510621ee4415814900fe20f45e68605065607c404581510556302466d86330e3a0c4433e408b810a0f0c16e883c80ff2bf437389d30dbe198c541405b94a60e241c3883b01e209a42f485a5160e1642010c3fb010a0f0c41187b91056000c0a4882500b60a7412f802116f220e42018ce90642163c63b85810a8604042c98117024620dc28a850f0872149454089dd1ada20ec15f85e91451016e4128831105602140018821176a17fc5ad805b06c60d8403f81f107f225bc6e0407f976a100c1918a71123500862bb83fb010a0f0c41288310f7220ac0018033053a008403f80f90202052c757838306fe300c13d808b0c6617dc0a1408b907620f40c0860b149101fe04283c3104a0084001807f037e02141fc820303e20f0c2bb83fb0f7220ac0018117024620dc2b2808b0c66062a03fc825037e20f405e8824804302141e1829d07f620c43dc882b074a000c201802101f204040ba832f064e18cc2fb8143121e0dfc7608837022e0534538883b0aca3ae403f417588061ee4415883d017a0e0c0ac8eaf060a27d43af8332817b045c091883719f61242010c3fb010a0f0c0018403053a15dc41887b9105600cc0ad815513ea045c08f811b024620dc2b28021064e1c843cf873b0aba05d404e8ceb017a0154314882e817b20c414e8da51315022e2f78603107601fe289882e804320c43dc882b0302258c184830512ae0df421886a90efa13d40108c748037021400d808b06de273c1fd8003077e1f2444e88a30f9606b44238185176a22ac1038995179a2e543a88323033e02f40ac8c4303ce1c6c2728a430f2201fa05ec3230ea2000c1038bcd19d20a9402f8ab902f213c43ca87930f2210ac37f871b17de152405e41e7988632820cfc085077e000c4ca83230ea233a45da88a31476293c5d98ca0830b02141df801b07f6273c04587cb035a211c0c98149033e07a41fc8119113e185c0f38633115e1b9c0c28c011152150c14f8a4e83cf1d44451889d0f92347c360810102a21a843588c0912d613c20d6c25f06da1e2c5f6419f87f6021400d83bf0f96228c44e87c90116273c00184030642067c4238bcd176a0c8c45786e7030a22a42728a4f01f206b45f785a9193e18ac120895b09b6377c34c8b07115906b65ca86fb02421df438e815913de2a942a982a100be150c21f8e8b0dba287c583419f8006097c1b680f517da0a0c64d408b810a006c4e783fb010a000c1df88810f92227445187cb0116211c5da8b5b1c32016c64c87930d460d8c1b08d850ace109445081ad179a067c0bc88aa835b016c1b18003176a32640f8896f04e60e0a0cfcbb5114622745e68403115e0c8419186e709b629c456187db1159022e04283bf11021f2c44e87c90006052414e825f011622ac1038ce9080631dc2c085430642163c22681010b26045c28785150a4a10e4221845d08be22b451482be811702141df808b1101062e3408da51a362f3c0d6408b810a0efc5aa87cb0dc21b943738645115e022c1fc8cde8117097c04283bf0006100c190818b0116003c1c7418b811e32e418d82f48117097c04283bf0006100c190808b031622bc17880b3046d062e08080f9053a0fec04283bf0f96228c44e87c900063aa419386330286243c1be837f1d8222a4134814d14e222b44d78eb91141050e1b080051a31022e0aa815b022e048c02888a90aca16f424885150bae1b9202dc003176a304200dc01b00b60fac1fd8aed1302050c045819f0a862784575898919d2062a0cfc6e50dc21bd43318e6083170fac5968deb08ea1bd46d8893909fa1b7a045c193033e081c045414390ee081c045820713120ed41fd800303ce1f04434886f0316210c06085ff0476325c1708bcd0186045c00b815509262d6c07c8cdb0ace16043c9842509a1022e642836f0326395c3c584d506d9016e00d805b15fa064c6428445040e022c26a8b9d105903ae02780e98a2a1f9a06cc6630c16176a045c3eb063233a202dc01b00b6218a03fc42502f1016e43b82070006100c1da805b04960db407a815b09e61aa41be82a10b1d016e0c588768037064c1fd801b00b62bf4642807f13be2bac576898112be279c04581c10a722ab400685ff01b21b9437086450dce3a8400c40d995d614e40068193155a321457e83fb000605242a185650b0a15fc54186df149e27bc331814b179a0062045c3fb010a26241b785770326052426a838907f2051427c80e880ff321457e857703260fec00183b7076a26040b982d305b6036403f836d04a2) (q (ReplayFast.packedGroup 6 0xfec3f78303172220ec492897d126e058c40c80ff03d2224c1cd8b8b02b6357c2be805111fa150c6b689b6860710240b181fd016602ec181836d10f20eac19c82308757064c0d88da707550c0e287829882c70a640fe80b50fde380c19e88790452087c12f888b0222058c4dc87d513590a660fe87ef10f20a6440c821f1c0620ec4ef8c6111590a6643c885b124a07f41f580b51126244447187ef0fda0e5c4a085ff16b60a6441d8b91044e277c49b829f115a1d4435981250d823614319845f060611745a24299924a216c05a8893072e25042ff8b5b03fa07a41f5891111c61fb407f815b03ee0554518805102462cdc47e892f07fa28e4153841f08560c842048299126e145c376859716190a665ba85810d4a32642dd83070cf20a6419a43fd81fe13dc1a0c5b71a3d09ae1a0840883fb101c0fe8c61115a0ed41db826b0fde24fc23d863315ce21e44a18a6303c61b920fec40703fa249219cc6ed0dd6250c69b893e83fb20ec1f5891111c61fbc0fe86b30d5a22b44a18887127e18cc23a41fd83fa09ae1a5887883fb30b449f4121885a1bfa05ac121115a02d41db81fd070e0a0c1c486210262135472241fd824239844564121824207f4135850f10b509ae0fe89410746206443c8e7d067107f60fe85131282370c40c83a30f16216a090c121016a24bc1b6892501ea293a0fecc610a09048612886b3128202d449783fd07d6244447187ef0fda1b141e0887910760ce412f810b03fa216c49289370bfe36142728e7d02761b0471684f111d220645318cd3053e18cc21685b108ba09ac09040b59606135c1fe8389070e02d414681410a2a20ec1118c3510f1145651780b500162c0c0c982e3822a0db205ac0b507fa0e1c6bd8297063a141417183b5115914161d5836c85c71acc1e08a9f1416250c683893e816b0ff45818387145e1fbc3c582870f660db407a83ab022600c428280a38712050457b895d080e08bc3c58b03076e0ed4570818f00d20b8c24180a3016a0bfa289cc611075141645683c11632249227ec109156902fe00180be87fb23141fe84fd1076043c73e84d706d913f646284fd10b61414287c25f10f11416282810906d9141646284fd10b61e2c3d9811106d913f60e78940837f06fc72344d7867221e226ac2630f65133e14184a59d7637d2248c10f07fb249400188188673099412e87b2859b09b43aa82cc83fb089c5fc85390a6e379c1138aeb15e60ce40fe8c2b144107f6579838506860a5c124836c83db07c40de41cf839e07e40fe81ed103224941e1839f0bfe244447187ed18c20a04456832307fa0f3c1878893054e094472241cf8786335453b839f0bfe244447187ed124a389c364869f0c721e3c38c8e0b080a0ffc6ad8307010626640e781a0890f18cc2fc85b8824304846668500800300042438c311135121e45f8001032622ec45a83a50d8211d635086af0d6213c4364842b08c737a41e2400190ce22fc3e688bb116a00043038463100e344c5ad86bf0ea20492231c193029207ba000c6330c62118c31c800088c717fc45f842d06cb0954197cadd147108460808a388003231c45c80010d9618ac45f85770f9a0d940a485ff042211d44418d51065e182423188c488eb39f46e181750fc5118e4e3827508c6094c2db8c8909e1118e13a8a1518ce0aa432c80c7090e1e9a197c8bf117217fc2bb862b0422052400081930f9a22ec45a84630fc603842b385b71cfa220c1978475054e2854134826d118a17744b4843908862a3c4604475864222ec45a832f0d2e13042bd85810396032c4b7820b0552121c3a1446384ba370a22fc6b30b6616dc1b385668423043c0368265079a0844298436580021b2c45f829d03261f3445d88b5100e0604181c5ff0ea2159c2d885b708ba09ac14c8335055a0c0c2688b7f0f222e4c38d815117a90c0e2c081f308bd0a663ae87610e361d9c0f98bd284d711743a880a704d60c0c18282a908be13443ca87930dfe1c8c1238365078a0a6222fc57b0b0205445c98a4f19d909ae22e8751054e0ab413589690dfe2e4c3ca815117a5000645f8577053a1f3445d88b511961ab4000880703021d442ff8b5b1b0a0a7c31981250ace16dc22e845f18ce1b5418387de88bf1c4c5b181f30af9117610280590b02033c15641259b0a10942b340578c0e09d421d8b69017a2a3c2e7854d0d4e16b42d5895707020c4c092805688af32c42dd42c180ee1834160411d8b4e169408e44378a66296a01ac035094a10da02ec1330a21015e02e89990e3a130c37d805708ad11361c0837d03a604aa222cdfb102210c41e88202886332fc66a88111332330475843fb82ba03b463d43f9865a0aaa1ebc6b917910ebe35986aa871f09a46bd8bff0b950dae21c8de286b3048c2728503162e0e04532826d04ea09c40eb8b6d087e016466e877c866717d46dd432f8c8a198c4e388c4864f1634370831983c60eda178c2750fb6271c1c0831319cd0b8607783b6857f152c58b42a1865a0c944cc429f8d5e392a13dcc6b106909ce2a5850484970d7c1be83af04d239ea11bc98115b5080e66a83fd07fe07b466041f197220b4c1dc41e7825e04240b341c5850639aa072c0e50d5506fe10383a107862a7c5fa830717ae318466a86c90d8a32dc2c08bc7092e1a8435781d7019e26643908a0f082a) (ReplayFast.packedGroup 6 0x170430940118b821842007c5c1088d001e05c80b7015e269c074850f009e012c01f87e7000e000c3db85190a1a150c2b28c710ff5001e01f87e701d20044003804b001e1f3c02487b1044e03ac6e985890815012601f80b9016e02bc025800f0326318454e84d501d500fe0088007001e01343f180030f6e143c1b7894b007e1ec45a38049009603a41108166807f03a401f8b830fb100fe00187b70a1e013c02487d30fba00fc0088007001e147404c87b1088a0f0c3f98aa909b6320204cc7b7009200440258b4702d10136272895901d201342878011000e003c0cf87b10ade057c58b8543044e1f6428287f302460e6c1f584f90fa61f741ea81c10132119437587fb0d5a2a7c573855113ca30a4317846283df1dac1e240998a1e0044003800f0f6215bc0af839b1486107c52781010ea21f6407483eb015e013c024846d09a602644db830f0f7d013628780e907d6067c0088007001e1ec42b7815f073607bc1fa87511486293c080804d0fe613e41ea83f78c660ec653e8456809b107c02684250fb20c3c30787be861f143c3e9803f08be0d62026c50f009e01341d887d919c20c3c3f743b1809e012426d846c83df143c0088007001e067c3d8856f02be2c5c2a180e9044e013c02685e507ee1efc0f785f30c0a0fd43f787f3061f19742ee41ef8f7e2aac30285050fe5067e5c387b701d20124025822d02ce268407a8a370fb103a6287804d009203a40cf83990aba1efa0cfc011000e003c3e8830f033e07bc07a8a4f0fce146c51a87d883df0044003800f10d60c3c1d8841f0fa207bc0a4804f00921f4c3ee804b02ce0db40f482510b0215f414f84c1092a150c212842d01d61f64527854508da03ec3c485e50a623922074c30f0022003c00387d110d607bc3f189970a8603a427980f5016e064c05782350092012c0b340e9809e012c27280e88763004400780070fa221ac0f7804f00960ec43f18a43095e1f9a1fbc04d0092179416183510a250ec6008800f000e1f445538011001e001c3e881ef009a01243e987dd007e1e844d687bf0bfe361427b80fb0206159a0f7c011001e001c18787b10ade0044003800f10d6143c1b787d30fba00fc3f1894b0afe0f3c1e8858f03de1b1466a86c90d5e1264668899907ee2f0a0f7c011001e001c3e887e30a1e0c3c2bf858f10d615ac277859307a20f3c1d887b10292067c3e987dd007e113c1f8858d16a616042be87bf092a0a7c2ff81ef193e1f6428d87e70a8a25a43c48729169e13b43b287a50cb2271c21f456b8022001c007886b0fa2013c0258b19149e15aa2c9c011000e003c2c987d08b1f0044003800f10d61f44027804b14862aa42b5c7e707e215aa2bfc50f06de252c0088007001e21ac3f187d1061e052463b858d06fe0df42bf8c430b1e164e01385928aff15fc0088007001e1f443d8830f033e290c3f3844f0a362d4c3ec8dcf0f7d164e21684f68b1f001c00780110f62143c3e987dd0b2613cc274858e8b27001c00780110f62143c3e987dd01c6163e4b787bf16a6113a2c6c50f0fa600fc693457f800e003c00887b11cba0c3a2b7c21f0092012c08781668aa70a9c06382a88a63143c3e9803f0e1e1bfc13682a70552031c030430f817202dc057830f0d5214c427989a68a630c3c0088007001e057c3e8850f06c604043548b75000614c2187c011000e003c435830f0aa61f9c027804b0ad729ac2be430f8022057c187814f0a1e046c003800f10d6081c3e781f3040a0e6c3e987dd0fa215ac3df85ff0ade2d6c129896f182229c418382aa8adf143c3e987dd05522d6c59b456b809201342aec9ad0f850c3e008815f0a1e0e6c1bf83810022001c007886b02be1f4410287dd03e600fc187871d040e1f3c287839b009a01243e98011000e003c3a887a1135a1efc136896f19b631b22a9c19f09f214822a4c6e10d121b920cfc19f1ba61f9a0cfc0b9016e02bc0cf89a68487268c63087b0833f00440cf815f000e003c4358011000e003c2878b170a961ebc1218b3a8a63143c3e9803f08bf0d841af89e307b31bfc3b483c48487000c3e7850f0736293c0088007001e2c5c2a587af0a8a153452180f90202139409187d30fba00fc37487f3180e090c53286a306c21b04614845e8487000c3e78011000e003c3d786e90fe603e4080850f07361f4c3ee803f0486283418783810d4e0d8431985f70b762f2c00242438202143c3e987dd007e0f6435982430e39145637486e0833f004400780070fa221ac024804b02de067c0f480f5009e012c5278ad50af9144e2fb87f28a1f2bb43e345058dda2fea172c01705c9135e36f86e109ae2a641da44d78026135603483b6899b29d41c244918d621e2223ac4cd065a1a0222fc62f12d10a6610f80770a3605c20d2c1a503e109ae205826b1721073e5c881f105a6069c17d40b5839e20ec05a88c509220db422f81cf1076321426b41cf928202d44628299039e216a14cc0b5118a0f0c4928299163111161e1844488bf02d4462858b11590ff635886c083a30f8c0e843fb805a037a1d5c6b91335072e32b87ad0a8e153c2638581040a1c220e4c11f02aa07240e5895283d7047c0f5815486731e1c36a430387822a7a14cc0f5111621e20fec6c10b6a13da0b1c0f509ed02d614c80b5068621e205ac879128207f405a82991116)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd2c25c41a39186068c2c588aa834721dc57e8c85076e2604575886b02fe12fc6f5415d927606c445581a302a6248c40b8003118620e4338815d0d6a216448688df0fd20ce40f4860d060206cc49e8b95046e057435a8859121a237c0ad815500b2045c5a2889105260e1211bc6b31b0a17fc07c8ba519b6159c3d284ef153e2b9c14f85b10cae1aac1d386d4824b2e5451880f9024906ce00188c30dd213b20d8c923102e000c11b41a392761ad442c815d034624f44918817000608dc45589831122230c0a98839067218342f98877069616940d981b10c760b5433082c1063d06c643b8839042617c404780950362069c6f5836d04ba0e2429a886b0aea14244f845f18be221da0d9c87703662a8c2f8cdb514460e1a19cc923102e000c43b8c51118508de43b815311860d2c41c8afd0dba30cc19c8237036e07040c3853a846f21dc57e808f046e21aa19cc87715fa18f404a8a25036e09940c1886a8347248c40b8877000611ec461415390ee068c1e188c30696054c68e893c82a721dc0d183c311860d2c1e088ab1276248c338815d0d6a216435683390be61b0431582950be205240a981ff112221ac2d28d5b04ea271c084865506da277c12882ed1592285415480c3066a018438887608be324ec35a88590be6243446f87e9102e03fc5c384f70932163627986a5172613dc14f84250bbe1ca422fc26f0efa303a19cc6ad124619c446f8d85053e117c40b80ff170e2e4c3698b6f03ae029c19c445f90ee068c1e188c306960f04455892312761ab435a8b2d0d8218ac14a8859121a237c3f481ff10d6038408489df0c820bb422f88fb146a040c092445f83460f0c461836d10ee0d2c0a989230d6a112c0cf858d0872117c4ec80d109ca2aca0d1c5f11246068c361844b1276057435a885910ee243446f87e916322aa43648cd50d8a040c07d84990d5e1ca44b48b2d0b6e1c3423d88c31c160184154826904de111a23dc34b1a39068e38a825101fe21dc00188c30696068c04082ff0c5611ea38ac15d01fe1cfc2f2800311861ad442c890d11be28e4215842d0346285c0fb8b930c621c5404141a3953e24f4374887706962b040d1473f9276000c4618a9f127a1ba443b834b0d6a216448688df0fd22cb4527892d0e7e01342278dff1b5635da39fc5a509ee11ec24c862b0c62177c34a826f160d057635a885910ee24ec1d1839f0732205c461889102a62c843044153918621dc20386411cfa0e241c3815d051a054a19bc345066e030236bc85316311ad635a89390dae20e439f88ab0e8b0f0460c46b58e8a1ad446186e910ee1d561a184088e8b24f439f88ab0dae0c0c41c473f8d6a230c43b8343080e1ad446188770686097c4ef82ed01621b5c44580d701a626dc17f82f505b60edc0778409031e1a34241863e8dbb21dc0e781f10c7a18ec6f746d790ee1ad446181930686097c4458c33080e18340d88da68d6b1b5c49c86b5102e2ef434846d78d6a205c43b8bbd047e248c361cd1311f51aee3078d2c8d6b000c49145f1953e24f226bc35707690b8e3748d0b0be2135a06cc25b050a0c3c6844013850a0362005c00b00260b8a1c7c38f0dc91a2670a83b48be318342f8467f862619620f6c6030c120ba40bf81ec842f102410b835c8cf30fd402e466f92160e2a336c04d0db919ae30583b68cd317942f4844e871b0e3431b4665876a0b4c06046638246279206dc40b062a077406d80c08cbb10e41fa8b971261194e2058409042e1822176c0c1139a101a0d2c2ed115d001e00381a484d7001c13541cf800e073a051c007014507b600381ec8287001c0a14327800e0c9a0f8c00703e119460038db880ff001c03f40ab800e02aa327c0071a55192e0038e868c83001c7014317800e0c5a31bc00712b918be0038d208c53001c5044615800e33e2309c007195518460038c4a8c1b001c5c8433f800e0cfa305c00711b918260038a628837001c20d448b800e122a246c0070919180e00388e08903001c24045f5800e2c8a2f8c007110d178e0038afe86bb001c4fe40c1800e0302176c3b5124e18ac1ae82ed1b7d178621e8bd88bbf2d6c5c9875112d1177631989268bb7001c24e84a7011e05fc0d48a63163a0bfc1698d710181010e02189f88bb3220c4128d9f1129175e2a78baf0af9170600187d083cb0794288447b94e61b1a003c0070fed028e2e080a2871f170423d42c18b820e3a05ac2c10169036606c80b48ba7170454d45d19ad202d22e7c5c10c8116f65cf80b48b57281405a45979cfe02d22c9c5e30169163e52980b482531704094458d98be02d22c4cde1016915fe50180b48adf19a405a456b940202d22aeca79016914c62e08d7a8a4735ac05a45139b0202d2287c9dd0169143654b80b48a0b178405a44ed8cd602d226acd150169134e4ff80b4895f2f8405a44659a0602d2231ccf70169117e29180b4889f2b6405a4449952602d2223ca910169110e4e080b4851f0a3c05a4293852602d2144c28901690a1614280b485230a4405a43f5888602d21eac66501690a2e14580b4861f182c05a429b8c1a02d214bc5c10c29067e30480b482d317043ea415f8b820a5a075c5c10cd903a62e0829a8173177405a40b78bb602d2057c5df016902662ec80b4809f17044a7404d8cc602d2025c5c1089101262e0866e807f) (ReplayFast.packedGroup 6 0x60c71841ad873e0f0c53b81ac8dcf14e429b86e68deb0f5434b46f38a6615ca330c227081500be26d819f0a2e0fd433086dd0b4611c4557802e8cc315d4117821b0cc11bbe1178355081910be217877b04f91b9e57e81990b82099437346ed8a7214dc43980850dd7162c45346e795fa31ac1b6408591b20ed203cc0790109049603c81248b1b01e42c641cb80f2072a222c0790889015e03c8056854301e415042f180f20bc2361c07916fd05e603c8178886301e4218420380f2080a0d6c0790359159e03c85668cd701e44b4428180f20a02316c0791375185e03c8e848c2301e456945df80f22982214c079085116ee03c8d3a8adb01e44b7453580f23342276c079165112de03c8a0c896b01e439e44b380f23042258c07917e1123603c899888fb01e4316443380f2305a1d9c07908f90ebe03c86f8871701e4381433980f21ca217ec0790f1d0b9603c870885b301e439042af80f21c72056c07901590a6e03c871a84fb01e43c4426380f21c12127c079116d093603c8a708493307c4f28abd04da2c520afc24902bd092e1cc8982842f02ec599420f842e102a0e4c6a706f217320d5c4dd08d5055e03c812303920bc40ab411d80f217fc539829f1b0a177a053c611081500160858113021e03ac02d87e304ba001442488c90302000407a88070bfe2d6c0c987cd116a2bf444d811d110608ec0c681ab014e083c13482910b4a34341998c8909e5083e11d88b5100e1f340c980f50716045c0aa820f0e861d4437f41ab80f203d440385ff03261f3445a8afd11360474441818d0d6606ac127838b058e045c0aa8bad14da309a0d5c079100e17fc5ad8afd11361acc11d88b50f9a0934148828d0b4a0d9c37d871d0386030404482fd0c56347a0c6c05902ae056c08b80cb14ce0e2a08ec0790bfe1acc11d835f16b618d45988b9316be2eb4065805902ae0aac08d826906f61bf41d9824e800b016c08780eb000a0474315810b02261f8c12e86331356231c5848be505fe0bdc0d58089036a0b4429a856d01810476002805b021e03ac08581130fc62bf444d80f511821e2c441807f86be139427a85b1075d0016087805b100e03ac08581130fc603d4464818d15fa226c359829d047622d43e685f700fe23240c685f715fa226c11d828500f21acc14e88b50f9a2e4c68d8da31b0a10b445c829b015e230408e8367000a16ea0c6c8c7031a2b9c465418d95fa226c35988c9053a08ec45a87cd002617a403fc5a513f6346c1b380290009016e08780eb00b618ac08780030226042c4058afd12ce201202dc10f0006044c085880b15fa201402d83bf0d6601fc1a38a0b103501fe001810f0226042c4058afd100a01fc001810f103a1ffc677805b0642044c085880b15fa201412e83bf080a07a408c81b504fa0bf203fc7ff19de097440183c7077e1acc125405b821e000c089810b10162bf412e8065103e0bdc17f8a2505a20b640da82e500b601fa075c8010006219a045c5650a32142a027c18d067210cc03c84e509f20e2415c83870506045c134804f1c6e27bc04584f309e2150c2a280f5004e0db413182af0dca101c32280eb03d2172c30b848d0b0216b4070849512d10ce619c8433929a20946308881076e0ed40b48863111626b457e80ef005620b219cc079031a17a41c3826905060ae461183391262169414f86151606173400c8e391ac60044225843d0efa214c5c98d1f09ee1264394433985ba36a469c418d86a234720b0c2b90c2901e603c8339123101e648c84b71232241425984b100f213b447940798dce06346128079033e19ac4794079920a12d42598079086600bc361851702c11b0e48284b5096611c41fa816080f31b0c2518693009a01e2373cc2509b5063633588f3184a136c0cf8905096a063436ec3f50a2e11a2335c9190cd62412361c919184a1b0c25bc4b712291b0e2de807980f2247219cc5e9067112de25b84b10c6617dc33d43398b4a0ce235ac59d01ba166233cc4db0d3919ae25984b109db17f427640b986ae02e2330c0c106ba0f5434d4179877e05e2101c3c304050d661cb8358815702c405544918c1e1242301c51b0cf1050e05981428aef15dc37745f18aee1bca28fc5770a3d14962bb85248a4315dc29042318aee08c211ac577046914ee2bb853a8b4315dc37a44e38aee138a119c577046515ce2bb85728a7b15dc29e41538b42054a2cdc59b02a5167e2cf81528b3b16740a945998b32054a2d1c5a302a508ae1158152845f08bc0a94215842a054a10cc21902a5086e10d81528a6f14dc0a9422d845a054a28cc51902a5145e28b81528a3b14740a944e189c2054a26ec4dd02a5136e26d81528b0f161c0a945838b06054a2b4c56902a5158e2b181528acb15940a945858b0a054a29cc53902a516f63738152844308840a94225844a054a2bac6ed02a514263758152844f089c0a940af87ea02ba276c42508a512461a88a86867312cc25b85c8863f16042be80cf19990b561ee85bc85830efc48942378c6605761e186c882a7057445581531272248c35a885910ee243446f87e915fa08dc435866b01c22b6c249893b0c0a18cc5f78daf053e1b0437f8490846f248c43b81531272099442982dc8367180c17a41b1842618343048d8c83470b9c301415d82a630bc49c415382ba054c41c88770346)) (q (ReplayFast.packedGroup 6 0x37d40388875068a26d21c6c9c9071a37d4098800f1d0204240b381e90456147c59e8d5c86a7133c1a98df4871b26941b681110f161e5a1bdc06b1a510d3e73e8e57069d0dde4cf890086e719c42bb434f86e60a1c320834e86e70e34252434f880e0d3c6fa421984560864060437189b6168a16fc5ff0d5a361416f856684e7136c3494001800220a20cac54b1a9e234c1f2854b06e239341f180cd05361e442bd84f91caa06541b9827309fe2a3c1bd86a5093e134423b84c70bd217321b9c54b06ee0f8c1f28b6d081e170c2e3848486e3234c1b98371032a0f8c1f286ad0a9603342bd8ba91c9a14046a7829b09d61e4424f84d1092e1b020cac54b15ae0f4c46b87e111a60f8c1f2854b032a353a1e9c54b1c9a13e472a83d30a96353a1e9c8d307c60f941e9854b15ce15f4066857b0c32184426181231cd212320cac6ad0a9615f454f8d5915ce15ec0ca861909862aec24644fb853e2b9c06686330c721c4a066c0cd0af9127e3248b4f0af5123e30c865686ef1aa41bb8500890b12141c0440f8a961a9420784fe890b13ec366440f8d3e171463140cd819a15ea185c575045a103a174c3510aea1022122c3e30da907c6091811f04c609343b285e083db31d4757837d023609b437d41cf876e062406041b3853e066431c83b304fa19ac3ac81a3048a09b4167830b06f906c60818c5483471bfc316825306c209b41234199853e2fbc360869f0b72356c215866a81230d2404382fe800f2bf40038485091e0b6c0cc87af011e09940d94007812207b40d18007036226046b941b195fa02540de818302fe1ebc01b8b1d00560bfc169849f01be03020d1c09115fa35fc0f881a70306385c0d840918122129c6b9852f1bf102460e781f115fa068c38e83b905d202420e7c1870bb635ca0d1c1a3039e101a2edcafd0306176c3d7471d95fa0bfc0478c850f5d0fe612a8b5c850b01641fc4091812206da05ac0b5103e0a14213c00312550a1614284270e3a0db43c580908e3b097c43f442791961c74142858f016a0edc3c58387050e0e2431080f11a861ebc21380a28e3b0fb44204285850a24aa38dc9fb1b52347a1f6cc6111650a1605a881f07da109448180030e362104142887f1b7a222a142c8cb0c5618cc43f89ab128e097c17b888b0c1e3424048816905091c6e05a881f0006232c07f8c611a3e22cc319887f1356251c12f89df05da183c6b743ed87da13da2f5c5f70c66346a229c0ff09ed10ee2ba897e83ab10ec2d28425117a2a946a985c90bd627b422981d5062227cc3398092867f183c26d8472816b24ac05a842d08560a7c19f888b10fd0cfe47787f901ea32745c984f3047613a4335416386a2101a05ac163120624ac38d871d00ee17944a485e90bee251c39080b5050a327468781710286030205ac9490bee251c2f485e500ee02d41618d43067e042468747218512271238ec51b148624d238dc92b0e2b13c427b80f514fa2ae2388c5fd0f09058e495842510fe24ac0b1888a8e130894060470588161024664835c8e071b0c2c04081810221ca37ec395088918fe18a83868af31024205821b0c6d020604088a70c7e029c2bc463f8c7e22fa377c6b31c4d1b9e12f828b061e0d1c15e463f81021baa299c3cb191d120e1a38a2a879b26fc45342e78436182420442399c760bea0d6c483091e18fa0cdc0811862229a040c2e712562b9c04088bf035a0d2c206819b04360f320cdc081117e06b41a5840d03d2160424b862b0c62020445f81ad069608e4173892b0ca6066c44686ad081a27341a5840d03d21f8446b83cd0462345c06180dd067212c45588492879b1bbc3324239810222fc0d682e712560d2c35686c10c56073c20641ad8bba0b9c61c419b88161024664860881030b9c49580810bba2b9a040c2e712561f8446b86ad00ca020442a819b106a2bf470f86c1190a18ac3e883cd011e27346d0419b940e0e840d685328103097c1a386e7106a0f0c0fc823905fe02041db8173111603d40cd46e78d5a1b04642862b16e62bf43e845338786291211cc62b078608e2173c2e70dc1124e2f1869885cf0b9c1db422f843608bc06042e789260b9c388449383c614cc2b984930a86277c06086fd117e24ac445892900ca1f8446b8855151a06b441a86e701091bf6304822f0819124e50880ef010a063a173c49305ce1b7a348c6330d21124e12f885504a2124c45f86e9124e1774348c6c10d3e247a249c1e3076a0b4c060825d04ca1f442998adb0306097c41a83c30186124c42a87e111ae24a41cf8691037e204c73e870311191a462de8691124d0b9e1db8533076a0b6c46a81e305a603040468afd0a861b6c37e88bf0e22099417387d10e0a03c441a83c30e111c461db8533076a0b6c46a81e305a603040468afd0e22063c3e8808518d61c142508ae28e230edc077836c8e131914128825f10aa36dc1c4888d142e17744e384628e0b021464284a70fa2099417f47038786391c6488cd5053e0f3c24646fd8c120ed420682d30c8218340608813106a32dc1174679874225da314c4db08e115e663088348947089c20642c18c7a18ec46a417985820ffc065817885df183c33c40d78aca1b82042cafd18d6260437c85790fa20994438808f02fe021431482ff05ea128c16982ef01ae0302314c9df0c511be657e81bb0382) (ReplayFast.packedGroup 6 0x2e4c0a480eb000618ac01b88430c6621ec4d5801f050e114200fc63910d218cc01b887d005a218c1cd801f0d5a0ecc3b6833900061f0427b84f30d8a10b427480630cd607ec10283c50b7609dc60f40378c661f04434887d005a218c1cd801f0c7209f43b2833910f601fc01b8a370246055c0be407f8bfe0e6c62a811d16c20d8425884b2806f0524075857510ea21f42ff88690f8213dc2c6802f1aa9007e43e802d10c60e6c00f863910d218cc0a480eb10fe21ec37483b30f561f0401b88650c6a2cc403f8659091a21d44e38b610aca19b201bc14905c603aa00fc87f003e18cc43d401f908618e4434827d029203ac3158351003e0c3c227401f90fa0524075884306a219a4374801f0c1e114200fc5a510fa00b4431814901d6210c1a8874d0eca1a5434e86450982172c2e48279006e10945648459003e095a01bca4f087900b60b0803710fe00b410d8d3710f500de01681610a120c5a016c02d10da21cc0b0803710fe0e1c1c480db0dd231fc43d413998c22192050c60707462f7201bc0370712045c1488873053a392409f8e50806f00b4436829104a221cc6e78842805b05840168801069e210c148825110fa00dc43f85ff08ae18cc43d86e905c6028436f4037805a200410b8139071100b61c48873005a21d4272887d042e05841b78117006e163c0278e7110fd00de4218149005a0a441c3803702be02ec4b88144806f21f408b802d10ea085c225829104a221cc0b0886913de152c2a2887f154a036c21f86e90efa21ec2ff847c805b0a441288b0302ea1e8401b802d05d2200415983f50a46210c1c3838905260504348887b033e127a174c51b14b10ace43e84f908960a44128816107d60acc14e83a30be60e1c134815f054e154c18085a513f6172c2e686750ec610f2159cb031c920a4210bc2b302c2085c43f80d78a12035a10bc2b30a2e085c400816105d215d41488b0310fa21ec35686cb04a205841c38e4904d20e8c30282a715f20c8414984ce85d3058420584090c7e08ba159c21710ea20040b0821b10f60acc69b887e856721cc0b0850908162e1c1138822843715d4205821b0811085e148887302c20d3c28e8a2f045a21d41598575080e085c174835b062a0e14098835d02e200b4179435d852200dc179c1750f410ba6272851d016601cc0b78c1302e10ace116840a85230a44158c75306d9036e06d840885370774060421b84360d7209cc873022e04e4728429190e621f443487c106da03d41c3829b1046043c08988010f421e2c14888430be639dc43286b3149e36142c6429b86da03d4439829b10ea1394158429b86da03d414d887f03260e1c57b868906062192158c4f310e50a6e4398161062e1ba42ca42878aea0bba133c26913d60a2a0b0c16110e5062e148819f015d05860b0844b01d6219c001887d10d21f04143825103160a741cf897100ca17fc43f8a2f070e05d41c4887504d2099c328811709ca3a2c2a982a7055200b44f7850306462fcc2a1829b087221ec2a4851d08d5062e0758a13050d06160c58184850f219c1b680f5000a208c1e18b1882c321b40b0884305e60db407a8450850716f4231416190da219c05f80eb10fa019c3e0858f01a717f40ea40a98a8e1adc68b8d99019a175c30840a190ca083c374868b10fe2a7c25c83c1104500ce42f84a5098e0e1c14380d3045e00cc12884cd081500ce263885f070e034c05489490506121440e8161126600cc45880a105d2348c4a2416192520db45c38b5681a702a44a4885f070e0a0c252848501a6058454f80a11ace22c20b0c933009609a415882b31aa624042908e1081a702a44a480331162217c1c3828301a6097c43e40d381422a7a019c85f098e05841c3828700661294242862f1606101c63c80d3014502a642f838705060a1c2638033071e02a42758b0318f213fc36d8515116218bc2c883b68a2b26fc050c3c1014113fe3aa887c89d70e3c05884ea871f131c42f8033070e0a1c1c480c103ba101a054c4c70a2a02c4252885f070e0a0c1c784eb160631e4054836d076a2d5c1e088b089d7217c1c4848516fa222c43e40ab89be02aa267c407081215dc11744cd8aea34e44a24033890a2074019885f068621f2263c48509872074019c033119112962c7885e881f183c207449f89be384a242ce7d18f2217c3c58dcc88ef00e40b841ab868e1aea0a1c92b10c225245908477093e06ac1cf85ff07d60dbc5178935094a121426189030286045c5528439161e107c1cf85ff055601442358dc3098232544204143899a050a0d5cb2110c211dc24f84c3120628bc49a84a5083e05bc1c4811702622a9421c838705260a343d7806d08de11ac26d803e82df03046f9822b035638f40b744c3884a12945178934894b214c4d8449f9292127c2528519126a13944298a7a894b252424f844b145e147a24fc39f06de240c28e851b126a12146e188410786294214dc54d199a0a6c2d3870b1ab60182242c39f0ff20c8c1948dc3108231847238cad132d11de23b8388828705b40b7810f028608d223bc1311c35103e03b851d0c510f4e4df882680cf28bc3c580671cfa106c01c865106d90d4e1da83b700d20e3a033c3d3126221d41a98df51ce60444033435384b20d4a1e9c8750b1e19c41e9801100ee2c840e28e5f1115019e043806687a7))) (q (q (ReplayFast.packedGroup 6 0xd2e4c7801e864b16f42b286e2863f067c269431588562a9c6c242d58d020c2433d42a389b60b5206ac1b70c12035468040b78bfe02da083c12319b6041a05bc3250bf6251418a8949140e232400f860112020a8c2f2827504d20d2c05b881d06b60c7a05bc97f0c820f5405b435b9292198c458434b803e252450388c90ca62074289834b06b6136c34e863d1672260441f8929005e16ba1adc94904d2007c50388c90ca60d7440e43258bf6251418a801f0c0224042f2827504d20c944a48a07119215d41a589291292281c464833f06b620721bacc51003d0d76494835b857e0c7a1a7cd4506da351414a82ff0062213219fc40713be1902192c315129217ec4a286011202179450388c9116215d413a8269015e2af4499431f815e24ca18bc017001a005420e431584ea179413485fb0ba22512185c81500062482179c2750bf60e5c1fc82850c662fbc12683250c9a19f2174c43916d50b8e240848b0a750b7e71a8b9d00310b5610c81528587293c521802702090ade6cc80cd055d04b601685471b3213ea021c12d00861ccc2d6826f0f02303a138c56d070609c41c042b38c0210945ad807709e10a663198aa085230d2c00f428781061c6417e40dd88e2126c23780dd08ed09de0668d990e2509c663a84b084d71d440ccc3fd033109266a580ff1726085e22e86c28413136c0cf86dc83eb0bf411d870680f7119c03d41ed83ea082415741e7842a1c220ecc72f08990736019889682af07cc1f28156831314741168170830b17fc1cd8275138e2dac6eb843d0efa07b437d8c750626094c1c0855303e105f633889ab0c1e1a520bac0cf0d85059630e861a82c708242ad4161967e3ad20abc11f039a153c0ec401f803e21ca0a2c1e30de504fe33d83090bbd01561cd85fd032a2d8c1f185470daa09f418886550eca375c1be844106c21bfc214805508a904760f98bd4805b0a7c360863905f9007e00f80f514fa00b203fc6af0d6209f203bc6a509d20502016c87d00ee210c2ff801f157213c443e8077108617fc22b8d55084a10ac00f802710fa01dc42185ff005a218c55c807f0c6618c42d8887b023a04fc07c80fb006e200441186ad043e3af443f413f80ee210c016886304e209b443d813f10d21f0437f87070cd61e9c3c186b1091e10fc355837506f21b54552887f0ad621d208ec13f1aaa18cc43d819f0c56109400f802710fa01dc42185ff005a218c1cc8ab900fe0fac43487c101d60a9c15485530642113c43f82df153e31d408e870d01fe018209fc07f07d621f4016886300ee210c1cc801f10d21f0413a85f301d600742d289c7028213bc215813f1a7228544fd855318ce18c419a875f067231d42ab41419da6159a09fc02d10c621f400f807710860e6413a85f301d621a400e87c104a61bfc3b989c70b4a01fc1f584ef0b6e2b9c6578a1b07021aac0e983130d660f9a00ec01d004a0aa2075c3631bb101fe43e802d10c601dc421839910ce21a43e085ff01d60efc03f8c4509e21a942748d5b036501fe03b884301d6000c032887f10fa00b44318399053e17fc00f807f10d21f04013842b1aaa04e43608bef0d461ac433583b301c61eac1bf838107de0f3c13482750cb6111c33e887a827313bc01385b10d7e00dc355810506c21bda075c00300ca21fc43e802d10c60e6414f85ff003e21a43e08cd50d921b144f18aa90c661264359802710f60bf40d980e306fe0e041e783d104ea118c1728ccf0b7901fe43e802d10c60e6400f88690f820f0c08180fb18c233542ff81b280ef007c43e802d10c621a43e0807f10ce03ac1ca8139088a0f0c713887b19aa1b2455486af0932107c6aa8077027e147419f413f87161e7c05f839512e6265c5288c9104020f3c18f855e82730a7407a882306da3924642818480ff007c07a887d00fe18cc090c5f7076101fe14e801f01ea21ec03f882306da0944724826b01c2208c00f80f510fa00b443188690f8215d4374887f0d5a065443a871f10da183c14c88010736040457386390c6232144328c1f05aa0eac13c85470cd50476016886310d21f041af836107b101fe1f589ab10f60a7400f80f5005a218c43e80ff100201fc43f813908120db42ba8e49032a190c43a8133198a03cc176818902c60ed4224857302d2173c55b8165058501fe1f589ab1a3a21ea031c637056e079a00fcd1f0c6618c400f403786c631a200fc87b003e200443e802d10c621a43e080630d5a01fc5c98bc500ca219c01b88430bfe315408e8575045a04844368d5514f613a42b3412184fa1d9422584db0a3a054c2a186d3149e10f45b5411d90fa00b443185ff18aa2e4c35688690f8213cc2eb84e9049206ca01bc063003e21f4016886300fe2e4c4348bc500ca219c3e0827d006e1cc443d88010c5626ac228828709220654279826909d2113203fc87d10f6007c400802d10c60e641ca884310ce26ac185887d005a218c1cc884300c6007c40088690f82065443a8b93178a13dc279827d083e109421685b109d21d942da886d0dfe10f42ae82790b99018e43e887f10f6007c400802d10c621a43e08b93178a13dc2798a4f04fa107c212842d0b6a16c435484e910ea1d94398886d0dfe10f4031844d0b9a0e642ae884280c700b4431826904da09e4421804d0a0900de354836106c6048427a401f8c62) (ReplayFast.packedGroup 6 0x18c42e89270006231c0518895014e007c2ff83a311ce1fc45ad8009107a03fc5c3811d056624c406a838901ae045c35e40d588562e1c4988003118e018c42e83a311ce251c573829f0b6e0e1c1248c35052608ba004c9270006231c0518895014e007c1c483870b120a4c16f8e350c1a002469780f101aa101a053c06310ba0e8c49385f30146225400188c711ce1fc400f85a516b6047c4fd86310c7204f412e8265003203840a586b109ce2e4c35580f501fe20f4053813b0c121b1473b88af075a14b42a18387080e057c18e82270dca15da0a5c5f3067219ac3af826f0b96154c0a5413d924e000c051889500c621741d185f3023e27ec31c863116b6169447388531726063419c875f027a09bc2e5814b854e319c19a413d924e214c5c988e70fe21d44335411f80c621742f9892716b6239c3f8825110a60d0408ec07709e9028e493806310ba239c3f880a305661fc4473806310ba0e8c13a85f31bae271c08e8a1b12ae0e0c1b085cd0246047c21e824d0efa0c2409e86fa823b1fc4473806310ba0e8c13a85f3138e0c4c08e8123023e061409ec003172a2f8c065837c823b09d46eb838106c2047466d8c6d0df5047618987710efa000c353835f0b9a10f458b86d103ae0f9a083c2f5148d028e08e806310ba249c00188c7014620f41b783a30292239c3f881a511fe041c32e89310a2e007c0f28517044e0dbc08584430a16264c09e81bb0c121614251411d823a249c0a581a511fd052e4a386ad0bae052c27986a903d5052e0ca89310ea21ab4031885d0746175c47387f1020209c408b814b0afa150c28742719b2e09c20d2c06310ba0694493411d80c6217449380a3107a047447f81a591ce1fc4159411d8006231c031885d0746239c3f8844b0cba041c49881a501ae047408f81eb8ea2018c42e83a30006239c3f885ff16b60c5413585670b6e11742b68307096504763a8806310ba239c3f88381016e09b45ad8d97062a0a7c335811d0ad90696463836f00c60d7c45781a5076e0ed44c08c8502fe0d5c2b78bfd003e2bf4304801904ca2892083c12306b22a941b08363087e041c3be8a8900a61bea051c92701fe018c42e83a317261d4427b8c6100d3018c42e88e70fe217fc21681b280c7239c4a28063107a01a4051881b05b20a14463858f112a0e6c49380ff1a3e07ac5278bc5172629cc1ae8947053e2dba142c0a305090b66031883d128a028c40d81fb00d20a7449380ff0b1e22541cd8d8285a7042412fc2f306d901a6034881b0147007c16c825f03fe0db40848afd003101a616982d90292018c179836d014603d44938a4f12620ed41db82e102d2264c03481150b9e32ea179c25f003d028e1b682b1022a0e2415c83b70062028c3104295852a007a16cc8af00c6318441e406380c6206c16982d905e615dc30942f3844e0bca17acafd1c690bce1f582f285b30b64031881b124e000c46382f39356101a16cc1e905b2231c3068227067a15f42a185610dca22bc18d86b30d8218ac25d801e85b3018c142c28510350b4e46382858006249a031c10f050a231c10f8dc31c72018c25c42858b1622bc6428e3906d905962cb801e829b0b4c00f40c585ea007a056c88300ce2122049c35f138e09d42f9839906de311c5988a1b18420f6c0a68093029202b463080c502ca0dfc35986c10b0219cc00f847b10790596630814d0732311c000414f949e2e4c27986cf0e661cc416c879d0abe0332056c35f0732286c1d880930be609d460f8c610765024e2f98275029a0d7c1cc8a1b07b60dbc6108381183e2cc462389c702ca207c1d886b3015a160414286c10c32024c02c80cf176102b613a85f3073207a4102814f015a0aac3b08321066a0dcc206428584ea0a141f1867709920bca0b2cc610be609d40a6835f0732286c1ed836f18422cc462389c7064a03140b2835f07320dbc6108c1f16621acc36085810c3219cc064809282cb0e642f98275188e2cc41af836f1842286c1ed8c61064a0314403814d0702307c4e3864505560cb425a873110261b3c0b280930cee1602196c32d10361ba437185431cdd031630880c501960aaa192c9c70c8a2c140a6839904ea0d7c50d83db06de30841c08b31188e0c942be43e3882a10642e643c780b239bc5d84325938e09d42f98399040a053c05682ab0ec20cd433b857a85e72f8c0f8414d873209d4623814d05e622fc284808085e7307c495414d86de1acc5ed835f0732286c1ed82750702307c5988c47138e191463083c7064a30a400f814d07c60bcc403414d938e191c13a85f30732207c1428c3f09ce2e4c35585ad02990c9663086b306be007c19283b11082251c113843a864b19141f18325118d0f8e28486e30aca15a430484a30ffa048c41b43c7878e0f8c1f2c22d0a12102a1f1c399138e0d7c623836f14360f6c3598bdb078e052413a8381064a231c3238c2907b2169435543d989ce1b3c39a82fc864b19142de83250dc623042a184e5194a171435543c798c20d7c1cc8a1b04ea307c2f983b107670dfc42043b1878e27421c7c22d070b10ec00f4307854e154c183837c86ff370c25c825117750df60568c4c85cb1df43c186fb05ca00745b0418f8c16063a126c33317c6321a0a6c14d029600745d8830704990d76284857886b70194403417986be0f1c1ca83bf02f1)) (q (ReplayFast.packedGroup 6 0x18ac00583eb10561ee42f485a50c6218e4148805304be0db4410825101ae04741d18b5b0f6203840a5821b00d3101c0f48d1680a720fc3fe800b0bd2169433883eb10561ee407a8b9307161cec029825105e6035c1088821022a0e8c070814a80a703d45c982910d5a06240b782c70062045407080ed01de0e2410d83b7104a175c413835f02ee313a027c62b00161ab441f83eb10561ee40a485e90b4a18c431c81ff0522013c08487b10476047414a8189104e096432083850e2a0d9c2168052809f07fc005883f04be0db4410811d0f6239f4412824b067e209a005c00b107e2104050833d00d217bc6d6400b907e2104050882b0f72002c412804f070e0e2441085f301b61ba4092400b82a220841b7814903920bcc12f800b01ea293c68f88370c5606240b782f902d21ec415d82bd01da04a4068807b0a21054641f8841014220ac3dc85f3008e049641e81238c6609aa050c509012b0b9c205405f89960284574830506f9014e054866a808f00bc26a8291005e1ba41f58671138e011c02f809500a5017e3228275072e0a74338844b00be0ccc14b8c3706120df434d8dab0186138a04ac047012617cc4e38291005e1ba43388094808f011c5b540958c8a09d41f58397012a286c1c081d30626103437184b703d2150c1e34095872e09d46eb83e30d4e0d842e68095186e0aac18482e506fa10f40918d96812b09d435385cd06c21aa41cb8dd707c60a9412681230a021f6c0eb82f080a717cc13a83e3072e319c1548553054e0104029833503e233643af402f86fe2524017809503e6081410388cb03f621041d185ff11de1fe409286b107fa001c459892b172631140a88ba50b6e0aa466d82ad060a0aba092c5ff119623bc3fc800711661acc4958b5b0ea2361414f802d0e0e2dec61f402f929202d44308427119615d42ff88ef0ff224ac5ad82b3120604944208217170e226449a8185005d085e2ba8704824b15d43304095853e02541d68581092e125436086a109e224aa04ac67112920eb405a8861074623bc3fc809512562e542c087510cd602e61d185ff0566094c10b4095875a025444c857d0a8a24d44958b9301ea0db408e80d716061eba04ac9490a4e0eb405a8861074623bc3fc86b107fa15f431585450a5217fc04a81251255025649a836f129202d443088ef0ff2240c1d8819f07ea12bc4958d7300062dd446588410522001c04a80b8876317fc1d1818504ea0fe21d6c92b0006232c2ba83ad0cc221021d6c0b510c225241d188ef0ff203fc5278a3109ee24d4481841f041217cc215858c84f309e413788448707203400188f682bf14c40af81a486ff02d4430437b80c621721a7c017069d0dce2f485f7068200221b2c5ff084a159a1aec4e901f613ca1acc883111a000c4014211885a08421a7c015001a08e62e0880a8173063411c80b8800b0014414434d877e353200fc34f003d0cfe19f801e86930dec00f41ab8356007a173c2e7003d001e003801e810b021400f43478926007a160c2c1003d0d1637c801e8687120c00f42398472007a0cdc19b003d0246048801e86831b9c00f41ff83fe007a19bc337003d0cf623d801e86771d5400f432d8a1a007a192c513003d07160e2801e864335e400f431b96a6007a183c4bf003d08fe11f801e85ff351400f42fb8e72007a17ccb1b003d0bde6bf801e85eb2bf400f42eb9482007a174cd49003d0b7e46c801e85b72c7c00f42d98c12007a16bcaf5003d0b462f1801e850b2bac00f427193be007a132c9b7003d09864e1801e8113022400f4087810e007a12ec2eb003d0966168801e84930d3400f422d8676007a0f5c2db003d023e047801e83cb0b5c00f41c98686007a0d2c2f9003d063617d801e812b025400f408d811a007a0c4c2f7003d05be17f801e827b18ec00f413b8c7a007a097c261003d047e12c801e823b097400f40d784ca007a06ac345003d029e1a3801e81470d2400f4019928a00264938009003100fe50d87db022e2d340e4401980d2206c06a88c700c621741cf88e70fe217fc00f803f112a162c45780a3020e20f457e8c8501ae00643158265011e029c6634107878606c458c80fb19aa06ca06bc22115fa321408380190a6e14e4132808f143a2ff201fc06310ba17fc1cf8b2114fe28bc4988a43083e10942db88ff0a3a05bc059857f070e00fc02582690a8211ba06ac81b00d2035444a822d0bea007a06ac81b07ca251c3568d8500c621742ff839915ce007c0ff80d506ca018c42e88e70fe2159c08e80e101ea3a941b640d58c62206c031885d11ce1fc421684250b6223fc01b80d5071619ac399836104da1aac272844c81ab147400f81ff045a139c5c986ab01ea0d7c1b6818902d622bc7528073025e1992034c81b00c621742ff8715084a23fc216831511ce1fc414f801f03fe01a45278b9309e624c413e84e90dfe03546b040699036018c42e85ff14fe007c0ff8715084a23fc21688e70fe203d41b68ea501c203544988e7d00d222544df8cd5073206ca06ac06310ba28bc301851b00ba0ba444a40698d7e13bc2d8881b0d560384031885d11ce1fc473e8895073204e41af806909122542053c41f084a00f403688fe80f30a7c18a8d130d922aa46678cd500f21b0c2db842d06721c3c2c081ed00c20c8c15640a381ea043c5398a848013) (ReplayFast.packedGroup 6 0x2041d08065000e16f40df800b018e229c0a2c2f5010a321456583b70fa214ec0bf8306818f020403280070b7a0efc33c83bf0742020403280070b7a081c46b87e107960f245fa8a7719aa361c2468be9018e2154099c15b021303d412f406587d6281c36580810de219c42f880651c82229a032c009010216f400386ad00ca05240848e270015042604285370a720416142834e81e716f4003409f868a229a02ec565000d016e02d805d128a027c084836d04a234e204fc1ff00ba0bfc4268dc3013e002a02dc0f31c4a017402d8db3020a30c4458410586da0bfc08288c90786063a082c36d00260bfa02dc0f300ba251402d81ff109a3064458801384e2073c320801280b703cc712805d1b66016c42f831b02ca39b202dc05d119225140a588970fea23ac6a8896711620db417f8c8500b6002a079c11d1b86002c02e809f85ea22c41e086b31b661b1a02ec05d023a370c005809f11920cf414880070d5a31844588acf0529027e02e811d1b86002c17a86ef116101760a58e25028e08fc42f8145020a2324537800700ba059c0968897064e05dc62388b080bb05140828007028e38941b6809f05fe24cc4cf813302d601740b681b901e6076c6f9846108b6380416886670d2d027e0a28105028e08fc464885f0896389433888eb06da0bfc0cc86b30d621abc4588c8500160f0c6c382fd06721ddc3c9809e8333162c71388b1031f32140054145828e112c1c7833d052207fc003884d028a334c499414589f205120a3ce251202097c1b6885f04a2051c716892882ef281c051414b87e622c40bb810f0295059e28e8166830b070400541779cfa0bfc1b6416780e608ac0b8409f8402265c2c0854d09a2027c667840107220fa20a8c62b0d91052e630800a828b0ddc0848133156e051407941478c0224020a1c4d7015d04e616886f5018104b63388575020a0ad200dc3dd003504ae1c3838905260a6a094c017001a00541a78b9b083a103a092c17102ce141c0a3400180022322091c37b10aa31fc427400180022122082ca07119103861af85590f361cdc19c81770c3e313a046c08d10910156265805481a30fac0c08af10173162c74d40b58dca001a051c283000d0236001885480ef0884005405b9bf6204421883d1040500be19784f104aa01da003c949016a218400389030bfe01ec495400780b6232c0178007023a370c0058c6105ea22ca003c08d000e002a046c3ed011a00bc0ff87af01c232741b6892b129202d443085ff11de1fe41388641039e01e40518073128e05c40b389d90a362cac12e83ba805f24ac4a480b510c217fc47787f9103e00bc09189468143089c005408d929202d4430808d125502661ae8078800f001c45986b3013200bc14884b9103d0266616894680b7252405a88610bfe23bc3fc83eb1256000c40f8099128e0284005805b0c66162c45982f50d22331c0cc8251083e03843d7808f084102864a48099128e02d4430892b0006207c0a18899073e23bc3fc8444813324ac4a480b50006207c0a1889910c20e7c2ff88ef0ff2162c45980990142041c00540a18006207c1f5805b04420bdc29c8537050a35ca04cc8ef016a21844a4839f0ce21fe44958003103e162c45983eb00ae0f0c005805b05f60bd464287af011e035c72982d101820534062408d811a251c148802f103e07fc203821f0c820e1c73e8271051a090a046c5ff1b5901e631981988017002c41a402199aa333c24640138146101a005c00b1b5a002c2fb883e801701e441480bf1082008441080791052000c3fe800b107a0c3c00980a70692023203cc00b107a01e426a884080f320f400580211042036403c87fd03fe023616987b080f301e4412883f0d5a002c41587b9073602343608099104e307c1eb83ab062218640e5409980422084315883d06a2002c18782f304c211240b780d105d9023610d883c80f30084410800b0b1d008641e883f00420e7c1d1839910521ff4412800b0afe0d5411484068043008441e821b0042023441783eb107a20ac3dc807910821ab454f85d7025a1dbc1e283a501320a7c41f83150a7a17fc41587b90ffa04645ad875103d21c1c2c08d1701710266148800b033e334c20388370c820fd41ea8098811b20fc2ff807b884a1c5203cc00b09a9008641e800b105202fc420804d00f20084192807b0a7a0284419803b0dca0edc1da81e3029a030201dc13b049213640468697095a05bc0cf803b0869028641e8829001602fc4208079004201344fb407b864a01342de866d064e158c1a5883280f320fc41e800b017e210441587b90506015e2ff800300f1014e13a839f0be62f8c155839f143631d43a0872f0e1a0d8c3ed8003080627d40e3820d00c2015c0954027814e0bba005c83f0e36002c41480030ffa20fc013802100a620841cf800b1052000c3fe80270042014c410834d107e20ac3dc80a10be61afc2d28d5b006e06cc0a081391725014e3158052804f002c41480030ffa20ac09286c515521a8c35986b10d5e2c6424c88270716009c03d872d0c660414412883d01c60e046898275105e08fc4104125907e0e54412807b07a50286412807b876e39f417a81ff1642063a029c2f306da18cc0ff8109107a1ec40538294809f0f143b782fc8017013c573800a809f013c319883c809f20fc02787fd0ce2)))) (q (q (q (ReplayFast.packedGroup 6 0x4a409783468243043c090423b8bee115a051c1cb1096016c11a884f084a0c546228243047618ac0518847077e2aa211dc4250bfa36942df823b0b71090e2128c450bfa212c00488e5147e121c2f5823b981600942d483af0e96095a0e5c23500b601dc11d80f30486147426d85a302a600340a582d1068e05146f981cb0181090e0878a7d048618ac0518b650499028e07980a302fe0a5c27082490d3909362c588a0848727ec051423b80b600240878a7d0d2105fe138817e846b212402d8077021e02cc11888c701e608d428e84db045e168c0a98883001a052c10e8346846b22e421288490bfe22d43e6802e84671a942748d5b028108c6059863304621b22075c271042a03aa118c5ff0c6622d4027422f871207fc1b68131023a1f8a027ccc70d820a7c21586b10d66013a115c2010d9239e466a86c50b021abc24b86c283cb052c06d408781120614005818702da14ec16b808703ca0b8a078c0f1086e166a0adcb3d02b508a609281990815089e356854704210876322821c844b09c410a82d901820684206422184da19aa0a1c19f028505fe1db817f0181069e20581a705b2102204bc4ab012d008666a83950d8a1b2455486af0932008429a421582fe0eda075c089018100762f9839904ea03ac00e8215087a173435385ad191908563be878318ea1cd422642118bae09da09bc519029604da106c10f06d904b6026815a810f021c253849d07f605ba071c4950221034612d8e74801b341411080f3044603cc10a84a7001a04f46f640178296056a00ac14b0421003609e812d044a136c07984a7044e1794347819f0c1e2e6c006820d081900362d284a7001a005400b84110ef218ac103851d13f6094c12a85b90d820a7c068842b0a7e1ac4527866b00ee038c23c8152844f005c00a800d08360c5c26d869b08d20a4428e8206844b03cc09682250bd201340b04225827a089407984a7044208546ea422581e608942128080844b18ac62e8080844701740ad412d825a129c1118b390c4634140b042239a0a14bc1108210841b15d42c3820d045d088610d822100b6130a110c6830c560204573871b0099087e322800300221ffc10ec9c70099085e40e800311910856297815a842702c462d8806842303cc0ad420d828a056a103c34f16b107e60fc80bd0c5621242ff820394fe02ca0fcc05b03f2207410d818083f307e410d808c83f30e741d1821b119107c626d819f08e5079e1cc839b0ffd078e026812502c1076e63988c8837702240dd41d38a86045c28741c7838e02240c24139836a06cc09c41cf833e09ca086c16d064101b6036810d02e101d603a84dd0397022406f41c78226042c3f141c5827a0d1a0e0c14502c1064e0c98230837f064c11a4115832604520dec193046506de0c9853c812f064c04b400b836e002a0ddc1bd001506e60dd800a836b085400541b3844a002a0d7c539001506a629b800a834f084c00540898112002a0d2c1b50015023e047800a821b043400541138226002a0d0c2230015066e10e800a8333087c005410b8216002a087c10f0015061e0c3800a831f06a40054183835e002a0bfc17f001505de0d3800a82db060c00541678d9615da0b2c6cb0be101263658048800f1b8400341618dbe001a0adc6e3000d052e2b48006828f142400341458cce001a097c65f000d01360268006824b1ba4003411f8bae0ada06ec60502c101ce03980dc8223104c21740e98bf20a6206dc51d0545034e20b83d881a318ac0cd40c7817a3ada05fc0631b8902c61c980b0817b0e7c0684011817e0042059c011117d02c6441839b1191027e46087cd1192034c45c408b8b16211a042c30d169501c60f3800a80d72c1400340678ac6001a032c6b918ce0f7c36a4023870e036c1c4402198460cac02b401187d60214409892900220024010800b0102043c2d082210dda306c04f40219252004400480851026235c3f086fd0786223460c8d75114d0046494801110aa01940038021001602042de83c3079a0f0c100839f11ae382c1db8173162206840118cd514ee361c14340219252004442a839f00ca001c46b87e1010216f403388a712ce0efc31c8631177214cc0104067810205142de40119252021440980b100220fac00485e900ca001c1698067111a0e542d2806b023e06ac47b831b001602f40f2808b1242272c038408b93aa354a038c065000e047c053808b0c8a172c13482bb057a01c43438e090181022e0328007016601c404540bd80ca001c4538081077a16f2059c0a7023e0b144468065000e002c04085bd0d1a0ef414a88a6811703042b886e480d7002405387d100d604bc1a482bb03561754134816901d223dc05980bb063a354c490808b1c0e0b040d2808f006208d409286e480cf029c2d280670f161f44035812f057606ac13480bd11ed00460428813125202c416983eb0ce2031c446878b0fa2020408885a11bea059c00882e8816324a40428813016201ac1698146816302c444680c700120c3c13041478fa20cb437540c791ae1f8406340b1851637d43c680b100e20bac0e287d0818f0c6c37e800a810b24a40638009010a306c453408581020fac2d083b5028e260404282de828f00241d08065000e235c3f0800b07861bf40fc888d028e377442a4147876e097c2c780ef06a5021629c8084818f) (ReplayFast.packedGroup 6 0xc5410083c31c8e0a7c2c08cd5080a32441e780cf0919008600c80b3001a0c54611829f004e008401e8201078616046898cd51cf21b0a010c58b11021f24010821d07e2056a013c58b0032391c01e80271101021e6e481270c2e0d841b186f7058500f60bf82f50492021c0858113021e202a005c00300ea02cc338809510961ef409188e50ffe211442f86fd0bee08ec087808b04a23174138817f05ea107c10a8df3011200f4005816d0f51025603a80b300ff0cac2fd8c7f0c66003418a80c718460a7c36083fd02c619f403f83390e1e0374188848d03da15f40eb8bcc80eb02cc3e688b500022324424888306ba07040048027843a058200ac5f7017d000e00181470129003602d881c800700340598015004e01d4055800300c60bcc57b82b90c9e23441c1400380ea00340598003002a009c055867105e62bdc15c8337018208dc038808904be05bc0628113021606b4312880b1bfa0bd40d78191037502ae05980d5015603ec03140d5824202ca03ac015001a009c08280f301aa018a013c0b30006009c079806301aa2074319871112ce0e0c402823700e902ae00187b51012200c37e80aa81ab08dc02540278166000c06f87b50616009c09480d500c6029c1b9834103aa0e0c30784db070e1a6c096c64504cd03562fb8161000e19142a182670cdd009e05980030f6a2024401812101560f0c37e8d130d92018c1c1862b004d02ae00187b510060bcc14e80d500c605e4053880502fe06cc04480ab02de0e0c315871081ab000c319858b0e2220141c1807582fe06cc06a807481bf037c0594129853a00ca06fc04b07860bcc36b404b85e60832006c01500960bcc06f88c701e604a4109812d1172136c013864b001a052c1c481dd0b3d04b6059812b85e62342094c0df118e00544d580b305e61aec04bc8d11171019e0ff8189012e0312025c0b3002a012c079807900c5012e059804b002a037c46381031172136c013823f001a04f409d880716b203fc0338a4f0b32145c4604103853a10940568453100d02b646485fd084a290c45a87cd029202b438884f109ee31141ae86310c721aa40818ab9049e0ce411e81d881bf01e405940db81fe0b7203cc8c900c317dc6d6405d800a02ca025c0b3002a0016002825e802b018406f806110be212400a80b3009603cc11b837a8097012c4228a2f1cfa215c7248853149d012e1e187bd10961bf4689837b109e147426d81c5025a0b44364862b01b61a6402e8067025e05140258b9b04323b1c250812880c301e400a80b3000604ac11b881b103a03cc05e806100f202cc001812b002a08dc40d80fb81e60412030c3c30bfe344c00187b510120c2c5278a430d8a1b2407d8103085616dc35886af00fe19ac3878e0b00c20aa40b0826f009904ae03c812b073e016a095c079002a04ac0798237003104ae0598079002a0f0c02d85ff046e0024095851d09b6071409685a50d9218ac16883470c8a051410c85c91be6030421c846b006a2762096c04d02a2073a095c3c30bfe344c3eb88cd0d8a1acc45081071112058473b804c80f323242ff807901e6231c04fcdad016501e603c8d511192060451788c90bfe005403c80b3118236b427281811aa204b404f851d12b222e204fc8c7026e16642ce86b509b6027c09541378296019c09b88b909b604a41218218826f1d3c460412d919217fc0598dad118e35440c081f9119217fc05988c11b5a231c3e68137025a036c0ea88b881b7136c0e280db028a0d1a09bc14b00ce160c168853f068e12a40a2804d02be0e1a03cc01500f2201c05980ff05ba231c0798a4f1182017445a87cd056622e428b82dd118e293c46088b50f9a0acc45c84db02a607a459a815480f3005446488b50f9a02cc0f280f3118e18cc0ed88b900f204dc26084dd0c6623242ff88b50f9a318444d8271198e1b0414f8681018210ac35881c3054101e62ff8a4f01f601e209bc8c1036a230445c851d119217fc45a8c61113609c466386c1083e10ac03f8765087a2dac1fa81371d8d079600a80b3119222d43e681e5020a230452780fb1486109445c81c10a3a231c26d8129038a1664126821883cb005405988c9116a1f3408288c1149e03ec521841f084a22e428e81c1118e003426d81c5068e0514026804b1d8d071605d81e4838317fc03c41b5945e220a082c05d000d005600a8105109202f442f41298a3a0dc2082c015014602f40c080ef9aa2043c11740a39192016c67740158146005406fc08d0ffd005e00180b2802b028c09480170166000c40487b5020a206c00a80df03d206d40d980c1060209c440283bf07fe10141e583290501037e08c82f5042a05fc168808909c206ec06f818501de00ac11c40158006041440d80f3035206bc1a7812f04460c2c52184250706136c00a81c4820b000c3198967100a05fc04481b3020a0bd40dd818501de044c11c4105800618cc4b38805035206bc08240178252028c11880b301e6005c11a81b503660704060401781e606a40d7800d040e04bc11188c11486109445c84db002e0d1a126c067048705140e2834702762d62118c1290462231a11ac11905ea071e0e3817e839717fc319804f809e1b22094c0a309850486001881c814702cc11a805b00ee072c051851d025200244728120825303cc26d81530b46052c03381af001a)) (q (ReplayFast.packedGroup 6 0x1ab417981ff05a608343cb86c10d8a18ac1e0829511410176019800306f6004442482f311a20bcc0018011135600841ad81650f9a22d445c805d11060d041b9864b040602ec315817d0312189c024405d80062b9c02e83150c5618c41028227067205f42588e1c80bb000c57385810c5613041a1403390be000c3568c2d000624a402d881d039a0afc4998011119207241bd8033061e097c17980d91a1209945ab82890056045407680570e4a101a02bc64f1502077c2034033800624a402d881d039a0afc499803300ae112c00785251952097a02bc37b0066000c00888c903921ab4480860f05e63424027c169159e0622025c883145e2302023cd37000500f628e810f00ee01b4517838902e2230408b8135026237cc27287e307aa0a3c2c9403b8a1623e2014c0ff03f6360a013cb9303e900963ff80d91015005e1d581d313c900561b7814280270f7459883d716921e1a006ca9f0005001e57380038006001c0068013002a0e8c2ff802503f603f400b863301b6292c01340238bfe0e8c6a581fb0afa318407e8a3316c2055462180270c7213443c987170e6e020c0ce80e702f5005e1d18017003204940118081110a002a012c0150026001c01280290bfe0fda014c3eb0bfe18cc03a810b02261f4417a8c2f114d009600a8007004a00f40928008804b003400180150026001c00bc047001100560068015002624a42fd86330fea23ac1354015928a018c0034013801a001c0018013002a018c1bd806107d61f8401440158006001c006801307d6018c00a837b0c6629fc74a83fd0fc201ac663829f099203a4525842306720b54065875f0661004e003885f04be0cec49480f5024a36cc68f400d800e00340258025002620243da8063103601744094013801a17fc0ff8017003218cc53f8745114e0bd400987d0804b012c0068007007600541bd8633004a36b43a28057114e09c4320403b824a0cec01d404b801a001c1f5804b0bfe01fc3198087101218cc00685ff009e204a043c20d04a2115a03fc00d0096001c00c81250452089401e88050126078a03cc425005d012e006800700c600541bd863314fe012a03ace95009d012e409804b10a900a60fd8a4b01b600a2035c6330bee013c0144063824a0a44204405d8bfe026202bc2db10a900f61f580230bb100ee10787fe804b29fc4094017824a083a003c03b002e00ec003800300ae003403180b3007a18ac3188639004a0bcc053812b00ba084c406864b0c1e0344162838900de34d202ec23f1cce0e341a0402585e6018c053858b004a0174025880501d605ba02ecc2304020f0c528858119aa05d2012cc23084a344c38f8a3509e231141e1802509d21cac13e403d801a02cc10185fd06e6018c14e806b10121ed440181790d921b0440283c30d621abc0bf803d062a0172035c15d0095017606181e90e05015e006804d8bee027a01dc007009a00ea029c16f03120224047816911e900a631983fd0bee331c22b829f0052044401384c5040a07cc09f8680809b000c003829d01660134031805d03f6258407f83c11136360c17980b107120edc0f088d10c9622e2026c0db0c6623242fb88b5009d00ee40380b300f2018c010c2f3047e025a003c007011a001c00b8020804f0ff42c0829f01c6331a010c0070292000c45a800111920604059800b83f6160414f80ff149a036c18a8b9303ee1b0a003c00b000e21243ff80b91092000c3de884b03d22114578885f0b16211c026805301860f0c72384ed13ad001e0138021000e02f40064007804e0084005800303d202cc006807f0bfe0064611858b0b0215f42608543007606f43da880502fe0bd401780b5050a0edc044841f000e1a0c0c7816d030e12b46fb403b83d215f42a1858118460c54590803b0182051405a4053833605fa013cd51004e002c0f480b3000600342ff807f00320c54611858b053e16042608053100a0d643da821f009a00bc53f80c30492109431586c307061a5c4a88b93003a067a029c1e90afa150c2c0858b18460c5401d804d1102087405a404d82fe27340df403b853e030c0cd83c319aa344c3614027800600ec03a400b8016008401380bd0066009c0058021017a028a013c00b0042009c05c87fe804f002c01080b30006003403f858b1846006401387b5100a015c1e1803c804f01fc2ff8c230b161c5421280270f92015c1e18ed6804f006401e83c30455008642488c90bfe000c0598001036e1c5418a8a7f085a10941ae829f18c218cc45c889b003239dc02680208017002c01d8af1001600ec05980030b4219c401380b3000619c402987c5110a225c02b83c3077e00f444040538ce200342ff821d0b16308c045803d0f92015c017842d084a014c1f8806b0af9014e45087c9043a31dc04388a9063e014c3ed801d0646310c0a7408b98460f0c08389e3184100ee05980030f9a22d400088c91092220c2d081b70bfe354410e867118c2226c18a802f06ba06c414f8425117200844e38275007619fc3d387a5076a1bfc63a82c708fd00ee50d808b13c500861388021063202d2010c2d10182137c01d802081170d7450d86a906c213cc244866b12a20072010c8c90bfe22d43e68325033e2d6434b85270c562fbc335400b800601d4578800300ea02cc00580190042009e42587bd108a217c0bc8847007a) (ReplayFast.packedGroup 6 0x641e081b106ba00941cc806b19a61c543e2888103fe0a54444888f0b620844113866b105a366c3014025800a000c0a486ad0bfe1b1400c835d03620f041488c2315ce18e4318862b185a00ac3e2888103fe0a5403c8031044e18b44168cd31112006c0128603111d00ae002800306ba17fc0d886ad0d8a175c6118ae70c7218c46168149003a03d41b6806b04a2006a00ecc23172613cc35480d3143208841c0401b800a000c25e8d110a8e2c2c3614019800a000c35685d718461b1457386390c6230b400885d9073200641e2824b00250066002800300221dac3b6838b0e8e151c68b80cd0415001600280030d5a0044464821b0bcd001e17a827b030a06e4047816d0fa100160038005016617742ba8080800b00640018011000a007400d80ef00062b9c00e8003002200ac00d8019021e18cc00486ad000a361403b87cd116a00c417a81c7035e06a45ac8325021a0c845b885d30fc6060c45c841f01ae1082018c5ff04aa16cc2db82330ace039427a402b803a000c008889b0c621ab40028d85003605243e688b50bfe00640158035035e06a45ac80310b4a2dc46ad83670e4e0092018c0050bfe000c008801d116a1f34356802b00ca006c31980090c6236140188883145e00cc460874f117100c600183d707563a5c0184035800a17fc001801d0022226c032801b0032043c319800900ee06e401a8b711172147426d80f102d500d600c801b00ee043c0dc8173030a0224047801d0c6600243188003000a1ab414e80110062220c1b6803d023a01f427e87e28063000c60f83d7059a3162015c2550b6616dc1b381408037000c008801d0056006400d82f5038e06bc0d48285040d00ae00e80190036011c004802b027604f41038187076d00ae00c80710036011c004822d029a06340bb83b88037000c00e835b000a17fc14e818116b600443e688b50032226c35c83150056002400d8031023206bc0d486c1053e2a7c3a882b3040e159c45c85b10b6e01940198025006a2ae433586ff0d560e9c4f485550aa2098c021805917420562019c7cd116a067c25784650b5623041348439194a154c56f403180062b9c00e80030022001445a87cd06b60a740c085ff16b60c540f48031117200640388301003600ac004889b0d7218ac31880330b4a0d9c2b385b7006a19ac37f8cd509ce1aac1d389e90aaa154413180431b2900d600186b90bfe09bc4748ba50aa6139c1f084328067136c0cf813880630d9407c8a308037000c00e835b000a17fc14e8181062a004444d86b916b61f3445a801913ca307c1eb801b023609b4042402b8006004400e88b5000a00640e54029808e0022010c1ef00061d5c165838a800b000c008802100320014424401b8756006c2958c58804300640508047070a0dea00dc01b0c6a27941d583d70236038200cc019003b011c10d8008803302cc0018011003200740108d51145e23040ff8a4f01ea0db408e8e7d0fc5008600c80b300060044424804d00420dea00ec01900060044059801d10920bcc05688b90356011c1bd401d808e000c0048ae70166000c35680110bfe1b1463081b10c7218c400c81490f9a22d41ae83650ace22e420f85b10b6e147426d801d033e08240f884691182014421c84e5055a0aa455286ab060a09041bc827e803b17fc0d8835d0ace107c1b280030d5a009455c81970d56007412082a906d6173200ec7010cd60da404e8551003900965278b930cd60ce422f40198166000c1ad801100322124179802504260184468837306f626ac45c8ae709b6183c3158697025a0af2012c00300220d6c00c884905e602cc57383030c5618cc44d837b1356040c0b78189170e22e401a814d03d6230426d860f0412012434b40198166000c07f80110f9a22d42ff80db149e2b9c00c88c10c6218e45ad82b30ea22e4c27b88b90c5a0ce4335841f0efa29a4104401787460e64401400f80061ab41bd803300ba003c42587bd005201ac4278017108a009436086310c7208442a5885716060fd40c5819f052239243d4836d005600e4018846d02de1a1418f40258f7a212c00186ad0b4a17a436086310c7208444788b0f0b99005e001806b109e1ef4425837b032a079c0128857002e00544234029801e00cc001806b109e00a44228a2f17ee215a014c00f000600cc0ca885706de01743de884b06f60a44225851b004a067c30183f51c9201cc10680af06ae019a012c36f00061ab42d285e90d821c543188639042210b44788227006e173413c866a801f04ac001803300ba018c356837b004a00a43eb88cd111214941a0800f0d8218c431c82110a86152c01d40298522183c014804f0b1e097c179826501b203d4684806f105a0a240768a4f00ae223a027c0030d5a16942f486c10c5618c431c86d9184608444788a5d0c8a195434b8b6309822c9a014c60f0522200c179826501a235bc325806f017633fc405402586f60a44001836f004a203412f82f307362b9c014862b00a6044c08580d90f2d00961bd82910006183c012839b15ce0c54315863118461d44027842d0b6e097c17980f51a1206245c28b9309e609a41638e050cd5013e08484f6804b183c001819506de0a4440a825f05e609940158d09009e009414480ed00ad013e00186ad009d018e02e803306f608fc031806b8bfa01ea031c2910006))) (q (q (ReplayFast.packedGroup 5 0x2c00782750762271c199844b0caa0df473785250a861b4401f400f87d600043f0800e800f000400381a102fd004e0008928801300040048812801f002c002800307322b9c14f800d0c72004a006c0030d5a00143628ae7053e0f1431c876b0e4600ac1c5400b800a000c1cc86ad0bfe18cc50581d118522fbc1fe847500422e9c1ee8986801300140018199000202041ba81668003003c14e800300220014004800d042e000445a835b0302002a006c009001e00140068c23002a005c1d1800a802f001400186ad001e17fc3628015078200a41488c2315ce18e4318862b185a1ed44028079052a08442a58815002e101c57b8b030326202c06b8090802f0014001800f0bfe2b9c61187b5005e16dc03c835d03621ab42eb86390c621b146168017003a200a00ac003001e308c2ff8ae70c7218c43568c2d002200541d180190082011404d80a5055231242db875f188a0ce200cc00f074600140018c230bfe2b9c31c86310d5a1b14616801100f200c4113821108ba00b45b1876f00ca0f1200ac0050006003c35685d7184617fc57386390c6230b400887b5015201e4017802d067208442d887490f26152c4788815002a00640618615070e289c149401989a22f9a00ac019001d003600186ad0d8a0094148800d00122074001801501fe293c49986ad078222c45818acf003d0036004881d002a1fd44758897006600341e08026806703fc00186ad03f9009e00180ff062a003c3568b5b005e09ac1ae8b7517260a7c016862d0b6e1aa4335875b04da091c167830d0489005600186ad0d8a00540d34025801e002440e87f511d625146d985fb04d5005600a8027001e17b42c48b570049009e004881d0fea23ac007831516b61d4414f802501ea009c5ab4025800a000c1b682ff16062fdc49940158fea23ac00780150c0201e200ac8eb000a002440e8897001e0e5c00181670ce21fd401285ed016e240415f8933053a000c60f80151161009601980250c7218c4007839700061ab40088b5b0ea213cc5c9802d0d5209f4335876f03460f141d482c907ae286c3c34033804a000c00786ad006616a41298361174500ce07c81010c7218c400280030d5a336c335802b8a8e047a012c26b001d0026007829d000a000c35680110292002400088b50f9a232461685ff15ce1b143188639036201e4017821106ba16dc2eb854b0056012a007c0030d5a0014616800e8013000c356805b185a0094107800880570e6400ec01b00390096001805b000a1ab4362816705220094669802b07820cfc51788a8805706642034025800a000c35685ff0d8a0a446118ae70c7218c43158c2d0292) (ReplayFast.packedGroup 3 0x7ec01180fd0b022f5c68b85d701ee19ac129805f0035001e00080b30002235c009800300120014000800b10aa0e8c6db87e10d5a001c1b783eb0102059c14886c1001a334c3158921001e01a400180050d5a1b0431c85d7053e0e8c016848d0e6a365c6c58b60801f000c18080650c2a0944044816e8017001c000825f0226042c3c587d0800f002400280130006000444681950736248400588550392005412f82f3001e001c4538c1f13ca0eac13481170a86173c15e40158002004c446800b10aa011c493825f01b209ea007c003034a2b9c315816e801700040048149000a0e6c0018157032a24843f083eb0bfe)) (q (ReplayFast.packedGroup 2 0x452004c0070002000c0048c6115ce2154453862b04be0bcc14a82f905621f42004c003000a001c6a58ae7053e125c004400b8002002c409839b1119002e003800500061ab400080470fc2204c44681fb15ce16043188639196e345c00480550d8621540648132801300140018007153e17fc02386ad0002) (q (ReplayFast.packedGroup 1 0x2cc0408003000a001c0b3829118c20cfc4534009800202cc04080051026002c001800702ce0a4400483a310aa097c5738a9f0c560f0417c88a705c2) (ReplayFast.packedGroup 0 0x980010006235c00240038022000a002c0090002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2295020 : (runProg 6 (evenMask 217) (s2295020,get4 s2295020 0) p2295020).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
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
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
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
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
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
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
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
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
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
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h22 h44 h46 h50 h59 h62 h64 h90 h92 h94 h95 h122 h188
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u37 := Z1871
  have u101 := Z1872
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u124 := (R u122 (R u121 (R u90 Z2976 90) 121) 122)
  have u126 := (R u122 (R u121 (R u90 Z2979 90) 121) 122)
  have u106 := (R u122 (R u121 (R u90 Z2982 90) 121) 122)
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
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u155 := (R Z3572 u205 205)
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
  have good : Claims4 f s2295020 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3941 u22 22),(R u1 Z5 1),(R u1 Z5 1)⟩,Z774,(R (R Z1630 u64 64) u160 160),(R u50 Z2663 50)⟩,⟨⟨Z247,Z4034,Z247,Z247⟩,Z944,(R u101 Z1890 101),(R (R Z2885 u64 64) u184 184)⟩,⟨⟨Z455,(R Z4111 u124 124),Z455,Z455⟩,Z1129,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3323⟩,⟨Z629,(R (R Z1365 u59 59) u155 155),(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176),Z3647⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3960,(R u1 Z39 1),(R u1 Z39 1)⟩,Z797,Z1723,(R Z2722 u181 181)⟩,⟨⟨(R u7 Z306 7),Z4053,(R u7 Z306 7),(R u7 Z306 7)⟩,Z976,(R u101 Z1936 101),(R u57 Z2924 57)⟩,⟨⟨Z500,(R Z4132 u106 106),Z500,Z500⟩,Z1182,(R (R Z2272 u106 106) u124 124),Z3386⟩,⟨(R (R Z676 u46 46) u142 142),Z1413,Z2486,Z3756⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3979,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u1 Z825 1),Z1791,(R (R Z2801 u114 114) u126 126)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4071,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R Z1020 u92 92),Z2011,(R (R (R u62 (R (R Z3179 u46 46) u58 58) 62) u64 64) u190 190)⟩,⟨⟨Z538,(R Z4159 u124 124),Z538,Z538⟩,Z1217,(R (R Z2381 u106 106) u126 126),Z3470⟩,⟨(R Z704 u94 94),(R u62 Z1510 62),Z2594,(R Z3901 u22 22)⟩⟩,⟨⟨⟨Z163,Z3998,Z163,Z163⟩,Z902,Z1854,Z2836⟩,⟨⟨Z387,Z4090,Z387,Z387⟩,Z1067,Z2057,(R (R (R Z3260 u95 95) u123 123) u125 125)⟩,⟨Z579,(R u57 Z1250 57),Z2409,Z3550⟩,⟨(R u71 Z742 71),Z1569,(R Z2645 u123 123),(R Z3921 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3946,(R u65 Z21 65),(R u65 Z21 65)⟩,Z778,(R (R (R Z1654 u92 92) u94 94) u95 95),Z2679⟩,⟨⟨Z287,Z4038,Z287,Z287⟩,Z950,(R u101 Z1896 101),Z2893⟩,⟨⟨(R u90 Z469 90),Z4116,(R u90 Z469 90),(R u90 Z469 90)⟩,(R u7 Z1139 7),Z2214,Z3328⟩,⟨Z637,(R (R (R (R Z1390 u89 89) u92 92) u95 95) u123 123),Z2467,Z3665⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3965,(R u1 Z45 1),(R u1 Z45 1)⟩,Z801,(R u50 Z1728 50),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u7 Z315 7),Z4057,(R u7 Z315 7),(R u7 Z315 7)⟩,(R Z994 u148 148),(R u101 Z1940 101),(R u57 Z2928 57)⟩,⟨⟨Z514,(R (R Z4137 u106 106) u124 124),Z514,Z514⟩,Z1199,(R u37 Z2287 37),Z3413⟩,⟨Z682,Z1449,(R u57 (R u50 Z2497 50) 57),Z3823⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3984,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u65 Z840 65),Z1817,Z2808⟩,⟨⟨(R u7 Z341 7),(R Z4076 u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1034,Z2028,(R (R (R u62 (R (R Z3184 u46 46) u58 58) 62) u64 64) u190 190)⟩,⟨⟨Z546,(R Z4166 u124 124),Z546,Z546⟩,Z1222,Z2386,Z3475⟩,⟨(R u7 Z713 7),Z1555,(R (R Z2615 u59 59) u179 179),Z3907⟩⟩,⟨⟨⟨Z180,(R Z4003 u22 22),Z180,Z180⟩,Z917,Z1865,Z2843⟩,⟨⟨(R u1 Z401 1),Z4096,(R u1 Z401 1),(R u1 Z401 1)⟩,Z1105,(R u57 Z2074 57),Z3299⟩,⟨Z594,(R Z1256 u26 26),Z2418,Z3601⟩,⟨Z758,Z1579,(R u50 Z2649 50),Z3925⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3950,(R u65 Z26 65),(R u65 Z26 65)⟩,Z785,Z1659,(R (R Z2694 u114 114) u124 124)⟩,⟨⟨Z291,Z4043,Z291,Z291⟩,Z958,(R u101 (R Z1904 u69 69) 101),Z2903⟩,⟨⟨(R u90 Z480 90),Z4122,(R u90 Z480 90),(R u90 Z480 90)⟩,(R u7 Z1148 7),(R (R Z2220 u105 105) u123 123),Z3357⟩,⟨(R Z651 u69 69),Z1399,Z2475,Z3689⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3969,(R u65 Z66 65),(R u65 Z66 65)⟩,Z806,Z1751,(R u62 (R u50 Z2758 50) 62)⟩,⟨⟨(R u71 Z320 71),(R Z4062 u124 124),(R u71 Z320 71),(R u71 Z320 71)⟩,Z999,(R u37 (R u7 Z1962 7) 37),(R u62 (R u57 Z3111 57) 62)⟩,⟨⟨Z522,Z4143,Z522,Z522⟩,(R Z1203 u22 22),(R u101 Z2311 101),Z3425⟩,⟨Z689,(R Z1470 u157 157),(R u50 Z2547 50),Z3866⟩⟩,⟨⟨⟨Z141,Z3988,Z141,Z141⟩,Z864,Z1831,Z2817⟩,⟨⟨(R u71 Z361 71),Z4082,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1050,Z2034,Z3231⟩,⟨Z557,Z1226,Z2394,Z3500⟩,⟨(R u7 Z720 7),Z1559,(R (R Z2620 u59 59) u179 179),Z3912⟩⟩,⟨⟨⟨Z184,(R Z4007 u22 22),Z184,Z184⟩,Z922,Z1869,Z2859⟩,⟨⟨(R u65 Z424 65),Z4102,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1114,(R (R (R (R Z2138 u44 44) u46 46) u58 58) u170 170),(R (R Z3312 u124 124) u126 126)⟩,⟨(R Z598 u92 92),Z1342,Z2427,Z3608⟩,⟨Z764,Z1609,Z2655,Z3931⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3955,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z791,(R u37 (R u1 Z1678 1) 37),(R u37 Z2703 37)⟩,⟨⟨(R Z296 u69 69),Z4049,(R Z296 u69 69),(R Z296 u69 69)⟩,Z967,(R u37 Z1911 37),Z2909⟩,⟨⟨Z494,(R Z4126 u124 124),Z494,Z494⟩,(R u71 Z1167 71),Z2256,Z3380⟩,⟨Z664,Z1403,Z2482,Z3696⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3973,(R u65 Z70 65),(R u65 Z70 65)⟩,Z810,Z1765,(R u62 (R u50 Z2770 50) 62)⟩,⟨⟨(R u71 Z328 71),Z4067,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1012,(R u101 (R u71 Z1988 71) 101),(R u57 Z3118 57)⟩,⟨⟨Z529,Z4149,Z529,Z529⟩,Z1210,Z2370,Z3445⟩,⟨Z700,(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R (R u50 Z2562 50) u58 58) u178 178),Z3897⟩⟩,⟨⟨⟨Z158,Z3992,Z158,Z158⟩,Z891,(R (R Z1844 u44 44) u164 164),Z2830⟩,⟨⟨(R u71 Z366 71),(R Z4086 u106 106),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1056,Z2053,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R (R Z571 u44 44) u140 140),Z1230,Z2404,Z3524⟩,⟨(R Z728 u143 143),Z1564,(R (R Z2641 u113 113) u123 123),Z3916⟩⟩,⟨⟨⟨Z188,(R Z4012 u22 22),Z188,Z188⟩,Z932,(R u37 Z1879 37),Z2875⟩,⟨⟨Z444,Z4106,Z444,Z444⟩,Z1125,Z2170,Z3318⟩,⟨(R Z623 u5 5),Z1355,Z2444,Z3613⟩,⟨Z770,Z1620,(R u50 Z2659 50),Z3937⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3943,(R u1 Z17 1),(R u1 Z17 1)⟩,Z775,(R (R Z1631 u64 64) u160 160),Z2664⟩,⟨⟨(R (R Z270 u5 5) u22 22),Z4035,(R (R Z270 u5 5) u22 22),(R (R Z270 u5 5) u22 22)⟩,Z945,(R u101 Z1891 101),Z2887⟩,⟨⟨Z458,Z4113,Z458,Z458⟩,(R u7 Z1132 7),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3324⟩,⟨Z631,(R (R Z1366 u59 59) u155 155),Z2463,Z3651⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3961 u22 22),(R u1 Z40 1),(R u1 Z40 1)⟩,Z798,(R u50 Z1724 50),(R u101 Z2729 101)⟩,⟨⟨(R u7 Z311 7),Z4054,(R u7 Z311 7),(R u7 Z311 7)⟩,Z979,(R u101 Z1937 101),(R u57 Z2925 57)⟩,⟨⟨Z503,(R Z4133 u106 106),Z503,Z503⟩,Z1187,(R (R Z2273 u106 106) u124 124),Z3388⟩,⟨(R (R Z678 u46 46) u142 142),Z1414,Z2487,Z3757⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3980 u22 22),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u1 Z827 1),Z1799,(R (R Z2805 u114 114) u126 126)⟩,⟨⟨Z334,Z4072,Z334,Z334⟩,(R Z1021 u92 92),Z2022,(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190)⟩,⟨⟨Z540,Z4161,Z540,Z540⟩,Z1219,Z2382,Z3471⟩,⟨Z705,(R u62 Z1516 62),Z2600,(R Z3902 u22 22)⟩⟩,⟨⟨⟨Z164,(R Z4000 u22 22),Z164,Z164⟩,(R u90 Z904 90),Z1859,Z2837⟩,⟨⟨(R u1 Z389 1),Z4093,(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1072 u69 69),Z2059,(R (R Z3262 u95 95) u123 123)⟩,⟨Z583,(R u57 Z1251 57),Z2411,Z3551⟩,⟨(R u71 Z746 71),Z1571,(R (R Z2646 u113 113) u123 123),(R Z3922 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3947,(R u65 Z22 65),(R u65 Z22 65)⟩,Z779,(R (R (R Z1655 u92 92) u94 94) u95 95),Z2680⟩,⟨⟨Z288,Z4040,Z288,Z288⟩,Z952,(R u101 Z1898 101),Z2894⟩,⟨⟨(R u90 Z472 90),Z4117,(R u90 Z472 90),(R u90 Z472 90)⟩,(R u7 Z1143 7),(R (R Z2217 u105 105) u123 123),Z3351⟩,⟨Z641,(R (R (R Z1391 u89 89) u92 92) u123 123),Z2470,Z3666⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3966,(R u65 Z63 65),(R u65 Z63 65)⟩,Z802,(R u50 Z1729 50),Z2753⟩,⟨⟨(R u7 Z316 7),Z4058,(R u7 Z316 7),(R u7 Z316 7)⟩,(R Z995 u148 148),(R u101 Z1941 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨Z515,(R Z4139 u106 106),Z515,Z515⟩,Z1200,(R u37 Z2291 37),Z3415⟩,⟨Z683,Z1450,(R u57 Z2499 57),Z3824⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3985,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u65 Z843 65),Z1818,Z2811⟩,⟨⟨(R u7 Z342 7),Z4078,(R u7 Z342 7),(R u7 Z342 7)⟩,(R (R Z1044 u5 5) u22 22),Z2029,Z3211⟩,⟨Z547,Z1223,Z2388,Z3488⟩,⟨(R u7 Z714 7),Z1556,(R (R Z2616 u59 59) u179 179),Z3908⟩⟩,⟨⟨⟨Z181,(R Z4004 u22 22),Z181,Z181⟩,Z918,Z1866,Z2850⟩,⟨⟨(R Z410 u137 137),(R Z4097 u124 124),(R Z410 u137 137),(R Z410 u137 137)⟩,Z1108,(R u57 Z2076 57),Z3300⟩,⟨(R Z595 u92 92),(R u122 (R u90 Z1334 90) 122),Z2420,Z3602⟩,⟨Z759,Z1606,(R u50 Z2650 50),Z3926⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3951 u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,Z787,(R u37 (R u1 Z1666 1) 37),(R (R Z2695 u114 114) u124 124)⟩,⟨⟨Z292,Z4045,Z292,Z292⟩,Z961,Z1905,Z2906⟩,⟨⟨(R u90 Z483 90),Z4123,(R u90 Z483 90),(R u90 Z483 90)⟩,(R u7 Z1149 7),(R Z2221 u123 123),Z3359⟩,⟨Z652,Z1400,Z2477,Z3690⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3970,(R u65 Z67 65),(R u65 Z67 65)⟩,Z807,(R (R Z1759 u106 106) u114 114),(R u62 (R u50 Z2764 50) 62)⟩,⟨⟨(R u71 Z321 71),Z4064,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1000,(R u37 (R u7 Z1971 7) 37),(R u62 (R u57 Z3112 57) 62)⟩,⟨⟨Z523,(R Z4144 u124 124),Z523,Z523⟩,(R Z1205 u22 22),(R u101 Z2317 101),Z3427⟩,⟨Z693,(R Z1473 u157 157),(R u50 Z2548 50),Z3868⟩⟩,⟨⟨⟨Z155,Z3989,Z155,Z155⟩,(R u50 Z868 50),(R (R Z1839 u44 44) u164 164),Z2821⟩,⟨⟨(R u71 Z362 71),Z4083,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1051,Z2048,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R (R Z568 u44 44) u140 140),Z1227,Z2395,Z3501⟩,⟨(R u7 Z722 7),Z1560,Z2626,Z3913⟩⟩,⟨⟨⟨Z185,(R (R Z4008 u22 22) u106 106),Z185,Z185⟩,Z924,Z1870,Z2862⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z4103,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,Z1121,(R (R (R (R Z2140 u44 44) u46 46) u58 58) u170 170),(R (R Z3313 u124 124) u126 126)⟩,⟨Z599,Z1347,Z2432,Z3609⟩,⟨Z765,Z1611,Z2656,Z3932⟩⟩⟩,⟨⟨⟨⟨Z35,Z3956,Z35,Z35⟩,Z794,(R u101 (R u65 Z1692 65) 101),(R u37 Z2712 37)⟩,⟨⟨(R u7 Z303 7),Z4050,(R u7 Z303 7),(R u7 Z303 7)⟩,Z969,(R u101 Z1932 101),Z2910⟩,⟨⟨Z496,(R Z4127 u124 124),Z496,Z496⟩,(R u71 Z1171 71),Z2258,Z3382⟩,⟨(R Z673 u142 142),Z1404,Z2483,Z3752⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3975,(R u65 Z71 65),(R u65 Z71 65)⟩,Z811,Z1773,Z2783⟩,⟨⟨(R u71 Z330 71),Z4068,(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1017 u92 92),(R u101 (R u71 Z1997 71) 101),(R u57 Z3123 57)⟩,⟨⟨Z531,(R Z4150 u124 124),Z531,Z531⟩,Z1212,(R (R Z2376 u106 106) u126 126),Z3446⟩,⟨(R Z701 u94 94),(R (R (R Z1498 u89 89) u94 94) u125 125),(R (R (R u50 Z2563 50) u58 58) u178 178),Z3898⟩⟩,⟨⟨⟨Z159,Z3994,Z159,Z159⟩,(R u90 Z892 90),Z1851,Z2832⟩,⟨⟨(R u71 Z368 71),Z4087,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1058,Z2054,Z3245⟩,⟨(R (R Z572 u44 44) u140 140),Z1231,Z2406,Z3525⟩,⟨(R u71 Z733 71),Z1565,(R (R Z2642 u113 113) u123 123),Z3918⟩⟩,⟨⟨⟨Z189,(R Z4013 u22 22),Z189,Z189⟩,Z935,(R u37 Z1880 37),(R (R Z2880 u64 64) u184 184)⟩,⟨⟨Z447,Z4107,Z447,Z447⟩,(R Z1126 u94 94),Z2185,Z3319⟩,⟨(R Z625 u5 5),Z1358,(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176),Z3635⟩,⟨Z771,(R Z1627 u160 160),(R u50 Z2660 50),Z3938⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3944,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z776,(R (R Z1632 u64 64) u160 160),Z2665⟩,⟨⟨Z284,Z4036,Z284,Z284⟩,Z947,(R u101 Z1892 101),Z2888⟩,⟨⟨(R Z461 u26 26),(R Z4114 u106 106),(R Z461 u26 26),(R Z461 u26 26)⟩,(R u7 Z1135 7),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3325⟩,⟨Z632,(R (R (R Z1388 u89 89) u92 92) u95 95),Z2464,Z3661⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3963,(R u1 Z43 1),(R u1 Z43 1)⟩,Z799,(R u50 Z1726 50),(R u101 Z2736 101)⟩,⟨⟨(R u7 Z312 7),Z4055,(R u7 Z312 7),(R u7 Z312 7)⟩,Z982,(R u101 Z1938 101),(R u57 Z2926 57)⟩,⟨⟨Z509,(R Z4135 u106 106),Z509,Z509⟩,Z1189,(R (R Z2275 u106 106) u124 124),Z3390⟩,⟨Z679,Z1447,(R u57 (R u50 Z2490 50) 57),Z3820⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3982,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u1 Z828 1),Z1813,Z2806⟩,⟨⟨(R u7 Z339 7),Z4074,(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1022 u92 92),Z2025,(R (R (R u62 (R (R Z3181 u46 46) u58 58) 62) u64 64) u190 190)⟩,⟨⟨Z541,(R Z4162 u124 124),Z541,Z541⟩,Z1220,Z2383,Z3472⟩,⟨(R u7 Z707 7),(R (R Z1521 u22 22) u26 26),Z2606,Z3905⟩⟩,⟨⟨⟨Z178,(R Z4001 u22 22),Z178,Z178⟩,(R u90 Z907 90),Z1861,Z2839⟩,⟨⟨(R u1 Z395 1),Z4094,(R u1 Z395 1),(R u1 Z395 1)⟩,(R Z1075 u69 69),(R u57 Z2067 57),(R (R (R Z3263 u95 95) u123 123) u125 125)⟩,⟨Z590,(R u57 Z1253 57),Z2414,Z3559⟩,⟨(R u71 Z749 71),Z1572,Z2647,Z3923⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3948,(R u65 Z23 65),(R u65 Z23 65)⟩,Z780,(R (R Z1656 u94 94) u95 95),Z2683⟩,⟨⟨Z289,(R Z4041 u106 106),Z289,Z289⟩,Z954,(R u101 Z1899 101),Z2896⟩,⟨⟨Z477,Z4118,Z477,Z477⟩,(R u7 Z1145 7),(R Z2218 u105 105),Z3352⟩,⟨Z644,(R (R (R Z1392 u92 92) u95 95) u123 123),Z2471,Z3668⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3967,(R u65 Z64 65),(R u65 Z64 65)⟩,Z803,(R u50 Z1732 50),(R u50 Z2754 50)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4060,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z996 u148 148),Z1957,(R u62 (R u57 Z3106 57) 62)⟩,⟨⟨Z519,Z4140,Z519,Z519⟩,Z1201,(R (R Z2299 u46 46) u173 173),Z3417⟩,⟨Z685,Z1453,(R u57 Z2503 57),Z3825⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3986,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u65 Z849 65),Z1819,Z2813⟩,⟨⟨(R u7 Z343 7),Z4079,(R u7 Z343 7),(R u7 Z343 7)⟩,(R (R Z1046 u5 5) u22 22),Z2031,Z3226⟩,⟨Z548,Z1224,Z2389,Z3491⟩,⟨(R u7 Z716 7),Z1557,(R (R Z2618 u59 59) u179 179),Z3909⟩⟩,⟨⟨⟨Z182,(R Z4005 u22 22),Z182,Z182⟩,Z919,Z1867,Z2855⟩,⟨⟨(R u65 Z415 65),(R Z4098 u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1109,(R u57 Z2080 57),Z3310⟩,⟨(R Z596 u92 92),(R (R (R u90 (R Z1335 u89 89) 90) u92 92) u94 94),Z2421,Z3603⟩,⟨Z761,Z1607,(R u50 Z2651 50),Z3929⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3952,(R u65 Z32 65),(R u65 Z32 65)⟩,Z788,(R u37 (R u1 Z1672 1) 37),(R (R Z2697 u114 114) u124 124)⟩,⟨⟨Z293,Z4046,Z293,Z293⟩,Z964,(R u37 Z1906 37),Z2907⟩,⟨⟨(R Z488 u106 106),Z4124,(R Z488 u106 106),(R Z488 u106 106)⟩,(R u71 Z1161 71),(R (R Z2222 u105 105) u123 123),Z3372⟩,⟨Z655,Z1401,Z2480,Z3691⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3971 u106 106),(R u65 Z68 65),(R u65 Z68 65)⟩,Z808,(R (R Z1762 u106 106) u114 114),(R u50 Z2765 50)⟩,⟨⟨(R u71 Z322 71),Z4065,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1006,(R u37 (R u7 Z1973 7) 37),(R u57 Z3116 57)⟩,⟨⟨Z525,Z4146,Z525,Z525⟩,(R Z1206 u22 22),(R (R Z2325 u105 105) u125 125),Z3430⟩,⟨Z696,(R (R (R (R Z1495 u89 89) u94 94) u95 95) u125 125),(R u50 Z2553 50),Z3895⟩⟩,⟨⟨⟨Z156,(R Z3990 u106 106),Z156,Z156⟩,(R u50 Z880 50),(R (R Z1842 u44 44) u164 164),Z2824⟩,⟨⟨(R u71 Z363 71),Z4084,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1053,Z2051,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R (R Z569 u44 44) u140 140),Z1228,Z2398,Z3519⟩,⟨(R u7 Z723 7),Z1562,Z2630,Z3914⟩⟩,⟨⟨⟨Z186,(R Z4009 u22 22),Z186,Z186⟩,Z926,(R u37 Z1873 37),Z2863⟩,⟨⟨Z440,Z4104,Z440,Z440⟩,(R Z1123 u94 94),(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R Z3316 u124 124) u126 126)⟩,⟨(R Z620 u5 5),Z1352,Z2433,Z3610⟩,⟨Z768,Z1612,Z2657,(R Z3933 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z3957 u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,Z795,(R u101 (R u65 Z1698 65) 101),(R u37 Z2714 37)⟩,⟨⟨(R u7 Z304 7),Z4051,(R u7 Z304 7),(R u7 Z304 7)⟩,Z970,(R u101 Z1933 101),Z2911⟩,⟨⟨Z497,Z4130,Z497,Z497⟩,(R u71 Z1174 71),Z2267,Z3384⟩,⟨(R (R Z674 u46 46) u142 142),Z1411,Z2484,Z3753⟩⟩,⟨⟨⟨Z87,Z3976,Z87,Z87⟩,(R u1 Z814 1),Z1787,Z2795⟩,⟨⟨(R u71 Z331 71),Z4069,(R u71 Z331 71),(R u71 Z331 71)⟩,(R Z1018 u92 92),(R u101 (R u71 Z1999 71) 101),(R u57 Z3124 57)⟩,⟨⟨Z532,Z4152,Z532,Z532⟩,Z1213,(R (R Z2378 u106 106) u126 126),Z3449⟩,⟨(R Z702 u94 94),Z1503,(R (R (R u50 Z2565 50) u58 58) u178 178),Z3899⟩⟩,⟨⟨⟨Z160,Z3995,Z160,Z160⟩,(R u90 Z895 90),Z1852,Z2833⟩,⟨⟨(R u71 Z369 71),Z4088,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1060,Z2055,(R (R Z3258 u123 123) u125 125)⟩,⟨Z573,Z1234,Z2407,Z3545⟩,⟨(R u71 Z736 71),Z1566,(R Z2643 u113 113),Z3919⟩⟩,⟨⟨⟨Z190,(R (R Z4014 u22 22) u124 124),Z190,Z190⟩,Z938,(R u37 (R Z1888 u5 5) 37),(R (R Z2881 u64 64) u184 184)⟩,⟨⟨Z451,Z4109,Z451,Z451⟩,(R Z1127 u94 94),Z2188,Z3321⟩,⟨Z626,(R (R Z1363 u59 59) u155 155),(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176),Z3644⟩,⟨Z772,(R (R Z1628 u64 64) u160 160),(R u50 Z2661 50),Z3939⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3945,(R u65 Z19 65),(R u65 Z19 65)⟩,Z777,(R (R (R Z1653 u92 92) u94 94) u95 95),Z2667⟩,⟨⟨Z285,Z4037,Z285,Z285⟩,Z948,(R u101 Z1895 101),Z2890⟩,⟨⟨Z467,(R Z4115 u106 106),Z467,Z467⟩,(R u7 Z1137 7),Z2203,Z3327⟩,⟨Z635,(R (R (R (R Z1389 u89 89) u92 92) u95 95) u123 123),Z2465,Z3663⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3964,(R u1 Z44 1),(R u1 Z44 1)⟩,Z800,Z1727,(R u101 Z2742 101)⟩,⟨⟨(R u7 Z314 7),(R Z4056 u106 106),(R u7 Z314 7),(R u7 Z314 7)⟩,(R Z992 u148 148),(R u101 Z1939 101),(R u57 Z2927 57)⟩,⟨⟨Z512,(R Z4136 u106 106),Z512,Z512⟩,Z1191,Z2276,Z3412⟩,⟨Z680,Z1448,(R u57 (R u50 Z2493 50) 57),Z3821⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3983,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z833 u145 145),Z1814,Z2807⟩,⟨⟨(R u7 Z340 7),Z4075,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1023,Z2026,(R (R u62 (R (R Z3183 u46 46) u58 58) 62) u190 190)⟩,⟨⟨Z545,Z4164,Z545,Z545⟩,Z1221,Z2385,Z3473⟩,⟨(R u7 Z710 7),Z1554,Z2613,Z3906⟩⟩,⟨⟨⟨Z179,(R Z4002 u22 22),Z179,Z179⟩,(R Z913 u114 114),Z1864,Z2841⟩,⟨⟨(R u1 Z398 1),Z4095,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1103,(R u57 Z2070 57),Z3298⟩,⟨(R Z593 u92 92),(R u57 Z1254 57),Z2415,Z3599⟩,⟨(R Z754 u95 95),Z1577,(R u50 Z2648 50),Z3924⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3949,(R u65 Z25 65),(R u65 Z25 65)⟩,Z782,(R (R Z1657 u92 92) u95 95),Z2692⟩,⟨⟨Z290,Z4042,Z290,Z290⟩,Z956,(R u101 Z1901 101),Z2898⟩,⟨⟨(R u90 Z478 90),Z4119,(R u90 Z478 90),(R u90 Z478 90)⟩,(R u7 Z1146 7),(R (R Z2219 u105 105) u123 123),Z3353⟩,⟨(R Z647 u69 69),(R (R (R Z1393 u89 89) u95 95) u123 123),Z2473,Z3670⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3968,(R u65 Z65 65),(R u65 Z65 65)⟩,Z804,Z1734,(R u62 Z2755 62)⟩,⟨⟨(R u71 Z319 71),Z4061,(R u71 Z319 71),(R u71 Z319 71)⟩,Z997,Z1958,(R u62 (R u57 Z3110 57) 62)⟩,⟨⟨Z520,Z4142,Z520,Z520⟩,Z1202,(R u101 Z2304 101),Z3424⟩,⟨Z687,(R Z1469 u157 157),(R u57 Z2506 57),Z3854⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3987,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R (R Z859 u89 89) u113 113),Z1828,Z2815⟩,⟨⟨(R u7 Z344 7),Z4080,(R u7 Z344 7),(R u7 Z344 7)⟩,(R (R Z1047 u5 5) u22 22),Z2033,Z3227⟩,⟨Z551,Z1225,Z2392,Z3495⟩,⟨(R u7 Z719 7),Z1558,(R (R Z2619 u59 59) u179 179),Z3910⟩⟩,⟨⟨⟨Z183,(R Z4006 u22 22),Z183,Z183⟩,Z921,Z1868,Z2858⟩,⟨⟨(R u65 Z418 65),Z4101,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1112,Z2126,(R (R Z3311 u124 124) u126 126)⟩,⟨(R Z597 u92 92),Z1341,Z2424,Z3604⟩,⟨Z762,Z1608,Z2652,Z3930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3953,(R u65 Z33 65),(R u65 Z33 65)⟩,Z790,(R u37 (R u1 Z1677 1) 37),Z2700⟩,⟨⟨(R Z295 u69 69),(R Z4047 u124 124),(R Z295 u69 69),(R Z295 u69 69)⟩,Z966,(R u37 Z1908 37),Z2908⟩,⟨⟨Z493,Z4125,Z493,Z493⟩,(R u71 Z1165 71),Z2254,Z3373⟩,⟨Z658,Z1402,Z2481,Z3694⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3972,(R u65 Z69 65),(R u65 Z69 65)⟩,Z809,(R (R Z1763 u106 106) u114 114),(R u62 Z2767 62)⟩,⟨⟨(R u71 Z327 71),Z4066,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1008,(R u37 (R u7 Z1974 7) 37),(R u57 Z3117 57)⟩,⟨⟨Z526,Z4148,Z526,Z526⟩,Z1209,Z2359,Z3443⟩,⟨(R Z699 u94 94),(R (R (R (R Z1496 u89 89) u94 94) u95 95) u125 125),(R u50 Z2560 50),Z3896⟩⟩,⟨⟨⟨Z157,Z3991,Z157,Z157⟩,(R (R Z885 u22 22) u26 26),(R (R Z1843 u44 44) u164 164),Z2829⟩,⟨⟨(R u71 Z365 71),(R Z4085 u106 106),(R u71 Z365 71),(R u71 Z365 71)⟩,Z1054,Z2052,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R (R Z570 u44 44) u140 140),Z1229,Z2401,Z3522⟩,⟨(R u7 Z725 7),Z1563,Z2639,Z3915⟩⟩,⟨⟨⟨Z187,(R Z4010 u22 22),Z187,Z187⟩,Z928,(R u37 Z1876 37),Z2869⟩,⟨⟨Z441,(R Z4105 u106 106),Z441,Z441⟩,(R Z1124 u94 94),(R (R (R (R Z2143 u44 44) u46 46) u58 58) u170 170),Z3317⟩,⟨(R Z621 u5 5),Z1353,Z2435,Z3612⟩,⟨Z769,Z1614,(R u50 Z2658 50),(R Z3934 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3959,(R u1 Z38 1),(R u1 Z38 1)⟩,Z796,Z1712,(R u37 Z2716 37)⟩,⟨⟨(R u7 Z305 7),Z4052,(R u7 Z305 7),(R u7 Z305 7)⟩,Z973,(R u101 Z1934 101),(R u57 Z2923 57)⟩,⟨⟨Z499,Z4131,Z499,Z499⟩,(R Z1177 u95 95),(R (R Z2270 u106 106) u124 124),Z3385⟩,⟨(R (R Z675 u46 46) u142 142),Z1412,Z2485,Z3754⟩⟩,⟨⟨⟨Z88,(R Z3977 u124 124),Z88,Z88⟩,(R u1 Z823 1),Z1788,(R (R Z2800 u114 114) u126 126)⟩,⟨⟨(R u71 Z332 71),(R Z4070 u106 106),(R u71 Z332 71),(R u71 Z332 71)⟩,Z1019,(R u101 (R u71 Z2000 71) 101),(R u62 Z3167 62)⟩,⟨⟨Z535,Z4158,Z535,Z535⟩,Z1215,(R (R Z2380 u106 106) u126 126),Z3469⟩,⟨(R Z703 u94 94),(R u62 Z1504 62),(R (R (R u50 Z2567 50) u58 58) u178 178),Z3900⟩⟩,⟨⟨⟨Z161,(R Z3996 u124 124),Z161,Z161⟩,(R u90 Z901 90),Z1853,Z2834⟩,⟨⟨Z386,Z4089,Z386,Z386⟩,Z1064,Z2056,(R (R (R Z3259 u95 95) u123 123) u125 125)⟩,⟨Z576,(R u57 Z1248 57),Z2408,Z3546⟩,⟨(R u71 Z740 71),Z1568,(R (R Z2644 u113 113) u123 123),Z3920⟩⟩,⟨⟨⟨Z191,(R Z4016 u22 22),Z191,Z191⟩,Z943,(R u101 Z1889 101),(R (R Z2884 u64 64) u184 184)⟩,⟨⟨Z453,Z4110,Z453,Z453⟩,(R Z1128 u94 94),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3322⟩,⟨Z628,(R (R Z1364 u59 59) u155 155),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3645⟩,⟨Z773,(R (R Z1629 u64 64) u160 160),(R u50 Z2662 50),Z3940⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2295020 ok2295020)
