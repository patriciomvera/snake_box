import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2295883 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 102266661453876) (lf 286739) (lf 286739)) (lf 62125695688745) (lf 8265118743802991411352) (lf 3211529)) (node (node (lf 29139004497941) (lf 117661166649416) (lf 29139004497941) (lf 29139004497941)) (lf 12550750362) (lf 12986944728738600452128) (lf 3162439)) (node (lf 10805829787) (lf 117111747322053) (lf 139104396091597) (lf 3309935)) (node (lf 56628003282983) (lf 1958095) (lf 8389615707) (lf 12215058456))) (node (node (node (lf 1630343) (lf 1491011) (lf 1630343) (lf 1630343)) (lf 132503030833321) (lf 68725987057749) (lf 3375385)) (node (node (lf 47830433718291) (lf 16912449615) (lf 47830433718291) (lf 47830433718291)) (lf 8389140525) (lf 23891640356) (lf 3457357)) (node (lf 35736342700049) (lf 1477220814650114056) (lf 110620845065368920025317422) (lf 3416479)) (node (lf 1400875) (lf 8855446076609906966728) (lf 14093884496544902529118) (lf 12215091228))) (node (node (node (lf 9961593105864873607174) (lf 13893058618) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12282290327) (lf 139103322218701) (lf 3375401)) (node (node (lf 1261025489527668744) (lf 139652339056726) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 11732417495893935505438) (lf 1071984270166769830) (lf 3391835)) (node (lf 8265006124671490523280) (lf 1794253) (lf 1657386792662171696) (lf 11274616839)) (node (lf 3288702989) (lf 12544200348022960848916) (lf 141304358969585) (lf 98967321215016))) (node (node (node (lf 9731940489) (lf 126456722931776) (lf 9731940489) (lf 9731940489)) (lf 16711590057) (lf 69825364418591) (lf 3506485)) (node (lf 121506840682651) (lf 4362592289) (lf 1941739) (lf 3457381)) (node (lf 24741763391493) (lf 14832771277) (lf 974931) (lf 14227767303)) (node (lf 4228243495) (lf 122060220711062) (lf 9482770504547611443392) (lf 98967589650476)))) (node (node (node (node (lf 1327238) (lf 12080242740) (lf 1327238) (lf 1327238)) (lf 35737416605713) (lf 6241869907) (lf 3162383)) (node (node (lf 46732801155093) (lf 16644636744) (lf 46732801155093) (lf 46732801155093)) (lf 4362559517) (lf 123709622460577) (lf 3408201)) (node (lf 14966579355) (lf 56630687899719) (lf 1135039063399416012) (lf 3441009)) (node (lf 127005875364007) (lf 62128917192781) (lf 8523833403) (lf 10201194520))) (node (node (node (lf 22541666230281) (lf 14228570196) (lf 22541666230281) (lf 22541666230281)) (lf 132504104607889) (lf 68725718556701) (lf 3490073)) (node (node (lf 118209782210711) (lf 117661971955796) (lf 118209782210711) (lf 118209782210711)) (lf 8389042205) (lf 195720318058532) (lf 3342673)) (node (lf 106113677910173) (lf 7969930299079227113608) (lf 132507192058031) (lf 3539325)) (node (lf 96218878664867) (lf 6107603027) (lf 14093884494345342271550) (lf 109961632350236))) (node (node (node (lf 1302663) (lf 126456320278586) (lf 1302663) (lf 1302663)) (lf 12282405017) (lf 121510330736797) (lf 3506473)) (node (node (lf 10404224882845128286226) (lf 138553498501216) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 140200686117051) (lf 136905372803273) (lf 3318163)) (node (lf 10699336765825203077155) (lf 1925339) (lf 1657386792527724592) (lf 12080021511)) (node (lf 130304007577771) (lf 118761551593620) (lf 141304358772929) (lf 11274838056))) (node (node (node (lf 14026940553) (lf 139650862661696) (lf 14026940553) (lf 14026940553)) (lf 16711688345) (lf 140202833862871) (lf 3326269)) (node (lf 121506572181645) (lf 1153027620231053472) (lf 1925291) (lf 3408231)) (node (lf 2751766533) (lf 13758931085) (lf 679987) (lf 15033491552)) (node (lf 12819243183) (lf 119311441764505) (lf 3227907) (lf 11543273516)))) (node (node (node (node (lf 4630814725) (lf 123157382692916) (lf 4630814725) (lf 4630814725)) (lf 62125695639569) (lf 14967070875) (lf 3293455)) (node (node (lf 117108525703317) (lf 14228774996) (lf 117108525703317) (lf 117108525703317)) (lf 8389091381) (lf 9445746397715736690848) (lf 3539273)) (node (lf 1318945) (lf 127008023060679) (lf 69826572574827) (lf 3539313)) (node (lf 22542605918217) (lf 62127843385361) (lf 17181941996) (lf 126454038577176))) (node (node (node (lf 756688309946753158) (lf 16107618416) (lf 756688309946753158) (lf 756688309946753158)) (lf 3557187603) (lf 139103322218715) (lf 3277083)) (node (node (lf 18143619768341) (lf 16644735060) (lf 18143619768341) (lf 18143619768341)) (lf 1564735) (lf 1612353545167495206) (lf 3473749)) (node (lf 106113677893777) (lf 8560262142083443753096) (lf 8855513644349823500462) (lf 3441023)) (node (lf 129205167038635) (lf 1744981) (lf 140754603065534) (lf 117658213859356))) (node (node (node (lf 1695919) (lf 139650460008506) (lf 1695919) (lf 1695919)) (lf 16711688375) (lf 1826911) (lf 3309867)) (node (node (lf 120409073885339) (lf 139653412798566) (lf 120409073885339) (lf 120409073885339)) (lf 140200551866551) (lf 1117024664621465768) (lf 3440993)) (node (lf 11476983971) (lf 6241787981) (lf 141303419347153) (lf 12482723847)) (node (lf 1062946280693907620) (lf 12618104422856248672326) (lf 141304224686305) (lf 116559507521576))) (node (node (node (lf 7674638256168252833928) (lf 14362001475) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1116998272785121432) (lf 9371954918371161129118) (lf 3408193)) (node (lf 990879889489035404) (lf 1613893) (lf 7584194637) (lf 3539303)) (node (lf 99517145063587) (lf 1695823) (lf 7986798679) (lf 2031623)) (node (lf 12819226791) (lf 136903762043033) (lf 3326211) (lf 116559775957036)))) (node (node (node (node (lf 581639) (lf 138550545711156) (lf 581639) (lf 581639)) (lf 106114751783085) (lf 68725987057755) (lf 3211543)) (node (node (lf 116558702772373) (lf 16107044943) (lf 116558702772373) (lf 116558702772373)) (lf 4362510381) (lf 1925283) (lf 3260747)) (node (lf 18143888220177) (lf 1646665) (lf 69826572574767) (lf 3187075)) (node (lf 1333088032240467976) (lf 123709085556881) (lf 2089087) (lf 139648178307096))) (node (node (node (lf 95118293082253) (lf 105565599039546) (lf 95118293082253) (lf 95118293082253)) (lf 1387137825643986964) (lf 139103053766813) (lf 3211559)) (node (node (lf 10330320810210796666888) (lf 126458199326806) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 69823350956079) (lf 15638257863) (lf 3408215)) (node (lf 123708011454609) (lf 876621) (lf 62129856946225) (lf 10200743943)) (node (lf 1053937981860438178) (lf 51132995510293) (lf 141304359002361) (lf 16644276252))) (node (node (node (lf 2214731785) (lf 13893107776) (lf 2214731785) (lf 2214731785)) (lf 12953493673) (lf 69825498701911) (lf 3375413)) (node (node (lf 2214830101) (lf 16913465468) (lf 2214830101) (lf 2214830101)) (lf 140200551833759) (lf 1925227) (lf 3539297)) (node (lf 29139809902627) (lf 7315497029) (lf 9445818464107209818288) (lf 1105987)) (node (lf 1433647) (lf 999917878962077846) (lf 141303956250817) (lf 131952670539816))) (node (node (node (lf 1220629) (lf 16912449603) (lf 1220629) (lf 1220629)) (lf 104466155389082) (lf 53332689952801) (lf 3522881)) (node (lf 2080595991) (lf 4899512325) (lf 110016824881924623630434348) (lf 3162479)) (node (lf 98967322140834) (lf 909391) (lf 16712016089) (lf 17046757502)) (node (lf 1450033) (lf 119311307448473) (lf 3482023) (lf 16644407340))))) (node (node (node (node (node (lf 548883) (lf 105565196386356) (lf 548883) (lf 548883)) (lf 62126769446959) (lf 9150593986187708924056) (lf 3326217)) (node (node (lf 46731190542357) (lf 123158724870216) (lf 46731190542357) (lf 46731190542357)) (lf 104466155389082) (lf 1585320401457250336) (lf 3211591)) (node (lf 12819112095) (lf 13691846853) (lf 139104396091565) (lf 3342703)) (node (lf 10847144907794593103878) (lf 1712209) (lf 8389615675) (lf 102264782405656))) (node (node (node (lf 1122313) (lf 13423263816) (lf 1122313) (lf 1122313)) (lf 106114751766673) (lf 53332555767837) (lf 3408153)) (node (node (lf 47830836387863) (lf 16913129596) (lf 47830836387863) (lf 47830836387863)) (lf 8389140509) (lf 195720318058532) (lf 3178833)) (node (lf 53328528744465) (lf 1477224663142154248) (lf 110621361578709332567638062) (lf 3441021)) (node (lf 25841543503907) (lf 8265082710607389065360) (lf 14093884496544902529086) (lf 102265050841116))) (node (node (node (lf 1187975) (lf 116560715481146) (lf 1187975) (lf 1187975)) (lf 104465886920854) (lf 123709890863261) (lf 3408169)) (node (node (lf 10268876937) (lf 126458870415456) (lf 10268876937) (lf 10268876937)) (lf 106115691405495) (lf 136905372803303) (lf 3473755)) (node (lf 1335331) (lf 1925325) (lf 13577312605488510795824) (lf 11275395112)) (node (lf 7315267629) (lf 1531274456545656852) (lf 141304358969569) (lf 12215189544))) (node (node (node (lf 11879456909) (lf 131954281152576) (lf 11879456909) (lf 11879456909)) (lf 16711590041) (lf 105784551419033653416149022) (lf 3522869)) (node (lf 121506572230805) (lf 1441187619047604256) (lf 15906726059) (lf 3506533)) (node (lf 3020234789) (lf 15906513101) (lf 974899) (lf 14228185172)) (node (lf 7449468967) (lf 123709622509781) (lf 3162371) (lf 12215222316)))) (node (node (node (node (lf 2483101701) (lf 13893009460) (lf 2483101701) (lf 2483101701)) (lf 62126769446957) (lf 104576584825608357357961242) (lf 3211535)) (node (node (lf 46732801187861) (lf 138551887888456) (lf 46732801187861) (lf 46732801187861)) (lf 8389140539) (lf 9445746397716005191888) (lf 3424585)) (node (lf 12819095703) (lf 98530627489893313900199942) (lf 1080994218401956012) (lf 3457393)) (node (lf 6715398561535624495238) (lf 53331750395921) (lf 2072701) (lf 13892780056))) (node (node (node (lf 40134926082057) (lf 14362787926) (lf 40134926082057) (lf 40134926082057)) (lf 8855301943827497287824) (lf 105181121531399715726917660) (lf 3522841)) (node (node (lf 819742003801809030) (lf 123159530176596) (lf 819742003801809030) (lf 819742003801809030)) (lf 8388976669) (lf 1892455) (lf 3375445)) (node (lf 123705863954589) (lf 8560226109437932765320) (lf 140203773485287) (lf 3359103)) (node (lf 102816082665643) (lf 5704933395) (lf 141304358887647) (lf 10469629980))) (node (node (node (lf 1433735) (lf 131953878499386) (lf 1433735) (lf 1433735)) (lf 16711606453) (lf 139103053717661) (lf 3522857)) (node (node (lf 10404369013426501156891) (lf 139653010145376) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 140200686117047) (lf 136905372803241) (lf 3342687)) (node (lf 11208532131) (lf 128657491869900) (lf 132507192107241) (lf 12080701492)) (node (lf 130303739125925) (lf 120960574849172) (lf 141304224751857) (lf 109962437656616))) (node (node (node (lf 11879587985) (lf 13422362691) (lf 11879587985) (lf 11879587985)) (lf 16711491737) (lf 140202833862815) (lf 3277119)) (node (lf 720662262378037388) (lf 565315) (lf 1941613) (lf 3424615)) (node (lf 3557138469) (lf 15906611405) (lf 1666398940255895602) (lf 15436144742)) (node (lf 11745452199) (lf 136904298930391) (lf 3252619) (lf 109962706092076)))) (node (node (node (node (lf 73735) (lf 126455917625396) (lf 73735) (lf 73735)) (lf 62126769446929) (lf 122060556427418) (lf 3326223)) (node (node (lf 117110136316053) (lf 14362992726) (lf 117110136316053) (lf 117110136316053)) (lf 3959791645) (lf 9445746396616225063072) (lf 3162443)) (node (lf 35736342749209) (lf 963883583378350214) (lf 62129856929839) (lf 3359091)) (node (lf 26940786663433) (lf 62128917192721) (lf 17181941980) (lf 131951596797976))) (node (node (node (lf 900812294652502150) (lf 2031798) (lf 900812294652502150) (lf 900812294652502150)) (lf 1482805) (lf 123709890977949) (lf 3391773)) (node (node (lf 13745439023113) (lf 138552693194836) (lf 13745439023113) (lf 13745439023113)) (lf 35738356244527) (lf 1612353544697462822) (lf 3490133)) (node (lf 123705863938193) (lf 647245) (lf 9372026984762365821102) (lf 3473791)) (node (lf 102816082649251) (lf 51132995625029) (lf 140754602934462) (lf 123155772080156))) (node (node (node (lf 927837191354318982) (lf 12885450816) (lf 927837191354318982) (lf 927837191354318982)) (lf 12282306713) (lf 53332690034775) (lf 3391789)) (node (node (lf 102265185861787) (lf 16644964464) (lf 102265185861787) (lf 102265185861787)) (lf 140200551866543) (lf 1080992019110232232) (lf 3473761)) (node (lf 1368227) (lf 7315529805) (lf 9445818464107210014928) (lf 12483354682)) (node (lf 1062946280693907596) (lf 12618104422856248672278) (lf 141304224686273) (lf 117659019165736))) (node (node (node (lf 1543675923) (lf 15033172035) (lf 1543675923) (lf 1543675923)) (lf 1531963) (lf 9371954918370892693662) (lf 3440961)) (node (lf 2214846487) (lf 46734412161093) (lf 7584194605) (lf 3359083)) (node (lf 99517413499043) (lf 663631) (lf 141303956185305) (lf 2031751)) (node (lf 16040452263) (lf 123709622493385) (lf 3350935) (lf 123156845821996)))) (node (node (node (node (lf 1122439) (lf 139650057355316) (lf 1122439) (lf 1122439)) (lf 132503030849709) (lf 53332555816989) (lf 3227927)) (node (node (lf 116560313385109) (lf 16107823216) (lf 116560313385109) (lf 116560313385109)) (lf 4362510365) (lf 15705358498) (lf 3293515)) (node (lf 35736342732825) (lf 44535120453641) (lf 69826438324327) (lf 3219847)) (node (lf 1333091880732508168) (lf 132506252353737) (lf 69826975227967) (lf 92369446043676))) (node (node (node (lf 112711552966797) (lf 12482797626) (lf 112711552966797) (lf 112711552966797)) (lf 12148048020) (lf 123709890928845) (lf 3227943)) (node (node (lf 1261025489527685140) (lf 131955757547606) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 69823350956063) (lf 131407277777095) (lf 3424599)) (node (lf 7084274890716363292816) (lf 876635) (lf 62129856716849) (lf 10201653272)) (node (lf 1053944579064422562) (lf 1531274456545771588) (lf 141304359002353) (lf 138548935098396))) (node (node (node (lf 3288473609) (lf 116561118134336) (lf 3288473609) (lf 3288473609)) (lf 12953493657) (lf 53332690001951) (lf 3391797)) (node (node (lf 6241361941) (lf 17047683198) (lf 6241361941) (lf 6241361941)) (lf 9371810785588483047582) (lf 7449976939) (lf 3375461)) (node (lf 2751766563) (lf 7315628109) (lf 9445818464106941382832) (lf 13422362631)) (node (lf 3288719399) (lf 122060287959190) (lf 141303956119745) (lf 16644374568))) (node (node (node (lf 29138736029715) (lf 13422420040) (lf 29138736029715) (lf 29138736029715)) (lf 12752216234) (lf 1585320401457348688) (lf 3547567)) (node (lf 4228112407) (lf 5704884293) (lf 139104396091627) (lf 3211631)) (node (lf 1368103) (lf 1712335) (lf 140754200363224) (lf 85772107743256)) (node (lf 35737416622125) (lf 136903762026649) (lf 3514795) (lf 138550008840236))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 12080144436) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 35737416605737) (lf 1794139) (lf 3178765)) (node (node (lf 29138736029701) (lf 126457259802696) (lf 29138736029701) (lf 29138736029701)) (lf 4362559541) (lf 1585320401323032608) (lf 3227975)) (node (lf 10671579287) (lf 14228750533) (lf 132507057627309) (lf 3375473)) (node (lf 127005875314855) (lf 53331750395977) (lf 8523833451) (lf 105563317338136))) (node (node (node (lf 22541666164741) (lf 1491023) (lf 22541666164741) (lf 22541666164741)) (lf 132504104607917) (lf 68725987057741) (lf 3424537)) (node (node (lf 10256777031044682629126) (lf 17046683727) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 3557138461) (lf 23891312676) (lf 3211601)) (node (lf 53330676293657) (lf 1477224663142137864) (lf 140203907735787) (lf 3473789)) (node (lf 10994520702001000833058) (lf 8855446076609906966672) (lf 14093884496544902398014) (lf 105563585773596))) (node (node (node (lf 1302673) (lf 117660227125306) (lf 1302673) (lf 1302673)) (lf 12953510069) (lf 139103322218653) (lf 3424553)) (node (node (lf 1269787) (lf 131956428636256) (lf 1269787) (lf 1269787)) (lf 106115691405487) (lf 136904835915977) (lf 3178845)) (node (lf 2617548835) (lf 1794255) (lf 13577312605488510795824) (lf 11543085063)) (node (lf 90673421184014633310388236) (lf 120960776315076) (lf 141304358969537) (lf 102265856147496))) (node (node (node (lf 10805715081) (lf 16644571200) (lf 10805715081) (lf 10805715081)) (lf 12953395353) (lf 123710025195735) (lf 3244349)) (node (lf 88521223348365) (lf 12953575585) (lf 1958123) (lf 3539301)) (node (lf 29139809902597) (lf 14832738501) (lf 1007699) (lf 14362402902)) (node (lf 7449600047) (lf 119311441764553) (lf 3187075) (lf 102266124582956)))) (node (node (node (node (lf 4630585349) (lf 116560312827956) (lf 4630585349) (lf 4630585349)) (lf 35737416572945) (lf 14967087323) (lf 3244303)) (node (node (lf 83418980840616371454885892) (lf 139651399532616) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 3959857197) (lf 8302034753247350751392) (lf 3457353)) (node (lf 14966579351) (lf 98531217785703672605851654) (lf 1957999) (lf 3482023)) (node (lf 8486285992611741450374) (lf 62128917192777) (lf 1711436586065690716) (lf 116558433779736))) (node (node (node (lf 79791760605864921497911300) (lf 15033876576) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 3959857203) (lf 105181121517887267174711324) (lf 3195163)) (node (node (lf 963857191877664902) (lf 126458065109076) (lf 963857191877664902) (lf 963857191877664902)) (lf 11658900736126495326236) (lf 65428391780391) (lf 3391829)) (node (lf 123708011454623) (lf 8560262138234951729288) (lf 140203773452463) (lf 3383707)) (node (lf 102815948431523) (lf 6107619411) (lf 141304358756543) (lf 13892812828))) (node (node (node (lf 1433759) (lf 16644522042) (lf 1433759) (lf 1433759)) (lf 12953510057) (lf 139103053652125) (lf 3195179)) (node (node (lf 10404369013426501148690) (lf 16644882534) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 105015911309487) (lf 132506789159081) (lf 3375457)) (node (lf 11476967587) (lf 1679437) (lf 132507192074449) (lf 1490951)) (node (lf 130303739125901) (lf 1761367) (lf 141304224751841) (lf 11274936360))) (node (node (node (lf 14027071633) (lf 1695811) (lf 14027071633) (lf 14027071633)) (lf 864791196094234776) (lf 140202699612375) (lf 3350935)) (node (lf 990879889489084564) (lf 581699) (lf 7584194667) (lf 3457383)) (node (lf 3557072901) (lf 14832738445) (lf 8523800679) (lf 16107044871)) (node (lf 12819226795) (lf 136903762043081) (lf 3260675) (lf 11543371820)))) (node (node (node (node (lf 188423) (lf 131953475846196) (lf 188423) (lf 188423)) (lf 91882494582086001678942224) (lf 1810525) (lf 3522835)) (node (node (lf 117110136348821) (lf 15034081376) (lf 117110136348821) (lf 117110136348821)) (lf 8389091373) (lf 1925351) (lf 3195211)) (node (lf 53328528793625) (lf 1035941177416278150) (lf 69826572574823) (lf 3252619)) (node (lf 26940786647049) (lf 101553310987325458780586000) (lf 140754468831452) (lf 16644243480))) (node (node (node (lf 9887797112474236461060) (lf 16912924796) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 3557187621) (lf 139103053766869) (lf 3522845)) (node (node (lf 18143619768329) (lf 139652204838996) (lf 18143619768329) (lf 18143619768329)) (lf 35738356244511) (lf 13208400242012120989734) (lf 3539285)) (node (lf 123708011454621) (lf 630851) (lf 1974385) (lf 3506559)) (node (lf 129205167055019) (lf 51132995624981) (lf 1153061708313116862) (lf 126454307012636))) (node (node (node (lf 1187857) (lf 109964048269376) (lf 1187857) (lf 1187857)) (lf 16711606441) (lf 69825498701915) (lf 3457327)) (node (node (lf 119857371906203) (lf 138554572243056) (lf 119857371906203) (lf 119857371906203)) (lf 140200551866527) (lf 1117020816129196200) (lf 3490145)) (node (lf 1400995) (lf 5436448781) (lf 9445818464107210014896) (lf 12885426183)) (node (lf 1062944631225090188) (lf 12618104422856248573974) (lf 141304224555201) (lf 123156577386536))) (node (node (node (lf 1812127763) (lf 16107044931) (lf 1812127763) (lf 1812127763)) (lf 4228341803) (lf 1843297) (lf 3473729)) (node (lf 4228128799) (lf 5167980613) (lf 68727060930637) (lf 3391851)) (node (lf 99517413531813) (lf 647239) (lf 17249018089) (lf 16912449543)) (node (lf 16040583343) (lf 136904298930389) (lf 3416479) (lf 126455380754476)))) (node (node (node (node (lf 1237127) (lf 12483739706) (lf 1237127) (lf 1237127)) (lf 132504104607919) (lf 68725718605909) (lf 3277079)) (node (node (lf 1237015) (lf 2031695) (lf 1237015) (lf 1237015)) (lf 8389140533) (lf 7315431461) (lf 3342667)) (node (lf 53328528777241) (lf 44535120437257) (lf 69826438324271) (lf 3375485)) (node (lf 1333091880732491784) (lf 123709085524113) (lf 69826975096895) (lf 94568469331996))) (node (node (node (lf 112161729937549) (lf 109963645616186) (lf 112161729937549) (lf 112161729937549)) (lf 12819292327) (lf 139103322218709) (lf 3309863)) (node (node (lf 1261021641035644936) (lf 16644751446) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 69823216705583) (lf 16040911047) (lf 3490135)) (node (lf 8265006124671624773784) (lf 12175328519692063703106) (lf 62129722499121) (lf 10469212167)) (node (lf 1417261) (lf 1531274456545771540) (lf 141304359002337) (lf 139648446742556))) (node (node (node (lf 5435957257) (lf 117660629778496) (lf 5435957257) (lf 5435957257)) (lf 16711688373) (lf 69825498701855) (lf 3424565)) (node (node (lf 85837127537679366701088780) (lf 139654889193596) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 1581121) (lf 13355992209000642732074) (lf 3391845)) (node (lf 3557072931) (lf 100344827939109294114897932) (lf 9445818463007429755056) (lf 1695751)) (node (lf 4228259887) (lf 118761685827734) (lf 141303419248833) (lf 138549740404776))) (node (node (node (lf 46730922074131) (lf 13893173320) (lf 46730922074131) (lf 46730922074131)) (lf 12752216218) (lf 12986944728738600452128) (lf 3178821)) (node (lf 6375596055) (lf 5704818693) (lf 132507057873069) (lf 3244399)) (node (lf 25841275035683) (lf 1695943) (lf 8523849851) (lf 94568200896536)) (node (lf 62125695688749) (lf 136904298930377) (lf 3547567) (lf 139649520484396))))) (node (node (node (node (node (lf 1335431) (lf 109963242962996) (lf 1335431) (lf 1335431)) (lf 62125695672361) (lf 6376104027) (lf 3326221)) (node (node (lf 46730922074117) (lf 131954818023496) (lf 46730922074117) (lf 46730922074117)) (lf 4362559533) (lf 123710025212113) (lf 3342663)) (node (lf 12819095707) (lf 1630279) (lf 139104127393965) (lf 3408241)) (node (lf 127005875298467) (lf 62127843418185) (lf 8523833435) (lf 10201096216))) (node (node (node (lf 40133852209157) (lf 1695926) (lf 40133852209157) (lf 40133852209157)) (lf 132503030833297) (lf 68725718556749) (lf 3473689)) (node (node (lf 118209782161559) (lf 17047347326) (lf 118209782161559) (lf 118209782161559)) (lf 8389042221) (lf 195720318058532) (lf 3260753)) (node (lf 53330676293649) (lf 8560262142083443769540) (lf 140203907735783) (lf 3506557)) (node (lf 10994736881380318609451) (lf 5839167571) (lf 14093884496544365527102) (lf 10469531676))) (node (node (node (lf 1695889) (lf 123157785346106) (lf 1695889) (lf 1695889)) (lf 12282405033) (lf 139103053717709) (lf 3457321)) (node (node (lf 50029859676187) (lf 16644833376) (lf 50029859676187) (lf 50029859676187)) (lf 106115691405471) (lf 136904835915945) (lf 3277149)) (node (lf 2885984291) (lf 1925327) (lf 1657386792661942320) (lf 11543830572)) (node (lf 97318390292621) (lf 120960776315028) (lf 141304358904033) (lf 105564391079976))) (node (node (node (lf 11879456905) (lf 138551351017536) (lf 11879456905) (lf 11879456905)) (lf 16711688361) (lf 140202833862875) (lf 3277117)) (node (lf 121506840682637) (lf 17248559295) (lf 16040943787) (lf 3359079)) (node (lf 3557105701) (lf 15906480325) (lf 1007667) (lf 15033171975)) (node (lf 91277957943850287122169894) (lf 136903762043093) (lf 3195139) (lf 105564659515436)))) (node (node (node (node (lf 4630618117) (lf 117659824472116) (lf 4630618117) (lf 4630618117)) (lf 62126769446953) (lf 14832853147) (lf 3260687)) (node (node (lf 99516339658901) (lf 14227767375) (lf 99516339658901) (lf 99516339658901)) (lf 3959857181) (lf 9445746397716005191840) (lf 3490121)) (node (lf 14966841503) (lf 98531217821735768159698950) (lf 62129856929895) (lf 3506545)) (node (lf 1384489) (lf 53331750363153) (lf 140754468831452) (lf 123155503644696))) (node (node (node (lf 110512261243017) (lf 15436529766) (lf 110512261243017) (lf 110512261243017)) (lf 3557187619) (lf 123709890978005) (lf 3244315)) (node (node (lf 1253401) (lf 131955623329876) (lf 1253401) (lf 1253401)) (lf 11658900732827557789724) (lf 1612353545167495238) (lf 3424597)) (node (lf 106113677893785) (lf 8560262142083443769480) (lf 9372026984762366017742) (lf 3408255)) (node (lf 129204227498147) (lf 5839151123) (lf 140754603065566) (lf 116558702215196))) (node (node (node (lf 1695903) (lf 138550948364346) (lf 1695903) (lf 1695903)) (lf 12953510041) (lf 8265136760400524181660) (lf 3244331)) (node (node (lf 102815008792731) (lf 138553901154406) (lf 102815008792731) (lf 102815008792731)) (lf 105015911309471) (lf 136904835670185) (lf 3408225)) (node (lf 1351843) (lf 5436448837) (lf 141303419347177) (lf 1491079)) (node (lf 792728653582860428) (lf 52232641372183) (lf 141304224751809) (lf 13892911144))) (node (node (node (lf 14027202705) (lf 14227767363) (lf 14027202705) (lf 14027202705)) (lf 1116998272919339160) (lf 8265145767599913156766) (lf 3375425)) (node (lf 990879889489084556) (lf 680003) (lf 8389533805) (lf 3506535)) (node (lf 95119098552483) (lf 15906480269) (lf 8523800663) (lf 16107233392)) (node (lf 16040452267) (lf 119311441666201) (lf 3285391) (lf 13892943916)))) (node (node (node (node (lf 319495) (lf 16644472884) (lf 319495) (lf 319495)) (lf 97318524526761) (lf 53332555817045) (lf 3195157)) (node (node (lf 98966516727957) (lf 15436734566) (lf 98966516727957) (lf 98966516727957)) (lf 8389091357) (lf 1892515) (lf 3244363)) (node (lf 53330676293663) (lf 1035945575865442438) (lf 62129856897071) (lf 3449251)) (node (lf 1333091880732508196) (lf 101553901283135817486237712) (lf 16980476124) (lf 138548666662936))) (node (node (node (lf 9887797121270329483268) (lf 17047142526) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 3557072917) (lf 121510733455517) (lf 3522851)) (node (node (lf 18143619751945) (lf 123159664394326) (lf 18143619751945) (lf 18143619751945)) (lf 69823350956091) (lf 16040927463) (lf 3359063)) (node (lf 123708011454617) (lf 745549) (lf 62129856946257) (lf 3539327)) (node (lf 129205167022243) (lf 46734814781461) (lf 140203706269886) (lf 131951865233436))) (node (node (node (lf 5435957261) (lf 12885549120) (lf 5435957261) (lf 5435957261)) (lf 16711606425) (lf 53332690034719) (lf 3309873)) (node (node (lf 1286173) (lf 139654083887216) (lf 1286173) (lf 1286173)) (lf 140200551833775) (lf 1117024664621220008) (lf 3514795)) (node (lf 1351717) (lf 6241755205) (lf 8892402629997261095088) (lf 12886007872)) (node (lf 1062946280693858444) (lf 122060287959238) (lf 141303956250849) (lf 126455112319016))) (node (node (node (lf 82814444134824463330082835) (lf 2031683) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 105015911211163) (lf 53332690051153) (lf 3506497)) (node (lf 6375612447) (lf 5704851525) (lf 8389500973) (lf 3309933)) (node (lf 94569275629730) (lf 778319) (lf 17249018073) (lf 16912539772)) (node (lf 8781505959783715651750) (lf 136903762026697) (lf 3449251) (lf 131952938975276)))) (node (node (node (node (lf 1368199) (lf 12886392896) (lf 1368199) (lf 1368199)) (lf 97318390276241) (lf 53332555767885) (lf 3326231)) (node (node (lf 17044108140563) (lf 2031823) (lf 17044108140563) (lf 17044108140563)) (lf 4362444829) (lf 23891640388) (lf 3391821)) (node (lf 53330676293661) (lf 1477224663142154308) (lf 69826438291503) (lf 3391869)) (node (lf 8560081976655523119240) (lf 132506252353681) (lf 69826438225983) (lf 98966515908636))) (node (node (node (lf 253969) (lf 12482895930) (lf 253969) (lf 253969)) (lf 12819292311) (lf 123709890928797) (lf 3326247)) (node (node (lf 1261025489527685128) (lf 138552827412566) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 69823216705567) (lf 16040911015) (lf 3539287)) (node (lf 8265006124671624741008) (lf 1695949) (lf 1657386792662171728) (lf 10470088732)) (node (lf 3288703013) (lf 1531270608053633044) (lf 141304359002305) (lf 94569274638376))) (node (node (node (lf 5436219409) (lf 123158187999296) (lf 5436219409) (lf 5436219409)) (lf 12148088985) (lf 69825364451415) (lf 3473717)) (node (lf 88521223397525) (lf 4362592305) (lf 16040960235) (lf 3424613)) (node (lf 29140078370853) (lf 14027432133) (lf 1007735) (lf 1695879)) (node (lf 7449485359) (lf 999917878962077846) (lf 9482770506746634698944) (lf 139649252048936))) (node (node (node (lf 15944596496389) (lf 116561655005256) (lf 15944596496389) (lf 15944596496389)) (lf 104466155389082) (lf 1585320401457348640) (lf 3227973)) (node (lf 6375858207) (lf 97926090784102505085681668) (lf 139104127639725) (lf 3285391)) (node (lf 56627600613411) (lf 1827023) (lf 8389615723) (lf 98966247473176)) (node (lf 35737416622121) (lf 136903761928345) (lf 3178761) (lf 12215287860))))))
set_option maxRecDepth 524288 in
private def p2295883 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11c2297c3810a5d14ce1c0853288df0dfc237447386fe11ca019c01b006527161bf89c4922b007448a4a6588d2123a4e5c61d0c1f183c020466b800a272c30c40ff8b46150410085a10a8203fc10882c18cd60b022f3c5e70009298e0b387c494c314fc2a4851104222492284c341069214224aac49d078501ae035895494bf119c2d94a5d813603c210dc2270436014a52dc6590ad71cb42b54695867a148434a871b0df5296622883d694af10342d9436d86d60db40e94a55803a007c12146e78e5a1b9c25743d9814e0f62514c8411451294e29285b094a3137c2d84a4f859209ea230c46108be24921dbc3b7077516d62da8a3e91c715944714a4d8a5616c2525c50d0a8d292628a84b087bf0c441ef4a478bca19f2335c66b0081183e37f860e948b14342604a4385222072520c40f04f928fe423885108b2211251ec1b104f528ee4798238947308e43238196876f0edc2524a37874e0ef23b5c76b001128d62ad855d06d6137c1a54a3385e20c9a16cc46907ad0b5e16b82d900a528c61c0837b0ab528be0b584a0945b00740044a2b871a1522514c75300a5289e04e845107b528960b781ad039d114e1d6845307a1288e391858c8cff15f42d245e38e32178c00243ff8e2a19fa017c3ff099e00bc1984a2191ee190250fc29d10d11a7634e833c943b059c0ce4a1b89920ff42bd4a1985321ff250bc3e5078d2856273855694271b44242462b8c561282508c3a705ee0efc4ac849e941f10841de4a07865e13040118a06941b15941de4a0b85ee127a4a9c2390ad20ef2323c9530c8d28260bf84b2940f05ec0cd4279819e09e2502c2230432014a501c62b093d257e08e84848dc31634315c95f0dc1189638b86248bfb17f4315460b8c160102500c309095d27fe262857a93fb00ec0ea45f98bf2191a36ec0410d461c6430445f58bea1b72322c7170c8927ee04189de93f3246c24249f78b9a232a47ac19d05c623d432249f5871a049419282e313e723d434549f1871a121234bc697067924fe49f89e093df0494107802b033a27b606089038c8e1c3431346ad92061ab24f5c94d0c8527a617b84a893cf008c0ce49e5824a02ea4f1c4f30941278617b83c293bf04744eec02b0181276e2e785948d3302241df416182c206722f7c33d0bde1a62314c6d70c51276647a862493af0e3419146dd8dba128235bc72d0d6d2756161827c93a7103c06a466b8c1e1bfc3354229892e002210ec229043a014a4e8c4fb139f14041a5469386220f5a2f2c5e50d260cf24e6c51508b2169a4e5c71b0bcd272610983930a91050613e84110b6d04f609e80450281271e02d805905c52716084841108e116a61d383d28b4f16a42af85a69387158c2b385a49383059c40b46af8e2e1aba4dfc2a30f3526f60d6827a9377269c02989b9819e0b3c13e49a78356269a4dbc5150a7d26d62758596936716fc2c849b186220f824d7c5f50dba12924d6c175013208ea4d5c695067926a604a8978934f0b3413d49a589d6163a4d1c5b90b25268640e828d0fc5267e16982d500a526762de899b88d216ca4ccc2530ffd265e0678280932b11142de8592932706b414042c78a2a151a162c2c5058d264622c85a491fb23f413d498f85620b8a10bc21700a526360d9827a93170b4c13d4989899215ea4c3c4450b25261614c82850fc924a649486e693071c4c1df49818b7215ea4bfc29d0f2d25f60d681d092f70a6414e87fa92f3112c1e3497789320d2a4bac29d11b125ce14c87f892e30d94182496f82e608ea4b6c29f0f7d18ce390863292d717042bd496986ce0d942c749678a4e16c24b2c5030b1d258e18883dc92c30a7c3fc495f8e1a1c924aec6630471256e16585b0858f0b1c02949598dc21c343584957803e00224aac1e90206014a4a9c5f90cbd25461bd837d065d18d62fe8634929f1c1c4a6c7210db9252e36e85f50e0e15224a4c32f065a0d7c18249478ba6250a4a2c3a7077d250e28185908c5b1c6c31646538e42194a3b7c76f001125063b98008927f1214486c90d0d5924ee49d8238927b1d2c004493b8cbe17e437084a48e8f1d1c004464d8e36193249cc5f90dc2129a49bc25f102d24d63ab80088dbf1c5c36f49338ea60022498c8031032173c40b43ef87fe0fbc45e492f922e1b32496c10901a924ae1b2830292531cb438249278a1e2496020833d0c161c6c34a492385e20f22490c43f078d247e2258592923b11442d9491b8cee1b5636b86d48e3f1c7c486c7210d9d241648b87048e57241439546798cf224342d246eb8e2e1baa48cc423023e11fa48bc72d0e55245608280aa9227034420949118a2a1502487c45908fd24362fe87369217112c2cb49098e621aee38b86ba920f13ac2c849058e5a19ba331c5fd0cc5196e32d89038e42188a389c5fb0cc115ae389856a9203010401686090e3217fa47fc095047523f60d6800891f700e40eb46138d0e17ce02085f30c251ace11282e88bf717ec35948f98e421c7a47bc72d0dcd23d638b86728bd7001402085e70e36182a2f4c0050bd617a2479c4a10cbe23c638686e091df17f433c48ed8e421ab2475c079047523a6002833d0bd21c5434b465d887a163a2fbc5f70cb917c600285f30be1239e390865a84ef09dc0e948e5826604ac02948e385ee0eea470c439089a0d2a46fc2870ff1) (q (ReplayFast.packedGroup 6 0x8e432c865f11e2129417882fd05ee29cc2e78855045a08e432c8917152e162442b88530eaa172c2e683cd07da2b9c4308ab314720afc2f64ae786220cb419380690b2e141c1d24a398a2a15b457042c7845a2a5c2c48a710b9e215c429875501120b1c0b3823914721964330865f122e18a42fc88f115422874252802b05f6215426288610a2a15b40c08acf894216842768aa2858f08b454b85890b9e02240b382390cb2197c2fc88f10d1a2874252802300560bc442a82c714e721741d3856f0ad50b1e1f6832d06620c441c182c710c127be53980ba800b16e42e68089050a1d4441d883f108e21440028a3f108a15bc56783a70142028c2b78125041e059c4f689ef004a00a45738ae50bda0b8c28c8ae98cde245c2d34ae78d0a1d642f48239147219640bf86b7061a0f42002c125107e20ec3a8820f01120f34002816713da27bc0128029107a131442485150ada2b8457282e30cde19c448b88e71566159c11c4ae18d0a1d641858239095e195432f4005879a049441f883b0ea2083c04489ed004a00a457085630ace08bc1188759000a187457282e30cde19cc48b86250b4a279422e80a495cb0ae415d85ec95c30224107812513da008c0b389ef107a0fb411c86610cbe18a4478868d13ca129404e82f114ce0cc44248383058d27b64f68a1c935f26bc32149fb8106108c57089fa95c71cac1904ae18c4623b44f046798cf2164a56fc589056e264256ec80b06952b6e26f853095b3049408d87b295af209c1a54a81841e049454082e28cf3172c33c88310496205233cc67915ab2074569c24b10012b3e1d389e507a61adc3104a83871a151c38887090e1e17f454146798b9e19e440f824b126111c64a78540815302a423883d694ff1b543874a078106108c1de472b935e1a2233ccabd14fe083c395824b0b721734408881b101e162415b856f08b219e4567472b940e092c3954acd936a1282564c58915651cae10785b91036204c2b685150b120adc2d1872b159d281e10785cd159a2b4c5408ac9098a281a569c5b9159e0adc125881a950319dc36a86730d1618945404a07841e16e42e683ed0622092c408881b024a0adc17186730cea19143468a0695a309041ee4acf8b9a0b8c0928acd84962042564c24b100d29fe10785b90b9a20b441b81250b120adc171866f0ce619d433b89170c4a1914345868d0daa2acc53f882f10462b24565c99110552b2626283ed0622281e4da85410a9214341c18a06958f0674562c023065a2afe17884a4957b1e0c55f8abc9587269425049098b4224241e84abf957e164a560c417083e1a7255fc5cf050a1e1255ecab90efd2aee1c7838515452ae61258780956f144434f4ab585e20c1c18f49918ade2642559c56d0a2a168a558c1730df12abe2648a8c955b1a2c3844aab8cc6059c11c4aa98b7e164a553c627154b1a342a44aa388aa11744924aa18052048c0604a9f8056067254ec96f1281273e3f789cf0fed2a6e1d583bc9533164c54bc5cf0b7221a254ac85d150e2182549c41f09092a461f5857a951f1314546c3ed0af527d6015820f13e92a2e14487ba951318dc3134a8787da1a4a542c38912492a0e34586d514fd2a060928a7f80560e344ee83250772121253ec31514f7125c35e4a7982ae23aa53bc7bb14eb0a244274a73944e11fa4ebc02b13ad29c62e785cd10bd29be0b184a0942718945094a6d8a9219143844a6b86ea184c18749e382c6278a534c4c50f6928d651a879d050e1e8a51ac289053e1f924d5c5cb0ed3130c2bd476589e615223b1c5cf0b2516b60b1819c891b124c2d6848c8eb308bc11885e88e7f0dac1b383ca8e77033c167827e8e5b0b4413d42198432088c13c472189de1f6213cc2c504f2014a38dc40f05011c660b3879a8e2f06ac0d6866d00a51c560e984fd06951c360d689348e171da400446ff8eee002237cc73b00111bd63a780088de71d8c00446ed8eca002236bc73f00111b263bc80088d871d0c00446c18ebe0d2a35ec02100111a9e3ac8008862f0df418b431386fa0c4a18ac37d062919b63af8008861f0dd4187430d86ea0c32185c37506150c3e176830e861b0bb4186430b85da0c2a334c66d0cd118fe336863e8c3f19b430f46078cda181a301c66d0c050cf6364833c80831b2402040058dfe0012350c6ff0d4d18ee38a863a8c371c5430d46858e2a1a1234fc71b1355179e38d85e68c2f1c6c30b46098e321822340c7190df119ee38c8680829319ec0a440778cf601da325c67b0c951a2e38b868a8c2b1c8430a46118e421842306c7210c191a6e36b86bc8d1f1b5c347435d8e1a0d720f3c70d03cd1a36386870a8cab1c3437646378e1a1a3226ec72d0de6137230ac6f509b9102e361840a8c231b04205435d8d420d72306c69f06b90cf634d833c83cf19540f341498c6e052203bc61500ed010630880408c13182402045ed8c1a0102002c5ed000928c65188a348d2b0de434a490180262402533c3ed12c5060e00b81828a470de4291439786e60e5a290c3790a41118e1bb846285ff0bac17f402d802600b2187c019061d0c3600c830c86170064185439586e60e52052c015014900c616885b68037006c01843a386f60e8a1d2c37b07490e861bd83a0815b007405640ab803a02aa0c6c01f031914c61c085308317007c0c5447186fe) (ReplayFast.packedGroup 6 0x16d62da881c979f10d42c94b5f8a922d7c38349ff87ee27fa5e6c8410b26141c5df4bcb86d6164a569c8ed077916d64838bbd1072083c5d2884715a6092c2bd880104ae1e0c0928bcb107a2a341fb884510860e9c0448593082a0ef435a86b10d5e23bc34686d11792150423f82b10a1a11442da4ad395a6095c3c14ad3977a20e41078ba5108e2f2c41e84c510922f342a0850d0a2a21442d882b117922b4c3384bcd8e0e2b4e4a684a102ce2b4a5e5c125041e0e3401585490e2217f432580c1173e092c11b8800979304941714bc7925212ba5e2c6ef146d2f0e48384a08ddf10542c9469b895e1bbc375869b0e620f442b28b70927f0e34041811d084624fa5e0c3e712f12efe21c834a974b2e945dec25110392eee17b8ae69767127c4ac83ba974b2ecc5d24bb985322b525d9cbb310722104220844508620d2c27f8a34976f13fc1a54bb58dca192c54f4bb38b9a1642573c08915cd2ec65cb8540975f0494107802b071a030431386250d1a19cc368854705c6167c2414b558a2a2d525d6c5cd15212eae08e80ba975316e42d84ba7887a2e962e685929747137c2c84903833a240c05f4a7f94fe15225d0c4e50b6118de31b86d2973f083c54f492b92560f1a5cec96906052e6e1a0830297330a741458800972f1a3433a4b9584960a1440c4b939072092c5a84b9187ce0f5a0f9c1f103e616c25c5c1eb1715260e04289830182188c47388ed0472004434c4b8f82da08e24c1c00b001a260a5c6c9bd0dfd2e2e0a881b89713175c2bd84c309920c525c3c819170b092c41a465585c6195433a4b83821a02b259bcb37093d260e4c18238970320d4125825110322dfe14d886696fb1a1434b4b7b82b62cda573c16715cd184e25884af0302184a5bcc2390cc227be31486d513dd184e309830a96ef02441e345eb86060f1203fc02500fe03021d7c3ad075e23a22c0c0a3014217aa2bfc58d0afe160434e4b758b422dce482853e94270e3450989dc96e315bc22c85a096df0f0c57882f312492db627b8a6e96d7175c1cd83fd09252da6041811b13b929962e183eb14c92d9e482854696cb0dcc3ad86dc96c7201c262881296c3220c18888b696bf253453740f381e603f423f4b5d822a02fa5adc1df0d29144e100851296b314942d74b578e7a1e9c4924b55892e21225a9c2fd02d212925a8c28b0522200a5a7c24510612d36122882c969714742d144f5884e13d42c64b4985de0bac1dd4b4786e60de429f4b45817a2c244924b438fda1d143f4892482c300940b04b41824217b259fc02502d2067259ec19d028a066a59dc0291673060c0cd45138a26150259bc4f109da127434e85f1075601f41df41e38a8215240f186dd8dba0e5259ac8a306952cce22885a4966322441a54b2f858e14044314119805204640604b2d8a06141c595c89b06952ca6014819c964f11442d74b2582ce1282591c15b09412ade1f083db0622100a215c549156e0e4c3054407880e0ef4585842a9643065c005819a963f179c2f4860b0a261a5a58ec02b03312c6e20b847e9633005400980be962f0e5c2424b15962a235c2e888ca962b16f42dd88c496270dcc1bc854683cb0d441a783c283c308040f081e5032e12742a04b118402151c2a481e3093a065a587c37306ee120a586c389083e11ea585c3bd06ae0efa215c5ef0d8e10aa584c2ef05d60efa4c7c58901ee263c05d44078752101c1de4b0788b20292335c3a7075619ac052498f8b1203f44c740f781ea03dc2d24b0586f20ddc2d04b038b1211744c74ab78a9215041c48ab69603162415e85190b452bf657984a505f61a7a002c00515fa1f6a57fc7cf06952bf63e187c515fa092c3e049a5934a127a57ec251050a1f1a57cc16d094900160028835109e236457c8afb8496206257cc251148f0a1443342b384a220d2002c005109a0acc5234af78a2a15b42d04af5890614ec2d34af389da1282578c3a9082e0ef2564c51109da1502523c8b10f2a205c11680890b2e13ac4e08a3a931f0afc2d2492783c6060a159c59310660acc122886491bf1b5432442b3909a0acc46988df09a3140c2cb42b39066213415988de856b15bc45e42b38a6a2bb4268884d15da0aca115c04d008a08aa159c8cd1162083c3ca889f113a1dc443b859709d613fc2838a9d069601e44a0840502860c144c781691592236c2de88c7024a054c15982e30ce219cc33a894d0c4a1a3424f89e51542150417d85170a1e291a159c2b1056a0acc121809d13ca188c313894d0d1a127c2a089c905f6249a564c2b70a2a2b24577c9050a81263e466820f0ee61284372894d11de192c3838a9f033a15242a0888900460e0c28685150656236c18b85bd08da231c2db8125131d2bb624b894095d7008c0604a478d3a17cc04f85f0800b001442188290496203452385929587197c4788ac2957b0a144064a478b9e0a1442d4679948e0bfa002cabd000a19e2573c4a50dca1b8c33185fb047215a434c4acf82f602741214a738fce28e612887e2858f21641a540bd802a004c05e40058b26173c2e5800510960a1443140058b9e02240028a71152e1d5442988571072162411682c70402084451c81670472196432f891711e2129417b82fb10aa131443085150ada2b3a054c0a907b928e62e782c7040e1f9c1088201045a2a5c2c4808902ce))) (q (ReplayFast.packedGroup 6 0xb442d84c2183ea2e8c2984b278d6e23dc25783d50a1a2c9a5e3cbc70a7d307e2d7810f08dd24ae49583c8983b0a5c3d249299252150228fc56d0572147c2d1454589d615121d2c36307491d4e08f84230ea5298e2be8a629837253c2504c1982e21d1a60bc1710de9305636f84a6860b0d9c1824c139166172c4574c118ff616e43fe4c0f90b6082c3f84c0d90c2082c3fa4c0b981617642e788d49817218c2e588669803300443485c110c530262eb85db10c5301e42d85cf1165301653888c8980713bc25047538ea611fa600c5c50bb2235a5ffc85f0bb223125fec33f06f60df4182832697f70bbc17583c08a772a1429d84dc97f304944ee4bf7820a02b2013c085004e03025fac6df09412d865b0878f11562eec3ea4b7f811602043c64b3385522dfa4e8c01d04511eb63d6834a8d370c242b784590d3517ae1f1843d0bd51bb644f89d08d7b1594599841287c3002437686bd003a0f82360c6c100112fce1c0837f0b5d2fc6506858c97df059c118807b04712fb620d845508fd2fa61c6847a97ab165c275849e945f13cc51740d981b2036c2424abf957e0f1233ec5e30cfa0bfa1acc4a509420d6417f4bbd8c7617b25d2c16709512dde22685010b2d2dae0988b6a8cf719ec3514b6b8252014a426c06110992d5627d859080b3017402c8482966f25345b64aa7871a2402518c3e7078d12461308b988737048c1088aa7017d0cbe2618b0c80cf0ff42eb839b065e006c032806716d612442068a30961b149c4b384c1092e07c40c54aef8b4a24bc23f4ae187ce02aa56acaef0b452b4e397894d093d2b4603e80870bcd2ab62a48aad0649248604a8920958f2acc28a8aee80c3018440e4a63956614542778aee947f1a342a0496b899225aa4acc959141528061fb8988930b13bc592497982ce065a4b8c2b905762492484c3f7078d20fe1848571096520f628c8511124920ee1c689b68fcb030405f807d01490186030825110711d4e56986ce8ea3055c5cf471f8b1a1c7c23d435f8ada0d7a378c56f0a2a2802030c0610b6a213a375c341081a17aa362c16711e51aee04a83c68b6b092c5cc4187830e090a2a7c5930a9e165a23cc3a9166d114e1c6848280c3018440e40ab87ba02ac1eb43ad878a0c0c086c5070b2d01865d28bbd107216d42dc85cb109601842bb8851108e095412582570f8a20043c18baf00f20224040884312f21e8a037cbb90da1018656a8061107a16d42bb85750b96212c5de883900de083c40e810d0e120a6c3d183ad10920c44229850d15a21302229c5470a820e0c27583270b2e112c4b843ad977a20e42da85cb10960184037820f174a211c2dc8851075a207412b8783021a1c2415c82bb079a1d4441d883f0a2a15b42a3839308a617b4378864b02ce065c0ce817f004a17a403d8ae0821b16d42dc8851107a01840378bbd10720eb440e86df0c8a0434424856d0b96212c28a86eb174a211c12b8783024a0aec10783cd0ea220fc30980291771114e2b685150726184a1d6cbbd107216d42e5884b107a0184037820f079a16e44288ba5108e1d4441f881d04ae1e0c5e4866f0ce219cc33a8917129a1914346810d109214542b685a70a8e117423c410d977a20e42da85cb1096083c2bb85750622298c56340ab821a02aa1afc515095d0c5e29d8a850b0a168a030c5b50b96212c5de883906be1d4c41e8061062e12ac18385b50b722144422856f174a28fc2e5884b177a20e44238751107620fc1d68843074e0f4435f86b90d6e1aec32588ed0d9a1cc43f28b0d05760ae440e82550496095c53187c510021e0c0ce808900522bc45f443ad908a2e942da85b9147e018418388510ade172c4258bbd1072211c2c58751107620fc1d8898505760ae440e82550496095c3e288010f0604945aa86d1090611fc14d839307121824362842d0b0e114c1d689090d7214dc4a684a114c7092c400825514c52d56092856f0bee1aec1ea83d10ad22ee40148025016616040ac8238930b16d42dc88510ade172c4258bbd10722e944238751107620fc3f286bb07a215942d2873711de0b8c08f898516ed27b622589b480c316d42dc8851174a28fc2bb85750b962ef441c806104ae20723f2c6730da21c2439882e30b4e264408b81270a3214442c3892508562a141ad847a80c3212c030835f841e01be5ea87c480c3211c3c181250fca207412a824b0f8a200414d87a300de008c5dc86d108fe105400d806500c203c403c89ec80df212c423832f065a0e0c1af8483074a1b4c03780390d1a151c2a48b5509d605e40eb4bb98c8a1894060823703391f965dc87e497d70b8c5cb854496cf0ae428c820316ce169a486c90d07752fa62b78be9124a0c342c2851112112f762c28bdc97d31a1c34285f315ca14642d34be7874e0f425f2c2b904060b8a5f1c549082a26d25f0cb2303492f7e28a8ab30b4e16145514bdd8b0e24924aec69100f2257232ac459154629ac17a831e88f3083c1c984790caa184a5edc435078d2f662c385a0950b0e4c5424bcd8dce1b6a4c2c44b0f4516d62da884b177a20e442085910b2613ec2808503069610e451a45b58b6a1f141308801177a20e414d89850f46164427f8bcc97af16bc2d884510562120c48dc91b05c52f5612a881c97a70e342a34bd189e615025bbc125023e1e0c3d183fb16ed) (q (ReplayFast.packedGroup 6 0x201c54f87c08b8f2fec0038993020e086c0f48053043e06b410c81f90562316c521898d044a2edc39684970b8e2a6c4bf849900f21cfc1a5497f989a25fc3378673122e189462c8c4f0fba222c5fc8796989f313c14e880e98b322343ef8bf90f31313e2be8990989b232414e8810976f001c2758bfb1326041c10d81e900a6087c0d6821903f20ac4521898d189e01e462c8bb71899316662c885e98b70f9c4954bb792fe19cc33a86250d1a316c5158bb698b71f643c98bf9110d31664188bb7071a152438888ef103e25fe4bf82e298a71f04628c7dd053a1f1a627c00717f601ac4d0822501e211244bb4c4d9192204414e885e976f2edc445497f824a25fc3bf4bfb93422fc60d68bcb829e073a5dbc807053a2152590c20f17d5268611289a09597041c02945c7917e171c4074a9b90be218c42a886918562182521c2250896165c4fec507176d268601d89768e2b074c2828714931b05cc47f492b844a15542a689768e03205455988128c4f2b2c41645c7853a21722adc1e904320b6a2aac1ad125615541e280e3050115560d6830306ce053c4fe44a989de12a22a6c30108920f1229bc5b909fb2f2c2c8447b90d2170c42f43a391b6231c2e388d285cb0de430580410bce1c04590820f0a4509de21a844715ad08960688992843b02241de41a980fa2a6a088c21104022a8a073c58708aa168429b847a81cb145423840e181ce0b94070811101ca06a43f18965106a153440e41a98222207414a8bfb1069039608880e50ffe2684088881d01ca1ffc0708965029b0a4441a40e581ce1d3c4138b6b025208745fd8835029a1f8c11d80e50dea06a40e7414d98a604463a7882701ce04445b540e7829a089407386b2844b0e8c0a6822501c21d3c41382c5007203bc13b80d10a0a13f456b4487807200ce019807087472074070814d12ca313a0a6c7e317f6053441a41b581a203ba0a6c2a7189904464c686f481d710342d740e1989a044431380e101ce05340da82e918ae290c3a78827058a00e40758277081e0dac56b41b5844a315a088c0e101ce189c3a7882705220a9c40e87e3044a1acc27e81b1090e0b12070c0e101cf176441940e18c4e1d3c4138b6b01c204c40738a43058a06d413f40e78c4e1d3c4138b6b0252087409a882d025e1e040708111082a314441480891066039c27583610c461b3c24283830746156c0fa81ef04fe290a1d1c0890992132c41189dd0f850d8647688f917e1039e41981350e9e209c5b58129043a0384073813106c231642ac855509920e8a62cc1f503de074c13f89a086c31d3c4138b6b0252087431383610ab207bc1b68c57854e1f8a62ac8ed12a505360a68c4982aa1bd20a6c14d0fc6038c5fd8835052a3122629c2951039189e41a85d30c4d3146224843715ad3126140881c829b312440e8c51029915362a682910ffd31462818c4f906a0a44626c7ff18970974419414d844a03a40e981d7029a1bd2624c22501d2312c62481d298970dac27e8ad70e3631260d686f4988f034413e4c4589c609ea613c4390b252fee2e989898b26189e2c88b77087213ec56b461d812a16a611d854d82e61bd2059c3a7146e16a41dd80b3093a0672272c60f0c3a0292243c03903a511f60b281590bd10f264f589e886cb15ec26484c3062a0d9440c8263049602aa1b2c57b0986132c3ee84c9062a222c4c4809d02ce20d40538797177622cc1eb825106ca08fc433854d079223c425282f1078a121c20685b101510f261c184510da6189c03c83c7082a121c464812508f90d9641a825104ae219c2bd84cb0fba08cc26184c9062a222c4c4809d04da08fc3cb8bbb11660f5c015816704660d9431385f911e2067459284a503f213ac178855907920f14272840d166a112404b436587ae01e404083c9078e1eec1b2840d087e2cd45d080a88c4f1ccc32f862708a200ac5fc80b904722324170846913862372032c065033d26264c48bfb07b929e635a86e5077e29e42524bfb8ed20c525a3c50509fa2cd218bc373062d078e00b81e2873700a41cd44079612101a335c2ef0cd503fe58280fe94c32d1c530453b86e614ea5b7cbfb16dd078e58981e287370e4c1cd440786ee101a58fc379163d30961758c268d7b158435e4abb86ee2aea604c56f184920f61bc883c950b0dcc5424581802a1602230c37708c12a8e1bb8aa28cfb0bac33e43af85de0eba335c0150cd52d5e3d58b569713063c002432f8b820cba033c4c900cd00860108b889727174c2c94a1b8bae286a2dac5b517252e561458b9494d7006453549cf965a273a5ffcc0917fd2cb627f8b2c92cb174c4b24c438fde0d2a420c8410695310644f834a862b008418a4c3f841e065a61ec5cb1285248e03c8922987706c41404c3989fe164261bc9d901752be617c8af8986b229c1a5453b8a7a14ea619c67305c5274e4e9859697372bb44664b7384f606b44a0472796e6169a38fca3d0935195632a87dd086a111c24a8afe8cab0e342be84ef0b1a1c7c39187250e4e1174345868d0daa14fc24285110a32048c32a4ab586320f9c5cd8ab507892e6e1f380a917360f12618c01d00420f724a7c4f3145e253c4db431380420c4a617c45908a530b622685948dd72e4437580a89857145434d4c29871e049c2424c2785ea0be44744c2588b226442b283d09847) (ReplayFast.packedGroup 6 0x18ac2c641e3842e202c0b382570f1608ac45384590166011c2e78859024a11fc2fa86ce8167095c3c581e3008e014427788a30b9a173c2dc889510b2229c10781250ade116423f86cd0db21b3c35b864b11da02cc11242e5912a17342ed81ce8457011c1bf8381045509e6453822b8b72171401885b5114508964f6889084330df41bf83f107b1078e10b880b067e0d141a387ad03c60aa445141e3867e0d141a387ad042e202c02385cf053621620bbc3a708b21d4a0a7c14f02ed011e41380470496202a0ddc1510315011e413804704a22162023c0470375013e5cb8546808f0a740f182b1056e21343af804f008e0a6413d87170fdd078e4518345068e0cfc0f18895053601943d641e39146209c2c884eb02ce2fd4028820f0ce62f2412b878a80a3227c028878b04ae209a028c89f0432078c42c889f113601442e5829d1145014644f8051113621b43ae837106f60e042a985590996130c26481f90f9e225c43e802b044a224c2b88309104e092c4058167033a190432186490d6e23dc473894d0d1e12cc2578bef164a129457c8323030205fc2f484db06a60ebc61286fd07a2117c2914225913e15e411241e383c6227a0e7c1cf114508961be837f07ad07de22285948297058c0cb4051913e01440fb87ef104e092c0a5415382a606320a5c80b051a213413d82c3029507de44d8345165a07dc5a3401b808e0fdc00d895083ef07dc10cc80b042f092c41341f7853a21640f1c251104d074e1a2834706fe0cfc1c085830afa210401888a6839f0a7442c414b85322162028c051068e052c0aa81b88297052c0d6866c83772fcc453414b80a20d1c0aa81ba8287150429d853e805f00bc12a8267103d00be0a18497005e052a035c439122501a61828327129201a41d2402f80d600ba0b7c15504f501ae130880b00a2013c2cc82dd04aa0b6c4de82990fdd01962e68986805f00bc24c816e805f037c13084fd089a17342cb84eb06de0d9c1b18153029e055413d8281019e00bc2bb83c4805f0b740e78007099e00bc04d80f1027e01ac03241cf85ba073c28a81d30416303c3f58a0b0dbe1c2441d87f283a71504383894d03a603943f88a0b0fd5074e4068a0b100d073e3fa8813181a22b4461888502d627a41c6894a8323082c072416f869603440aa82808297050c0b780df029505be1c0837f114e16e42d7414b8286098429a814b0b7214dc2c884990a15052e50c881a81cb13cc072414384c2206445180df0ff6055413d829910ce0b0c41a40e588e228ba06fc49700e1030e07284a080e3001c0d689a1044a030c39d80df14b201c206fc21b0a0a074a038c9a1035a030c39d82170e5a08941a183fb000e14bc03880df02e6073c0ea824b03f213ac46988db0afa2b1c46640df81be055c62e81cf03f2050c62f8c6081bf037c60185c680e30b0c03840df90c2316443140c3844a0d0c1fd8007035a268406f8219149e074c0e7850502ae14bc03882b1125620c2038c1ad1342001c10c81cf02e6052c11281d306c60db40f481f704f22dac03880f10186026a06fc225000e06b44d089bd17e201ac06f816f042e07540678aca81bf037c3e1414383f2086c2aa40df81be1c5441840df831e08941a683fb03d2001c0d689a1028614d44bb8173039e07540fc822b09d60dac1b1823b04f60a0403c80df011e156c4cf826f00aa207c158819109421b9436f88ef0c961c2417181970f022f245cf811303c50646417816905621e04412874d10522084172819103021234354857f0ce21c1c5e48549105a0e545328a11105512362f885f3013e044c17189d901710b9617283ab0a2e23b44a68a0f141620b424688228a2f0ac433886430e0e0b8c5e4819b0a821524089882d0056145c2468b6485cb20843a682b114c617c42bf86710c861c1c17185410226143c28b82e48aff2084412894d11f2282c2bf882308421234416497787f62fec40f4225844a25da630c157039e08640b38802925720bc495883698bf314c14e8a631035314e0b3881298070b7462c829d102512a60b482fd09512f2e4778bc886630ff4262833095372bcc2f74997811210842c687290e46198c3578952891b0ff424649938ade203a370c4150dc10fee4d081ad044a0fec4cb8a9a87f706b44d083fb179517fe0728b2487f708940d689a1132627f446c84eb0bfe0fea565c36b01dd17fe0fc88d50bfe2e1a488c3ed062213144a445ff835a059c25086df0e12125c46785ff1222237252cc2b11379290e47b891706be2bdc1838a588bff1cb441a45e38bc617fa512c0890f29265e4fe8b46932706b44d08a9a87f71f744cb821683d3125c0f4421f853a207a0f4c1e91379085e0038a25043e085a0f4c9a1035a2f2c0f48007035a290c1fd898d03f2086438a8c53180507a64d08007144a087c0f48acb1325314e62e8c530562059c40c881314c6206c16887fe98bb1f640b3881498b7234c27788d898070ac460182d1189a207a62cc92b10d20a7440d4c0391b6233446988d9125715f4559872f129a300a1fdc3fb07ee24aa2e3c29d102915563ec87df14c61f5a1fdc3fb07ea15521fdc5c707f61552627c815041e1f02626c83517f70a743ff4715835a09ec14081071342001c112821b0e29171e2e389bc976f1f5410788c48b8f26840d685c71537053c0ea497f8efe)))) (q (q (ReplayFast.packedGroup 6 0x15b42b1821902fa236446488bf119e08ac17f88d5041e059c13c823906e2197c44585f911e20c442628ac5143909e603c808904f107de2868bb082fb086419d856d0ade07dc0be8001118617342b18167158608e20bec079011205f20fbc001031e15bc057856306c60cfc4d583c503ee22ac5db808916c2059c5dd82391106197c262832d0bf2279a0fbc3630ade000419f8365078a173454781f686e3158c11c8647173d07de2e6856302ce0dc443f8089053608e43d4865f11e2128427581f686e32eec14d836d80ca1eba1b2c0010ade22dc2e6857b053613143d888811776247c454433f867e0d921b1c00106c60db419fc3eb067d0db62b78365916e0fd41fe88a9177622021b1c2f1000215bc4d58363116e22ec2e6857b098a059c252888113d62e7a1b1c2f10ac60d8c044816712750d8e4d582f100020d1c2e68a8f06b222bc43f820f0056059c4d78a1c86b325a42f54347892e1c2a19dc56d17350866000856f043208ac19d88c7088a0d1614d87b8867700042b7833b116e0cfe1f383ed11562eec441433b87d61114199c29b0f6108ae46c88c907d622fa10cc56d043208ac467829b0f76110c219849516690bfe2eb836484571104218843d088a15b411588cd092a3102115c5cd0af608ac14d8a690f5108ae01582ff135608ac107832b977622ba17fc29b0f6908ae115819d0c8625345e1422b831e0a6c38c42198002063c2b7856d0b3202bc46188c9105a086414d87b3089622dc5b080a8843310e40c9c29b0f6505f645c8a31115901ee0928561043a1ad435788ef0da20862000c1670ade15b400080790112020414e829900f60bfc187832b069205f40c9844b0f621ed43db81a787ce26aa0c9cc130fe22cb42c8417d892a233a0a4c5cb0f6d032641a882908961e8203dc12502920324000808900f2064c0d38415173e000403d8081011201e40928149019215bc50e8979002600a414e833f04562f243388677129a1b542528af3090a11fc1a7867d02fa2a8a115c59d08fe1b3c369894d0d1a0d6458983ff15c9086623f859d05c5069e5cf853508ea0b742b7856d0b32287401181a7116217840f141a7834e22a44848880834f28c4456891110fd064e000807b011204940a480c90c86192432286290daa19cc58782e30b3a11fc2418393043100060928149019215bc2b685630472198432f85f70c521b542fc8673163202ec5508b0f05c60ae415d8ae50c3618ec0528001030625e20a4c563004a0214060865b04710326106820f03fe081409280c9053a0a6c14282df029211740c98353069e069c044807b094e1b9437186d504550c3e45887b9089623620d3c563047224e432f4193824a08140ff820f041a032414e828505be052422e83330ac2158c0c982390cc2197c31485fb11e22c645fc8b0b0bda0ffc1ac4193866615bc03c808900f60bfc20a84850db217f458c85ed0082182c30d8651014a069c0c980be82930ce42b7856d0ac603e436686d90d9e1b4448b86630bfa253434585a704722c64290808900f61bf437d83ff0d0a193418781a703260d641c2832281f311fc1a884828193083410781ff040a04942b7856d0ac2158c14e829b050a0b7c06482390cb2198432f89170c5217ec36a88f116322fe405d809d01f20cec0a4821d082a0d1422884a109d6165c46c88bf119e222c1f683de868b169c1a1c4db094105260a4845d01e6120c21683970d421b1a0a4cb0f0c1e182436386a3085a2c5a07ccb0f01f2117455185ed0006186c05240f98906169c1cb85210d021a8a064c56f0ada158c03c808900f60bfc20a832b09b20cfc07c847f0d9a1b6448b85fd0b4e2c64064852103261bf437d85e90c9a052207cc45508ba2a8c5ab877508961d82064c56d0ac2157c58c80bf154611fc36686cf122e169c5ad85210c221bec07c862d01910cfe43b88710f4e21bc5e0887886570cfc182832b11610cfe45987bb089210dc59a432b860a304c3f88943115d0c162258435088e1eb217fc2e504f2164c60985cb146222ea172c8d90ff213444694279917e28c4459422b961e17f458c856f0bda183c30480410c16186c36386a30ca2029405f802b0326069c1cb84850906115421641a78ac60cd419c85e70293069c0a4421986a20aec0928b19129a15bc57283ff0c36029405f802b05fe129210bc49707ca28b44b141e3853a0a6c46c891f0f71074e17b86988037006c44f404f809e0b8a00dc01b04aa209a0e7c4f1154503de006890081670bc419540518be21a1a00dc01b0f9d011e5de81828037227c41382171016011c17282171016006c10c878b06fa0dfc5c88891008e014442c85cf1146074c0598167132d02ce023805110b2173c11588a280a3006c10c878b06fa0dfc5c8889108ea011c10b880b0166229c0448051068a2ebc43e83ed015102ce2dc85c5039d006e023837f070209e44498257008e063c18280b310fa15d400d8bfc8167078c22c856f04ae1e2c05982171016011c028886d0eba0dc41c6806f10b2173c451816703a6106421284ef16ea1464288869f067e1b643888737090603dc530433f805601443ae83710bfa192c54f82110c16028c5ae43058aee011a037c125041e00ac0378452845713bc02841e3842e202c17280468167085c405804705ca02cc10b880b02ce078c45181d3044b) (q (ReplayFast.packedGroup 6 0x131c164801b14a2295c1a544c78002164c20a87df0ffa057c15287bd123e0e9445a4471803602bc119837f04da173c2c884fd0b2613fc2128471109a0d2c14784390f4111c61648a57137a1b02212c001106d0dfe000825106fe1092232c59309fa164403284310f5a13fc3ce442590d22a5c29b85930b22109416384ff09c61f9c3968433851a2132212ca5708720b441ffc4430f490dfe2c5800105320a14426837f18221ff42c984fd0b220b443968a5709c6310a1bfc001050a213414d837f05a20ebe00d87bd01be1b221bfc285109a295447e40c981122792054c84d05320a6c3fc87b9088a165c27f850718821194489400180020cea03dc435088e3102034cb9d078900060548069000220d2034c0a900d215bc41583e7105202241f5882d0ac2157c1bf4001815201a400087c304ce15dc40f807b10620a642c885030fc501ee05480690ade20ac1f3882900021f0c133881f07d620b42bb88250dde01ea054c069000215bc05483eb04aa1f4a054c2550152000406440a984aa02a21a0c285109902a600087d501521f642e582510f8e0a642c885030f7d02a600080690ade1f4c1f687cb07ce1f442b080a90f8e173c0e982f70d6223c4483849e815300043e6807b082a1412034c0010ade15b41a0882f10561f0c263806904ce207c5d6847080d302a41a08829011215842af882d00d220d41bfc421141e1abc14e82a90e46207c3d0858d01c213bc418406981520d04414882d0ada20bc00087c3098e15bc41588250ac226ac1338831103e01ec20a859709d601a41bf882280d30c440344341800215b4212834100020ffa1d2c56301120ebc2b0821c86ff25640e943418ade00041bf83a504f202a412a82510fa21f1c1a084db088a10ca1a0c001074a09441a044db8f9615842e681d305ee1ac447889a4874b000405482550f9a1f443ea83a5082a01ec12887c680f7158410e86af0da21ad42fe88ef011200042b1812517ca279403d8983018212140798213154d0e96000825501521f4429a856109b60e9426281d305ee1ac4478849f0e4214143ee4517850a1f1226dc00104aa02a43e885350ade0dfc2cc857b04a21f1c2ef82850f8a136c282c7cb0ac2074c17b86b111e22f5226dc311092a258c1eb8241047e2714260828309a307bc29940a98ada02a4417848d892e1bd2054c0010ada109400080a907ff09543ec89ab0193094462840a9800202a41ff87c304ce207c064843f08bf0a6c3d040c987fe00043e1856d105e131c133881f0af602a429a83b10b32177c2c5829b01910ffe2b68001084a02a4000825507fe094421f87c708670a6c3cd43ff84aa15b4000856f06fe0ffc0548415000215b43e687c90e8219543ea40a98ada15bc000837f015e0f1421980a9105e1f0c263857b04ce207c22f85cd08e30a7441a445f80021f0c13383190a6a16642ef830306b30d9c2cb40a98ada000421280a904a202bc2b680010ade0dfc219831906b20d061a084c718a10d661e285cd06b10d062bd82550b9a3142054c56d000210942b6856f00020dfc1e28599015e10cc18c853506060d040548367097216642bd82510b2e177a219c3ff105e208c18880aa87ff0ffc212c2550fad0ffe12a82170f950e9626384c50f950dfe3e9837d84aa20aa1bdc2a905221ee40d3c2ff1099000619d837b000215b40d3837f07fe0e942b7837d07ce094441885d90ed10ffe2b7856d10c221740b383ff05521e9421b8449092a0b1a1ffc3e70ac628c41e2807905e224ea1bfc3ff06f6069c2af837e88330a4442643ff8ade00041bd81a706fa0f7e2af885d06ff059c21284ef00f212843708a30834f0dec000856f0ada0f641bf81a707be130c1288830834f217443381a710c50dfe2b6856f00020dec1ec837f06320ffc219841904a220d421e882c883315bc2b683d906fe0c64219841907ce0f14181836704a220d441685cf0cb910ce42e886710be0f9c2e6843d06b20f121ffc0af0ade00041bd856d07b20dfc01583b1071a0ffc219845f08e22b8406483070102277c54489d688e309441ff445f8ade0df2221c28f109910ce2b1841907ce28c41e2807905e20c945558690883315bc3b188be87bf0df41f383df0af50ffe2cc856f00020dec2b683d906fe0e3423a8563103e217443383e702ce0ffc20a844b0f4a020408e8b7887ff158c55a895d14610f66417825110c10dfe1ec89ff06fe0f7e2e782b287b30f7c42a437f90ba085c42a437b8ada0dec1ec83a507b20dec1bf838184a220a21bfc08907b20e041bd856f07fe0dfc20c84258ac6059c2778a3a883309e445f43ff87b20dec5dd83df84a2208a1ecc37b000215bc2b6886110ba216c5dd827910a90e061bd80010ade15b41c0886110ba216c1ec83ed177621521ecc8631356219c044818f015e15842b18167177608e442a8661043217ec507885e87030dec2b683a50ade0dec1c0825106f50ebe3898238870320ac41885d9151e0e021d2c251105d0e064118bbb10510cae195888686ff173c547837d84a220aa1bdc233138222c42b08563011208e433085fb043a105432f88f106ca2b3446c43718ff2164c2208431187231021b2c29105520a9c42683638f720cfe3fc82ff8036037c4a04001853a000213cc9d114cd08ae2618a9084330c44033417d892e1dba000c0010ade) (ReplayFast.packedGroup 6 0xa843f0472b912a24f237fc2f7129a23b41db89e0822f045c23f468f9732156c40c45178a2e1f02315c29b0f7916ae14d87ae8b370a6c14c879c8abf144456045518aa61fea0c4c189059a090a282c6ed0b2d135e0b889408977164c2a88596895b049400087c1102a313c540859b150511ee45a856f11510fee446856f11010ad615a88da87df00044c9881a87bf0a143c1414d894213ac24a80eb829a165a053c447092a0d2a023c017008d000600080eb0f2a029c1ebc24f106507c646b856f117503ae053800101d5062e46e856f117d03ae13482510f0102a643687b8814f029c432829b05320a143dc87f9109a0bfc053c0a7000202a413587808153029c0758911031602a405383ef09760a6c14c821f07e216e44d589810a6e16442c983d703e21edc3fb843916590f5e3cd86ff0f7d07c6275816709421b7c38481f107ae12dc2d743d788d211b4197c3e90fe507c61078549071a208a0c5c0a7031603ae3e180a909760fbc1f8881f02ce0a7414c88350b7226042c880eb09d620c4250820f0dca1b7c325870912f21504256882e831702a405383ef09760fc41e685990abe13141888981065e0f5c0c581f10f8e219c431847b07be13bc4c288970dbe108451143d7862213141f884c103e216ac1eb418b8152029c25d83ef07e213144c0818a83e313141f8857a831711c4297855b053a0fec0c581eb03e209ea25dc62b092a087c28285b90a6e19742c943ef80021e02053c00111f21e5412988f910ca02a41f784bb00021e54053829b05320a143dc87f9109a01c44d3818d0eb912ee47c8aec87df23e4576885887d313fc1a542d987d611a45d688a709760b621eec46f0b6d02a6054848d063f20dc2b6882e83c710e461a4179906e15bc41540a9800202a412a82530f2902a647c886502f225d446d856f117a0a14054417991f221944ba88f910ca23ec0bc88db118e15bc45e856d119a1f6c00087950466234c10789c103c60fbc1f4888909ae22c41c682f7094a1b9437186df0c961a3c3848979063e2f4c0bd83071489078e46982331382231c000879511b615bc45e80a70ada23340f188b107ba0c1c1888889071a1caa47dc8f910ca17840bcc58b0ee608cc14d8299050a1ee43fc884d07f6140c29d822702f223ea488c4971269242614e85528d031a042b6856f117123e6000825711f11cae17b872b063d23e63c288e585360a7414c82850ef61df43c188e187f61be2460c507089a165a453c5bd0b5d228e27f8c408ab708cc2ad489b8a5e219c142889a910b219414e888487ff0ffc14d82850f4522164428864913f218414e829b05320a143da87f510920fec3b5489b971a213a44bc85b053a22ca44ac2851265224e42d82851085053621c844d15ad0006000814d1066224c126886491270534448c29d110b0a6c14c82850f721fe4426887d87f62502436c439089a310242cc8bd0ae22332420c59104ef1f8c27f8276907716ec2c94827888e0d2a405c91316591d7616882428d670c041a5454d97ee090a295c3e50a990006000814d0fb50006000814d06c90dee46986b30ff107a61bd87f8800307a43ae80010b92053446c852b117a266c16588328a5717240a68571119a20cc165895b14be14ac62084410b2500060a6800111b5038607088308ac716fc48f41e9829a231c0f480890002053446d875d046615842b189c1047219842fd8a0f043a236420a8aa883d305343ae88b103d200040a688db0b7e247c4d987ef0f7213fc15287f883d323641548291054e1ee442681e90ff11fbe2c984fd086a31023f5c63d03051f3e20a8acc8f8b30c4004478b92ea21920f4c1e912811d7e43184fb165d1d76057814d0e7708cc138472191161c5e5dd88b28e2b22ac22287ae8e27164c27f8439166103ae29a85910b26152c27d80eb139d1bfe21c84ff15fd1a86350847a8dfb03ec05f46fb8aaa1f9a340c68111a11a862ed85c511951a062b888c0875f0ebc42644c78562131a336c66d13ee2372336c5b90b86232232ec4390695196e11f83dc8cab111c163462b8c5620ba328c85f04a220b2323c43500d118ee21e8068847b259c293823d098118ae2b8882a8c2305ac0b387be8bef037c37a45f581be1b0a1d6c44b0759171e06f86c88037006c47040df8036037a038c01b00e1160e00d89fc87f7006c1fd41e9803607a22bfc01b14090d2e00d834a85af006c16b45798036267a10dc01b043514ee00d89ba858b006c16240538036014a299c01b11c90dfe00d80df001105360a6825504ce0dfc40f82990fc50dfe1bf814d04ce095411985330a76156e426828516a2219a2aac01b01be24d229dc01b06fe053413382550a6611c406f853b0aa7006c06f86fe8a770a7449a421f843e20d2299c01b0b7214dc2c9859109fe2efc282c7a10536207a212c4ff18690dfe0a68255084905361bf8505029a315c41a414d8a0a0dfc299814d109914ce05782330a0a09b40008533059220da299c5050a4726f437a450586fe094429185050a5f25ec43382a70fcd148e42685b5148d141600d837f04a211c400083a505a2037c26dca550011131e14e8b8c88e32ccc3dd829d0f490e9650f88dc86ff02bc119837f04da173c2c9841508e2131c426828d051e1efc3ce891f0fe2059c1d244c788e202bc119837f04da173c2c884fd0b26))) (q (q (ReplayFast.packedGroup 6 0x14640f340118abe02245788377024a2f940088415083e165c55384ff08ba2c1c56b416d81a205b2008c12517ca0ddc04485ef077a0f0c36c8565002217f42d185a50182144422e8b6f12011396448851d024a0a1403087e9118202244c287410d86139439b872f0e6a23bc2fe88ed0daa2f9417189e501820bbc587820f007e08d430f8415083e165c27f825501122bc457f8a4581a205b422889128c3f049458781170c3d1b0e06f812504260b8c33982550c4a2a8436144e586ee04940448a4505da000c58486ab0d6a1abc35b88ef0bfa1b444888be505c6279457a845d09c929161bb8125148a2cce33886cf1306259e4b38b2f883e0e242424a4591ce23b45224741802a189433982e3041e09543a04a4581120a1403087e911c208d42af825501122bc41bb88c1024a291420a841f0b2e13ac27f89cb15fe1174583c0d103a605b2522c3bd078615942d185a50a32144417d8aa28abf02245788377024a083c0b28159179219cc33a86770c4a1a3436a89e50cd6105420f859709d6272c2a0809f0abd1fa614c8a4505321fa44ef87e2939720f455389cb1461277e12a87be9397080c23b8bea92cf2f941718aa708ba2bd201fc1250112239c476823911c21cdc39a85fd0daa279401f80c08fd30a643a287e90112083c5e4866f0ce219cc48b88e711da1894550816711c119ae08b866b07792386578823912a6159c4e1841f0b4622ee22e883c8abf17c42af478792ce164239ccbdd124a20f430a451d8a3a2242363c6d9090914764c282850a3a018235ec8e718a9147614d877b0532147230fc00b011208741e184850cd60c7402e8159120117be0448af1024a087408b85650bdd178e4e380c083a7188431289170ce61b444ef416d82da022409280c10bc619bc48b86bd03a5178e0928089018227940b6815d05c62f9430f87350daa114c480802d013e178a30fc16d0d7a2bd40e986cc8ad7270c22e856a8c0321b444645ef824e168a203c5a70aca1614203451d8f0e1df2216c739085a1b1c2f785850b4a168c22e851d0c1d15ae2b589910b4602940ef89ca8ad7107c2c28bdd1582077c30f8b070b4d074e0e9802d0c0215ac2c2869e807f15a4117823103a61a6417e85e70c021864016803f160e01623c3c58b11c11ce62c384550b490bbe17782eb10de1a643c340c98112049408b847f1176116430d87390d6a06a44a980a50cc218a406447398cc617f45f780a50191005600a876101921ce24a8c58708aa25442d24b1b8ffa1b264de86c8962f14045024af990321fd6151879f0fea2e62574c82f106220ac615882295970c3c5084ac588e214bc1bf855a894f236415087f8842b26d4253411788ba045a093c2e3090a077c10a405f824e0b8c02f848495870a7c3dc437786f20ddc2d34ab58d1a151a072c51501c9281627d834a92730a8c3d982a10fe60a2c49c470388b22fa206ac27b01aa0a0234ac3670a1514863cf811f140a0b8a1c5ca850a421a54381838b0be52aae46c81a78546069c3dc49f7892a23324c2c98513ed2aa64318c0b0ebf30f42c985910fce1d7c21c82a50f49195e43382a90cae1e92553c83d17ba168a518c5a70b4a161c41e49df95ea0b8a486caef08fe15944864985946226144ef40d5820e0352507c515041e116422e82e3009e19bc1c6839311ee184a4c2c9850536283a548c20f0a2a2ba41714a8984c62062541c59309fa164421c84fb166129a63f08c3d102929963fb8a6181be1dba52fc8131356205252cc0df1279291e2e58b770b26164421c84fb15b929163fb85cb0b26164421c84fb139d28c64ef898514621e8251dcc3d106128c64c28a3081d706c40e580ea9313172c4c44a31941e0a6414287e30bee018202bc48500ae03724f6c69310c1195e4f6855a842b017c02083170cae08524bec17312f928b622c891894470a6c40b4a1f8536203250cc6ed0bc10826093820905c50cfe19f884c834f0a843fc828b034d284644687f890870a2c37988428a47148c3f14827886a209a48dc20f1236114a507c2630ffd28162cd8c3d189d27f62fa87be93ef261440f49ed8aaa14ba028c051061927ae2be84f51079040e08182da8e271644283871293d313fc3f149e782e6250240ec2b71039277e4c288328d131a2419049d985320a6c2e3c7bd0ffa0a142e3885093a3164428384ff0b2610d41a541918a2a06424ddc5930b223114436498584ae26124d9c29b0f6d154614c85508cab10d432a40fb81f60f4a4d2c187126926164c28b9a8feb24f406f88588ed71fd4038876a934327141ed499f850a205a4cdc79f00e224f24c9c3050f5d26164328249102e0d04124881709560d144a0807112e5260e22a8b1a8dcf145437344b585120a143cf41db83b612d228fc29b0546206228dc5a30a3e146c5514977851221324bac2a30f79259e27d865c83c713ec0f1495d987a1eda4adc0550a752546170847e92970bb4177887108b20f420c6c15103190f5600a801907a90cce199880e9293140456e493b85321fc20a8c24302a209ea2cdc59b0fc20a7c3cf418d848609ec0f5818c9273211c499c0df0e1524ae23f80f9082e1a7a488c45917cd23ee48b86b705da302443848f985461e7a45dc5ed15ca07fc17140a7886a029a44ac415111b22342c946f381be1bca446c5970a06178242cc97b1032) (ReplayFast.packedGroup 6 0x65c0bd84c10a1a013c23b85a687670c1c1888911101d06264c2800310220784092818f0462291c1b78815189e09c415882b70ffe018413e80c904f627143f084f30186204c5438bf7092a061c0c481b886df2054627880712fe237c4f84271902a063c6278125101220143a48bc9150219bc3388677100e245c47686d51306121423f838307120e4c22c8a0f046a203c4098b630aca0fb41888a33077508c64c2818f04e107864c280030efe2ae44c28794804b2ac43be40038006009432b4149899e2a32012c025000613241b7414584621f1a073c507058d009600180250b162aa443240258006216c4c2885f01ce219421187a5082a1e1404480250f8e10b441c822d0472197c4788acc804b000c42d80e7004a26143c2808915ce0ecc0a288390b1208b452d8238828b26143c2885f15ce0bf420b841f082a0ac4044875510a6215c1398597028a13ac383872f03c2197c4788a2f0291078611c85670eb203fc288869681cf000c012898510ca0ab442d878510be022435e862315421cbc38386cf0c861d54429885717762b9c42a82fd05f6078427286b50d62198c478823915e61d6425080e70d2d139643280890eaa214c42b8af112a628dc330865f10ba23c41f68afd13de0454305402d87861214060805d03ca0c741cb802d0c061aa2012c36f00060094264c167055910b62c5823086df000c43242ef8ebe218a012c00310ca0094156c05b0f8d08c6017893480b7095440f4025800626143c2885f10b621942c58089004a218c6058bbb10aa1324546885d08b2016c11c86610bf62f1202dc9c30e5e1bbc35e4025800626143c2885b10ca022440f8025040e016c11c86590cc2197c48b85fb0bf223c454f88550f9e08c211ac5a311761692118c3bd146e159442e85a515660fb422889ec80b7000c42d8207130a1e1442f8865011208c44a6805a8463159c321872f153e270c4c88ab310aa114454a4025930a1e1442f80890eaa214c01288390b1208b411c86590cc2245c31485fb1606168c5508af1107a00fe20f803e804b022442b8273004a08e432c86610cbe245c31485fb11e22a845788149077a0f0c2b285a30b4a1464288845d05f62d120a4c58b10a6215c211841f055a2a6c33340258fce02243ab81490a761e9408e8423004a1af4311811882931f9c3ab8055004a04741bf87a4804b09cc2c5875510a6009421182ad02921992012c231045e159c04486bd15de188c367872f08aa117406084850b4600941c48b1e8007000c23888910a5e0a144848060840700940604149811215a43ac802505fa030435686988007000c0a485aa83cf283c54841498006052444941cf8a2a2acc5ef83890b0a169c0e78c1b0a7d05260a480030de506d633b86d50cde245c07c842d08fd05b62c384a5094213c433c4149800624ea0a3c593027f13f40a340039122000c14c87f305360a14030805992661eca00ac4390369002e20a84230292164a001c00b05622244142806105360a64001801112ba1e72008c0c904fa1fdc06885cb16ee2d54621400380160b7c14c829b05760ac4448851d024a0a140308089130a004435c86230c861b3c383801513ca0304587809d00b22b9430d8003027e1e84121825502f625e43cd41479482113a001c2ed00062444052413f856204944c182b90576032409f4059872601640a38484827f1f8c121827b04aa2e2c3df84d900522d0c5428a928023002c14c829b05622244008813f0f39051e20a859f0a8a165a09fc28500c226f436b401180160ac4448828500c2004406487448023224428e828500c2002c158898511da0bbc0088055019204fa0a2c8ed15e2239c35e8239082a107c2b387590b2e09ec34b84eb0342144430a413f8fc626e409f814504aa18420a2c27d01a2022411986bd082a165c6228c4306de2972008c28500c20ac415c82bb0022032646080df147a09f406886c080230a1403080890fda1f8c2f9827b034200440b389de802323b457888e70d7a08e420a841f1582159c2cb883d09d61852005c8910a3a049414d829900161e7461e87b701921cdc47787a105c6083c00840c9824a1e7461e87b70f4e1eac39e80c90ce21b3c17189830426259a064c79d187a1e843db81250112032410982e30ce6189455080108193022447688e70f6e1e9c39e88e10abe004612a879a8017224428e87e9187a002c008872f106230f411980c9129a022402dc7cf0d790046092808900b6004433886230bc5016e3f48c3d002220c461e823300b6032612a8c5c80b71b3c044862313ca19c461e889910ea1db402d8c3d04aa1f6202dc12505c6032420a859709d623cc044823917de15aa008c28500c21fa461e80890466004462e8255106100fe17d83c28023239c35e8239082a270c2cb84511015002e448851d024a0a1403087e9118202244c284e50e9a004439b872f0e6a1ccc47785fd11da1b5417180c105de083c02d803f046a049404480c1161e2bc44f2874d0016105420f859709fe291456b40118a3a04942728891050a01843f488c10022084c1c982e30cea19dc34686d517c61212008c74d10420ddc0928b330532022447388ed11c208d42af808915e20ddc09280110ce619d433b86250daa2794060800b082a107c2cb84eb09fe272c56b845d02d9002e00580890cd6187c0a381450406)) (q (ReplayFast.packedGroup 6 0x20cc42687f9147a09f444680c5081e21b422787b9069a13f404185e10a6a091c3ed89fb002a046431186250c661b4402b40158be618243548605072e1b1c2fe863500fe00dc06e400d802a1ee414f800c805b0c7411a836e801b00543dc842303c2020c44e8125001a234c01687370e5e1cd447785fd11da1b541718be501820f0c08b805f13e2083c07b402d801a234c2f087f9002a1ee421181e101061dc443b8125020a261401686710ce619dc47686250daa28340608983022e121459785a300ba20f2016c5930f72020c3b88877113a0494171828917ca083c109884d0fb613f4123844f02ee073c2068a41081e22f4466828103560b6c0858ab6801b00543dc842303c2020c3b8889d024a14d401a87370e5e1cd447785fd11da1b5417180c10786045c242805f001a079418e8397005a1a8c0ff8608806b14d400a87b908460784041877110ee227409280450ce219cc33b88ed0c4a1b541e180c11306045c242805d03ca00d2022c0150f72108c0f08083024a041417180450db21b3c2fe88ed129a03041e189c7141a2bbc17d84550b4614d43b888770a360d0c5ad40458f720a2409282e30846020c3b8889d130624645168117090a017c22888bd008a0e141aa81e511121aac35a88f70bfa18d405d80dd013a01d406689b10c5e18c446686850c1e0c2c0ef81da808b0494211848500be045c4c185350ee221dc44e836f13f600f60eb87da806b0c741b7401583c200542f0889d10ee1dc4469803d0ff2082c06b812505c61bbc09286770daa2cbc4c1867111da194c33789170416045c2428393154e08d42b28585035216441de869d09d6021c30385f1006a068c0e2403d8b2630e44364015832e0784092810501c6105444687f9002a1cdc47785fd05c60a1c0fc884d0b2e153c27d86ed01a2135c140823b171601e4575819e802b04140cb80e3082a223400a81270ff100562c48b770b2e213437680d104fa0a0412381ed05b6040c022803d0029049e2d28451050e2134035850481c707840928771032e14d408280e30e6e1cbc39a88ef11da1b54171805f161e045c23f848503f2049c44481890ff207ec30486a305e60e5a093c87708a20abc10a87f881c707840928197020a049c07186d90d9e23bc47682e303f2222426681890ff2082414381c1038607ec4268b7703a20ce4228806b0dda08842d1850d0aae0e0c17d860c8443159417d83ba83a321dc092877103a22bbc2288aa309b201ac62041d18aca07441de41d7848e20ca0c4c4cd02ea140c0c481d7047603a425d40e3824a14d44c18117090a038c338867311da189411082f383a20792110c87706ee04943b8836f00ba03040e8c079069d06260ba82210a0607440c4886d0b2d038e0928485070611fc228811713060ddc3b8853505c6017c0fc887711120dbc266834d05e60a1c426806b0dda31042cb81890502038c1a7c4d704750bce17181f9090a0e0c3fc81750a0607440c48600824f07840928771032e041409386d90d9e1b4c47788ed05c60abc3fc81c103860824143884d11c62bbc1a7838505e60d72093c1e1024a1dc40cb818f020a000c4c1847f090a30a41c281270ce223b415787f907360d3e43b845100d62ddc62088e30a3627da157c17511d62782093c12508fe21dc242838508a20ddc06b858b05c6049c10ac28703f6213455d806b09b22ddc6204197832e1f6a093c117024e08542d1419783c204940cb86cd0db21b3c48b88ef11da2534171820503fe08343fc889503c204943b88003055e0bec1db83c286730bec48642af8ff2140c43b837701ae162c10a8aef1546165c26c886c842b16242c28587055e19a434e419783c2049408281970cde19c433988ef122e25343128339069e105420f838b15420ee410a438b90ee14d41c584510b2e223437687f900d60e6e143884c87172c3c24185a5072e161449586a4869f0784082819711de19bc48b86730c4a0ce443b812513062c3c3b88535022e12141c5820d069e0dba1c5c1e1032e19cc0928485022e0414477866f122e1894322833910ee260c58787710a6a0d3c594836e869f0d3c1a98c1486df0e5c35286a30d3e18242c28b4a867304944c2831900562fe420180bf013a0ce423f83b5077229e219cc45108b20f6c45e4335840a16b20cbc1e1024a000c1718205032e09c620a8a10832f0494171820d03fe08144c18b0f0ee214d406b858b022e11fc24285ed0c1e182430584590d0a199c35182af0b12065c1cb830b066a0ce41a7835304e20e2c2d18c150e6109c625186db0dc623dc2fd83c314122b420cbc1250ee20b8c10681ff0bda186c22c802b032e1cdc2fe87e4832f21dc2c4838500561dc410681ff08b2146c53582f70dfe1a22082c003020a1f040cb823184aa1ffa0cbc003102d062627d8a14820b08c40f0818f00062044092898503121e7c0418423032e313c40a836f03420ac415b87ff00c209f44e28177101e0fb4349827d10260634061810509d6274a0d0c00304e220420cbc0830b9605dc4fd880f155e201a0c4c23103c2063c0018811101220143a48a47189e20540c48415083e105c0cb82b1056e0aec15c87ff00c203242cb84eb188a09ec0d08b8b048602741cd842b0e721c1a0cbc815031e313c09288090e922f24540866f0ce6201c35b89170c8a079c4098b630766) (ReplayFast.packedGroup 6 0xa8407184ef056e018417082a105760ae4158857d0546083c255800b08ea092c402874b0e9221643cf80b909ea163420e895b00ed02e63948723016e17f436f817b1646090c0c1809d0c7218f45688041005202e205bc7290e461c9432586af0dbe1a3459f819b1646152401481a10c16109c17d8ad10bce0eac1e04013802602dc0f281a080ef0ae415d860b0c9a0adc1078971107a2b24382870709ba25345f04071801611d416e80710fba1dd443c88a10eee2354467820f0a2a20d41258257172a20643cb80610112216414d8471035203a429d805501fa1594065818100ee044c171804f0cea0d4c51f40cb89621ba44768b0a80ef083c07e85650ace0cdc04485150c1617cc2f6862d0d96032c0d7823902ca056423e807706b60d441ab85410e4e1c1c23188ed128901de044851500ee118c2d3872f11da087203bca370b0201dc35a41af8cb2198448b85fb080d03f628a8ab3158e1ccc1a98ab481d3022428a820f035e16142c3853b0d3e015407481810c16044c54880fd008906be28a820f001611d455987370e6623bc325868d05c6151c0898167035d06a60388835049620645ca8061098e216203fc2a305420a2c03f806080e301c46268b95035221620d7c20f187e06740c081a08353018414e82a313350686014802b0db906565828905162501c612582a105461f8c3d0828b00c201c437a410785321fec14d837f0f75040e42c829d032d03a62588a2112f1027e220858e80eb17442c9859108621bb202fc2ed095d00de0b184f3018500b60ba8c188017002c463800b05ba0ec400181271021002e16e83b1000600dc40b82dd0762000c01b8075006e0b741d88003035220644c2877f0016017c016879f031e049440488050e92291c40a8c4f179219bc33986750342245c312868d082a105c20f80870b2e13ac0ad8ac913922b044e585f100fb01f404f8044805b063c06b808308461484081802c80bf017c03ac7ff04aa1f0202fc16305620adc40087e1137a24f201bc05f007a0b741d8800b035200dc02f80e9130a055c11d807900ea10545c4800b006e017c07482dd0b32055c0d488d9047601e403a841f0846105408181250b261784083866f0ce619dc48b86250daa27741c587b8820f01e403a8423179206fc1b14075820604943b8819500ea00b40608bc90c42188c312820f122e23b4368837712a20f0c24282eb03ca0bdc1b740e985ba26143ca805f849609843e180e9006e002c0ab823b00f2040c0d7824b04c2017c0168423020e03aa02fcbc9037e017a0d7c24b035220d2074c2dd130a2ae200dc0e90872006c2c181af03a907664978452806f0adc426800b006e00f400582b1006e2dcc0b187f8806f0adc030826104961f0c1588163006d06a616e83b1000606a40e1c58b0fe906a600581c3034e0494210815704c2092c0ec82a305420a2c030823b00f201fc0ca81a90181076640e81d185420a8c07141c385ba26143ca81c18b160b740e04195820606540168bc88353188c476895506c1002e2cc82dd0762002c0e14105856e0dfc426400b8b320b741d8800b020a000c0e281a8839f037c35341c584960a8c3d082a10fc61d3c145837f00c1070e082800300162e140d44087810e080a0e0c9850f2e0a8c3bd879705420a2c3be8061036f037c37c41a98d1e068e40c819f85421f840cbc2a3031329643cf41778aa61eea0a6c247106904160058aaa801b0a2c426400b801604140068127849620b2022cc3705c50036463800b801a0784082800b008a0ac415b8061023309ec1258c48808b0a7c0224117850e0182085c24b0f85041e09280790ce6189405d86770daa2cbc4c18b190cde245c0168261082a165c275809d06ee049412588210f86079c4e58a81105e028c4118a67105500b633b86d5024a01d4016404584960114075c83113121e82022c12504160b8c3398625163219bc48b83770ce22534130824b0f421f0c0f3814d105d002e006810500160ac415b8061006f092c291400b801a07840828985006e105402280eb0015040e0928aa1041a189461940eb84e6162c13080048017105403085930b96002c20a859709d604941098393019b0b8c5528674808b0784082800d006e105c20f80cd01d601142c481030cde19c4339891711da18941bb8b030b462c042888b4482070494171820f049603de13087c28017299400540eb80c2092c21180e38fc617dc3d040cd820a003403c824b0b521f8a03fc9fd0f3500de01b8125008a084c1c989f905c500de130803700c2092c092807f024a017c171407f8cde19c43398677122e23b431286d5163201142c48aef08aa2cbc5a4823480eb117408b8aef0d9e23b4506403780ea00da016c485130619bc3388673122e23b4312802c80eb092c130805f8f8601761078056806f0494171866f0ce219cc33b891711da189436a8117090a00dc1c980458496015a01bc48513062c64016807901060114125823b006e09ea016cb1906ee03041e18a0d03ca0bac016404593060ddc03c8083049608ec5a4804500ae2cbc553405794761f8a022c1d905b6041c14080378fc603ac3d04035848e1f6a00ac27d1376165c0688a18801b005400682b70562213413d827d053e1ee44dd80d10bc22ddc62081b71281005613881e1024a1dc400682b905760adc1588105113a))))) (q (q (q (ReplayFast.packedGroup 6 0x1eba113c5d704960c7c1158178842b092c41441f18b3211ec01b81f084271dcc0c8820384522332081c1031731046608c82dd1309046608c81bf91ca1dfa0dbc1b70f05046608c81be80330a2c3d140178032005c25941e1902e06fe1068794834708743bf411984c62ae2074c00b010f00dc03ec07511a500de01b807d068100de01b88170ffe095401b8817002615b4409859907de1d244048805023203a429a8c4f0f82068c4088125095a2f245b188070ce219cc33a80870ced068e01b8817016e068a08cc07d056e213203ec0370232000440b87ff04aa03a408c8001006e068c03e879f102e019440881250ada204c3ff859907de06fc29a8c4f0f8212b417188070ce20fb44a68963047e278c06487e0837f01f40d1803701d214d42cc82b1023200042b683ef102e1e7c3ff881304fa01944e2881104aa12b45438806823301f401b8013102e03de10187b880fb01f401b829b0462205a03ec0370346288c00980010f8201f414f80479022173402340cb848e305c11d404584f613a40aa849a806f0114419803701ed01161258035006f00dc074820f0b320114005856d063e05e4410874d104a20cc416812502322a045e488230ce219cc33a8677098a021e1f6831111da253431286450d1a1b540438b2f13062b2434f86390196127c5bd84a481970bc4196832700460e0c58880ca823300dc41982b10232207203ec0e90ac2083c0418a070ea61ad42ce8bca808b00dc11981a3016e20ca01bc213044e002c12580e90346162c05783b1006e213414487b9088a2e2201bc24b119a1dcc10a800b008a0f340df82cf059a014c02a889d10ee1dc423a820f006e0d8c28a80e9041e046c03e82e30cde19d40fc868d061619ec0f040458496233410a820f117a011401b8362808b03a4107811b01060b8c0228a910cde0f3c0fc4215842a089e1258aec80fb020c17b8b6900fa188c0ad816911da253423c83be84432fdc0c389570485085615b884d056206fe125820f119a00dc3fc89bd0e3d068e10a81eb042a06fc00081a2842b085441a800d042a074441a4215837e084e2b6824b173503a610980e9000208541068816842b084c0748001042a087612b87fe842b098c109c0e90f0200043bf824b0f290836124883284130a8c3bd420385fe25ca0d7c3ff0f3d03a607481ae83cb1f6c49b879481d303a40f28013109a09244cf41fb840e00da0fcc56d0dcd07b648f8a8283d70b7434741e786d20c0a0ddc1eb037503a607481bf002607942c587b90492205c43e897281d3004c0f2829b01d107960098794836306c406a41e18a82151c1a9839483bf048410982e283b72b4c55941cf85161e0a0e0c29b0f760a142a8884e837f07040df41c3849220d2038c0711091070600981a6837f004c46c41af802620ca074c249102d004e00580e9019a004a0d4c11b010601120d0c26b04c21dfa0b2c2611031004e0b28013032b09843ff416584aa004a074c0e905ba1a3c07480130206095441a40e984c2004e00580130b9a03a4009800b032a01842e68164832b17344c385930b2213f40c4c43107d2060e28584e301a905f62e680e882cb0a240328a3502ca02e62c980b90b21059622085070b2902de2e680b70496041a0acc50715ad041e4c385930b2213f43d0843115ae0a7c4f440fd8562207413e827b0b26164427e840f09c62b5a074c5910b2613f427d80e388620d2a066c5cd05360a6423240b989fe10c43d640b78b9a019e023829f130e1e7a023c7e10b22141c27f859308622b72009c00b0026019c01080b7008e019c3cb87dd07621c8205bc047170d019e02382571069011e14e800b0026286c0098047038a02bc00582a3173221643cf82dd04da1d2c4d3853b0a660e7c113848680430ff4010806680ff062442c40718ed61ed2023c1c3008e098c3c040478496095c3bf401380e2004c3ee88d5008e01fc05c82990ff6083c3bb88a110f21dd400583b105ba1c5c445828500c211c40718a1d004602dc066883481c7059c044820f0c82190c322891711ce25345f782390ace08bc2d18b530bd214646198113168103361ce853a817301fc00980b881972cf459c40b9856e01843bb8106816f0cc41788ae680ff004c5c3407d85ee26bc5cf404780260b743cb804700ef08cc4bd84710aa61a3a023ca89002701c4009817c808329843db401380fe15f41078195053a070403884ab00ee0a841458061008213bc2be82a3041e2b5428885190fc6004c27a858d083a011c171811302422d5c0e7874d13d5011e338894d016e1d3410786750d1a1524338894d164612a433986450afa2b5428c80130b1a107427a8511001611d403e869d0d3e18fc3528b3b0729004e107800b08ea1ca4391872511de192c35786df0d1a0b8c5918549022604840098047033502de175849e808301c40e0807709de0a2c030857d0546083c255800b08ea092c402874910b21e7c56a85110a32010427a858d083a02dc05c816900f902de40285e50d461d243a5820f12b624941ca81130199010610787290e4623bc36f82e31646044c09080410fd602da03ec57d041e2b5428c851100560bdc05c8aad02b60e1c1c880cb0b1a107434b89250bd2044c03e40cb8e3a1ca4391891711de1a2c33f82e3064211840898a6a81730f245cf407783820a8c03882b700c2) (q (ReplayFast.packedGroup 6 0x9c21e88890fb622f403a859711a613ac107804f173501761e5873f0605013e37885151251009e008807f01d222c2008c119015e013c05b80ab00ba02dc027801100fe046406483b1004e172c12a81ed01b7117c3ff402781b6095441188310b32095424b83ef06fa1c2c092838d08b2114c0e986cd0db21b3c35b891711f623bc4a68b6706ee189c2d387ff03be0b8c2b280270241036e12a80da819302dc193807e816f013c064805d84c2013a02bc0370376004a027c05d00fe0464057859905ba013c02b80b70f82000400183e703e2017403f804f00ae0b7405b87c10002000c1f3829b027e1e6a05bc04f0215015e2e683eb02161f0400080130c761f42027c05d00fe0464057859905ba013c05b8057036a0f9c0f8c9ab04da0c5411f41b580ae02dc027807f036a04620ecc80d000207620dac1b50b9630f42c9859109f607c400980011022089e52389fb0f3d015e027805700fd07c60f687f1053e264a02bc5350496015a0ddc0010ada297a0dac80710fe05f60008012816f01fc0be804f82320174008807f016e02bc2cc82dd044e013c1f38343027e06d40dd8339102906ee56c820f05c619dc36a81bb0576114c183831e8377064c408404f8376013c0f84227815e089c1f38c3104960bca113c1bb009e22bc12582ec809f00ac01b820f0ec221bc4558bc9024a0e344fa867511ea246c02782f5093a1a3422e8455139220f205bc07f019a02da0f8c32b102906ee43f8037110d03ae2e680cd00cd036e574882c80bb004403f811901b6213402e80eb050a201a075c0eb00ba14d40dd41d9800620320ddc287050a29a2075c05d01b603ac0ae8517050a08da075c05d174e03aa0aec285102903ae2cc83ef00262af202ec05d0496208a02ec0eb00ba05742e5891e82bb092c089c2890f410176089805d0fa61f643ea845915be04940ec405d822603ac015815d049623fc0ab805d11ea0494416405d840a01720aec58915b20574171866f122e092c313415d841e0a243db4113864e03ae057815d01d610042cc811313561a040098214822707c408980130fa222a411888aa82bb16641fd801310fd044e0f88013115d03ae2cc8113044e03aa089c1f101d7004c144836c81b7036c07581130b9605742e585910b2613ec14d830482bb13f42c8859309f610d456e411381b603ac193815d123e044c0dac331100d044e08989b31029057606d80eb064e16641f783b10b1605743e5880710f621ac3ad8881110e220c107816708b204945e4829b11ea00a40da415d8b32044c40a8339053220c422589b90fee165c239880a822716641f781130f9a1f243e087d30faa1164092838d03a6114c5b380270d9a1b6436786b7122e23bc4a689910b4e0b8c0ef8565024314e425083d302ba1602089c59907de083c01581bb0896165c2758237059a044c0908125116e1d9c4398167143a19043218645122e25343848ba515e6150417a851908c228c2166c02b041e0b8c5dc8672846f203c408823188b2049448d41bb8056083c56c82e311ea19cc33b86250daa030411b880f185e2042075c0db174e092c3e18823105620b409284591236015e075829f00ad036e2cc82dd03760fbc00980da83771664093c24b01fb05e40098828802301fc08c82b700222132023c31515c10046057804704c2004406480ab87ce09540558a7b062903261188001002609544144011808e004412a882280231664023826107de004c15880af01fa08c416f82e103760a6c0668127089603240088597105620b41c684eb08b229fc241412784aa1e8207ec59904c20fbc00982dd01b7049c4064047815e166416e804701b603f44038001002621fc1f383430b9604fc19840fd815e011c06d82b10b320b7407e83e7065a0d0c2e5813f15b20b7c166829b066e1e6c38c87b700de00ac5138902859b0f9c2cc87ff0f82204440a879f047e0e345d7830701b20b34368413f9862112c1d680090b2e04fc1e2434387ce0cb42bd826d047e12e418a43398b9626ca196c5cd0c7504fe24c869481fb0b7407e8001024f033400140fd901a00dc40a85cb148e164c033813e81b70ac42cc824b04fa036c48a85cd0aee268206dc24b01f9011e15880af0b320b7c170812707de004c023880710fe208c14d80c90f51011e057859907de004c0dd82dd008e033400180db065a004206dc59905ba0fbc066800305360ccc19b879d0f36116461e806f0f6d011e05781bb0ffe1f0440687e1019200ac61e827d0f3e20545fb824302f6066c32486290daa030406d89f1008d06ee14c829f0ffe2034064879e824f0c4c1588599049603f413d85cd0b9615d40dd812715d2130427484d0865b032441687c31056116403740c981920cb219bc3270f650cc614d87a8865b112c13e859704f62fdc6228b8b04850c9e2e683f50c750c8e48a841280ff01fc555432183ce0f2a18fc45117210c76000800285db00dc41841c1901a0fbc009402f805e002203fc07f05da0702179ca7d15c10bb614e807e85b71efc1bf879a859b00ac312868b17f2248c19041d184c21f7203fc07f106a2bec03fc28b109a01fc0e842bb841e275c4f98bc8857321643cf83e701be1f1203fc28b00fe2132157c4830c6e0c8a03fc2a3049601fa138c4cb0af508fe1f386ea846b0004009889684570a843f882a31086) (ReplayFast.packedGroup 6 0x16e44194045808a08ea02bc0571099038e07183dc80af0ac40b78056810f16f44ce8987010e1ec41448844820701dc5c388d881fb140461640f98b7214dc2c884df15b902de05b824281d316c42c98a5709fa03a42c840f78b62164c27e8591087203a626f834a81c709ec62384e703de05540dc88c10695036e27381ef0a6102de0f98152813f140404f40ab87520ef2035c46d00d5025e2dc85370b22294456e4087917e16f427e85910b2609ec27180e280ef01dc006407d882224b203bc2b100ea0ac413d82a102aa1d1a03ac9bd00af136c37a404182a20022017c2471061009e42c817703d5008624c834a80230d6c24f400b850a0102001c0031066008400583b10b16000c2cc82dd005e0c3c0138a11000602dc001802f0f72009c010858b00160ec418780110b320b741cd8095123e26e42cb85e10dda2f6c48983e508e5009e001802f0f72009c40b80570ff20bfc1a040578042000c013881700ea084c46940278022000c00583f3004e00be01780030042002c3b9859905ba0a7c3fc888d020601ea01bc7f90b2630e403d402f8006008403e8003005e288a01ac09717b500be001802f041e00d2017c003005e0084005843d0232046c3b982e30cea1a342cb84eb0a821454101402f800600bc4b0400b800622c401b88d3004201d419d800a808b05d4137402f80060ac415b8b731099009e49087b88043000c46c81a700070044001802107da09840138255010e03243ff858b186220c4142884d053600bc3d040278006008400883ed04c2133c16e802700ae2eb40ec4027804e000c13082dd01ee07640be8818804f000c13082dd046a009a010c011008a021c01080e9004201dc3ff874f010e162c00180db050a00bc42640878042313403bc261000501162cc80fd00430954001c0450f86046401080770006004407c8087008a02bc5708311105a0c1c0558831041e2f2433781f9105d011600180f9002201dc04383f7042e011412587c10022046405781050681011608c8021002201dc07c808700060fdc0578045049604fc082884d0b1205741078bc90cde245c1428700820b30c4082844b0a56165c00484e101be142a082c1050936055404b8bdb01a904161a484e901a9011615882b7008a213207cc119015e0b74082826d020a03e428b87c10e860a6414d82da81f3004403b8003019204140bc816d0022061c08c820f179219bc48b83770cee1b5433a868d0d6e049409384ab06322b240c584591812264447d80f902420c320c5c187002201dc001816d0232083c5e48671129a04141fb880f0666059c2258abe830f049c010834682db046409380af05620adc426822104f9049e010801100ee000c0648105024e05b43a187c10fae1f640c887bf05361e6c1bf851682db0ec409f816d02f320540ae8041853221343fb829b008105b62cc83ef00220c6408c820f179219bc33886730cea1adc48b894d0c8a1a341bb8179139a26444a58c530b0a2cfc0b6417986ee21c445c880f1566059c59f8ac902d904fe4628bb7118620442ff84eb0536242c3d94127823202bc15882b7109a09f45fb818c820b092c3e1848d020904862c38b7c820b000c03b80110192004400183f700ee26a408c824b00422b6441680ab105620c44178459152102ae15880451039000e010807700220b7400183ed0156092c02b81d88157004403b80030156021e2e58aae800700842cc81270005008603b8011023202bc23a83fd004217345d380ab0496015c013829b0e2a164a03bc2dd00ee1ddc0438ac51031021e5c2807780ee021c0e280f7053a2e6415182b88207126400440f785ba076400980010fe9021e008807707da046405781c5004230c413c829d0546216440a8c4f10261e7c0828a6280ef0b7404380f700ee206207bc103010f021c125883505420a8c3f1861d0f41021e043824b0b3205e4009822a81d320c4064c5cb140102ae17688288007166416e83ef000616640e040878b3222cc0c58012804f004408c80af0b32203401b8013102a15b41f788130ffe095410c401584c20082008c07f010e0ec40088015102e009c2c5859905ba03dc05587f901d22232055c011002a02da043c011002a205c000807f05ba22c40438002802b02ac09f83b10022222408c87db00560484463812500fe162c2cc82dd002a1fe4064830f1119032616e8599023201fc0088121027e231c09287db111200ac1d880150ff225dc446843500f6112c0d840158b160b740648287053e0ac442687b9061e005209fc0110242222408c88b1001615843ed802b118e049417b8a790bfa192c4ee80790476055c4f3819d040a1fe2090c01100fe01d446980371162009c07bc3e3087a0f141ac85ea81d30a6c18740b78532205a013c011004e205c1a08011004e205c14d80f6804f009c055c01103ad013e26b88fe804f0044027807f0b320ad401383b10b160b74055884d05120a1c56540ab80221f6c02788c700fe046409288bd1112166415a802708b202ac469802b0b1602dc06487f905ca140c03d849508b222243ed802b0ee6233426a83090d3620cc157850d0706155c51e82cf04350326102816311e902de00881190ee602bc158827d10662fdc0c68187001102ae08c812500221f6c4448baf00de114c03c88170db208ec3258750809f01fc2cc8011056a))) (q (ReplayFast.packedGroup 6 0xc4c2b9885501ee217461588610a6a177c3c280110c96198c26480b109d6029c2cb40b181ee30ac4308459071a00040588b750a1a130440f817b030a2c743e340b18002159c2b2823909421b6c37186b70daa0f4c058845281ef03dc08241478b9a16e40814105820a041c401413d87ce0fac08141278a4e308a091c6fb0ab5046e41f8a210331039e27f80e6823300045e68b24822b1b4448741078496207a082c2ef0ab611c42aa80f705de14ba081c31d10d103de07b881e81f3263449a40f781ee218c60585cb0b6a092c401855508e103de6008c0b17fe1f9c07b82ab0f4a09843f3857d020602542bb84f701f21b841e341038f8e1f9c2be885b084213dc2c687230dbe29ba07cc7e704c229bc3e340f790c6172c297880281eb280c2c64067824a019a075c77d036e1dea071c8ff0ef5033600188b5000a1e62060c0890102216c22587a4816f0f9c18940b5840e052a04fc5a10b4e07745ee401188b215bc36c86bf10aa1c0c22981150246004404f83d280231cdc372875510a6159420485a1107a0d5c008409f88b21b6442a84531856218409181150e060e342b787370d221d54429809d016a207c4d282b114620d5c192409780061fe42e787e6810f0fe41e3407d829e23fa035c24b128100f607a86fc8067055403e8282801b0014019803d001a01ac3e885b90a6e16442c984ff086a2bfa035c033007a003403585b913a101ae00285b90e261ebc1308a1e801b01ac3ee800d00d61f7401985f5137d01ae03582dd0ab601ac16e847100662424035407f88da0c8c0a34077832e2062035c03d02ca00f4248803d006609840cb403d806600f440b834105fe0d12027c507114500ce019804f12da1e6a033c38d14962f5a023c3e70ed2011a027c04f006609842cd406596aa1fba027c03315861fe2019c0050066013c2dc8065123e1fc2032c0050066013c2dc80650532247c40640658b26112c13087d0809f00143ed88b10ff20a6402788168067129c019885880af17041384033806609843df403385420742002c005000600cc4ec881a8067000c00288db0496000c002883680632ddc2c981e30b21006614f82990f3d005653b82a30031001600a803100fe00142dc859109d6164c29b806500ae213451a8287051230f427f80b70f361edc3d68ad9041e103417181f70b5d0056018807f000a16e42c9853700ca0ec416e80af002a03ac2278a5705a209b200ac03100fe00142dc859109d6164c20a853700ca015c1d880af020a0b4c1688033002a2b642278349081a103c2d782810a1a05540dc8c3d03962b6c11d84c5097a01e441887c3041e2c8417183830ce219cc47686250786021c06040158b7216442c98537002a0622019c07f000a041401885b90b22164c29b806507620b74057803300ce113c200840d130216bc2a584b709a5019e03f8005020a0b442dc810680670b4c2dc85910b2614dc1e68067027a113c1a4840d081e0a0408181550af206e461e81cd03920e8401940678b72027c16c812680832cb44e784fb0fed00c603f80050b72164c21c85910a6e03da002c06500fe015c3ed80050f720a2414f884d0ff20544469820f0352027441982d10ee60102002c00500ca0b74057873a800b01943ed807f0762205c4ca80311066019c4268287000a1fe2033c2d101c500c603f858b00ca205c1d880af0062213414381190ff100c606b836300fe01ac4ca88c7024a01943ed811b11a6015c10782e30cee1b54338894d00ee0d2c033841508fe1144419872d09ce00c203bc44d00cf26d4537406580fe0ec40a985370b72164c032829b050a03344268067089e295c16887a080cf0a642dc85910b2614dc21c80e907d21f8a032c07f02a601940338077109a098425a4077815e01dc0ca40678b72052413080671022201c3cf829f0fc230f449f881480cb01fc0a985b90b26019421c815d0292098404b80f9183d057603f81530b72164c21c85910a6e0fa403f815304c216e42c9843900ca291c40880f9100e1f8440a8125071a082c5eb41539122075c40b41518b76250a0a3c46d07b5009e28f8026827f2cf40cd81810b01049e2e18469133a3084453412180a60b5c29685b0813f027c2348b59069610c42c9411388720cba074c2d101d101de16880768207001c1f040fd869613ec4624005831e162c0578a9d05fe001207bc4e1069502e62dd80fd0f0e20ea05bc5bd0f3a14dc05c40b3849620da043c0230165015e02b80030562021c40d8299050a1ff43648850810f02dc1258086816f000c02b88da810f015c001883680ef16e42d98b830b722ea43ae8255010d015e02b82b1020a01da02bc89100ad01de03b805705620b7444d4087897e02da02bc1130206021c158810500ae04841d383cd015e1ee4144829f010621343fc827d17ee03dc123875d031a12fc2db84510ea503de1d882dd015e03da090c7b9118e0a7c2de837081c709f462380cf01c5046e2dd85930b2210e437640978b72309c04b4087810e044e1588103102e04162dc80e8810f015c0818087056203a42dc8a550f720a2414f884d11fa1fe2043c05702260ac40818077010e015c1d882dd015e21340a385b90f720a7c3fc80f7935a09ba02bc10300ae09cc14380770562041407b85b9076202bc3fc824702332a74002c94102e6006c002410581ee) (q (ReplayFast.packedGroup 6 0xa0e09980528503288441f4215842a22c209cc1f10b2504b6096813900a509e642d8003116a225c2dc885b112e0a6414d82758fe21c4c3d7415f82be081c1c68271953e1914384876482b313fc0ac42558bd206ca04fc13b0b21015e02b809e827f015c09f423f80ae23a211ec057058108de02b8bde846b015c2c0423180ae184a115c057168908a602b833c83f3015c34f41cf80ae17ca0d9c0570bd9051e51288b08277173c0a3410184ae09a440f401b8036041c432408f848e207a00dc08f01a6001437c817302021e5c00d80030f321e5c4d187948203001404786f901be073a069c77d000a1f9a009c1ef002600241e3806d0826024c04a810101a604ec02981b3149d01b6009806d03f108660e982188443074c2ca421b96aa086a02bc89d032e015c1108808844b047c10b42218496209210dc59309fa08660f8834a842f06442c9417989de05e20a5c12f0295084e21b89128023174c008420b88ea177a102c475089d080e23a846e8027123c00941f98916004a0fbc493002504e609c8012825704ac009412d825a004a0f8c431002507be2178012826f04dc00941e38912004a0efc39900250776235801283b7119c00941d988d2004a0ebc43b0025074e2208012839710fc00941338266004a0e0c4450025064e2ee8012832310f4009418b8ba2004a0c4c5bd002505962ed801282931724009414587ea004a09ac1350025050e2e680128247170c009411f8baa004a08cc3f3002500462dd85d10021040e1fe801280af22740818057053a215a02bc057111e227408c8857000a1e2412b882482332274081c2511049015e44e88a106f20dd41b980010206004c1fa85cd087a047c452858f09d604645e387cd00ae226208fc43d113a000c3b188568207047c36688f70205047e4508b0f113a11d4091891f0f56047c08e885704d21e22091c5cf0b720042081c00106ea0de425740b7831202dc2bd40359216230421240118022000c46d8035053a0a64142829b075e304201ac01100062614066829b0f7a247c1d240118022219407b8985002600d423880b5024500d615688648023162c43280f70026004414682a5109a1e940a481448023004c434886501ee040c4298755130a1f9c01a844b0aaa21340b28405123e242c00884eb078a0024178858902de14540ed849f04ea0afc15e86db0dbe1c240a14165820602c448540358fce040c4328869130a08cc00983ff02ca039c21a8593002200d20b2c1030b2e10d438680d480b306440c540138382217c0c9816500260a4442382a900b1070649c801282cb004c3f981650542217a0b2c16503272d34408416580260a9c3f941178b5a03f659b86428027231c00988110326059442f8003022e14d400280fd1155045e463816510be000c33681c11192247c46581cb0fe6268c29b8591086a060c08b41d1831e00320e0c8c702ca217c00981c11021072e463816510be000c33688c91196004c40881bd134614dc2c8832f086a070645580050327098c3c74165918e004c12e8810822713842c840fd918a23244658b151076164427e843501f9004e463800111920594455811314e2004c336411382ca22ac46480010ca2004c46581c103261fcc46089a3022616420e0c2990ca10596464816500063014001885f0382209c3b141c1987207020b2c8c90cda232c0b281c18fe6247c15287b283731dbc14881b9109506ee0d680df01a906e615482a70f6e037c3fb41219096218c27081210b261dbc0aa82e704f506de1b5840f1655048622384351655001e0038120836b001c1bf4197800e065a0d8c0070afd06a600382d6834f001c2bc419d800e086a0cdc0070589014e003805283330a9c46a4127903e038607087a081eb02045d54009800e0022021c42105ee13bc021856501e9036e25580da80e3049c0384121824201c20cbc22900e106565268070832308f4038418d936201c20c5cb0d00e106264ff8070830f2a3c038418592c601c20bec31100e105ee294807082ef14b4038416f892e01c20b6c4ab09a5054e25584d4815712ac2984085898201c2035c4ab0935012e25583148093130c038404385ee10845d9401f883a02aa00ec085171d001e003874f04a21dca003c007126a0074139874f00d61caa00ec74f00960124021801f000e0074514875d0ef2090c161800312690546277822480e301c43c8816f02a6227c4094071919a01c40a9881302a21ed40bb844b02da233a0bcc6e3094105de456800507b105d62fd8a0c82a3054c409829b07b101c603888cd0b26173c2dc815082db0a440b6884882e30b0c13d416f849e20ba0b6c2a70ed501c6467815300e2204a0b2c5930b2214dc21a83e882a7054c4174161886a28120aec42312bd0456357811482a7092c466415191a2000c4304071854e0aa41488070829f173c4c2414b812203c20a4c0f7016a030612b881e816b13cc1038785000206f43aa885314de1b6c37286df122e198c325870917de0a3405a8161107221940608567045e179c31c81490a5e21a440f8a9701d1052627981fb124e03fa060c4f314de2194372815f0f0a198c0de852f047201e406080891346164c42d886900220f1a028c3d307a20284028413d82e223fa082c0f710c902c607387e680430f141808020814f173c48f401188ea166408183f7027a) (ReplayFast.packedGroup 6 0x162089c1bd0a15043e0d680588213075402c403b8076016207ec50700b103ee0b9805881f3088c02c40e781ce1e4c124883081cf22bc0028b4f10c500be4be80588017039c005802f1029039e0738862815707d405540e7849a20c2064c86304d2234a05fc297109902de00288630762234c09d82a5051e164c02c884d0b2230e40db89d5106102d60d58058815b16442c981f101cd028e10a880c814309f413d80db028204242db406d8f2a09443c2879501461e5405085b90b9e01b2051c24b0efd02861ef800301d21e6204bc20717a101d603a805880fb250c02c407783f6065a037c06f0b2601bc089821880df062408f806d8f32000c3c2406980d21e1400181430f321e04125877f050a03a442640698286164c0a181c104321dec61c8059054a09743bf40678316086a030c13906950116022805880ab14541c6839308b21174118404d836a0162024c1f103a63102021c04300b1011e00282148087010c0238061056e0a2c5454043808e010c0304047801206b438d81ba8087097443380f9183900f622d80fa806b05fc524400d800e048440d4007834602d40068803000a07444068007028a0fdc403803d10060014406800707ee201c0218144800f025c026880303a2003401e800d009a0c6440181d1000a15ec0b680af04da01a40568195101a043c03685b103ba2b740bb800703ae077c0fb806f11f1003610e877f008e003410e8035009a1dfc3e0802b016a200c03380591006162c5a88077109900d610e877f0b8200d2006c1a3016a200c03e880f015e011c002826d101a05141fb88070b82200c0068047000a2034024880500560c24092874900aa028c050811b15c605fc0c082f904690286015815b02d208d405081810501028e2b880bf164e1882050c0a10bd2028a02ac055071e06a448e82ae8147028c0d981ff027d01f61f383f1101a00143bf406d83b607bc03681a90b65019e07e8334806b206401a8067101a051406482890c8e13ec4a44035806a201c02683f7101a019e00280b6806b206402387c1006a089c406404784ce07444014035816e00d40c780490632012c057881902962f3c56e852500fa16c41f3865b008d00f63e08005024a2054627803d00cd052e0018537103501a601a88190632052c401821d0efe0014034880c829720641128035103220342c9821d0efe0bdc01a8819082a07043cf8083120e25641e14121800602de05a8802812f02dc3ff804d043a1dfc02182511005010e01a8121102a010c277858b05ba049410581d10f82313c04b40b782ca048c05b41218bb2170405bc8030006206a01ac8190b7224c40018034809b013405a88030006206c5b1898115f1013605a88030006206c02685b91032067c05a88030006206c02685b9103216d43ff404d816a201c4018003103625ac40a80b7189e1ffc0268819015a13bc3e085b10a1a1504383894d05462db43cf8059036a16d2056c803000602b440d410f8b6602b616885b4809b02d440180030ffe095c3bf881b009a0b4440089a3016a200c002880d089612d2026c04d016a200c0018ba11035013605a880300061ffc12b877f000a2034403881b12d6043c055804d03e607d42d980ad0d66048456e40ad88da02b4121410f816a200c00187ff04ae1dfc002880d103616bc0a5810f15b9052e4b48121888e0f12087c40d134502de0e881a0816b09443ff40a788aa2f6203ec525016e2d62037c12b050500460878059002201bc4328b9b0ac6084c46988db00fa1f6c10380e480fb0934419406f8022043c02c80a7123e03dc0a78143016a0ab2008c10f089600440378121014e1aec401406f821e205c037807c82430fdc053885480230044087c85b070222c2008c16f014e004418c809108960c840a5401182de0044087805902420e3440b82590f2a081c0b1827083db29b454f41218242112c5c94121969e2052008c16f014e043c02c843304e60044485812109d60e340b584a10dbe1c242a48207030705e4419416f821e01640c1880310ca24d422580f715320e344a7816e8307112c04a83cb0632242c1b38302821f089448f814310c90426084820281a7047c2ca40b78b62043c1014011802207b202cc7f900b229ca04bc03d145501663fc809705762162024c049016e016204bc58b012e0af43f38003057202bc06987f1123e1fe43fe89a30a6e164421a8c4309f6060c51a42bd94721fe215dc24b0fc50ae63f187f904ae1df215ac4350789025e3fc87fb012e304212cc2590fb5094e14888d884270044032417982f209343ed417990ca05e43ca8003001a236a0bcc2530fb5057e0c988d2827b06442cb40d98382164a052c77f05221e5a046c11f0b2501be09e8008806b23743368319152e00d43ef806f0aee02343fe83ad056a206c3158a96811b0ad414c881a80df00d43ef8a9704d6033201ac03500dd01ce13180cc80df02cc40d403d8056083c1c687110e121c3c47785fd0c961a2c36a8bc917f202fc59f89d7090600f406c83cf00e500d60468a970b96235c01a814f0f3100d6037829b050a057c22887bd10a21ff41098034811b2a5c0668257106d01a60a2806880e701cc05286190c2e02320bac4210112059c277817902ea265a15bc98d001100c601885cb11b50ad61238836856305141e34069832201a2144c1910b1d)))) (q (q (ReplayFast.packedGroup 6 0x2a62014c01f02aa07144da402381ee008c2868515152e06dc40f81ab0885008e38386430dd2059c00080f7003e05544298755095e12c4183817f0302207c028825709d613b427887850102016c2a38a1d167e2a7c1c18023005221541fb832905e2129437288f10cc62fbc11c85e9047e04f42b385690366031c22b841b0815016e40f82570f0a03dc02884f109da13ac36788530eaa14f402d89070b2e050c20a811d0222120202dca970b21014600f8155103e095c3c2808101ee1c1c04b872f02ce00043aa8b250dca198c221828f0472159c07f8a970356164c0a58654803f007c0808784803f007c07b84ef10ce13ac1d88107013e200a00fc1071006016c3e381670762007c433813b0942022437286e30cc617ec2c9841512a5007e02d87c701ee041c40181750b162eec04480af02ce0004429875504da02ac17e82fb010a21741d386c517de08e41488567045e1d640b9855b0942193c36d86e30dbe1adc2fd8709003e08fc28981a509ba143c28880510d4206ac22881ba810b041c02d88030f8e059c25080af020e016c13687c701ee200c0b381750b162eec42a808900021d5436d86e50dbe0212055c10700b61f1c5738802810b198c38482390522159c2ad8917020602ac3508575148603fc0be81850a1a090404240ab8206061c5218115035606ea051c4fd01461642023c047015606ea06bc0d7040900ce077803281db03b4019412b825600ca099c133006507060e08032825304a40194039807200ca098c131006504be0978032838b112c019403b807600ca0dec449006503460688032819f033c01940478b5e011a0ddc5b3008d06de2d88046836b077402341498292011a0d8c2d5008d06be1648046835b0b2c02341ab85a2011a0d4c5bb008d069e2df8046834316e402341938b8a011a028c3d500a10626004826e80ab15b402a404580120112048c173012100d62b6803480cb001c032417b80120d8a010c021180d05de004820c82c30e040aac02110b5054e56b8159044105163ca80070f250436223810c809b0a6c01982850532013209fc189008d04d615380b882470a6405c40b5816a011a010c8b105ba008205ac0b5131504560ec8046821706844a0410988520d8a078c0f1006503ee07a879481d307a405c40e180660136026884c81bf10e401940d9886e00ca018c2a705520a44018803281ab001c033878a8167001c29a819301660e8a066c0070aba15640a9817a8173003440b40b380062192005c0070015025604a8032815b042c3ed40a389c2044a050c2a711b1026606c803280d319740194061833a01a40304093849e20d2048c55b009a11c203fc0910065004614c801080fb037c0194011854a00440194073839600ca023c07d00e601fc02385c7103501fe023881b053201f646d883704a221a2039c837008e206c14d828f054a21a442882c3163501c609a803280d3074c0864063809a00ca02cc0590065011e05988da808713e411486f680671ee401987a104a2092c00684710b7203a40d740338f7a000c03187a480630cfc003c0070a6a011c07b800300621ef4019829b001900ce0038535008e03dc001803100661ef2018c535008e03dc00380030062000c02188dc80c709443d0404784a214d4070825104ba0034023804b855220d2023c25d001a1764152807c8033006442640138552004a021c3a50542004a019c29f0011006614882950027002400640078032098c00382570a6a004c07b821f053205da010c279014500660108033002614d407b801903d500ce01080471099008600c8535002603dc2e0802105a201c452985b30496062c02680328043006429a801301ee20d40e28535002603dc00c80431069006605c80190b82268c2c8853702c10066009853501ee170403e80210031011e009853501ee0a1c0044043853a001a010c24b004100ce019806a805f099c3e1401384ba001c12882dd0a6a004c0938835054a05da00dc2a70fb9004e15481268017002c3ec400984ba004c10a80090036098c04c4025822a28da010c81f105200560028780802706ac00980030165004e0098009827e0022009c013049602543d082a3106a164413b89a28027065c2dc8043004a024c004801304960f9c570804b00fe0082009c197002616e402180250012055407d80950b82005405080d5034e14240178063021100962bb83c680270974039812304c6004c10b8069008e02b2009c1ab019a009410a81a90f7625dc0398123004a08540a28013035903360398123004a08540a28013019a21340d6c1a10011004e0ed8012819b0a2c0d54025849609740128005103d009601282630f2e098c12e87850476006c104402584c60092039c1ab000601cc13180cd03521ef4151821711b906ae12e8106821f043c004407382ca041c0d583b100e506ae001814311ba22d44ba81a98396025415840e78762039a02cc2b700b102b605680588347274402c4011837a00420acc15900b104360868058834306ec02c419f928e01620cecc3900b1013e0278058832b30ec02c418b837a21620bbcc3d00b105ce0de852e81bf037c02c416f937a01620b6c1bd171505a60d8805882b7259402c414f833a01620a5ca3d00b105064d38058827f25bc02c40398072016209cc1cd00b104960e380588243072402c411b89fe) (q (ReplayFast.packedGroup 6 0x1400182510209002e0028003020a01ec46985d300dd0016002801b008a02e400582a90016006c0028291109a0d8c0678193005900de1288178806300c4469402d835e0ba407c80c48017002c0398004802b0024419400b8016005400d8005034e068a005c00b002b00b4002400b80c2006c00281a7011e02e400580151162032c07e811b0b262cc42068091037500560cb80150846059c5bf8001003600140d380470f2a20cc08e81ad01821af428686e90c4612c456780ba8017065c0d38037049a002a023c007019603f408d8593008e035a005c1a7001614d40c180cb033a164c0238158806f1f6c00380cb023600dc2c98047881a011a048c1af0885002e005883280c3001412780611065023e002808f005a006c034408f8326069c46c407b91b2001c46a406b800e032200dc01b032d009e12280788037001403980050172006c01380a1032601ac51786df0e120a3442680ef0a1a025a013c0b9054a00140d380b9004e069c03d8535051a20cc42680c101b6043203dc1a700de234a00dc0b900f6006c03d87db000a064c013c00701aa009a03dc00500eb099c0c1406f8b22164c06f8b1680d7001c0cc406184d20012026c26504d21f6a013c061036d0016013806f00d60014152804c80df001414f806a800b009c014806f00ea0014055815480eb08cc0c7826103c901be014812300d700a4013818f00dd019e0de80d9069501360478802804f009c056403781fa01d2013c091004e00a40268005017205540358067017e0a7c004803680d702440148015004e01ac14f802909e6083c0b180dd000a055402680b9015e07142c98597034209bc44480b1050e21340d58c4504f6033413e406b812200a402680b9000a055401380af031201640cb807b0b2e046c03580c712ed01ee02680b9001201ec0838976812300a4059829f004e024405180bf80ce164c2c880df038a2c5c07381548147009c04882330166028c0d081e0814714d405140b380460242033c1a10352234a020c5910b26037c0204027804e02cc433402780520a8c0138029054200140aa804d00b202e2013c02900ce1e5c0e1802680cf0244033802880f320cc003883080cf0a840114061835e01e200fc09b01e10056030801f002a052405f81b700ce164c0e9859109be044a06acba30b2213f40894061802a018400f40bf802a007c05f81af109a0a4c030c14900c102fe0a48098816b0a4405c407d80e20ba200fc01f00fa2364155801f00fa236400a80bf029206bc05a812d01fd01f600a825d003e2e04042801f802a007c039c2451895007e00f80b9014202e400f8015054e0aca00fc015005a007c022c009010100b615988d8803f02e400a8071003d008e00481770f29007e20c81490201005600a81110052007c0268023029a2062011c029054601cc0148023009a02bc00a801f00fa091c022402381aa1e5c01482a1005203543cb8015003e008c3bf802d0546038a011c0d50f2e0aa406a8797004600a206ac029003e0354026899881ab097c00f406f809a02e40048182808b02540224015803e00540148155000a01bc135818f009a079200ac02901aa055400a80050542017206ac0150052007c12f818a802b03540148155003e005412380f681ab007c01480d50546097c08740f7800a06fa00ac01502a9035612f802680eb046c57f401f803e00a414f80f701aa00a400f8119027e01d208cc0d50232007c01480f7042e01d603a8a7481ef007c01480f70232049414f818880eb06ac03a41258222147a08cc02902aa001407b801f0546017207bc0910052007c14f817681ab00a4151801e8123024401440c7835605ba00fc01f015b1f1c02680ad0f81007e01480f7003e02ce46c804d170d007e00f8073854200a202ec06f0f2d008e14580ea803f007c07b8115024a055405980d500e602e404a83c7004604640f1812b0266017406341258052024408a815500e600a404a8009078e08ec1e5879511a6316c08c815705e2083c2518bb51111045601480050f2a00240484111827e085a00fc029003e013405c826301ee2362087c04d00fb162c49e807d03d5031605a80c500a5007e00f80b902ee098c1508864803f2214026801e821b06bc13d41078356052a081c0d10695033e0988129016a014a028c0cf00a104060d780ff83760ba40da816881ef070409f859280b7043c0b8403381a2016c019819b027209fa077c1af036d027e0e085948047025401180730796046404f403b837a00ec07840dd871a07b2066c16d0a99032e0d08590818f014c0a780cc818b06c406240698b22164c27e811b00d10316067827c818306b40db40b1838a025450b40ab812a032a011c0950045027e0f380f08123013405c4085855202e2040c245106501e6426828d017101962e98064801f1d8c007405b807200ca028c033024a09fa014c01f10c9008e03983c6803f041c4018091001f041c4018197055a007c0aa816701ee1d5401480230c66239c4a68443094228bc252890709d613c41788577028604342cb82b5058e1054060878501022fbc08e8239142608bc0ca867d018a003c06e402981ee00a459286df0e121b9433186db122e23dc00f8155038a059c00087550b2e01442c980b10aee050c54b8bdb0a2a26dc03c80550472159c2d0405181ee007c0aa81c503f6) (ReplayFast.packedGroup 5 0x2c00280030052004c09b8019003e00b446c8177017200c400c800b002600140018029026e007c01688d9021205dc00889c1009900b608f81c1013e00cc027401f8016004c0bb80b90552002c0028003007200a2008c0130022001200cc00b002605dc42680b904a600140018029005a002c0098177088602e2009c005004e000c014800b002600dc01e800902ca003412882670032007c20a87c302ce0134093401f80e2011400f819a808b01c4024807c803300f400c8036807b00dc00280030052004c038800b030620cc02382c3008a05ec4e0804d007a0dea026c0050afa0542022c005004e000c0148047002601c40058415008a05ec04d404980a205a2023c84d106600dc02680b4808b03b4068810a806f001400180290026017401b800b000a000c01480450112060c46c804902ce047c04f884d09d608b436282388027002c0238013008e20cc042804d800a000c1228028808f001400180290016011c024816504a220d4007819d03e2054a024c8d91066047c0a082c302e204b4174814b024201240694047909a0a5c00280030052002c22180458172002401cc8d9023e06740248592803f00e400f4027800a00ac0058027008a02e201ec16502bd009e0138291109a00f40058062807b0aa4013c00b004e094441a8191106620d40b2802f93b62f3c0ac402b800600a2013c22511b1005e00280030052005c01387da802f0014001807500510046001804d0051002e002801100ee002a008c011000a000c0138028802300140058017002200bc103803d0172000c014825b11121e540158116807b0a9c008402f800a000c0148259026a00460178005000600a446c8225001613cc00b8889071a00441038b5e802300bc46c83b1000a000c0148259002202e2017c197002e2224458800b000a13cc28a8a0b0db61b9436f88f70c961c241af8183040e150c18d85ac802f005c152802f000a000c0238028805f00140178163001613cc10380c3173500be00280030052096405c82a5002f00bc0028017000600a412e8134805f001400b800300520a9c04080b8802f00140018029002e00bc01bc0370079011e12e80b8807b001400182b3005100de0b28098805f00140018029002e00b446c4017800a000c014801704ba002c00280030052005c03b8258804f00dc01740178632065c05c816b0002001400584f3129e145425080e507260e2436d81fd0d6e23dc48b835f002e017c0538237004e0c2c22c8b7100ae159401e40278d061a1c0fc81cf0b0a117457b400b800a000c0828027001500b60e0808c801702e415280b9054e002a00dc8d300ca22c2005c00b00f2))) (q (q (ReplayFast.packedGroup 4 0x34002800300520094147801704a2007a00bc005000600a400c85cf0022009c00b800b0012003457382fb004a04740b3842301161af43678bed05d6188c55080bd01ea03cc41e815d0e5e1c1c00089070a82080411e8316804f00140018029004e00b4018c24f00d900b60138013000a000c014824f0f2d009e0028003005200641348780804b00140018029003209440058019000a000c014801f0b9e01a200fc0131069006600988d9000a000c014800b005a20cc002800300520064008801f004e24fc4448017023a020c2118005004a22f4057877102ce1af437486230d9e03ec0ae847f013a114402a818c805b067c46940278022007c057800b000a0ec400180290026236443b80171066091405c89c1028e0d8c426822d0472198432f85fb11e2009c01f8af111a6056c0548b2509b2010a013c01f0762004c00b800b000a000c0148833048a02bc05c8363004e10545c4402780220ec400b801f015e0014005800102ce051c57386bd05f6188c3978aa106c62134116898f160208e4330865f0bf623c45788af30455007e4198795000a000c12780288027004c00b800b001200340b380070022108402681b88027002c009811510660d9400cc2450171004e002800307ae2192008c027002205844584011800a000c014801304d2) (ReplayFast.packedGroup 3 0x3e00580030036173c020400d838a0b74426800f06c5001e006800704a22362003c00d048a001c05c400d906a007c00380b900160162004c00900620024001800d00261e32006c24f00131e040048003003220a2004c7810016008c004800b0019007e001882880271e5c0058013012a02940754013801609143bf82910f060b0c0a58013025204c40a0805280330714097807f01e20c8403f81c5010d005e2c58003001622c401082748027019c01d810301d9001e1488006801b09a4074400981261e5a003c00b01c1000e00980050006002c00c80070012003400b88d51816010403580b70289005e00580190012)) (q (ReplayFast.packedGroup 2 0x14015800b0b9e2104009400780160052000c0050056000443b8251104100060058011000a00240038019002e003c0e28245001a02e4116800104a21dc40bc89c1003626d425085ff0db61b94100821111ee245c3318035160600745f78254803700641288b9a8033001c0058017038a004e41985cf005d) (ReplayFast.packedGroup 1 0xc00580050056016c00180050056091405c84430001000e00188290002001c05c804b1066))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2295883 : (runProg 6 (evenMask 217) (s2295883,get4 s2295883 0) p2295883).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2612 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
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
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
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
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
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
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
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
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h28 h30 h44 h50 h52 h58 h64 h66 h73 h92 h113 h188
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u49 := (R u113 Z2488 113)
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u113 Z2932 113) 121)
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u60 := (R (R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s2295883 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4018,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1189,Z2271,Z3352⟩,⟨⟨Z452,Z4106,Z452,Z452⟩,(R (R (R Z1498 u89 89) u94 94) u125 125),(R Z2459 u64 64),Z3642⟩,⟨(R u71 Z733 71),Z1749,Z2793,Z3824⟩,⟨Z924,(R u101 (R u71 Z2000 71) 101),(R u57 Z3111 57),(R Z3943 u27 27)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4036 u27 27),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1221,Z2341,Z3432⟩,⟨⟨Z497,Z4128,Z497,Z497⟩,(R u30 Z1515 30),(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3675⟩,⟨Z775,(R (R Z1842 u44 44) u52 52),Z2829,Z3875⟩,⟨Z1023,Z2058,(R Z3232 u64 64),(R Z3963 u27 27)⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4055,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u92 Z1375 92),Z2369,Z3508⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4146,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,(R Z1574 u27 27),(R Z2645 u123 123),Z3735⟩,⟨Z810,(R u101 Z1891 101),(R (R Z2881 u52 52) u64 64),Z3899⟩,⟨(R u30 Z1090 30),(R Z2142 u58 58),Z3295,Z3981⟩⟩,⟨⟨⟨(R u71 Z361 71),Z4074,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u92 Z1435 92),Z2401,Z3569⟩,⟨Z682,(R u30 Z1609 30),(R u113 (R u101 Z2732 101) 113),Z3780⟩,⟨Z876,(R u101 Z1933 101),(R u57 Z2921 57),Z3921⟩,⟨(R u7 Z1146 7),(R (R Z2222 u105 105) u123 123),Z3315,Z3999⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),Z4023,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97)⟩,Z1196,(R u37 Z2281 37),Z3382⟩,⟨⟨Z456,(R Z4111 u60 60),Z456,Z456⟩,(R u30 Z1503 30),Z2479,Z3653⟩,⟨(R u71 Z746 71),Z1773,(R Z2800 u114 114),Z3828⟩,⟨Z961,Z2025,(R u57 Z3118 57),Z3949⟩⟩,⟨⟨⟨Z158,(R Z4041 u27 27),Z158,Z158⟩,Z1228,Z2348,Z3437⟩,⟨⟨Z538,Z4132,Z538,Z538⟩,(R u30 Z1519 30),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3696⟩,⟨Z787,Z1866,Z2839,Z3879⟩,⟨Z1050,(R u57 Z2070 57),(R Z3236 u64 64),Z3968⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4060,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u92 Z1423 92),Z2373,Z3514⟩,⟨⟨(R Z620 u5 5),Z4151,(R Z620 u5 5),(R Z620 u5 5)⟩,Z1583,Z2690,Z3756⟩,⟨(R Z833 u49 49),(R u101 Z1901 101),(R (R Z2885 u52 52) u64 64),Z3903⟩,⟨Z1106,(R (R Z2167 u105 105) u122 122),Z3300,Z3985⟩⟩,⟨⟨⟨(R u71 Z367 71),Z4078,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u92 Z1439 92),Z2414,Z3604⟩,⟨Z696,(R Z1656 u94 94),(R u113 (R u101 Z2745 101) 113),Z3786⟩,⟨(R u50 Z880 50),(R u101 Z1938 101),(R u57 Z2928 57),Z3926⟩,⟨(R u71 Z1163 71),Z2253,Z3321,Z4003⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4027,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1201,(R u101 Z2317 101),Z3388⟩,⟨⟨Z479,Z4115,Z479,Z479⟩,(R u30 Z1507 30),Z2486,Z3660⟩,⟨Z758,Z1799,Z2808,Z3832⟩,⟨Z973,Z2030,(R (R (R Z3206 u94 94) u122 122) u125 125),Z3955⟩⟩,⟨⟨⟨(R Z188 u66 66),(R Z4046 u27 27),(R Z188 u66 66),(R Z188 u66 66)⟩,(R u57 Z1245 57),Z2358,Z3446⟩,⟨⟨Z547,(R Z4137 u60 60),Z547,Z547⟩,Z1553,(R (R Z2616 u49 49) u52 52),Z3712⟩,⟨Z798,Z1870,Z2855,Z3883⟩,⟨Z1058,Z2117,(R (R Z3259 u123 123) u125 125),Z3972⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4064,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u92 Z1427 92),Z2382,Z3524⟩,⟨⟨Z635,Z4161,Z635,Z635⟩,Z1592,(R Z2695 u114 114),Z3760⟩,⟨(R u65 Z849 65),(R u37 Z1907 37),Z2899,Z3907⟩,⟨(R Z1124 u94 94),(R Z2191 u44 44),Z3304,Z3990⟩⟩,⟨⟨⟨Z386,Z4087,Z386,Z386⟩,(R u92 Z1446 92),Z2432,Z3615⟩,⟨(R Z704 u94 94),Z1712,(R u50 Z2765 50),Z3792⟩,⟨Z892,Z1958,(R u57 Z3013 57),(R Z3933 u60 60)⟩,⟨(R u71 Z1172 71),Z2259,Z3327,Z4008⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4032,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1210,Z2332,Z3424⟩,⟨⟨(R (R Z488 u66 66) u73 73),Z4124,(R (R Z488 u66 66) u73 73),(R (R Z488 u66 66) u73 73)⟩,(R u30 Z1511 30),(R u121 (R u113 Z2532 113) 121),Z3666⟩,⟨Z769,Z1818,Z2815,Z3866⟩,⟨(R (R Z994 u28 28) u52 52),Z2052,Z3211,Z3959⟩⟩,⟨⟨⟨Z287,Z4050,Z287,Z287⟩,(R (R Z1312 u28 28) u58 58),Z2365,Z3500⟩,⟨⟨(R Z567 u28 28),Z4142,(R Z567 u28 28),(R Z567 u28 28)⟩,Z1562,(R u113 Z2623 113),Z3718⟩,⟨Z804,(R u37 Z1876 37),Z2863,Z3895⟩,⟨(R Z1072 u69 69),Z2135,Z3291,(R Z3977 u60 60)⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4069,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u92 Z1431 92),Z2388,Z3563⟩,⟨⟨(R u30 Z664 30),(R Z4165 u60 60),(R u30 Z664 30),(R u30 Z664 30)⟩,Z1598,Z2700,Z3764⟩,⟨Z866,(R u37 Z1911 37),Z2909,Z3913⟩,⟨Z1129,(R Z2218 u105 105),Z3308,Z3995⟩⟩,⟨⟨⟨Z440,Z4099,Z440,Z440⟩,(R (R Z1494 u89 89) u94 94),Z2444,Z3619⟩,⟨(R u7 Z716 7),(R u50 Z1728 50),Z2777,Z3818⟩,⟨(R (R Z914 u66 66) u114 114),(R u37 (R u7 Z1974 7) 37),(R u92 Z3098 92),Z3938⟩,⟨Z1182,Z2264,Z3335,(R Z4014 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4019,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1191,Z2275,Z3359⟩,⟨⟨Z453,Z4107,Z453,Z453⟩,(R (R Z1499 u89 89) u125 125),(R (R Z2460 u44 44) u64 64),Z3644⟩,⟨(R u71 Z739 71),(R (R (R Z1761 u66 66) u97 97) u114 114),Z2794,Z3825⟩,⟨(R Z943 u27 27),Z2011,(R u57 Z3112 57),Z3944⟩⟩,⟨⟨⟨Z141,(R Z4038 u27 27),Z141,Z141⟩,Z1222,Z2342,Z3433⟩,⟨⟨Z500,Z4129,Z500,Z500⟩,(R u30 Z1516 30),(R (R u50 (R Z2564 u49 49) 50) u52 52),Z3689⟩,⟨Z776,(R (R Z1843 u44 44) u52 52),Z2830,Z3876⟩,⟨Z1024,Z2059,(R Z3233 u64 64),Z3964⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4056,(R u71 Z319 71),(R u71 Z319 71)⟩,(R (R Z1393 u89 89) u123 123),Z2370,Z3509⟩,⟨⟨(R u92 Z586 92),Z4148,(R u92 Z586 92),(R u92 Z586 92)⟩,Z1580,Z2678,Z3738⟩,⟨Z811,(R u101 Z1892 101),(R Z2882 u52 52),Z3900⟩,⟨(R u30 Z1091 30),(R (R Z2143 u44 44) u58 58),Z3296,(R Z3982 u27 27)⟩⟩,⟨⟨⟨(R u71 Z363 71),Z4075,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u92 Z1436 92),Z2404,Z3570⟩,⟨Z685,(R (R Z1631 u28 28) u64 64),(R u101 Z2736 101),Z3782⟩,⟨(R u50 Z877 50),(R u101 Z1934 101),(R u57 Z2922 57),Z3922⟩,⟨(R u7 Z1148 7),Z2250,Z3317,(R Z4000 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4024,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1197,Z2299,Z3384⟩,⟨⟨Z459,Z4112,Z459,Z459⟩,(R u30 Z1504 30),Z2482,Z3654⟩,⟨(R u71 Z748 71),Z1787,(R Z2802 u114 114),Z3829⟩,⟨Z964,Z2026,Z3158,Z3950⟩⟩,⟨⟨⟨Z161,(R Z4042 u27 27),Z161,Z161⟩,Z1233,Z2353,Z3439⟩,⟨⟨(R Z540 u73 73),Z4133,(R Z540 u73 73),(R Z540 u73 73)⟩,(R u30 Z1520 30),Z2594,Z3707⟩,⟨Z788,Z1867,Z2843,Z3880⟩,⟨Z1051,(R u57 Z2074 57),Z3245,Z3969⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4061,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u92 Z1424 92),Z2374,Z3515⟩,⟨⟨(R Z623 u5 5),Z4152,(R Z623 u5 5),(R Z623 u5 5)⟩,Z1586,Z2691,Z3757⟩,⟨(R u65 Z840 65),(R u101 (R (R Z1904 u69 69) u97 97) 101),Z2886,Z3904⟩,⟨Z1109,(R (R Z2168 u105 105) u122 122),Z3301,Z3987⟩⟩,⟨⟨⟨(R u71 Z368 71),Z4079,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u92 Z1440 92),Z2418,Z3610⟩,⟨(R Z699 u94 94),(R u37 (R u1 Z1666 1) 37),Z2753,Z3787⟩,⟨(R u50 Z882 50),(R u101 Z1939 101),(R (R u57 (R Z2929 u49 49) 57) u58 58),Z3930⟩,⟨(R u71 Z1167 71),Z2255,Z3322,Z4005⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4029,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1202,(R (R Z2325 u105 105) u125 125),Z3390⟩,⟨⟨Z482,Z4117,Z482,Z482⟩,(R u30 Z1508 30),Z2487,Z3661⟩,⟨Z764,(R Z1813 u97 97),Z2810,Z3833⟩,⟨Z976,Z2031,(R (R (R Z3207 u94 94) u122 122) u125 125),Z3956⟩⟩,⟨⟨⟨(R Z191 u66 66),(R (R Z4047 u27 27) u60 60),(R Z191 u66 66),(R Z191 u66 66)⟩,Z1288,Z2359,Z3452⟩,⟨⟨Z548,Z4138,Z548,Z548⟩,Z1555,(R (R Z2618 u49 49) u52 52),Z3713⟩,⟨Z799,(R u37 Z1873 37),Z2856,Z3884⟩,⟨Z1060,Z2122,(R (R Z3260 u123 123) u125 125),Z3973⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4065,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u92 Z1428 92),Z2383,Z3528⟩,⟨⟨(R (R Z646 u69 69) u73 73),(R Z4162 u60 60),(R (R Z646 u69 69) u73 73),(R (R Z646 u69 69) u73 73)⟩,Z1594,(R Z2696 u114 114),Z3761⟩,⟨(R u113 (R u65 Z853 65) 113),(R u37 Z1908 37),Z2906,Z3908⟩,⟨(R Z1126 u94 94),(R Z2193 u44 44),Z3305,Z3991⟩⟩,⟨⟨⟨(R u1 Z389 1),Z4089,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1447,Z2433,Z3616⟩,⟨(R u7 Z710 7),Z1723,(R u50 Z2766 50),Z3801⟩,⟨Z895,(R u37 (R u7 Z1962 7) 37),Z3095,(R Z3934 u60 60)⟩,⟨(R u71 Z1174 71),Z2260,Z3328,Z4010⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4033,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1212,Z2333,Z3425⟩,⟨⟨(R (R Z490 u66 66) u73 73),Z4125,(R (R Z490 u66 66) u73 73),(R (R Z490 u66 66) u73 73)⟩,(R u30 Z1512 30),(R (R u113 (R Z2537 u97 97) 113) u114 114),Z3668⟩,⟨Z770,Z1825,Z2817,Z3868⟩,⟨(R (R Z995 u28 28) u52 52),Z2054,Z3229,Z3960⟩⟩,⟨⟨⟨Z293,Z4051,Z293,Z293⟩,(R (R (R Z1339 u89 89) u94 94) u122 122),Z2366,Z3501⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4143,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,Z1563,Z2626,Z3719⟩,⟨Z805,(R u37 Z1885 37),Z2869,Z3896⟩,⟨(R Z1075 u69 69),(R (R Z2138 u44 44) u58 58),Z3292,Z3978⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4070,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u92 Z1432 92),Z2389,Z3564⟩,⟨⟨(R u30 Z671 30),(R Z4166 u60 60),(R u30 Z671 30),(R u30 Z671 30)⟩,Z1604,(R u37 Z2703 37),Z3775⟩,⟨(R u50 Z868 50),(R u37 Z1913 37),Z2910,Z3915⟩,⟨(R u7 Z1135 7),(R (R Z2219 u105 105) u123 123),Z3309,(R Z3996 u60 60)⟩⟩,⟨⟨⟨Z443,Z4103,Z443,Z443⟩,(R (R (R Z1495 u89 89) u94 94) u125 125),(R (R Z2456 u44 44) u64 64),Z3620⟩,⟨(R u7 Z722 7),(R u50 Z1729 50),Z2781,Z3820⟩,⟨Z917,(R u101 (R u71 Z1988 71) 101),(R (R Z3099 u122 122) u123 123),Z3939⟩,⟨Z1184,Z2265,Z3337,Z4015⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4020,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1193,Z2276,Z3372⟩,⟨⟨Z454,Z4109,Z454,Z454⟩,(R u30 Z1501 30),(R (R Z2461 u44 44) u64 64),Z3645⟩,⟨(R u71 Z742 71),(R (R (R Z1763 u66 66) u97 97) u114 114),Z2795,Z3826⟩,⟨Z952,Z2022,(R u57 Z3116 57),Z3945⟩⟩,⟨⟨⟨Z155,(R Z4039 u27 27),Z155,Z155⟩,Z1223,Z2343,Z3434⟩,⟨⟨(R Z519 u27 27),Z4130,(R Z519 u27 27),(R Z519 u27 27)⟩,(R u30 Z1517 30),(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3690⟩,⟨Z777,(R (R Z1844 u44 44) u52 52),Z2834,Z3877⟩,⟨(R Z1044 u5 5),Z2061,(R Z3234 u64 64),Z3965⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4057,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u92 Z1421 92),Z2371,Z3510⟩,⟨⟨Z599,Z4149,Z599,Z599⟩,Z1581,Z2681,Z3742⟩,⟨(R u1 Z814 1),(R u101 Z1895 101),(R Z2883 u64 64),Z3901⟩,⟨Z1099,(R (R Z2164 u105 105) u122 122),Z3297,Z3983⟩⟩,⟨⟨⟨(R u71 Z365 71),(R Z4076 u60 60),(R u71 Z365 71),(R u71 Z365 71)⟩,(R u92 Z1437 92),Z2409,Z3601⟩,⟨Z689,(R u92 Z1638 92),(R u113 (R u101 Z2738 101) 113),Z3783⟩,⟨Z878,(R u101 Z1936 101),(R u57 Z2924 57),Z3924⟩,⟨(R u7 Z1149 7),Z2251,Z3318,Z4001⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4025,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1199,(R u101 Z2304 101),Z3385⟩,⟨⟨Z465,Z4113,Z465,Z465⟩,(R u30 Z1505 30),Z2483,Z3656⟩,⟨(R u71 Z749 71),Z1788,Z2806,Z3830⟩,⟨Z966,Z2028,(R (R Z3179 u58 58) u64 64),Z3951⟩⟩,⟨⟨⟨Z164,(R Z4043 u27 27),Z164,Z164⟩,(R u57 Z1242 57),Z2354,Z3443⟩,⟨⟨(R Z541 u73 73),Z4135,(R Z541 u73 73),(R Z541 u73 73)⟩,(R u30 Z1524 30),Z2612,Z3708⟩,⟨Z794,Z1868,Z2850,Z3881⟩,⟨Z1054,(R u57 Z2076 57),Z3247,Z3970⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z4062 u60 60),(R u71 Z330 71),(R u71 Z330 71)⟩,(R u92 Z1425 92),Z2375,Z3519⟩,⟨⟨(R Z625 u5 5),(R Z4159 u60 60),(R Z625 u5 5),(R Z625 u5 5)⟩,Z1590,Z2692,Z3758⟩,⟨(R u65 Z843 65),Z1905,Z2891,(R Z3905 u27 27)⟩,⟨Z1112,Z2170,Z3302,Z3988⟩⟩,⟨⟨⟨(R u71 Z369 71),Z4082,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u92 Z1441 92),Z2420,Z3613⟩,⟨(R Z701 u94 94),(R u37 (R u1 Z1672 1) 37),(R u50 Z2754 50),Z3789⟩,⟨(R u50 Z884 50),(R u101 Z1940 101),(R u57 Z3010 57),Z3931⟩,⟨(R u71 Z1169 71),Z2257,Z3323,Z4006⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4030,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1205,Z2329,Z3410⟩,⟨⟨Z485,Z4119,Z485,Z485⟩,(R u30 Z1509 30),(R u121 (R u113 Z2525 113) 121),Z3663⟩,⟨Z765,(R Z1814 u97 97),Z2811,Z3854⟩,⟨Z982,Z2033,(R (R Z3208 u94 94) u125 125),(R Z3957 u60 60)⟩⟩,⟨⟨⟨(R Z269 u5 5),(R Z4048 u27 27),(R Z269 u5 5),(R Z269 u5 5)⟩,(R u30 Z1293 30),Z2361,Z3458⟩,⟨⟨Z551,Z4139,Z551,Z551⟩,Z1556,(R Z2620 u49 49),Z3715⟩,⟨Z800,(R u37 Z1874 37),Z2859,Z3885⟩,⟨Z1064,Z2124,(R Z3262 u123 123),Z3975⟩⟩,⟨⟨⟨Z334,Z4067,Z334,Z334⟩,(R u92 Z1429 92),Z2385,Z3540⟩,⟨⟨(R (R Z647 u69 69) u73 73),Z4163,(R (R Z647 u69 69) u73 73),(R (R Z647 u69 69) u73 73)⟩,Z1595,(R Z2697 u114 114),Z3762⟩,⟨(R u113 (R u65 Z856 65) 113),(R u37 Z1909 37),Z2907,Z3909⟩,⟨(R Z1127 u94 94),(R Z2195 u44 44),Z3306,Z3992⟩⟩,⟨⟨⟨(R u1 Z398 1),Z4095,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u30 Z1449 30),Z2435,Z3617⟩,⟨(R u7 Z713 7),(R u50 Z1724 50),Z2767,Z3803⟩,⟨Z901,(R u37 (R u7 Z1971 7) 37),(R u92 Z3096 92),Z3935⟩,⟨(R u71 Z1175 71),Z2261,Z3331,Z4012⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4034 u27 27),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1217,Z2335,Z3427⟩,⟨⟨Z493,(R Z4126 u60 60),Z493,Z493⟩,(R u30 Z1513 30),(R u50 Z2560 50),Z3670⟩,⟨Z771,Z1831,Z2821,Z3873⟩,⟨(R (R Z996 u28 28) u52 52),Z2055,Z3230,Z3961⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4053,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R u92 Z1372 92),Z2367,Z3505⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R Z4144 u60 60),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,Z1568,(R u113 Z2632 113),Z3722⟩,⟨Z807,(R u37 (R Z1888 u5 5) 37),Z2875,Z3897⟩,⟨Z1076,(R (R Z2140 u44 44) u58 58),Z3293,Z3979⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4071,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u92 Z1433 92),Z2392,Z3566⟩,⟨⟨Z674,Z4167,Z674,Z674⟩,Z1606,(R Z2722 u49 49),Z3776⟩,⟨(R u50 Z873 50),Z1931,Z2911,Z3918⟩,⟨(R u7 Z1137 7),(R (R Z2220 u105 105) u123 123),Z3310,Z3997⟩⟩,⟨⟨⟨Z444,Z4104,Z444,Z444⟩,(R (R (R Z1496 u89 89) u94 94) u125 125),(R Z2457 u44 44),Z3632⟩,⟨(R u7 Z723 7),(R u50 Z1732 50),Z2783,Z3821⟩,⟨Z918,(R u101 (R u71 Z1997 71) 101),(R u57 Z3106 57),Z3941⟩,⟨Z1186,Z2266,Z3339,Z4016⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4022,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1195,(R u37 Z2278 37),Z3380⟩,⟨⟨Z455,Z4110,Z455,Z455⟩,(R u30 Z1502 30),Z2463,Z3651⟩,⟨(R u71 Z745 71),Z1765,Z2799,Z3827⟩,⟨Z958,Z2023,(R u57 Z3117 57),Z3946⟩⟩,⟨⟨⟨Z156,(R Z4040 u27 27),Z156,Z156⟩,Z1224,Z2346,Z3436⟩,⟨⟨Z529,Z4131,Z529,Z529⟩,(R u30 Z1518 30),(R (R u50 (R Z2566 u49 49) 50) u58 58),Z3692⟩,⟨Z778,Z1865,Z2837,Z3878⟩,⟨(R Z1047 u5 5),(R u57 Z2067 57),(R Z3235 u64 64),Z3966⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4058,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u92 Z1422 92),Z2372,Z3512⟩,⟨⟨Z603,(R Z4150 u60 60),Z603,Z603⟩,Z1582,Z2682,Z3746⟩,⟨(R u1 Z817 1),(R u101 Z1896 101),(R (R Z2884 u52 52) u64 64),Z3902⟩,⟨Z1105,(R (R Z2166 u105 105) u122 122),Z3298,Z3984⟩⟩,⟨⟨⟨(R u71 Z366 71),Z4077,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u92 Z1438 92),Z2411,Z3602⟩,⟨Z693,(R u92 Z1639 92),(R u101 Z2742 101),Z3784⟩,⟨(R u50 Z879 50),(R u101 Z1937 101),(R u57 Z2925 57),Z3925⟩,⟨Z1151,Z2252,Z3319,Z4002⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4026,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1200,(R u101 Z2311 101),Z3386⟩,⟨⟨Z478,Z4114,Z478,Z478⟩,(R u30 Z1506 30),Z2484,Z3658⟩,⟨(R u71 Z751 71),Z1791,Z2807,Z3831⟩,⟨Z970,Z2029,(R (R Z3205 u122 122) u125 125),Z3953⟩⟩,⟨⟨⟨Z187,(R Z4045 u27 27),Z187,Z187⟩,(R u57 Z1244 57),Z2356,Z3445⟩,⟨⟨Z546,Z4136,Z546,Z546⟩,(R u30 Z1525 30),(R (R Z2615 u49 49) u52 52),Z3710⟩,⟨Z796,Z1869,Z2853,Z3882⟩,⟨Z1056,(R u57 Z2080 57),(R (R Z3258 u123 123) u125 125),Z3971⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4063,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u92 Z1426 92),Z2377,Z3521⟩,⟨⟨Z628,Z4160,Z628,Z628⟩,Z1591,Z2693,Z3759⟩,⟨(R u113 (R u65 Z847 65) 113),(R u37 Z1906 37),Z2896,(R Z3906 u27 27)⟩,⟨(R Z1123 u94 94),Z2188,Z3303,Z3989⟩⟩,⟨⟨⟨(R u71 Z370 71),Z4085,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u92 Z1445 92),Z2430,Z3614⟩,⟨(R Z702 u94 94),(R u37 (R u1 Z1677 1) 37),(R u50 Z2764 50),Z3791⟩,⟨Z891,(R u101 Z1941 101),(R u57 Z3011 57),Z3932⟩,⟨(R u71 Z1171 71),Z2258,Z3324,Z4007⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4031 u60 60),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1209,Z2330,Z3413⟩,⟨⟨(R (R Z487 u66 66) u73 73),Z4123,(R (R Z487 u66 66) u73 73),(R (R Z487 u66 66) u73 73)⟩,(R u30 Z1510 30),(R u121 (R u113 Z2529 113) 121),Z3665⟩,⟨Z768,(R Z1817 u97 97),Z2813,Z3861⟩,⟨(R (R Z992 u28 28) u52 52),Z2034,(R (R (R Z3209 u94 94) u122 122) u125 125),Z3958⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z4049 u27 27),(R Z270 u5 5),(R Z270 u5 5)⟩,(R u30 Z1305 30),Z2362,Z3486⟩,⟨⟨Z557,Z4140,Z557,Z557⟩,Z1557,(R u113 Z2621 113),Z3716⟩,⟨Z803,(R u37 Z1875 37),Z2862,Z3886⟩,⟨Z1067,Z2126,(R (R Z3263 u123 123) u125 125),Z3976⟩⟩,⟨⟨⟨(R u7 Z338 7),Z4068,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u92 Z1430 92),Z2386,Z3550⟩,⟨⟨Z652,Z4164,Z652,Z652⟩,Z1597,(R Z2699 u114 114),Z3763⟩,⟨Z864,(R u37 Z1910 37),Z2908,Z3910⟩,⟨(R Z1128 u94 94),(R (R Z2217 u105 105) u123 123),Z3307,Z3994⟩⟩,⟨⟨⟨Z410,(R Z4097 u60 60),Z410,Z410⟩,Z1487,Z2437,Z3618⟩,⟨(R u7 Z714 7),(R u50 Z1726 50),(R u50 Z2771 50),Z3816⟩,⟨(R (R Z913 u66 66) u114 114),(R u37 (R u7 Z1973 7) 37),(R u92 Z3097 92),Z3936⟩,⟨Z1177,Z2263,Z3333,Z4013⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4035 u27 27),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1220,Z2340,Z3430⟩,⟨⟨Z494,(R Z4127 u60 60),Z494,Z494⟩,(R u30 Z1514 30),(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3672⟩,⟨Z774,(R (R Z1839 u44 44) u52 52),Z2824,Z3874⟩,⟨Z1019,Z2057,Z3231,Z3962⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4054,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u92 Z1373 92),Z2368,Z3506⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4145,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,Z1569,(R u113 Z2633 113),Z3724⟩,⟨Z809,(R u101 Z1889 101),(R (R Z2880 u52 52) u64 64),Z3898⟩,⟨(R u30 Z1087 30),(R (R Z2141 u44 44) u58 58),Z3294,Z3980⟩⟩,⟨⟨⟨(R u7 Z344 7),Z4072,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u92 Z1434 92),Z2394,Z3568⟩,⟨Z679,(R u30 Z1608 30),(R u101 Z2729 101),Z3778⟩,⟨Z875,(R u101 Z1932 101),(R u57 Z2919 57),Z3920⟩,⟨(R u7 Z1139 7),(R Z2221 u123 123),Z3314,Z3998⟩⟩,⟨⟨⟨Z451,Z4105,Z451,Z451⟩,(R (R Z1497 u94 94) u125 125),(R (R Z2458 u44 44) u64 64),Z3635⟩,⟨(R u7 Z725 7),Z1734,Z2788,Z3823⟩,⟨Z921,(R u101 (R u71 Z1999 71) 101),(R u57 Z3110 57),Z3942⟩,⟨Z1187,Z2269,Z3351,(R Z4017 u27 27)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2295883 ok2295883)
