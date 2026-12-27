import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2472505 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 15435874371) (lf 155653) (lf 155653)) (lf 100617059360931) (lf 1843419) (lf 3408153)) (node (lf 24740957888517) (lf 97318390276241) (lf 128108474179749) (lf 3473761)) (node (lf 10537312389) (lf 1728707) (lf 139104127639725) (lf 548871)) (node (lf 53328528744465) (lf 1941709) (lf 136905708339384) (lf 125355600674856))) (node (node (node (lf 1409359877) (lf 15033172047) (lf 1409359877) (lf 1409359877)) (lf 1333091880732491784) (lf 1135030266031079580) (lf 3309863)) (node (lf 927837191354318982) (lf 103366241058964) (lf 9076870068535266394278) (lf 3359083)) (node (lf 7895918115861830975622) (lf 56630687899719) (lf 7315529777) (lf 16643981319)) (node (lf 15235063971) (lf 5436416017) (lf 208915598884972) (lf 136350985551916))) (node (node (node (lf 1105927) (lf 126458870415456) (lf 1105927) (lf 1105927)) (lf 129204227498147) (lf 1585320401457250336) (lf 3506485)) (node (lf 14027202705) (lf 136901614297241) (lf 1049465172316979368) (lf 3506553)) (node (lf 828750302635278472) (lf 12101460473106039095304) (lf 2056439) (lf 123155503644696)) (node (lf 29140078338053) (lf 1613973) (lf 17249042680) (lf 1491011))) (node (node (lf 40134926082057) (lf 8707709974640019669132) (lf 106993846205060452603936802) (lf 3457353)) (node (lf 29138736029701) (lf 103916399599773) (lf 7315742821) (lf 3506559)) (node (lf 10537361557) (lf 1679555) (lf 16712130743) (lf 123155772080156)) (node (lf 125905424130181) (lf 66526963769431) (lf 3227913) (lf 14362820694)))) (node (node (node (node (lf 9518817198302440767492) (lf 16912449603) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8486285992611741450374) (lf 1794205) (lf 3522841)) (node (lf 95117487743109) (lf 1482805) (lf 1062975421309026468) (lf 3309923)) (node (lf 1237015) (lf 55530236715013) (lf 139104127393965) (lf 13422878792)) (node (lf 88521357631641) (lf 778319) (lf 8389615723) (lf 98967589650476))) (node (node (node (lf 2483134469) (lf 15435874383) (lf 2483134469) (lf 2483134469)) (lf 6789194545579406164104) (lf 6510338135) (lf 3424553)) (node (lf 3288473609) (lf 135801968320663) (lf 9076870067985174806694) (lf 3441009)) (node (lf 10330320810210796666888) (lf 7896134315035445444742) (lf 202317522141232) (lf 85772107743256)) (node (lf 1017906985415508131) (lf 123709085524113) (lf 17249050875) (lf 12080144436))) (node (node (node (lf 581639) (lf 136354743648356) (lf 581639) (lf 581639)) (lf 1053937981860438178) (lf 141302345490641) (lf 3408193)) (node (lf 3422740499) (lf 136901614182553) (lf 7315742763) (lf 3375485)) (node (lf 102815008792731) (lf 128106595147913) (lf 2056403) (lf 138548666662936)) (node (lf 88255274378863047984037892) (lf 103367511432038939215151174) (lf 3195139) (lf 1695926))) (node (node (lf 92918464454789) (lf 16040452263) (lf 15772475619) (lf 3342667)) (node (lf 99516071190675) (lf 139100905971885) (lf 59930565189677) (lf 10469212167)) (node (lf 10805829783) (lf 1794243) (lf 2039929) (lf 138548935098396)) (node (lf 125906229436549) (lf 66526426882073) (lf 3211535) (lf 16644522104)))) (node (node (node (node (lf 1597573) (lf 117661166649416) (lf 1597573) (lf 1597573)) (lf 22542605918217) (lf 1843357) (lf 3391773)) (node (lf 647185) (lf 169328347742228) (lf 13208400242012121219142) (lf 3457381)) (node (lf 87421443301523) (lf 112713432342661) (lf 1957999) (lf 14362001415)) (node (lf 123705863905425) (lf 1827023) (lf 16980599019) (lf 13087637548))) (node (node (node (lf 4630814725) (lf 16912449615) (lf 4630814725) (lf 4630814725)) (lf 8560118009301034123400) (lf 1008928926708908190) (lf 3195179)) (node (lf 5436219409) (lf 1107986675685179542) (lf 136904835915977) (lf 3539313)) (node (lf 10330573015638421438472) (lf 44535120453701) (lf 974899) (lf 12215058456)) (node (lf 55528088969251) (lf 5839151123) (lf 1153060609606910140) (lf 13893009460))) (node (node (node (lf 1630343) (lf 138555109113976) (lf 1630343) (lf 1630343)) (lf 11068532859376786292772) (lf 141302345375905) (lf 3522881)) (node (lf 14161240211) (lf 103366643761306) (lf 16846266603) (lf 3473789)) (node (lf 120409073868947) (lf 1044949476249747592) (lf 991351) (lf 12215091228)) (node (lf 99517413499043) (lf 103367511432038389123694614) (lf 3350935) (lf 15436529766))) (node (node (lf 92919001391241) (lf 3288703017) (lf 1876069) (lf 3359063)) (node (lf 12147925139) (lf 401441) (lf 8389501005) (lf 11543085063)) (node (lf 14966579351) (lf 5436448837) (lf 206716307161176) (lf 12483625000)) (node (lf 56627600613411) (lf 66526426767385) (lf 3326223) (lf 1695811)))) (node (node (node (node (lf 1597587) (lf 136352864600136) (lf 1597587) (lf 1597587)) (lf 1333091880732508196) (lf 2072781) (lf 3277089)) (node (lf 1695889) (lf 103915996881045) (lf 128108608643239) (lf 3424615)) (node (lf 118209782161559) (lf 15369609413) (lf 7449960551) (lf 15301640199)) (node (lf 2617548835) (lf 5436448841) (lf 16846119099) (lf 117659287601196))) (node (node (node (lf 13221601413) (lf 126458199326806) (lf 13221601413) (lf 13221601413)) (lf 163834346430498) (lf 53332689952801) (lf 3375413)) (node (lf 11879456905) (lf 101717107974297) (lf 136904835899561) (lf 3408249)) (node (lf 6789122479188201341064) (lf 44535120437257) (lf 811091) (lf 109961363914776)) (node (lf 24741763391493) (lf 14698602707) (lf 974943) (lf 126455917625396))) (node (node (lf 40134925950981) (lf 130304812884133) (lf 7181475939) (lf 3293509)) (node (lf 29138736029715) (lf 137451504222362) (lf 16040943787) (lf 3383707)) (node (lf 1279039888305635348) (lf 745551) (lf 974935) (lf 109961632350236)) (node (lf 95119098552453) (lf 1108003719927611542) (lf 3514795) (lf 1597626))) (node (node (lf 6198790635083801870468) (lf 401449) (lf 1603340847750594628) (lf 3318163)) (node (lf 99516071190661) (lf 680003) (lf 68726792429613) (lf 1490951)) (node (lf 2214830097) (lf 1712333) (lf 141303956185273) (lf 11274936360)) (node (lf 100616656707747) (lf 1794203) (lf 3211543) (lf 15033172035))))) (node (node (node (node (node (lf 286725) (lf 15436636262) (lf 286725) (lf 286725)) (lf 127005875298467) (lf 16980386011) (lf 3424537)) (node (lf 9887797112474236461060) (lf 97318457376912) (lf 1062977070778040516) (lf 3490145)) (node (lf 12147990677) (lf 1859779) (lf 139104127590605) (lf 1105987)) (node (lf 6509830169) (lf 1695823) (lf 140754200363192) (lf 126455112319016))) (node (node (node (lf 2483101701) (lf 15034081376) (lf 2483101701) (lf 2483101701)) (lf 128104447402149) (lf 1826911) (lf 3326247)) (node (lf 1187857) (lf 846777897163456660) (lf 8781695141208057757862) (lf 3285391)) (node (lf 1253401) (lf 98530627489893313900199942) (lf 202317522370640) (lf 16644104312)) (node (lf 11476983971) (lf 6510223377) (lf 25502392442) (lf 138550008840236))) (node (node (node (lf 73735) (lf 136354475212896) (lf 73735) (lf 73735)) (lf 129205167038635) (lf 12986944728738332016672) (lf 3522869)) (node (lf 1204243) (lf 101716973658265) (lf 1117020816129196200) (lf 3539321)) (node (lf 828750302635262088) (lf 12101460473106039078920) (lf 2023651) (lf 125354526933016)) (node (lf 55528894341157) (lf 14094467220) (lf 17249042656) (lf 1597622))) (node (node (lf 79791760533807327459983364) (lf 8707709976289488437388) (lf 15504023779) (lf 3490121)) (node (lf 29139004465157) (lf 139100906021037) (lf 8389501035) (lf 3539327)) (node (lf 10805813389) (lf 1925325) (lf 16577781975) (lf 125354795368476)) (node (lf 99517413499013) (lf 53332287348761) (lf 3178765) (lf 15033909344)))) (node (node (node (node (lf 1106053) (lf 16913031292) (lf 1106053) (lf 1106053)) (lf 8486322024707295297670) (lf 16980336797) (lf 3195163)) (node (lf 95118293049477) (lf 169328347856932) (lf 1062977070777794724) (lf 3375461)) (node (lf 47830433718291) (lf 11953832472922519257092) (lf 1135037413930598572) (lf 1695751)) (node (lf 123705863954585) (lf 909391) (lf 8389615707) (lf 12215222316))) (node (node (node (lf 4630618117) (lf 15436734566) (lf 4630618117) (lf 4630618117)) (lf 8560118009301034123428) (lf 6376087639) (lf 3457321)) (node (lf 5435957257) (lf 101167352037526) (lf 136904835916005) (lf 3457393)) (node (lf 10330573015638421454868) (lf 8486430125394151096454) (lf 202317387923504) (lf 92369177608216)) (node (lf 1351717) (lf 1008921229322190992) (lf 17249050861) (lf 13087703092))) (node (node (node (lf 1122439) (lf 138553766936676) (lf 1122439) (lf 1122439)) (lf 1417261) (lf 141302345490593) (lf 3440961)) (node (lf 10134659219) (lf 833265998702641304) (lf 109412288176133265261609002) (lf 3391869)) (node (lf 102814874558611) (lf 1044949476249747652) (lf 1859795) (lf 92369446043676)) (node (lf 95119098552483) (lf 103367511432038939215151126) (lf 3227907) (lf 14362787926))) (node (node (lf 110510650499205) (lf 1450033) (lf 15504007331) (lf 3178833)) (node (lf 10268876947) (lf 139100905971869) (lf 8389501029) (lf 10470088732)) (node (lf 14966595743) (lf 1925315) (lf 206716307161176) (lf 94569274638376)) (node (lf 6641602578041397330052) (lf 66526963769417) (lf 3244303) (lf 16912957564)))) (node (node (node (node (lf 1204359) (lf 123158724870216) (lf 1204359) (lf 1204359)) (lf 26940786663433) (lf 16980385997) (lf 3490077)) (node (lf 148439304372230) (lf 103916265447589) (lf 13208400242012121219110) (lf 3539301)) (node (lf 100615582834835) (lf 15369576645) (lf 7449960551) (lf 14362402902)) (node (lf 725166411895472272) (lf 1958095) (lf 16980599003) (lf 109962706092076))) (node (node (node (lf 10000343173) (lf 16913129596) (lf 10000343173) (lf 10000343173)) (lf 8560118009301034107016) (lf 1004422578034032798) (lf 3244331)) (node (lf 82209907429036952849055752) (lf 1107986675685179542) (lf 136904835915945) (lf 3359091)) (node (lf 84122774184073) (lf 48933703852103) (lf 1007715) (lf 12483493912)) (node (lf 29140078338083) (lf 1761491) (lf 1007727) (lf 117659824472116))) (node (node (lf 1122313) (lf 11068532859376786243596) (lf 1153045214564843680) (lf 3547567)) (node (lf 945840594210685075) (lf 137451571470506) (lf 15906726059) (lf 3506557)) (node (lf 981871590655615122) (lf 1044949476249731208) (lf 8121147495) (lf 12483526684)) (node (lf 125905692565667) (lf 1108007568553951430) (lf 3416479) (lf 16644489336))) (node (node (lf 110511187435657) (lf 3288702993) (lf 59930162520133) (lf 3408215)) (node (lf 86321931657349) (lf 21475229728) (lf 8389500973) (lf 11543830572)) (node (lf 1318945) (lf 7315529805) (lf 206716307161176) (lf 11274838056)) (node (lf 1324080283297005574) (lf 1827035) (lf 3457297) (lf 1695939)))) (node (node (node (node (lf 1597603) (lf 138551887888456) (lf 1597603) (lf 1597603)) (lf 10920688686960707141640) (lf 1679517) (lf 3178789)) (node (lf 1433759) (lf 103366442524836) (lf 128108608413863) (lf 3457383)) (node (lf 118209782145171) (lf 15369543813) (lf 131407344681134) (lf 15301927012)) (node (lf 2886000675) (lf 6510223437) (lf 1135045110511911098) (lf 123156845821996))) (node (node (node (lf 11074183301) (lf 136353804124246) (lf 11074183301) (lf 11074183301)) (lf 96218878664867) (lf 53332287299617) (lf 3391797)) (node (lf 14026940553) (lf 136901614297269) (lf 128108474212521) (lf 3424633)) (node (lf 720660063086346376) (lf 12101460473106039095364) (lf 811059) (lf 10201194520)) (node (lf 55528357437477) (lf 14430134419) (lf 909407) (lf 136351522422836))) (node (node (lf 22541666230281) (lf 6936768500368374268044) (lf 6778806307) (lf 3227975)) (node (lf 29139004465171) (lf 103916399665325) (lf 15772442795) (lf 3408255)) (node (lf 1279039888305635340) (lf 876623) (lf 7986798679) (lf 10469629980)) (node (lf 125905692598437) (lf 1108007568553853078) (lf 3547567) (lf 13423296584))) (node (node (lf 7379382255801213173892) (lf 3288670225) (lf 1603340847750594596) (lf 3375457)) (node (lf 10268876933) (lf 811075) (lf 59930162339885) (lf 1491079)) (node (lf 53328528777233) (lf 1679557) (lf 140754200477928) (lf 13892911144)) (node (lf 127004935774371) (lf 14967070931) (lf 3227927) (lf 15033983072))))) (node (node (node (node (node (lf 548869) (lf 16643981379) (lf 548869) (lf 548869)) (lf 127005875364007) (lf 15101288605) (lf 3473689)) (node (lf 9887797121270329483268) (lf 3557187619) (lf 1062977070778040484) (lf 3514795)) (node (lf 12147925125) (lf 1613893) (lf 139104127590573) (lf 1597575)) (node (lf 6509830161) (lf 663631) (lf 2056315) (lf 136350717116456))) (node (node (node (lf 4630585349) (lf 15301640271) (lf 4630585349) (lf 4630585349)) (lf 128104447402121) (lf 53332690034775) (lf 3375401)) (node (lf 3288473613) (lf 101717107859607) (lf 9076843046387410583718) (lf 3375473)) (node (lf 18143619751945) (lf 98531217821735768159698950) (lf 202317522370608) (lf 16912449543)) (node (lf 15235080355) (lf 101553310987325458780586000) (lf 25502392428) (lf 12215287860))) (node (node (node (lf 188423) (lf 138553498501216) (lf 188423) (lf 188423)) (lf 102816082649251) (lf 1585320401054597152) (lf 3350935)) (node (lf 1543675923) (lf 136901614280873) (lf 1925227) (lf 3187075)) (node (lf 1269787) (lf 128106595147973) (lf 2023635) (lf 126454038577176)) (node (lf 55528357404677) (lf 1761367) (lf 17249009888) (lf 13423263816))) (node (node (lf 79791760605864921497911300) (lf 11745452199) (lf 15772459235) (lf 3195211)) (node (lf 10182728842672787832836) (lf 139100906021021) (lf 7315742765) (lf 10200743943)) (node (lf 12684894365) (lf 1794255) (lf 16577781943) (lf 126454307012636)) (node (lf 125906229502117) (lf 66526426882121) (lf 3195149) (lf 15302344804)))) (node (node (node (node (lf 1204357) (lf 13422420040) (lf 1204357) (lf 1204357)) (lf 1384489) (lf 1843405) (lf 3244315)) (node (lf 918820095555379332) (lf 169328347856916) (lf 1892455) (lf 3391845)) (node (lf 1252013892092182534) (lf 13758963909) (lf 1135037413930401964) (lf 1105999)) (node (lf 88521223381137) (lf 1712335) (lf 1007723) (lf 12483657772))) (node (node (node (lf 2483200005) (lf 16643981391) (lf 2483200005) (lf 2483200005)) (lf 8560081976655523119240) (lf 123710025195735) (lf 3506473)) (node (lf 3288604689) (lf 135252279746726) (lf 128108608659657) (lf 3482023)) (node (lf 10330573011789929414664) (lf 8486466157489704943750) (lf 1007735) (lf 94568200896536)) (node (lf 24741763391523) (lf 1728595) (lf 17249050813) (lf 109963242962996))) (node (node (node (lf 1237127) (lf 136354877866086) (lf 1237127) (lf 1237127)) (lf 26941055082509) (lf 17248821457) (lf 3473729)) (node (lf 10403094675) (lf 1116994424628641944) (lf 16040960235) (lf 3416479)) (node (lf 120409073885339) (lf 936859236700815496) (lf 137455464104146) (lf 94568469331996)) (node (lf 99517145063587) (lf 103367511405016791359471638) (lf 3252619) (lf 15033876576))) (node (node (lf 92919001325701) (lf 3288703017) (lf 15772442787) (lf 3244369)) (node (lf 99516339626131) (lf 139100905906333) (lf 7315693645) (lf 11274616839)) (node (lf 10671579287) (lf 1925339) (lf 25233924214) (lf 98967321215016)) (node (lf 8412490009117514285188) (lf 53332287234073) (lf 3260687) (lf 13422362691)))) (node (node (node (node (lf 1335431) (lf 125357748158536) (lf 1335431) (lf 1335431)) (lf 26940786647049) (lf 15101173917) (lf 3522845)) (node (lf 1302673) (lf 103916265447573) (lf 13208400238163494748198) (lf 3359079)) (node (lf 118207768879251) (lf 13490495621) (lf 909419) (lf 15033171975)) (node (lf 1008894837821505680) (lf 1712209) (lf 16980598971) (lf 11543371820))) (node (node (node (lf 11074084997) (lf 123159664394326) (lf 11074084997) (lf 11074084997)) (lf 1400875) (lf 1843297) (lf 3391789)) (node (lf 10805715085) (lf 135252212498582) (lf 128108608430249) (lf 3252619)) (node (lf 101715094462613) (lf 44535120453641) (lf 1007699) (lf 10201096216)) (node (lf 55528894275619) (lf 1794259) (lf 1007711) (lf 123157382692916))) (node (node (lf 22541666164741) (lf 130303739125925) (lf 1859683) (lf 3178821)) (node (lf 1220629) (lf 137451571470490) (lf 16040943843) (lf 3539325)) (node (lf 1286173) (lf 647245) (lf 8121147479) (lf 10469531676)) (node (lf 125906229436579) (lf 999917328870719638) (lf 3449251) (lf 16912924796))) (node (node (lf 110512261177481) (lf 401453) (lf 59930162520101) (lf 3424599)) (node (lf 99516339658901) (lf 565315) (lf 7315497005) (lf 12080021511)) (node (lf 2214830105) (lf 5436448781) (lf 25233924184) (lf 13087604776)) (node (lf 1324114368157466630) (lf 1794259) (lf 3178773) (lf 14362001475)))) (node (node (node (node (lf 873787397950718084) (lf 14362001487) (lf 873787397950718084) (lf 873787397950718084)) (lf 1333088032240467976) (lf 2072733) (lf 3211559)) (node (lf 1695903) (lf 103366442524820) (lf 127008828350631) (lf 3506535)) (node (lf 118209782210711) (lf 8412634141899923931268) (lf 131407076245678) (lf 15435874311)) (node (lf 11208532131) (lf 6510223433) (lf 2072701) (lf 125355869110316))) (node (node (node (lf 13221798021) (lf 138552827412566) (lf 13221798021) (lf 13221798021)) (lf 102816082665643) (lf 1585320401457315920) (lf 3424565)) (node (lf 11879587985) (lf 101717107875993) (lf 136904835670185) (lf 3449251)) (node (lf 828750302635278484) (lf 12101424440460528091144) (lf 679987) (lf 13892780056)) (node (lf 29139809902597) (lf 1728709) (lf 1720442135784570974) (lf 138550545711156))) (node (node (lf 40133852274697) (lf 8707709976289488486564) (lf 7181492323) (lf 3342663)) (node (lf 15944596496389) (lf 103916399665309) (lf 9224444023324234498218) (lf 3441023)) (node (lf 1279039888305586188) (lf 12175328519692063703106) (lf 16712130791) (lf 13892812828)) (node (lf 99517145063557) (lf 9076798001593970114710) (lf 3383707) (lf 1523791))) (node (node (lf 7379454313395251101828) (lf 401425) (lf 1603336999258325028) (lf 3408225)) (node (lf 12147957909) (lf 1614019) (lf 139104127639781) (lf 1523719)) (node (lf 6509830173) (lf 15906480325) (lf 1153058410315186360) (lf 117659019165736)) (node (lf 100617059377319) (lf 16846151899) (lf 3277079) (lf 15301640259))))) (node (node (node (node (node (lf 286739) (lf 16644595832) (lf 286739) (lf 286739)) (lf 6715398561535624495238) (lf 2072795) (lf 3490073)) (node (lf 86321394720901) (lf 3557187603) (lf 1044961022799544484) (lf 3539297)) (node (lf 6641530511650192507012) (lf 55530505183301) (lf 130307497500845) (lf 13422362631)) (node (lf 10625756950164750401552) (lf 647239) (lf 1024123) (lf 138549740404776))) (node (node (node (lf 1409392645) (lf 15302516836) (lf 1409392645) (lf 1409392645)) (lf 101716168319113) (lf 6510338139) (lf 3408169)) (node (lf 2214731785) (lf 135802102669463) (lf 9076870068535266164902) (lf 3408241)) (node (lf 48930482233353) (lf 127008023060679) (lf 1657385143260282928) (lf 16912539772)) (node (lf 15235113123) (lf 123709085556937) (lf 141304224768237) (lf 12483723316))) (node (node (node (lf 319495) (lf 126459138850916) (lf 319495) (lf 319495)) (lf 129205167022243) (lf 17248821471) (lf 3375425)) (node (lf 5570207763) (lf 136901614280857) (lf 7449976939) (lf 3219847)) (node (lf 155037179535378) (lf 110514274869385) (lf 2056419) (lf 136349643374616)) (node (lf 55528894275589) (lf 52232641372183) (lf 3162371) (lf 1491023))) (node (node (lf 84122371432581) (lf 16040452267) (lf 15369789603) (lf 3244363)) (node (lf 86321931657363) (lf 103915996946589) (lf 68726792478821) (lf 10201653272)) (node (lf 6936696433977169445004) (lf 1925327) (lf 16577650871) (lf 136349911810076)) (node (lf 125905692565637) (lf 48934106505241) (lf 3162383) (lf 15436562534)))) (node (node (node (node (lf 1335429) (lf 13893173320) (lf 1335429) (lf 1335429)) (lf 26940786663461) (lf 2072801) (lf 3277083)) (node (lf 918828892453732493) (lf 1387137825643986964) (lf 61029808136231) (lf 3424613)) (node (lf 1252047976952643590) (lf 125907840344261) (lf 1135037413527748780) (lf 1695879)) (node (lf 123705863938201) (lf 1695943) (lf 1007707) (lf 11543273516))) (node (node (node (lf 4630683653) (lf 16644694136) (lf 4630683653) (lf 4630683653)) (lf 8560118005452542083208) (lf 123710025162911) (lf 3522857)) (node (lf 5436088337) (lf 135252279746710) (lf 128108608659625) (lf 3506545)) (node (lf 10330573015638421454856) (lf 1646665) (lf 974947) (lf 98966247473176)) (node (lf 29139809902627) (lf 6107619411) (lf 16980484285) (lf 12080242740))) (node (node (node (lf 1368199) (lf 138553901154406) (lf 1368199) (lf 1368199)) (lf 11068262641749675245580) (lf 17248821409) (lf 3506497)) (node (lf 10403111059) (lf 1116994424494424216) (lf 15906726115) (lf 3441021)) (node (lf 102815008776339) (lf 1044945627757707400) (lf 2023543) (lf 98966515908636)) (node (lf 125905424130211) (lf 103367511432038939215052822) (lf 3326211) (lf 15302312036))) (node (node (lf 110511187370117) (lf 26941055115281) (lf 8634112179769926238370) (lf 3342673)) (node (lf 10537312403) (lf 1135011022027194524) (lf 7315693613) (lf 11275395112)) (node (lf 14966579355) (lf 1053962173398220994) (lf 206716307161176) (lf 12215189544)) (node (lf 1368103) (lf 66526963769369) (lf 3293455) (lf 13423370312)))) (node (node (node (node (lf 1335443) (lf 126457259802696) (lf 1335443) (lf 1335443)) (lf 10920688686960707141640) (lf 16980385949) (lf 3178785)) (node (lf 1433745) (lf 101716973625493) (lf 13208400242012120989734) (lf 3408231)) (node (lf 100615985504407) (lf 125907571875973) (lf 909415) (lf 15033491552)) (node (lf 1335331) (lf 53331750395977) (lf 16846250171) (lf 13892943916))) (node (node (node (lf 13221568645) (lf 125358687682646) (lf 13221568645) (lf 13221568645)) (lf 163830185680930) (lf 53332690018385) (lf 3522861)) (node (lf 10805715081) (lf 101717107974313) (lf 136904835899593) (lf 3375481)) (node (lf 101715094462601) (lf 48933703852101) (lf 1007667) (lf 13087473688)) (node (lf 29140078370853) (lf 1728659) (lf 974959) (lf 125356405981236))) (node (node (lf 40133852209157) (lf 130304812884139) (lf 6913040483) (lf 3227973)) (node (lf 15944596496403) (lf 1126003273486385306) (lf 16846282987) (lf 3359103)) (node (lf 10477894764999764770828) (lf 876621) (lf 974951) (lf 13087506460)) (node (lf 99517413531813) (lf 1108007568553951382) (lf 3482023) (lf 1523779))) (node (node (lf 110512261243017) (lf 3288670225) (lf 59930162274341) (lf 3490135)) (node (lf 10537345173) (lf 581699) (lf 68726792429645) (lf 12080701492)) (node (lf 53328528777241) (lf 7315497029) (lf 141303956299961) (lf 109962437656616)) (node (lf 96218610196643) (lf 2056411) (lf 3227925) (lf 14362894422)))) (node (node (node (node (lf 1089541) (lf 14362992726) (lf 1089541) (lf 1089541)) (lf 1333091880732508168) (lf 16980222109) (lf 3227943)) (node (lf 1695919) (lf 101167217803412) (lf 9076870068535266394310) (lf 3539303)) (node (lf 6715326495144419672198) (lf 1630279) (lf 7449747505) (lf 15436144742)) (node (lf 11476967587) (lf 53331750363153) (lf 208915598884972) (lf 126455380754476))) (node (node (node (lf 7231862348606289805445) (lf 125359358771296) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 102815948431523) (lf 1585320401457315872) (lf 3473717)) (node (lf 14027071633) (lf 136901614297257) (lf 1117020816129425608) (lf 3473785)) (node (lf 828746454143238280) (lf 12101460469257547055112) (lf 13651140118577370775602) (lf 117657945423896)) (node (lf 55528894308389) (lf 1728661) (lf 141304224751841) (lf 1523894))) (node (node (lf 40134926016521) (lf 8707655931444491223180) (lf 6913024035) (lf 3424585)) (node (lf 29139004497941) (lf 139100906021045) (lf 1941613) (lf 3473791)) (node (lf 10805813403) (lf 1695949) (lf 16712130775) (lf 117658213859356)) (node (lf 125906229469349) (lf 53332287348809) (lf 3178761) (lf 1695930))) (node (node (lf 24740957921293) (lf 97318524526761) (lf 1603340847750348836) (lf 3440993)) (node (lf 99516339626117) (lf 1630403) (lf 130307900350637) (lf 1523847)) (node (lf 2214797329) (lf 13758931085) (lf 140754200477880) (lf 123156577386536)) (node (lf 127005875314855) (lf 14967070875) (lf 3375385) (lf 15302418532))))))
set_option maxRecDepth 524288 in
private def p2472505 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x90612081a894031b5c35b49ff8b7a27f621183d293f7159c08e82ae93f321ec14849f7803e172a4fac11907a926664cc814293e702844f8c04d009e0aaa4f7c2e113db165c4f5c24305a527a639581bf0e8515ce2a9857293cf10ac45d43db87b6024a4f2c51109510f6e2f386c50c2d0f561ea854507b5278e2c385a293c3158c19383da8d47014c09d45ed8d4617b21bcc3790755277e0df879c87ef0fdc1fc82d493bb1f8c21487e092530abc15681171251276e08981388c7b161c31e43f587ea0fcc1e949d9838606dc3c049d7873a14aa4eac463093d274e31e828c929b161c2a886cb8d96168a31ec63d129a168a4e8c109139f108c1eb49cd847e06a246ec3af084a0f222e3c6c50b8e002232bc6b50cad1aee35d86bd0d51178635a85e08ceb10fc46e867487730f641ed83b90861272e43986c88cd321cc312435d8cd20d724e4c2c50b01271e16d82a0938b170c2bf49c3837e08824e0c1ef056926fe15d82ae922304c4441c88305191b2e48886ca91bf0e742ba88df0d7526f6348847a937712f403b834e91cf137c244462b91ce18aa47ac5a1115a14aa474c32109291a4647a86908c0f23a4303460989d61682301c6bd0c05176e2ed8608937309d44cf45e98bd2024a4dbc883026126d619089b388ae12424d8c26d133d26be07e829c935b040c14e49ab896215ea489c9130c55175e2eb862a9353024c33586c50bcd269e0be899e934b067415649a390e20882314c6bd0c5126860f282a0933f24342ba499d82120aba438c8710c51266e08d82b08ccf199c1ae499980a608824cbc27505e5265616082ac932704641574991896e15ea4c7c0610261263608c898b857a0aba4b7c96f0add26260fc82ac930f25bc2ba4985863212220dcc1b90441260603083f112e6260409649838aea04ac4c0c6c112ff1a14303497d862e121a4bdc8710c050986171824304c1177e0c585de92f30fac2ba4977873a0d024bac119056125ce1f8857492e3118c2b18327095a12924a5c55d0962252a4b7c85f051925b623d85330b4125a62a682d9076a25a24b5c2d305a216644b4c16d02a5259e0c188b90b41259642f828a8ce31b64338496387f2054a2fac00901ca171c36285f492c3118c18984ad090d257e0f0831b090d10b621683b907a52576232848292b703ec1e1495980de0c541a749578aa215b24aac119064e0f624a9c45708f5254636385c8929f0cb425a8328929b1af4367494b864e243c2a584a487ff05bc1ff8430929315442b7486f8a6614dc23e886f0515251e3dd81bf109117562ea86bb0add251629b85a2928724fc050894182920b5249fc23d05a524f618984829277145c29149398ace0aba49bc14b11911996332835c926b161c2d0461385b60b522ecc5d90c2524ce0ef829e926308fc16b48f9829223e2497c5170a5124b60fe82aa92570b2425e85828993093c12984c9047121f6076829c8ca30bcc328887d0add22f61f0856e846708c40ce82328d2b22f434a492983fa0282493c5610b01249611f825c9247073c11748fd80a223f2490c85f0ad9247e2318482923b0ba40e882a08d9b141424246118d9a184248dc1ff045d24660eb863b85d20a6a2e9c2910ba618ea48bc861069e0d4418783aa922b145c24949138bae1afa2e9c5d30c920bca488c5d30d7215aa487c3270ac60f62486c6bb0baa242e32582f29213161c27c85a0920f03ac482c3b70785240e47789018d1a15b247fc8d905e523f62c088fb8aba157c19648f9855e23de2a082d491eb1ab436848f38626121a478c1f9056123be22b847c91db007417e82ff069d23ae0fc82aa91d31a1436948e78bae18fa430c38d071e0d4230ac5db0c291a36430868c91cb1a9c471c6cd0d1923860e6829a91bf111446ec5d50cfd232e2a5846711960f0a46dc5d50d7615b246cc65110fa15b2305c6c70c15235e32486358d9a18d246ac0e90539234e28285b091a3217432448cf81d604fa318c6c70c6123362df8582919703ac00e48c9876e034a347c6bd0d1d1f663ec86ff0039231e15d88c58ac215fa461c55d095615ea460c46d0a9922fe2af857e917b1b6435248bb81260d742f486c70cc910861b68420917321e417946838d0a1a0a45bc481078522d61638580916710fc458c6cb0d9a19f2457c3b307b122b643b86a6915719342eb86ab113522a629285bd114f1b5c35248a581e20a7234cc6bd0d31228e0be843e8daf1b6436b48a18b2a153244fc6bd0d75227643986b6823f05b4067811e8bbb177433883ca9137145c2924899885210fa44bc26d112b05d417948938ca216f42ed86e2912307fc156488f8dba223635e867491170ed42a6488987d22042443c28d0c87176c321488587660f4a441c63b0d9a1802359c4df0b41177e0c880a08a7f1acc29f4065812601942f386c50bbd197608182a08be319742e8c0930ba217c2440c1b7051521fe0e1828a90fb176c361487b90d21b3a43cc64910ef1b343654875858215fa439c6d90d2921c635e864a8b9b002404985c90d8e17a22e5c0090b9a172a437c63f10db1ab4348486b8bb61942434c5d50c79219e2d088658ada218e36588618d9a1ae242fc6b910bb1b3431d436b86d6007242dc39b08892166212843e90af215c1f083eb1021215e41a83e5102521561f083ef0e7d214e3e583e10f99) (q (ReplayFast.packedGroup 6 0x19da56ac76501fe2b52570c75101fe1ab2529c56114a52b7e08d83bb121d2b7617380ed05412b6e15d829e95b30e141c38a9b147a0d0244ac27911292b5e3d684b10f71259e136896695ab1d94076869a95a72b0c45d4ad188b229b2567c53909292b360f782ac95971ba43aa88ba9593080c2544ac78bd22b160d785c8958709dc0bf82f29553116c5544ac1904a1ff438c88ba957f09d43b54abd82ea26e255dc05d026106e602a81b8957305fc2e74ab794f204ba55ac46706052ace2338488956308840cc821e95432a842504aaf83ea087a53cca79043d26a64d483a4955b20cc00d801100321b12137c26f04412aae13c8183133d2aa60d8847a954f03b407f87d8954b0a1414381bd0b992a8e4e08218954307bc0d58218843b018410e4a9f886a15a42e24a9d808a010c0974a9b870a0e2c2944a9985d20bac3a64a9786020c0c2a64a95870a0e242214a9380b605fc0984a91886a17124a8c951021d2a3e1c583890b792a2e3bd8a8a951b1b7c2f784909517004400d80190cf12a2652c8528950f187c0fa4a858a2e155c2de4a8389c2116423d4a818a2a1384292430f861e12b424148a98a2e22a253fc559107529f623d821908aa07bc2504a7b91a20a2a53cc1ef14ef042415a4a238022288a4efc1b713bd296e52d83d894eb06dc2e94a738f22173a538c62f0bb629aa537c18305e528ce3d88a3294db06ec23d4a6b8442087c0d581ef053e0ac406a8109025929a6065812094cf060c0ba876094cb1f2400d801100321ab24d5c55f1355298e33885fe94c3238c23d4a5f833a082252ec8e50a49296e08e843107a5296634186ae94af20dc0dd879894ab118c255848494a70aec2c04a51896e1602527c5470a92129415283d8949b12ac2318a3f064e25c424f804f054a0814101890f0a360eec1b584cd062e120a525c2bb0535292624f84a504d2146a523c219044207bc02984a5069e1154182847c911f16f444783c8948b26940f64a4391c61a9c44d4a4188c617ac2f9852b0a52137c2888483093e0c1418f833a947f12c42c04a3d8cbe1aa251dc457092928960088a24947312c42504a218022288251bc427117528d6030822084a709bc03f8252945300445144a338036006400886aa9463074414d4a2f886a170a516c39b117528ae2ae89aa9453006400d8676944f137c2954a25803600643ec4a23803600643444a218036006435a4a1f84e214aa50ec3870be20c9250dc2750a5525ee4bd8130943306ec11049f389c622ea4a7c28104fe27ca4a1c23f039607e40d48543055923f60758113022204e44968071014123ee15582af0a821594169823f0411237e11f8a03003522264f680189017208c1f7873c900f0fdc20d814b0032165c16a47f78fee208a401c7cd07de1cc23ffc01d07de1af23fdc855106a0fa43a047f787c2207a3f9c7f311121ce23f9c3e507e21cfa3f7c7ef0e820fc440947ef87de0fac39c47c387aa0f5c2b1832a8f5711942a64791850a0a1c2e547758b32054416a475789d61e02088c3b70222053c06947378a920f0a38bc74b037e1d8a251c4a30a86129a0a8c15106d1186e11e823f0c8a02820e4c5c70b96186c33384f703911c262b28a188e0b0b844a146f387d6237a375c38f11f9007638b801c8d8b1c9c36246bd8dce1af235ac7230d691ab637d86ac8d571bdc35546a18e261a8234dc71f0d351a2637586888d0b1c6c34246798dde19e233bc6f30ced199638486648db30e3c4a7436f8e1e0dba17fc05105fd1b1e1c788fa865b0e3c1964329871e0ca2195c38f065519163878644864b0e1c1924323870e0c8a192c2f706490c8e17b832286df1c141b7401b80360dba008c01106dd006600c836e803b1fec00e46c59016007235ec73700391ad6403801c8d5b1f0c00e46ab8f560072350c7f700391a6e401801c8d131d5c00e46858ffe007233cc775003919de3c8801c8ccb1fbc00e46458fe600721b4c36900390bfe17f801c86030c0400e436186c2007217ec2fd00390c0e181801c8013191400446238c8a188a049c6790125196633c86588c3f1ad430f45fb8d6a17ea2fbc6b50bed196e35a865a8ca71b1c33245c98d8e17222f2c6c70bc9179e36285e68c5f194c31746378ca618da32fc6bd0cbd198e34286768cc31a1433140b38d5a02ca2f9c6ad0d5517be356869a8bd71ab433044cb8db21a8426544618d121182059c5f30165024e2f780928bcf179c04945cf8bd6024a004c5cf0011286615b889092530af449448cb8606232a032c04300c923f617f88fc942f154c2b642618a0209824a7c2ff129d07d602381f483e7011c0f9410d808a0432230c2fb08c10c2e17a830a80c7010c031432580920c92191c04906450e961c283a4821f01140874379871a0de24dfc561137d23ee17f88fa80fb012c03e4079809601e203dc04b00f50eae1c683aa824301340904209809e0822103c04f040d082e027820a88630e44218431d85fa0c7228dc3930a3514761c9851c88df0c0c2374433872210ca196c2ff06590ca617f832886570bfc19543ff87220ffa08fc04d023d285628b8a1388ae124a2f6c5ed0125254600489510bf128461438285037a172a2e4c5c90011283e0348228941b119c0d44a0b8a7611ea504c11b055d281e2cc82d48a7f1b6429f4a05847e0b4a501c59705a5) (ReplayFast.packedGroup 6 0x1dc43d38221138606ac58087e488ef27ec1dc40838bce178c041443784fa0bca192c3a30b9d0c8e2c68b7e85e309e41794237881e2d3c3f186fd0fae1f742c082370fb612dc25884bd0fca1f9c3b8851704f20bc42148427064606141d18b2f0a510c8e13c85570a2e115c2e785f10cb621cc19186a50d2a2a0451642f1881e2d3c2c082370fb612f43b8827909621f9c2ab8517096e1f9422b87bf086e1f8c37e87d70fba0bc41928a2d0b1a138445443258aae163c2de85ef0dbd0bc620787e305da09e437e87d70fba14a417886a70b7a238c2c6858f16de18ea176c3a3151108de2078b4f0b0210dc3f1839d11ca1f9c25584b30fca1dc413c823705da061402f84430d0e19fc340862f0cbe17cc110834308ee14aa176c40f0fc610dc5a7858111ca1f9c25587e509661dc411b839d05da19f421e42ed8dfa1f742e7840f0fc610dc5a7858111ca1f9c25587e509661dc411b8b730b6e09e41ce885d11c61abc29584ef0f1a0c941768aa7888618b65af868685db103c5a7858111ca1f9c259877109561f943df87e30dfa1f5c0be875305da2a9c3d381bf08fa0a2c1848790864b187c32d853908b611cc23a81f50432189431686710cc21a0c19d834308860c94029806102e60f2c399810902811abe20787e3086e2d3c2c088e50fce12ac3f284b30ee208dc1ce86af0d0610f25b9c279073a1bf43eb87dd16b60bc454486a70d521abc2e788e30cbe1a0c32d844302e6060c0be87330ea62dec1928af70a6616342c788bb09da2df211bc2790dfa1f5c3ee85b50b762d6c35286b10d4e1aa443588e30cbe08dc568c18505e508de1ce85e9143a18c422c8ad109c2132c554823691cb0cbc3df840f169e160421b87e30dfe123419588e508462c7c4ee48e5865e1bfc246832b0aae145c1ce86fd0fae1f7417885bd0b1a163c5448533117623943f284b90ee209e45ad86950d5e0c8434187e10886060c5b94a89830a09f4544844285e31b8436f86830be6110c178852891cb0e7422b84ed060e24ec472847896ff163c45d4b7d860e11e25bdc34100a62dd607b8142943b10a451b8a1d060e0cea5b7c4ed11752dae29c8490886f103c5a78581086e2daa5b4c4690a9900de07d83c3006e04fa21bc7e30f7e2dbc3f385170fc61efc5b787e70aae1bfc37e87d70fba2da43528b75063e0cac5b884b7097a1a643f287710dba115c13c8695150210dc5168b798b1e16f25bac557078a1bf43eb87dd163e108c5ba87db096e12f43f2877108ae09e42948a81074628b42f8858f0d322dde36e85bc96eb0fb45b9cb090e652da63f187bf16de1f9c2ab88730dae2dc458f842316d216f25b8c7e70dfe0c7c1958491096e115c3f24b6f89621f6c1f6873302322c24159c49b05652da6299852d16d12dae3f186fd0fae1f743f0855907be1f6c25b84b1097a1f943f3877108ae145c13c87bf16d61b7c57b858d0b1e28b429486a510e62da25b6c31512b528b61d18a2c96d7145c22b85590bdf17bc5b4cacd09252d9e29e83ca96cb21cc2484b63837e254a520cb4f0afe29045a94883910604aa5b0c55d096615f234ac6950a51290652087be96b70e7429448d191a20a32592c4ef0a4929062b08b5b04f2103c3f18183165e103c3f1818316c2158413c8b2505e61924325885d0c52197c5b187e516ca15ea4bbc39d00c214a4520821f12ee123c3f34b65896e12ac3ed87e7073a0fb40308529043e123c4bb4b6389de1e3417482ed0f4e1d4c0df80df05212c965b084df16492d862b0857b0ac22d6c13c840f0fc6060c5b087db09621f9c597889a96c3060c13c839d165e14aa5afc86b05e52d762b0887496b721d439946958d2a12425acc4910d3a1a6433186dd079214d457b463b88f629b40d581bf0f1a18ec3d34b578fca06ac0db8a550a0a1e325a9cb530ee12d565a8873296a70afc3df4b5185821efa5a7c5610f7d2d3614982ca969712dc2414b4981f603ac3ec4b4781e204143ec4b45821204a25a1c3ed0c092d06190888e964b16c42c88b248c0b060c13c8061073a04c430286030be619fc29485bb08852cfe2df8aee967b0adc4c449ff876627fa592c7df080e2c9259dc17702552ce61628932966f0b1c2bf4b358ac20aec14e85ad0afd2cce2f58680966309e451a4b2f96420bca596c1d303ce0daa438c871043d2cae2e188c29653118c25249a393460bca593c3eb134d2c9620c8a24939312f44e44b2382e6050a590c5f30c992c7e2af8884963b0b14589497b81c2174c179802312f52c561328b149637071c1474b19962e28143624b1782960b5258ac1a304912c4e0eb82db05350cd6323864b0c9a21cc30185f3092204c419a85289623192c44a4ac7837a2b1a587c15d010a17942f445f18be21242586c86b112927464bf86830256274421f45f18be20c8a585c8590ccd037602a80dd02612b462748ad09613159c08c88ae960f091c0d44b0582161732581c0fd138d2c06189848715ff152c1e14afd9172169257dc5bd114e148a456c935115a1492553ca4b053a07445534af195e213e457cc86d0da2168257bc559085216f257ac5a1115a148a579c4eb037e168443d828a95e313e4536426984d2081a577c55f0af52bb625b858295d713cc13888f495d312dc5294ae383ca07a40ea8ae295cf07a433b4ae58abe2942571c74d10fa))) (q (q (ReplayFast.packedGroup 6 0x6d42e54b89837e11fa5c3c0a9015614aa437c86f0b412e1609389570fd12e0e1938b0897032b3c1e44b7f836617325bec199051527ce13e84f113e52dee19083ce947f157451f4b778abe2c7c4578b7382e20fcc2184b71860a2bfa5b7c2e70cb92d8629b85a096af03540944127824e1efa5aac8770c4d2d4e2af8976884b162c46e84250b452b4e25c858095a315141e14a3d8b16168a462c4eb08fd224e2ae84ab0b0119ce13b8ad0884b21dc3394237884a22ea093c127046e231c3d3486f8a6611e211bc2370ee20afc4624237846e1fac2c3812716ba1ccc2b086fd0fae1f7451e82790fb601842bd8af90fca230c3f38517115a13c427188930fc20ecc43786250c72191c1108ab1158606f42e648938aae145c13c83e716821a5456989e711252d4606f8175136f26dc1484b4f85220a2c070879095f313ac0df89c30c4e21744718a7194160a2a51ec1270ac2231415f8771046e1fac51589910fce291c3f248c5824e2312517c561057e12e42be49fd857e2d82458c68f0dbd02fe05f834c90df1b5c43987e70aae08dc3f585870a2e16f45b889fc8dbf1b3c49a4201837e11fc4378af8824f08dc3f58587145e1f6c09382bf05761dc451e87a6824f28bc3ed82370fd6161c36f82010e66049c2b0858111621dc413c8061169e1e9c5388a72969f28bc3ed86df046e1fac45887710b0e28f651e8a738daa168a458c2370fd612cc25c87e711621f9251ec62f0bb621ac36f82010e66049c37e87d70fba09e40308ac316622ac42f481bd160a172406c812c945f15845178a730b0128be51787e3046e1fac1008733057e1dc44f186d510d628f25a0c3af0856156428b8b40965f138c5974b4793e622ec597c5890b412b2628a88ba916722cc2d14a8d8c860a2a544c4b903b608aa520c1ef092d1b7e36f87e0936b13ac47a4977897a160236fc2010e6615844da89770fc6160415f87710dbe28f644a84110ea528461468a110521272e43b85a292ef272c3f289b504021ccc09385610306160415f877104f20bcc325864d0c9e18a432f89770fb60ecc18983c301aa27424bbc5f312ed272e11b87eb09d626d42b0858114a6161c49a82bf0f4e1b3c3b8868f037e282c57949b58af229cc2b086ff136a0cac24d82ac936b08dc2e1890b8ac2290233ec561055d08062b082c104020b042b0858114e61f6c11b87eb0b0e049c37e87d70fba156433e87e70642145c45887e509721dc413c88ad09c613c434a89e7111e16f429c8a8c8d2b017c1d08695147a14a2458c4eb136a272c49a467d8ab20b042b0858114e61f6c11b87eb0b0e049c37e87d70fba12ac25987e50ee213ac13c8935115a23d436486cf0a2a0e841cc86710d1e279c45d83af07920f2c198810908fe181433e469d818a043234ac3210681198e2cf88b10879196e2fd810c8c7706fc10c42b38aae145c4d9420193261f82093c90b0ac2160453981270e661bfc10087e102322c24159832a8403242c2b0858114e61f6c11b87eb0b0e049c39986ff0dfa1f5c3ee83c50ab20ca432d84eb09e2138c27987e50f1a12e425587710fce09e428b83210c76080434a849107421a644f38b768c7718ec1db80eb116d080629c84550ac2242c2c082370fd629cc3ed83c50dfe0ca432d84eb0fca049c39984ab0fce0c8428b84e309e2137c2ac87df0dfa1f5c3ee848906360abc15681090226045c0f787d9092e080434e80a10cc6028c4f383d08cb708dc3f58a890fca12e425587710cb61f9a544c2370fd624d4367868f0d9221cc2c38561136a1f9c259877104f222b447a8511066e11fc23c867d08aa2b224dac5590a2e26d2539c561046e1fac51f84b7097a1f9c3f28771148f13ac32d4a2f846e28ba093c561121608dc3f586ff024e13ac3f28581095612dc19587db07ce0fb43f087e31483111c44249ff85e614ac0bf83a493f7060c17841278ac2242c11b87eb13fe1e9c52989350d921b5436b886b0c5e27ec3b8827905e6049c566821e93ff242c2b082370fd61bf43eb87dd126a1b2445486d70ee216044fdc2370fd6161c37f84bd09661f6c19587e707ce155c28b89ff0fc1242e11b87eb0b0e1f743eb86fd057e1dc415d87a705821ccc472c5a311531b54446c86b0c862b0c44681bd035e17362e68a730519173606c85cc911b0a4414580e114e51b8e2c386088dbf192443b82370d5f278c3f5467d835606fc3d38b4715b5196e13c8517115918ee0e981e70fb118162b28203056917be1ce8442846f1efc20782370bde1f8c15f82bb05821dc43d3873307da181406f841d0ea517be11b840f0fc618ec13c87bf05821ccc0c1890b081e1f8c11b87bf05821ccc0c187db0bde18ec13c83c50dfa1f5c3ee86290d1e1a6432d87e70a2e0bcc323864d0dae17cc29485570a2e0e8c1cd85f10a66117451b85bc8cb7290413c82370aee15e419386af149a291c3f2463b96a608da2f7c2370c761f6c3f0840f13ba17bc32d831f046e1f8c37e87d70fba1efc1608733030619f448546af846e0aec3d382bf0ee206fc5ab467d8306156444683c911ba14d433e85bd0a2a28b4553467d96be1b8a32dc237081e1f8c1f18b548bdf29043f0840f13ba08dc2bc8b510bde18ee13c8b528bdf1f8c399818305e61ccc1f1864b0c9e180c314868308860e541a88053026203543df82bf0576) (ReplayFast.packedGroup 6 0x28de1c48a3696d7156c5b545c785ea171a5a0c58f16812c661708b1895971d6c5654a5b8ace296a4a1c2bd1285293e2b38a4e899b12bc2664bff8aaa22f2507c281141d2ff615f8b94861f118c187499b8ace266a5e3c567178d2fee2af899094531e5c5144a258fbe2892510c82f1441044607581109733013c5cc4b618b2e2d8236cc0510db11b1e02886c6865b0144196432b80a20caa3f4c1270fd12fe60d1820897ef09e410c462b8c560a2a591c6250c8e085c179805316452fd607c8bf383ba0a7a5f8c13d00fb02dc03e4bef8a8612dc4794bed84860b5a5f5c0210be92fa605d807897cf0c4c1e14be5873a0cea562c28d0516038c5624be389be16925f0c401081a006a184c309038e11f2441c3e711052f7e3d68bcb0f65148640a8bcb106d132e29084ca840313ac1004bdd876620ea5edc3ed07be1d1c584883a8eeb005c006877497b30c845b5c67110e62dac1e64bd78a8612125eac1ff0aca198a507c1d9141d2ca62b3816c92bb0c4c25d895c943b040407786aa8cc712bc594465f89fa16c20c0c39d07da161c275859f0cc61b3c36886d30cbe17cc3418523088a14540c08a1c86530144194407b817201ec1174bd383fa0ab25e8c6830bdd2f3e21485ee979b070c27789529797145c4474bc98abe16025e3c3bb02360f72474c39f088503fe22b88e881db1d8c07f80ec978b0edc14f8bc3839a07741804bc192be119420d840900210dee1e1837b06392efe026804f05612986353853314c12ef606582ae959f2b3c1e64bbb8366172a5dcc4f3126905b6067816c976f155c28b84eb0a4a1a945dac2ad10e607bc5094bb382fa1ca25d8c4eb11592ebe16e829c975b0b7c09340ed8d0a03b43b14bab8b2a0b7c16a48b184ea1e62119c4eb116208ca5d4c873056508ce2758952841708cc1054ba78aae2852265ca2d0a3e132a5d2c2df0fd12e160c18b8482db05b40904ba381c2015c0984ba184060ac25cfc24503512e6624d832a845719c42ac842b021a0f4205cc22b017208ba511c5871165133623181e1039e0bfc25244838eba288a068c55d08c612ac2528a49093e080c2cb84cd09b2153452a848305b2034401e8300972b15745acc4b30b01223e190855907be10a45ac85330a72223a5c9c82f09fa140c51044a78ac612d419384a6970b01841f6813096c316542cc8aac9693075414d49658032004408345898f1606dc3b7428f837e0a1c06c828e89cf162427385a0929f25942ba491b88b215c2437c427087d1bfe08988ce8d1b28f43334655928a0a2a308c1c309f22d8414545c78b8e1954185447390c624d222cc68d08f508b643781ab037e1dc422c87e70c2212d4116873300ee1efc15e891a845b049c3f4847311b221bc0df877108b21f9c09387e902ea0bcc13580df0c2212d40d587bf03fe159415a822d0212014c094897f0d8215b222cc86f03861e340df8771038e06d40d58611024e1fa437e87d70fba154c22c87e30ada1b0c43586430c2a1bfc39980df02ea0bcc5c985cc8dff01dc3ef86ff0f7e0af45a4822904fe253c2ef8b9496930af43ef86ff03fa07e42ef8b49028524560bc843688b3049c3f4886f037e1dc40e381b50356184422c86fd0fae1f740be8a170d6e1b0c439886b0c86176c1798b850e6601dc0be81270fd20bcc13585530f7e0af411481ef12292e160be80df07de04c405485cc90df2e144374b95857a045c0a04169828605a409f486f8c220cbc22c86fd0fae0a2c1488285050e038c2e386550a62049c3f4856d0d72238c23e847b06ee0c2a308c1270fd21f6c308886f07d61f8c5c2828b0a6215b435c887717312e1642e86b9170921be43786110dfa1f5c5ca86c30c860a2c1488285050e038c2e58b950d821a0c35c88770dfa1f745cc87e302fa2e762228b9b8162173a5ccc40f128a1faa5cac1270aea1fa2437c1270fd2154409387e90c221bf43eb87dd10de0a2c1488285050e038c2e5856d0d8621ac179892182f2173a437c12712421fa2308c1270fd21f6c22c86ff037e06d4437848d065618445ca81270fd2154c37e87dd0ae21adc439865102ea05e439987bf16121f841908495172f07cc30f85ce8c23049c3f48553172e15c430886b8972f049c3f48b9587ca0fc43f0873316121efa308c1270fd2154c0e381b50dfa1f5c3ee85710d82198430880d501b617245ca80b101520d0c1a0830506421f841d983c2972b1bf43ee85e88c23217430881c7036a0a3414385c90bd22e4e0bc8b0b814a057253bc791171d21be0df87710fb61f9c43780df0fce2c2c3b8486f824e1fa43df81ff0aca21bc399817507e229dc4c14b0b8e6621be3df886583fe159423ac2bd055911ce09385510fd1116e297853b037e25942b6445988b214bc29d81270fd21bf43eb87dd0ada1b0c35f86430be6116c14584750a5609f42e74459872a11cc3f584570fce1164297853b024e1fa437e87d70fba15b436186c10c861a0c22d828d0516037c0df87330ee221943ed84b500ee0d4419387e1081e1f8c0be839b07c22c2a432c1270fd214bc2b686c30c861f5c37e845b0fba0e842e744738a66049c3f488650b4211cc43748658a5e2192437c53b170a1b0c35c864311c621dc145847510dd2e460da81c70f2217245c7c0db0519116e29d845b051a036c07185ca971b0a2c29d847c9717)) (q (ReplayFast.packedGroup 6 0x275425b882b1796203a2c7c38f072227d20c9c9950d3221a410d87b10c8a06f42c7882713aa20ac13c835f06ca0d9c241819310661fc438583830a2e155c3e488ad09c613c4522873d112a037c324828d10ee1e443464a458ac2275441582c1055a160415781ef096e046424b8c6f101d26560c988ab106519160c988330c8a22ae36789e28c8b086c3d8835f06ca0d9c2418279185a1cf43148bf703de1f242b089948b1f086c3d88193106616360df839389d60a0e628865518920a2a0c9c35f06ca0d9c241821b0f6201542df882302fa09e4179864b0c520a0c415855d13aa209c0df863b185a064c3e4428380aa0d7c1b28367090616fc411817d04f20bcc32685f30c8e1b5c3f8870b071e0e4428b8529163e207c57b858d0b1e28b210dca4504360a0c419421b843620ac52282790c8a1c3c1b2836706be0e4c41387df05ba0b6c241879709e622ac44a873d116f03f416388b5053e22dc575c1d503d229661db83008727086c523882a8437291410d879705b61f7a10dca4504362eb4419421b93aa209c0dd84ef04f219141c783930b0e16845788aeb0daa1b3c22a862f0d1e12a424f847f03de12c410d8339101d2916322820d013e29144ea87c90576292c5a4829d03d22962522caf90c8a08343e482bb14960a7401d8a4495f31f2415d8a4b053a03c46394a59841231a243ac51704e2218627988ac8c8b15843e4428385be1f7a02ac0550f62231c3e442078a5629642f741638696218418b80788157068c10340558156145c24687c90ac209e42b4820d06ca027c1b3835f0fd2058c4198b6118e22fe415682c10e7a015429284df0b620b8c1728797090606dc61640558f9215842b487e9013e0834055848d02c620cc6388bf9055a0b0439e823506be2d8413c870b07061ac435386370c5e238c141864500aa2be43cb81b7049e21d4616808295f30b8c2d884df0a0a2d8c413487589ea30aa322c56100b621d439e428384f2270c1108827036e1e5c17188d282c702ac28b827902c62be429441938e7a07bc4ca41638156145c13c8bb1104e1f242b0816307422644407416384f202ac28b88ad09e61e5c5d8882709c613c426f85870aae1f2404c820d013e0a0c3f8870b071e0e0c04e838d072222ec64285bd084e279c411881f117e2f1c16084530c8a064c0b2816304c5321e5428c8593961b6a641cb1f103d2be62c389cb0d4d02ae13c87f10e160e0c41589d5104e320c2c3820109d62be457988f5004a1e4405585ce990720ac4ea8827037e1f2413c836506ce0d7c419841d090630b45ae873c93ab12ac4ea4c8182120f3a438c1ef10e131fe15c829e98fb06dc1484c7b85720a7263cc567132531de2ca87de8c8b079c0e9864490170b7c14e47f78fee202a63ac1e5138d305e0ec8c1698e707440f1864498db0e3c1c883e918d91fde1c7839113ea1fda638c59506ca027c04e82d305b20b940a980cf002e082415a4c6f8642207a636c81f0ace22124eac38f072615744ea4c6b856e0a6a634c2b101961912615c26d036e094243cc87912692a4e5498c2a98cf107c205801a98cb2f2c4bb880e98c3145c63087b50f36318e13a8a5c98c3145c5ef8c6114ba317e62f879898c309d44588c5f97961e4a290c8470a4220fa52ec4ef14ba2f3262ecbcd18b71a3c354889b89de09d444d4c5992ae213262bc7b70f7213ac521ca4312a5315642381bf0f71314e317821e98a318fc434886d0d9e25b2627c4b106a531362b282030c0a04d41564a398aba28e2625c5590f653126367853b0d1e11ea4bac561058225d2543ca870b9d311e2ca82d2939b07ec4e64c4588e6255a621c5171761310642f8290920324044a94c3f86a60d34258832c987b09e43b64c3b8b8615ea4c2c1d30a0e261261cc39d136930de13c877e986b2f2c4274c338efe1ddc3be8bcb0f0524c63c0878704661e0a0b0c1610785237e49882e10836237a618c31502020f0a617c4630b5624f2616c0df02ea174a615cb05025530a61c085b0984f14b42d04c2590ba21dc611c945051910861b184209843101c20c8a64983f0bcc148828b04ee30762e78c1b81c61e42498c2e1029a1664498491392e6244c51a4c198d1e227c23d852f0ad9218e431890885af091c16b4c178116098a60ac46511e50b5e2cb82d69827106c2048a64982316640a682d4981f134c5014ba987de25225a5c1bf039126ce3df85950faa26cc2148b4b0306161445949b396961efc2ca87d5086a1f2c4d987cf0b862fec4a687d2936726cc3e5410f818a043a4d9c7bf0b2a1f545a581830b0a15042a485a311661b2421185b90b7621cc1e9831f064e26cc3e84b4b82461efc2ca87d50b2e16645328547086a200c1f183ed0fa61f2c3e28b77061a0c9c18f83810fa22ea45a587ce975316142d18ba90d9117f62f685fd021d30363a188250ffa1c6442588e50f01302e3218b4e8b372a5c1b583690b35302610182ac980f03d45d74c05837a06bc2e543db87b6061a601c1d103c61b124e6c46b0396273234ac27b0d2923f600988fc92ab159c4aa477580261dd2583c46d160d143e1c783930945142e28583630a1d2d1e13e8b4689970e14265422b875e08aa526c56514992e7654a8b9c980315941564ac987162b22516c385145908de1c48236960b011458249e78712279a47ec2bd11f9) (ReplayFast.packedGroup 6 0xecc00485570a62153c3bc87730dda1dfc1f681810f0e10743a580df02ee20ce4e88641051920ae1d9882b0af60e442e187810b5220be231854c905712cc2558780862320bc413882b179215ec1c883110eed20be3c18817057e25da415c82717920e441528776904f12cc2588776901f1df441c8bfd0f95058e428840f02c514be2988448854b132c19382a489ab16442c98a20854b22bc15284a4885f013c25242158a5e13bc5364009801215442178843042a14b429884110b461d9c36a80df110d120e3ae8848885f155c217871d100220a410a852d11c9112631e828a885f0854004842f095611243ae883e885f085421784490a5a14c4208840d0802168c36a864305160a3444081ab01be1d3452a84ff09051126298844910d20a2c208880e889322ac10a442f842a16742a78c3a874f10443ac431195be0c44258842e86230154193842d0962128c4a584a509aa0134235830300220c441d3834a885f01541938a4f15be013c1018205054a2a5c4f0842f0892028403583508e7b2b3431d42158e7a103c10a881f88221da2407c20d042a1c5a315c5310c56088239ec009108a085430cc41d0ec1085629880df11a22252004c61900120fb421a85590aae08541b6873d076620f43e4c41d0ebd0db61b684070b691cf63f887c9083a20f4427873d103508560c1853101be16e4407828d036e06f4320886912fe1764341864b02ba11041798ac306ea0e1410a8b0f008a04a23e4c7f10eca1d7c3ac873d864e296a0b1c84d10761f4c5ee816310310ff61fe854c8c33154430c882d100a1c843464619824618642ce820d0a5a14c42d18c0d0daa06fc54646198aae186441488010e3a1a3230cc59d086a2caa004c009030614c406f881e8013203c0d781bd037e09e40c187c90aa2208c38585590aae14c4179828d0c96193c06c86030d06186454e8a95088a10fc004839d0736109c39e835d098a143a411c52d0b7222ca40fc7c90519203e0c187f784f21e5a3f8c7d50fbf10743a847c98c821a0c2dc843e8f2f14c453d82f28ebb14b42988af28e7b20f442787d510362934425470b8ece107442846198eaa107440445b58ed2163e20d84091559143e20e84070832120a265c54b02c70c9c442809d87e6296a02ac055105e058c4ab40558c3220cc02a840f1045015602a809c871f12cc2ae82c90b0101561c780551796203c25e87c907230afc493438f871e0e44641426385c6098a0b1c163105e132c04ec82b013a1f22265c163105e015426582bf0f91132e3e486191066058c41785610996163c40f850f0afb16fc2bf450f80aa319441144cb82c620bc2b085170c3220cc35f85f30d821a0c39e84cb0b7e208c2c0818300aa1fc438584b9097a209c40783ed073a17bc294852304fa13842768a368997058c41785610d6e21cc02a838f072228bc2be8827097a0acc407832119050e36175838c82c715a436086830d8621ac35b861910661fc43858a450fbe058c20e840f0eba208c0be82f304ea1e5c1718af10a0a209c3e487f70a1e0b4c222843f10de20ac11a85b508ae132a578c61910660b8c2e285b082c7203c30c883302c61d742078823158b05f43794a458c3231dc419450f80aa12d428741638c32058a516c567131927d60c2843693ab042415548a9945a110a3bdc4df1889015602a877a8a1f01543bd81ff0a1d1ec62a888668e1f145c331c27510c1186e2a988668c331f2430d882b0aae145c02a877b0c32209c2758935188a1b2441788730ac20afc5668a128c33186c41580550ef6186449a86cf113e285c41786458ac2191230cc0550ef6137c279879703b618645eb8383142e198a1c1c5870705198e4178645857e2b4a30cc58700aa1dec25c86188c3701543bd838f03fe159404e8663105e0d7c413409d80aa1dec0ff84b30a1d015604e858700aa186641785510ada0e0e4e586b886cf06ac182847e86cb13c42d2435f89d6311210dc4f30b41027e1568b29055502764198055105e1f2404e8c6d0aea1b0c435836706ca0d7c10d8895013d027602a882f12ae1b0c321886b06ce0d941af8a250b2a186c16982d5043610d413c82f3013a05e404fc4170905027639e836706ca0d7c512820d0fe21c2c1c1809f013a173c2f685e90c32061c0aa8153002e030c067824911f60ae43d88c05158a18b660d82908c370d9c1b2835f144a0154417855104f21fc4385838305be0b9417187b109061e5c0db856d0d8621ac32182f3052222040bc8c1c871b03d463d421b80aa20bc1b3836506be1fdc4118279134e107424140558f920e3c1c88b1f00aa207a0c9c535150902660c182790c5a17ba02ac21b0f62186c39e80550fe21c2c1c180990326208c2df88330b0e22a42cf41938c361cf421483e304f2060c316843e8133064c04c882709d6058e20e88328133186c106838f01320e344ea882b0e1e208c5e5864502c6203a387c21b0f62186c39e80550fe21c2c1c185bf10661a362c388e48c370b042b0819304361ec402a8569041a1c3c04f809d01320d9c2ac868d106616fc2c088230c8a10a413c8827037e1fa41728595162e0b4c15682af162a186c0f78bf9021203cc25884991646203c2a6867107be26561d683ca8d1b086c3d885590582158413c89e30d921b54439862f055a07bc31d882713aa20ac28b8a448c8b)))) (q (q (q (ReplayFast.packedGroup 6 0x322e13b85ce8d3b3014316410d850e036c4b740c98d3a0434064896e991305f4642c2750ca118b6316828a990705f453d4ba18aca2e8263bc69108fd30060ff8c0098e705f45114c7181ce03cc3504c6f8f420b8c3f44c6d836e09b417981850b9e1e4414588690d9e2ee25e8cbd10c9d24de089893698d31e8453ac26d14e931962b282050569234e2e288d298970a7c0ee837a96eb0aec4e248878776046c44380d296d3102420d8a3292e3238414e897105352d6e2c88b6896b303c40828a9696a700246254aa38296034a4f0c4191173004400d88b893830ecc1eb8423087d26ae0798067031a04ea2dcc36f0b7125d627f848880131544004495b8636256a4b8c03b0d6924a618d81e783ce1222491c55910791b360ed86cc922f141c27f8a209173006435e4891831a0282419c17d117224a2415c0110032006c34247f785c616c23cbc40d14411d76053821e8c57122428384ff08022882297c1f91245021e0f08087007d120e033814280e701cc0c68142812b09e45ad4009812a1f4c2db80090e62153c24182c916b1120e2db84830ede14bc25587cf0eba175e20787d48a5f1dbc2db848306922cfc3ea82790eba1f3c3fb852e8b6f155c3e844838ede120c3e684ab0f9e06fc3ae82790b6d120e3b7854f0af61f342e182790b3a120c3e781bf0b6f1fc40be879689070d242a7857b0b86118c093844b8b2a2f021a4c5590f950256004809506921d1c2ab8559057a213441d81ff02320aaa1eac2bd03fe0aaa1a4c54f0b6e120c1a48bfd02320afc5a983910afe0cac1ea844b12ea08940a045b7857e153c1a484830a63046423b8581093712cc25e832a8907002415f8c650966153c2c04349857e153c4488c66812b0d243c280950a62214424d8482842f270410b449b86921e1404a853110a2126c0d582790aae213423185591076153c1d985b70fd222b426f88330911126e00487470ab220ec08c849a8a6300243a38559107604642ab884d0a9e126c0db87a10fd21654171860513da104c411449b84f214c42a7828b0c7e175c551409586921e1424d885110861d7442485591076155c42680090e8e153c04a881913c209e43538c6e89370d242ac883b0aae21342a783b310561fa204ac119064e12b424d83b900de025448b449b92e22b7c10186b486930d24315849b0a9e15644c989aa941331b45e449ab98ce20f43be88930eba20da24dc0090e5631943a48893093518ae1a4800905821cac63287490c56230c24d462b858215e431547f78356295426f85b7115918ae004875d0e86118c13c85590e7e153c1d987330b6e22b42a684df0b32165c50445a78ab21cfa1a4c40f0691126e3ae874286930d245ae800918ca0d242ac873f13561ce43a0872b0a6209e424d89e9051618fc2f98c6e8937002463288c30693169c004854f18d2126c6328c670232160423b84c1069205040b9855705121e0c62a87f6893731a42d3854f18e218ac08c858108ee126c155462b8b4e31a463885590efa20d441b8279037e1e5c315817302fa014c5ba875e98e30024298872b0e8227a413c828b0c7e28fc2f9873918df16dc5ad4c6d9612126c4ba4c698b4e0024449854f18ca319c08c8ae5065611da633c5570ab220e2632c5570e89169e2e1800905821cac13c85590e7e155c3a287410af2153c2d389e90f2e2ece20e8bb28b4f0ecc231854d0b22164c2d38a098632247a36cca090d69128625486d909412f862008be098a313f42444c498812288260ec4191759306e28785b4981b0b9416a4be1881a249c008801905fe22125ebc0110032006c3504bc1876615325d6c0190022006c00e41eb802207aa18cc31b06320dbc594c01900360bf2591c4670a992c3e18c850709152be618a82fc95e330a42038a20951b011c5434a7b84f2267a536c5db021204ba527c04d00a20f62526c1ef0555291613a8a6e93c314b44e549d3902e0f9c41c496593b2277c3b543bd8a960ef4244494b83822dfa494c52d0b45015602a8c66924f01545f048df80aa237a47ec05512c9239602a8bc088ef015423b401180aa004200cc0550031201e02a880691a3015447e401b80aa006a455c05512510ee602a83b88bbf01542ef470580aa1c12050c055014122262318484910f0ffc1eb482380aa0fdc00c801106de2a5a2dcc05513da22240088a968303107428782430e99058e05185ce801315440c08163001214c441185b90519208e06f863d88221d9a2dcc5510c7a2142004c55103021f4c2ab884d00121e140ff85b90a9e0ab22dcc5510302210c3e985591076155c42680090f0a153c2dc81810aa2058c4288183104520ce23183190a9a165c2cc8a208b73210c1f68819096a0a9203dc4af00f5058e20785510302210c2a785570ab216740b185b901be10743b345b983060fb4298828d0b722f44320482b8b2a1534234880f880e1064510407b88c613344af807a862302ec060823084cf099c28d41818a5a14c40c08311081e10443ea882b0ea10c460c080090ede155c2ac880f0fa212cc2a7857b076614c43e68b770b86060c193859d0f8a1fc41f680df106506062ab85590012203c1d9854f06220cbc0c0878306560afc58f88bf07e6111c52d4181801214b42988bfd0302103c20887870e9620ae06f89d283032ff42a785570012156440783111056) (ReplayFast.packedGroup 6 0x1f6a1f9c08907e60ec24b7c11902d50ec64b78119076125be3f58cad0fc10fce04483f302320d1e20e834687e70224246841d02d60d1e3a98cf70fc105ae2b388af07660cac1eb83c307e60d1c218816b0275022615c80890eda33b409a80f701f603ac3a786ab19de25bc3de4cfd90ee278a677c17d19de1ecc678c3e114f533be2ca8567076633bc2a64ced8572022467681190f660f842ba8cf119f732b43de4cf18d821a0c15c87b307c210a420e88a30e9d33b615c808919da1ef450b86b710e633c465687b299e312342b388af07660c7c19582b503de125422b8be70f6d33b615c80890eda12342ca8ced0f660f842ba86c3083a33c4435874f194a1e22676c567110e22bc1d9854d00a20cac1eb83c307e6106418a82fd08da28ca044c08919da035409a80f701f603ac3a5867919ee1df42b383b319de22843c38c250d7215b2677c1a5056933b6044848d19da1d2c67b877d0ace04641d98cef07ae1e1c2118cf98b0e321a677c59519dd33de0be8cf588520f846688bfe99df159c44388af0766014419583d70a9a0f0c186831507e60c0c2368a8a99db022420e896f0f0d32b61f0894c958f02c4221496f93c61a8e367858f913e285a044ca170d861ae4435864310ee022406a813501ee04dc53b828d05221d54374875b050a0a1c0de85c90ce617a209bc48d142e1b0c32180f701aa21ac35b86d70b2a04dc14682910a6e0a1c0db8a8f11d20b8c2c7817d054e0bcc1f082770e221fd4563458f81f603ac5028688826f03542b38291036e04dc0be83cd051a1e54179878f0de20a1c65642a7942e1b0c32182910d6e1b5c439896f0a6e14ec1438a8f134e09dc107849500920bdc56341378b2a1c5c1d987ab0a1d022650b86b910ee1b0c321886b0d6e19c415c81230d46042408c8113022e04dc153858f011229dc3aa86e90ebe10a41f08c1f991a0f2a044c04d142e1b0c321886b0b2a33b41f08857194e1d7c40e87110fea0b8c502893f02fa307c54b80a10356022418a803e99db042450b86c10d061adc3388caf05f210a465483cb114632322c7ca170d7221dc20e858f19d70f8465ac9e31079163e0aa8a170d8618bc32186b70ce2048c17c8beb0b1e33aa5f5c26d036e22041108291050a0a1c0218bea97af134c5eb46a3942e1ae443b86c30c8621ac35b86d719da1a8c53b8769076232d43af4a7782fa0bcc13b89e3106220243928c1f0b9e06f453b869c8763159c50b86b7076222ba351cced142e1b0c435862f0d46190c67788e919e20f843af8cf382fa0bc2678c2e30d821a0c15c8caf085227b4451850e91d3329c3a686f10f2a1e3c1f088e899df12342b383cd0e9a1bc43ca878f02fa22bc1d98c1f06560f0c189896499db10744e7ca17139e163e4f786b910ee278c2c749cf942e1b0c435862f0d46273c67546a384da06dc64a86a3044133ae50b86b70dae1e8c3cc8cb5885232d24e7ca170d8618bc4358567139e085e13681b7192a085c351c1730d45273e50b86b70dae1e8c1d989cf196901562b3805499d331f43c643cd8b2a0f321d8c31f07610f3617181a28763145c2b382b510e62902062c3b1018a0f32673c1cb045209fc14080a08cfb0af433e4ce593ce2a12670c0f301ce3382671c6a119c32f2c3324cdf98c220da66ec1fd0451336e0e681dd00392e6e0798b9a99ab0af44754ccd8b7629041554ccb8b9218740f94b9b81ce0072526c1cd03ba1a8229cc67110e60f2429c8a4d092923e65e58818879f0f3c4a6884e879f15bc35b86710d7221dc0c483cb079e14d46654189929a20f2064c8f90312335c064884f18e61d92064c0450246334c66a856f0d6e1ae4360867110ee1a0c5bd80c90bf62e6c06a896f0a6e14f41e48ccb8642168c40d4b9b8ade1b0434182bd11d63334036813902e62a542218b9b0ca123e62b785418d7221dc357418981ee24dc15e8ccb11d627c41558cc5055e06240a488f90a8204e416c82e100da0dac58a419383260f2a4fbc7f50e2218b40d5822903de07e424986a108be27da66ccbdf0f71335e2b786b70d8219c43418b7b079e228c6584b7b91461d7a4eec9dd0fce15bc35b86710fb62dec3f04cd58ade1b0434188d102e610fa669c74f02fa15ac668c6c1199f1a0c21f4ccd91461a22665c071031a04e2448c189112133265e980a0998f23ac35a4cc593e224b40504cc385ba1fa24c9c0fd05be31ea369c567132510962c3842913c622cc21286d3030a1a0c45d839708791fde2ca87f699830b8c65e4cbf8b2a0b9465ec2d3055a32ee1328bf89973090c26e4cb78a2e025232dc65b0b9d32d62c38a8485f30bdc17c87f508520f220b3c18902cd32ce13681b7192a088464fc0a707b501562ca82e500aa327a0d1c1a3193d32c63b283210eb132be2ba86c30c861ecc388881d0fea1d7c08689a7195b1a746454cab84da269a654c04500920f3a653c75f194a1e62474c17d05e609dc4744ca582fa325202ac2e50b2a0b4c1238054994709cc1794ab38a0a2aca0d1c2b503460b4a650c1bf183d327e15a82d304ca082264ecc7b19370b7c3f14c998b0e10a464bc17d1165325613682f299271ae443b87eb0f1a24243f24c9185720aba4c9c2b91325323e35b856a91d315bc3618643021a1a742e7417b82f623a2646c56f0d86190c29e83b112de0a2c0de81af0be9)) (q (ReplayFast.packedGroup 6 0x18cc3d082e3154b27b453bc5c515e118ce319885d0c6a09b40db88810b9e0a1403f84c8804f1eec3f4815502461074428802713971e84357c41b05c227b462440278e42201441686af00061924325885d0c522faa001c1b704da32540c285e90c62000c36a8bb88007000c3218637004e0a42357c58718da116e4e5864880ab116c044878300aa03ec0758c4d0cf1116e02a80fd00aa0224357845b0ad925be42781491355116e361845b10d6190c07b80fb01d629dc4b746af8ada1abc02a86c310d6190c3d387dd0dfa1f5c07b82a70ea51abe357856c91f72ffc41c46af8d5e015404486b70d861b04338886b0c861a0c07b80fb01d625bc47d8c4d0d5523ee435864301ee25bc47d842907c232a417c8aa502fa2a541534aa581d603ec07b8a77989a1a2247dc8fb0ebd25be38e880110521ee415387648d5f015404483c50ace046407b80fb01d622bc1d982ff0d5e31343f346af914211ac3dc876511f61506361856c82cf04245d0405580aa059c3be8bff0d7221dc1c680551906059e02a80890f06059c2b783eb17061dda0b3c05501121e0c35c88770ee2059c1c6c9e30f0d01562b680550d861ae443588770a821abc15c838d053a1d4c174817d192a1e322a0c6c30c8621ac02a854102fa0bcc13b87dd0dfa1f5c3d3816b0b9d150602a875300aa10742a0405580aa255c15c8c7910161ae436088770d0625bc0be8cb508520f8421f49c185b61e8a4b7c2b918f2202c4b783e1180e25343b4496f8572301c3af4055811201544b7856c93571b544f1496f82fa116c678896e88b71ae443b845b0d7221dc361864310d629da4b7c6c10d061b0c0be88fb0f721ecc2b28119115e270419383eb0f5923ee321886b0292059c474c81d0e221fd415341678aca046415a88af0766127445041498c8621ac38e880110520a9a02ac56d01121adc36186b90ce221dc02a842907c205243b2874f0aca059c3ec88878e9a1a7617189ed0a1d059e32181668293015435b86710d7221dc3618089083a116c091813b0aca0f141f082f9085232a434e8c1f049624dc0a4469d87c210a4321869d02cf059c440810916cd1a764f187a280ab1ae443b808900aa1d943af869d0fb3278c3b4469d8aca0ecc1dccb5b0a1d015635c887707721ecc02a845b93c61ef21dcc089083a1ae443b8cb50d7221dc36185670232221c1a381670293278c0a4421788b611f20a4cc650e4e1e8c46f82e10291059e317886b042d0526362808b135602840a48166868f1ae443b813b93c6213a02ac2e50b2a25042b38119110e01541dc8c6500a202840c6813b00ce181417f408981121f8c0448843068e1dfc34e80fd0f691a7638a87f91042048c50b86c310d6190c31782a70ec232cc5cd88df0f350d1e3f1877f068e1ed415c880b081721141d8c3830ad90d1e38a87f91042048c50b86c30d7221ac321862f10ee0a9c3b08cb30f36278c422840b083e27bc5d642a7826e05ae34e8287171d04de4908c8b05e5022609b87e9026e02240b580d501fa03dc63c87530fc20f843b882a70f4d05ae09b83b1026e12344b78346826f05ac06a80fd01ee03ec0758137105a20143908785154a1eea09bc16b01ee03f4044813718f21a8c1f08ca119191a8e3518cb4868b16642a6413782d603f407580fb01ee035404487d911d223ec0b580d501fa03dc07d80eb01121f6447483e10b2a15d435b86c30ce221ac17c813702fa0a9c64a86ab068a1e2209bc3e1085215d435b86711952048c3a78c1f026d23a62ca877d0f661d7c350817d14ea0d143cc47d98b2a159c08c83b305622efc54b81a5114105ae04488e902d61f6442849cf907610a464347d998f21f6441d416b811231e44748785101605aa474c08918f223a44e7877d191b32b43c349cf98f2273c14e8c0705b632341f0875f0f3232d40be86d510d63252646c5750d721b0443b8683196a10a44518c8c939f31e450b86c30d7221ac3218877139e32841f087b314ee1d7a650ccaf19f6285c35c88770d86190c4358a77191b32b43b449cf942e1ae443b8c7919d631e40c48cfb142e1adc3388c79031210a465482f902aa048c4e78c1f8212307a474c08918f223a4641c41d0efa23ee67b874a91d30224405859518f223a41f0881d0e221fd43d98a170d8621ac321841d194e1d7c17188d302fa328441b48e98112202c20e88e919061d3a474c80b18f232bc67b880b0aea1adc3388c79195e10a465482f90d8618bc321886b0b2a048c5f58c8d11d20f2c171893f021223ea5edc2df053504d65d2829c811302243f4808905721eec3c28721100a20b409a80d501ee03ec0758aa58ece1ad40be8bdb10a2278c36a886b0c860bcc148828d04ee2a925edc7bb01aa29d43d08595068b0b8c5024135811204d408c8344826b022409a834590760d143ec8850804f009c26447d9885233e21a2c08905721e140b5c41d0ece05f417886470c92193c36b885d11c61a0c41d8429091a0cb43dd872102d62f6c40c83451092251c22b8b6305220a2c23e80db01c60a141f9c3770b8d0d16189840707862e4c1de81ab051614dc542416b82fa226209ac48d02d5022615c808907e604d43d3877101aa285c36186b910d6190c43b80f701f603ac3ec8753045a33a41488a7719ee0a9c3f281ab0fc20fac2338ab30a0a12142b388af068a) (ReplayFast.packedGroup 6 0x1dc1bd831902c6042408982a913ba0bf40e78b0682c70324214818882bf151407b83c3065a0af4073813f02d2050c084804d055205940af88f713ba08d461882fd0ad6339c6494111804e0af44f8898b022e04440388cc88223262c08b80f7057a050c0c68cc880e7233c07d82fe806f009c4328027057a01cc2a285670222058c39187bb109a20ec5e5881900ee00dc08981170552145c5b686b519ce318c3d0403780ee0af44678037198d058e20e80730a8a009c0c983e108522ffc360868302c6228c3b2416388520f845ff86b70ce21b5c15e8539064233dc3ac816300ee0af4467803711d61a220c9c111083a01cc2b38545004e0af43d988390ebe05f42b686c310d61f84179826b093201dc0c982a9045206ac2e289011162137c3fb4193857a00dc0c944998ebe05f42b686c310d60bcc36086830c861adc439845708e20af442b8b7b021a16ec24981ef0556044c24c806d02660dea24cc26b0e2227dc5ce411180e6159c196802702222134424883b17962064210c0770469044620e80730ace0cb4013811100ee23e411ac31309760d3a088c56710ae044424c87b28223159c09189490d821a0c088871d105220e440b8765085205ec66b810d0cb504464a486b7057a04442148cf7196214e2088c5670a8a150c15e883710221d7c4ad8b270fc209ac4f8823500e20444089811705521a8405081cf173d044615e88eb198a044435042358a8a256c2b382bd0326044c15486a1039e08a20c9c2bd027e23ac07586a082c704240c94073804e0af4210840b00e61eec3dc87b307c215ac0b186b680e7009c15e8421046a01cc20589f111f621343b3822d0b2a17140b1868b179a24fe3d082e30fee140457848fb865a01dc15e893f10721d9447d842907c205f4360868308860e544c482af069a044c57c493f942e1adc15e8162913b22742b5440b945a009a039c027046a0af44f880f700e622aa11ac027057a27c4195840b083a08d2413c22d0ea5108601382bd13e21074210898d065a209c42488f98ec633dc41b482780ee0af425d852f069e0c5c04488ec8843009c15e89f10656102c11ac2350841126621487bb10ae334a11ac2bd046a23e442642358852215c11a4421857a20ec3d9881110722074388875f10ae2c9c086894904d61adc36186c110e6190c3418b7b0b7622ac15780a300e2044c4fb85ce846b267466b40e78226039c09f415392920c8429c86b680bf317c3cf402780be009c2b082c11389017e013867b00be1dfc0138561058209e42c087b502a612c425b8841107e145c52e87e30f361654660415380be1dfc3da80270ac20b042c08421106a209c449883f0fc6165420e82350f360b8c0a9423584f213bc15782ad022607bc24c863b12d2189c11a86351855054e2b082c102a5209e409877f0ac20b042c088410982145c19087e3104e1e6c474c1b7055a07bc5fb888b8cd2125a413c59505c6141449f8407083214745d6824308ca1372210c0270ac20b04210858080bf009c2b082c10afe017c2e1473d85b6078c0e8837b076e166a02fc02700be19ee07e8b348bbb2b8c52545398ce2320429c405f804e2d7402f85c288ef0eb41e441499096209438c87fd171e1d8a02fc02700be0524093802708ee1df421485610582160441383df0b2a10743a5817d0bde19ec33882ad055e126408489950a990526013805f0eda049c3c180270ac20b042c08477186612dc3c0859502c61a2c5e68cc10ed5017e01384770292017c3d98c3d08521e9c24685610582160456b839d08ee1ecc1ef88930f6e165420e874f02fa17bc34085f3012a14ac28884df09de1e242038419146611a465c405f804e049c01384770292009c20e84770582224c2b085810962017c214859504f2222c2ee817d05e6192c314873c8bbb09e4214875907be0ab415781ef0932042431d854d0c4a0eb42ee488b902a1d8c1ef88e882a70ab415782d50932044c08b888b02a5017e40e87110fea20dc40881bf04f210743af817d05e6268c324805f10ba18b42e741498292049c2b082c10b021ee45ef84b70f6e145c61e859502c61a9429284ef197a0c96171878882c7145c5da4149824e15841608581029212dc65f8561058209e4192871d100220a462a876502fa0bcc2e989a30c920354029885d028605a40b5816303290c9628b8325037e0ab40f78bf70cd2284a192c51704f2209438c87fd064a1d8a0a4cbeb083a0522474c39d02fa2a9a0a4c149102e1c1c40687590fda09e428b832582fa0bcc324864d10ba17cc0b583250a51052621483df17961d940be814911d1301e3b28bcb0eb12fae2b082c11072204413c8517024e02542ca86b110d60bcc0be8cbd05ca1d7a5dbc27918712e9613c8bb691d31a1c2f74421858204642108b99055511de1608c7888431584160840b823211da02ac64310d623a43af4027804e210c02a840b01fa3272044c113055d015601388430816009c42187b50ada1dfc38a87f910421b0c4358643054e1862013c08900aa213401387e9057203f414e8ba5053e159460382db055e0ab4089820504061ad401e8aff0e6e1084124896897371924319c8771771009e02a87850e42201441687bb004e1d9c5c788510c661fa25c7c9e317071b545b3c86b0c860a9a319c7bb02fa0bc4324885d0b2a1c84402882d02d6))) (q (q (ReplayFast.packedGroup 6 0x1404171824304c20974140808c804f000c04b81410592183c1c780270fa2109449583de884b025c2e143df8f9610a43ea85870f8e1f0437c87c507be0c8464b875118261314212460f8b8622fa0a0c027012e1a8a073c0fd0282039c1db80c08bdb301c3af420b8586050407340c1853e077c6254097812e000c01388ee812f000c013820b05920e3c06085e3047a0b2403b84bd13760d4418680968bc703042af8b1f115e05c420384308417009c3e9820b083a1d440be87bf05c61e2c1d5c54110d6265a105c0270fa60eac429820b0fbd0eae01387d3076610743a8820b07d61f145b687bf0b2a0eac07586ad05a6091c61043ab8ea205f41d983c306261f3c2a087510f8e1f0437c886b0c860dd6179827d049b17a42e78b910c59082e0be87d30f8e1f0437c856f021a194436186c10c86185434180b190de11145ce80b10c5a17b42f3860f0bc6051c0ac815b01c60dd412680848183126c37540978756025c060820b06212406277839d143523ee036813e91f3077415148f783f61292477c7a50f7e0b0c16f88e110162fd407486ac8a1307340ee86ac8007009c00187cc831b157c1e1831306562c7c5b983d881eb0f7c1908b808007009c3b78509031a009c00180f50faa1e943a880fd058e05f43df829d05b61e2c467c26d17360bca07ac003031a009c07a468b8aba271207ac7a501ea1efa001c509004e000c37c87c10f8e1f545c78750843721dc10d458991be0b842a483b5076e0c04169841b04860042001c1550a12009c09187bf0faa304c2c385a30b2e1b54435864300060b844f540038f8e1f0437c878b0b122204001816305211426013876f031a009c34581270f4a03f428441818b2a0604169468b8d16009c3e58429083a1d440be82f10c92193c341885d02fa1f1c3e086f902d6173c1d184408d170634345855f01fa0b1c59b85ad05391a2e01387a5004e1a2c0c6485788d6228234bc4b712791a2e20e87510f8e1f0437c855f07662d9c34987bf0d161f3c34b87d116b6308234bc1bf0b2a115c23e830518420f0c07580fb11821ab2345c55f076630842ca87aa831b009c345818d10ae1f4c3ea87cb0f4a214c2c3842901fa15bc64b86b90ea221dc3df82dd05421a5c3e789090f1607440f188070d591a5e3df82dd0542064c1db869690af063401387cb08521f4c4298bff0d821a0c45187de831b063401386a2831b009c0c6876e85531bcc3bb418d804e1f4c013868b083a0ecc3d2875101fa05f41e18305031a1f3c2b686c30d7221ac4718c950f160ba43df8b03055206ac2b188ef0fa1063607e83c302fa0c4c3e283eb13620632345c0270d161a8e3e983b10fa91a5e1e18313129a0fac3e2468b804e1dbc013841d0fa61be43e087c70ea22d9c2a040bd8a2e02f233ec19f0d59196e0a58bed003103d607a82c7175d17ae0e889248a6307540f486b48a3f101c60e4509858e202a0c6c18d0f15064e0ea8192807300e418e4499804e1f32134c4a5093e0674134440b815e0f6a1e7c1e900390aa645082a108aa06ac23e423d847a1f2a131c5050fed08f63e88bcb0f8902b60568ac6844b07a40ea8678832707a4356418d85d226820c4c37b007a0f0a0b1c285050e17d201bc23d17f1009e013803702bf0af40a080b501cd050603b806d009603f414f81cd03be29641bd41118bd61afa073c0fd027e0a7c5fa804d039a2f0c17e83c2817b21cc36b84930a662a1205ac0e9022604fa01bc027006e0af42b080bd004e00dc5fe80e702820af42b08ad3107e21045ae89770b8631843f18943083a02d437f801c816b03ec0b480b481cf009c15e80370ac2039c05ec581044a0ab205ac51708ae03ec0ec8143032a02f405a8a0f007e07bc1828a130d2e238c23c84df04c6049a073c0e7004e00dc5ae8a2d0b860af42b089770222044c08b8b5d024e16544b185ad05a9044615e813f11e203ac07d811082830af42b0853081cf009c0738071004e0af401b856113e219f408b8cc88223338c34d40e7804e0af401b856112ee009c01b82bd0ac227c45168111022e039c569815f014206340a180f30282058c0b2c9890d35058e2b082bd131233820afc56117a5050608b82bd107231c40fc8ce719bd044615e80e7065a158409f88f101e631c434d82fd1376338201bc02710ca00dc4218027028221142c38111145a0cb442b8077046a057c41f4111804e0af44a486b910ee24d40b1807702220464196823509d620fa0b1c84110260cac0648b091069050601b884110861ed40138163145a0cb442b8077046a20fc2b686b911c605020b1c8411086009c15e89490d72238c5168835065a03244098077046a20fc0a0c5c5179a1f8c3cd87f70a1214042038bac822301dc15e813f119e03ec66a801c8193054c19089490d6e032408485bb16d5032635b8873199900de01b8027057a032460088510b0e213451689ce8193009c4328037004e102c08880c907c21a8c41c40c9831210a40a08077019204241e74141831210a40b289490d6e19c436086830d86190c36b82bd028204241e5853d0a6a0a3457b80d5028605cc328851f0885050615e814102e6058a0b2c74f18e61ef20b1ccd11291044601b840b065a009c08883e110ae20f403b82350b0e20dc0afc4eb10cd044601b840b004e04442a280f7078610240af804b00da) (ReplayFast.packedGroup 6 0xa7c0378337108d01be07e829f053a2efc2ce820d00de0cde51f873d03a32c0c156406f81fa0a7c0d58c790b0e167410684c104f213ac5d888f50b4214441ca86cf055e1a3c089847f08f60c1422a8c3f07861cdc03783b5081a1a6c0cf801b03a2142c26e4189816a1d1c3a282790e6a1b942c3859d147e1ce44498743176226d4557851507320e8436486cf0ce21a3c578829f031206ac1d683b3118a1cfc2d383370662279c1e44af1820a03c455986bc8d23115c23e86910b4502260448530941f03f414f808915e102d6507820d160e15142b0851704f203f45d8829f078621240f485310626044c5f880b4960f283c5df80fd160e0a7c0ea81e9055e044c54b82fd0e6d2c1e50780fd10ea1fa428b8279176221243ce82db11ed283e3a38561091a16745078b0697b303e40f4829e96d72dac11040498092011c24a4bcd8aca07fc15a4a138b7e284a55fc7bb18d21e1249cc175112a2afc179403b856e24e42b3829b053a23844f8811b00762a5a0d3c4db034e11ba066c59505be0b4c5d582b7179a0a6c14e88e113e200ec066836a92730adc49c4b5f8d8605d45af4bcd92320adc58a82aa977b075c4e3467d8f7e2eac2ca82df17b6202c169803b019a19f2153cab7054e187c55c4b0d961a1b0a5dac01100362a5a5d7c6d314fd1b3625786cc974b0b94171874c8e7b079439e49a9870a26a2152c56505492e7e16f8c4694bb09c452e409987da02625cec4eb18312ace2b28c0894130b0450449ff83a62aca455ca6f13fd19a6004866888170af445540f58ab603d21b1c385081502f62ab80bc811b0d8c04640e78586039a086c009021920be2b2882e8997159426549858ab62f620a6c2e50299021e00a8ce680d301a4043425d85c6097204bc463012d24de077893681ff156c07f40b5857202d22f5c2db0bd5196e170865a8a3f119c4c24425801215b21ebc56707ad0dfe2ae842484cb103c28f403986fe00e2055c26501551b3623186cc864b0b7c1924b978aca2132335c2870519010e02180470dda09e410f44518b2a21ac179827904ea1dcc3b58b8105c6051416a40858bce19ac28b84510a4a14a41b983a4805700ac0424b9182f20bca5c0c6430c2a18b4146815700521e425bdc5171113137c29246d1895e222221bc285086d149e28b858704ea2ee427986c90daa1b4436b886b0be62a141798527084605cc1ca845296d7010c64f4b3791b61b7259ac517176209e40cc4af5858a1e92570c6630f152b765fe881694270c945094a158e5e0e3c3dc44378f22173455c8436846708340ccc51709d6161c49a823318862bd4364827d070a21cc50a804703322e5a56ac61f03e52b1e42787090fa92abe3048748954f145c19a44138e961dac4b282751859100e3fb84130a02100c5454a6b8ac20aec2be44d385c61e4a1fcc7bf0b2a2eac16985b118520fe42698a6494271e242ca87f7185214042018a328c4f078c4e344058ea20b743c588df1426078c20286ac85a303cc3254037855a32f41688597006e2c52153cab1155d088e32685f30c9618a432488e304f206ec57c84ef0a2229f2079c6030c5229aa033c2790e4e20c440487250aba1f5416082ad11260abc0f782050406212c08b81130c76177c36280a10c4e18a4033885d0c96050c15380f30ed1049e3de82c7024e1f54563822305b62a9a17dc2f505f611e2550c043008e087a52ac55d0956118c5508a5484030bd410087fc8ebb1924313875d05e529e60bf8ac300b6192c301862914f204a24d4c2790442016c03089a8914f2a3c4538a9a9117012402180471116087a202c405082a196e32d85970031284e3a88add15c2271a303c607025524c63b687830a2e1e1c3bc87730dda1d5c3c08931115a24d40e381b504fa269636a86430b9917762b08a4b11ee269456a40ed81da273c3a682dd0bb903b63b1879d05ba237c07688f68cd3284c334863a964b02243624a0f84f2145c3998a0f11592c1e3a48745174a1d0a36cc56713121b62581c2050406177c0f6803502852be613a8b24898313042c04ae9909a2ba440b4af183c6074435a4aeb8ac215f4449884e95c7242427c81bb18ed2b1e07e8ada956b0bdc17d8490954f292c46a8c02941f273c279872c88a30c8428b8b410a52149424883730742117445d422393e215844df82ad166e15f408c811314a6067411186c501f207a401a814308a2177c1028a0e94bb06ec52cc4ef1485286e3b882dd0e9508960ef8224941f07b4260803d187d22ae4f888ab00e206440a149f793821fac174878c93830b7c4e049eb8faa0adc3c349dd8d062a524e7c2db03ca0a6a2fec0450bf927163e786850ac22ef21ebc3bb02360f5a4ddc9e30daa21ac522499d856a15942b38838932f1f344c6c1270b2a0b7c5d5898d05a5265648c87cc931b23dc06685610576292c4f8803b033e2a5a4c5c2b70539246615b8918924b09b450c424998ca092247bc2bb0539214e5a785cf158616e667e864888b709e422d8a6e84bb1404121825c888b12f41c8441f874611120a6c595083e237c2b089ef181a05342dc47df88ca1212011c0a900461732351c4b70916121418b8ab489670c4c2598960898b0c4c15084b395d60f0a24cc0fb11951096259846b11ed009e013849887bf336c151426191aa00720a0c46518a1025e2578486811b)) (q (ReplayFast.packedGroup 6 0x16ec2484037806e019c02a82c9071e12e456986eb0722153c01388cd08421f4425c83910faa12e4569854f0a860e445e4851709721f143e583210cc61e2c0ed848509be24d445686c904d621cc5208a8880ab019c037803700aa06643b780e70012009c0d285bf11861f420d2c0e70012009c2bf87d48333039c004802705822bac44987830e3a20a4400841113c62e0c3b2405580de00dc03380e70012009c207806f006e019c07380550f0e1f54393848d0012009c2b082c114a20cac40d8b090a2e20f419087e9034a1e8c200840d16c2066455641a5801223a202ac06f006e019c07380550ede1bbc00480270ac2145c331876b0ee210042068a8b0b2e06663d584ff076e2cb41de405580de00dc03380e700aa00242bf802680ab039c2b082c114a212341958b090b0e0024013851704f2222c45684e309e20ab40f784110b461b2436a887710e602f402a875d156a279a093c5990035039e07387b911260b043d240e7824e009c0cc876d091a049c3d486f50a2e09e43d285610582294419587ad16121ecc19080e7159a125a073c5170b0e21cc34c86a50dba14942948a8509c613c41d089e680cf019c037803701ce002401381a5109616fc5ae87ce80cf0694037803701ce00240138067081e1f540048027071e0b242b089f10afa213c62e87a30fd22f4c4a185df11a20ccc362406780de00dc07381a50466019c00485d7004d019e004802716ba16fc3c38067109d08ce037803701ce06941198009004e1dbc62e81bf04f2290c3ea878b0fd2137c2df87f684670024013856116ba0b042df878704f2145c5668668834b01bc01b80e7034a08cc3e78009004e15841648989081603ec4e2423380de00dc07381a5071e08cc3e88037071e002401382c90ac2262420580eb01f61a6a119c00904650cce03680fb02850696037803701ce0024013850b034a211c3e7855d0012009c160871b055e0ab408b8113040608142c08684834b1c6c24687cf0ac20b0426085170fd2198c3ce82af055a044c65d833316da1a140d2854d0b2e249a285c06f006e145407385890f06142c2ae86ef0012009c16082af055a045c0898203040a160433c45898b1a039a2c0c5df0142120e07d84828a2b01bc28a80368aff1be43e087c70b0e10442d18b830ea1145607383bf80122cd2199c54b0a9216244b440e78f6e049c01380e703331ef42df8b5d0f49049e2ab8b530f7228243d240e781ce083405a8a1481cf1e942b082c10b0230f462187b915ae28245a987b309d6161c3d787a90dea2ec42d088f50a2a16ec3648399074219c445d83af055e04241e88333079500de03780370e56039c3a481270e6106261718732824f15842228bfd057e15f40c4873881cf00dc39580e70e8612e41c8873081cf00dc39881270e5500de39780370e921cc4207874101ce09e420c8407083a22e439484fd08ca05f4179864b0c9a18a42f986970e720254288851714aa1d12073c40f0e8215843a180e704f21ccc20c8407083a22e43948b5b02fa0efc17981990e5a0b8c4f640e78e8608344f4840f0e821cec39a86e50e8a115c20e872916ce1a4c34f86b116c611f41bb817d04f2145c5d385d3012a07c406d80e30b8d00de106872f0b3a00dc165857f0c76039c39c867b8b8628aa073c57f0b3a2cac2bf80e68c7715fc2b0859d0c7619ec39c873d8b86264233dc57f065e0cac3a286e50e6a1cec3a08b8f0e522f2c39f84090766296a31dc74500122cd43a1457f8b0e1cec39a86e50822168c5c1872888f7161c57984eb0a7626f449a40378e6216742b0857f0b86158439780090b0215fc106873b0e6a1b9439982ad055e07bc23d8743112612dc3a2832b0e72145c387872d12161cfc0b68321006e125c170869f16ce1ca223dc27909d618ec217cb5512690b1e21780d081cf1d043a18587176d01be03780e70e8e0ae43e941998c92238c0dd84ef03322dc423f41998c9a17cc325862904f206ec23d8af904321ce428881ef147104d620d84090cb5039e15d82c70e6101be03787d3026a01bc0cc867b01ce009c2db838f0edd039e07e840f0e4e1e1c5e28b3901cd19ee07e850b12661dba073c5a70286113c49580e68b4f01dc036837a8a171f3c3b780b5071e1f420ccc06f0332074223dc4ef03761924325864d11c618a42f9847f04420ce429541d18cfa1f520ccc13500de06640e888930fa1074607e81d0866f0a7439e829e83a3161c3df87cf0fa213ac14e8279147e168447a82db0f8a1b543c5862f15c60ce450c4199826a01bc07e87bf053a09e428b82db10c21e2a09ac73100df01bc09a819902be1e120ccc13500de06640af867b0f0d06662b08bbf026a01bc2ce858701fa2d7445a829d053e31e445b815f03561e043ab85c30b4202d436787830d1e12c423d873d065211543b58b0313ca198a09ac06f0e8e1cac2b089770e7204d43a48a6b17fa06263a085e30e8a2f2c39f41358ac21cac5698743024f02d45fe8744816b155c0cc406f80de02d4093885101fa04d2093c0b50cf60a2403780b516ba049c2e140b580de1d1c4c687488113041407886bc80df02d40378561172d01be0c4859d041a01bc00185c30afe2eba037c18900de074407e8089053d07465df88b680df2efc0c480b5041a01bc4268a0f01fa074414f406f977e167410680fd053a) (ReplayFast.packedGroup 6 0x1ee4208874f02ea2254323864b0dae180c3148a85156e108c1f38b1f0f6503b62b082bb1126273c27b8acd0576273c01b80ed00c22ba443a879281db11c415d8279043e18a4325889501da21d42ee82dd0ec913de3c1870f0ed50f3e2e18a2e85f71ed43b082bb05ba21f45258b49079d03b615d80ec82cb2d3c60280d9142104de0ba80df16a2244409881bd026d038e07182fb0f0e05943ea82bf0c1e20f4422881b0b8627f461a416581c6059442582fb0f0e13dc0e38725101220c401b84110faa1da45fe8561057e037c42782ad03de2e9c34f886b0c8610dc14644f7806e1f542b082bf17fa213c208876901be0a4431c82ad10e60e660f78ba685f70594071884b103600dc0308167108a060c42581bf04f2268a0b3c1bf006e09e4616881e81c7059c17d87cf01c61e0415f8bfd0c1e22fc195839881c7059401b816705f6205441287fd0e320f14071883f02921fa427b885313be27bc1708c11083620aa27bc3ed03060184320886912fe192c5c2812f158610be06c85fc81c7059417d88250ffa1c642c3841101c61d8a17dc165006e0bec3e286f90f821f1c2c384eb072610bc49a81c7036a269217dc1650b1a0bea24dc90904e61b5460585ce874f06d40e381c30935059e0b28167074e1f3c3c082bf09ee300429044f7857e158441b8815006e2ff4423851709ed0dee1db837a89ef0f9c20882af0ec604240ba80df130a17fc09543a782ca00dc1d384f70f8a0b042c387cb0f9a060c285c429116513de3e285870f8e1f0437c84110ea213ac217893510f6093226ec587151e2084370818313b913061cf88ba874f059c0b282fb874e0bec1c9449b90ba21dc146893509ce28f414381c885f706d40e382fb006d12660048131122217fc29e867110e601541e44449960a173c3c8888285f7161c00484eb016a24d436486d50d9e1b5c321868f151e0bec21785cd0e3a2ff4376442f84fa0e844da416782ca00dc0b38815106e10bc41f844388520262217c815006e0f9c01b8061104a1ff438c842f037a10443b1817501be04c448881378c061e443258136885f01845a8840b88221d8a168ca9d14c632a20b3c58d02cb00dc16881650f7a1f542af83b305760ccc208876902ce1e1c060810501e2262436241678576206c425820d00c2059c260437d98061e8a0b3c27902ea0aec39389a3112a06ac0dd864b14962b6c30189c101aa0414078812902ce166a168c1650faa05943de82d10f0e20f440d884b17fa213c1908517056621cc3528af90f462c743f442d182ca0b443ea433784da268a168c165103600dc41e83e70f7a0aec2b0806104f203cc325889506fa1da20b2c1650f6e0b4419b8781058a183c5e488bf09360e6219bc2d1006e1f3c40a80610abe0aec19984110ec605d444a82790c96268c30186290356087c56d81ef01aa2d1415842d185a21e043e782c5172a211c38d8561167a102c58e8337020a03c42cd440b8e1e1e72168c815006e018441b83e705a21d8c1be87ce85a31f3c2b082bb04f20b4444a43af93da2da2103c4eb04f20e7410343418cea23720d8c44316660d020b2c165036202d43b787a5058a2e543e8438f85ba26b20b2c1b102ca0e3c1d3c777016a2b720b2c0b502ca0ccc3dc8bfd0ed905960b28bfd0eda0aec45f8a530ac20ab45cc8399888e2c7a0b2c3b30ac21e0c19587b9057e22bc08d80c1020a05921c7c1b1006e02d42b0839917fa1db437786ed0efa0aec2ac83e7071e2acc3b58337020a03c433c43998ac2274c3c187b918ce1c7438f8839057e26241c7879f066e0414078869a871f13ac49a86cf0d1e0bec36486710b0e09d433189b50b760e641d089bf159204241d741b183621eb43e2803706660c741d341b1806e06c41c743af875e0f2a1c7c31d019e1e943a881ab03762dbc3c543338ac22dd20d8ca47066600dc030838f019e06c43d786f5041a161c61e84eb11ea24d41d086d5150e314a1c7c56105760e3c0d58adb020a03c408182ad0d12080c3b2438f819e00da1bec2bb198626b2199c037063b13ac43c889485930ecc04ec09d163d0b061f683e71069097e2c3869113c60c1436a83c30bb62d5a119c4f71175056e27c8966819f13ac2178b3080df10043cb403980720c741be825e80cf0c4c25d88f309322c0201bc0370e8e01bc3dd8009004e103c3f4815b046601bc01b87bb10a2170403381ab0e8e002401387d3057a300442685270f42250c200840d122e28841de84650b2e090c4ad84dd05b21ad428e80cf125908ce01b874700de1eec0048027081e00dc03780671092251c3c2874710a202d442688650fa5019e01b874700de1eec0048027081e019a0d2c3230b79019e01b87d300ce056c0d280370e8e08ae21082bd145a300419641a5806e214442480370e8e0af41068c01033302d4426415b80de00dc3dd80090e8e009c31e806f006e1e1442885870f7620b4390880501c72d9c53940a584ee2e42033c0370e8e01bc3dd8009004e18f401b881900ce1d1c3e98a2d10760af4600884d064201bc3dd8851105a1c8440289e308921b2436a8285050e21ac3218615052218b4071860d0b9e24842e482f30bf20294115814702b5039e28b8490807b00f417e4067806e01bc3c288510b0e1eec3a38009004e10d44168721100a09e4539886b0c5e2d9c5b582f280ab))))) (q (q (q (q (ReplayFast.packedGroup 6 0x216125877d0f66295c1368c2d0f91015e4c682df0ede1f143e583f907ce16fc4cb8183085209e45e88a6e80ab02143e980ed00aa02144288819105a1c8440280370fd203041e2856717ba06c4421818307da039c3dd81dd0ece272c1f680571356060c43585db14de04c40978273085d015e02b805d0b9e278c36a864302532dfc5a740e783be0adc09486d88183021402a80ed06522f544268819006e20ec53f882d0e42201406087bb1796210c31e832107ce05d406f80e7122214ec24c40e781be05d4190805700ba1124142845f051a18e443980e68183015404280ed06522f544268819006e20ec1f387e903be0adc060829f0ece035408280f102ea1ad44758109025617fc28b898481db1fa404280370f0a21444168721100a03b434687ba81db01540428819006e018408787a104da03b4421818307da29bc325864f0c0618a434182070ace2ada103c819179e20ea076c08500aa043c3d0841101da1d9a0d8c3b300de049e2cb87aa821f31d416d810501e227b435a851f024e2812076c26d010a00dc428817501d9015604287d300aa1fa2060c2b7071d01560878037010a2064060884307da060c4248851105a1c84402805503621eec09683b30f420dfc0eec56714460d04211810907ba2f3419541b1856e1b640ee8129820a0a7a02ac10f006e021440c80c110860fb44288849105a1c84402883b193201543b387bb025a272a087c08510a203044218785103204a41e280370f0a20b439085b900c20fb40c186730b9e278c2fd86d50bb62e14087812e8253021401b885110920304421881907da060c41d8429040d030606087e8819f22944b840c1810a1f4c0428849019e06c406087bb10a220644168721100a00dc09687a1066a21345e689cd0212046c35a812906ff1abc3b34129803e00dc4028721105a08340ba80df072606d41d38601025201742e6886909d61b7a19ac08510a2212406780c1077e1eea0d8c08501821eec4288819006e2014390882d041a20ec1f383bf109a2f34084863d02ea037c095860110ba0e9c148412d9212070c36a849b10d6190c1798b4f1571030615b808510a2206402a883b0db22f7408280c080ab1c2442684570aae0adc01b83e706422c4c3d089090d9221cc02a853881e721740b240e383760cda068c76701a227bc3d040cf810a1e14042881910a2212406787bb128e11ea068c7a101a21d9a067c037063a033c3b381ab05ba1972068c2e118221054510408581a2021407180f3066a1f52079c0d1010a038c3f48845065203cc42782c70fa903ce41e8bcb1035021606880e3010a12e41c887d4810b03443c387d501a2038c01b85610fd20214079832b08c6145446140f3876610b42068aad16c21eaa042c81b0652248c41e83e700c210d407987bd07ce09e40308725101220c4163884f0a2e1a542e7808516622ac40de8c05160a03644c285ff02590216312862910e61aa404240f384f2158415d837f01e62c443b440d181c600dc06881b10fd212e41e7845b8abe30ea1e7c3cf05821f3419484b90f8a1f2c64c875111ca2f2c3e8846303590d0606f860713c506c606880e3006e06c43f442fb8f5a0fb43da41b182460bec0d883b30abe2ddc19584ab08c61a2c165854d0b2e166418c83c3052e121a0d8c2fb16560b041a484dd0ede1f143e086f90f961f343e88061030606c217dc2fb066b2cac04ec3b30656027217dcb2b18660b0422d82fa85830b041a0881285f70bec19a834185820f8c408433585f6060c63384dd066a130421482d109ee1ea41a087ac89ef0dfc2f644c18f660dfc3af433582aa0cd217dc8130f6a0bec160837f0669116e61984c10b0e116a260c00909ba1c543fc868c872f117424843418f7201840d8c4290642223c1a081b10a320e5c260437f85760e3a19aca67066a32644f1877d10221ecc36a806114da26fa19ac7b50efe0aec4e7879b04da299c076c5b905e5034607180ed01a21fa425c846312be230c2ae8391035a145419441ad8aba0dfc52486ad0b2e06b2068c0e301da12e41c880d106560e8401b87c50f8e1f0437c87d10f96145c331878b03b6104419a875087432c7c2238aee866b037c0ba851700120f9c1d088ad05e6137c19a845509090e8613e85cf0bd2182c1d040ed8fd2038c01b812301a20a2427b82cb11260cac3e8841101d913de2b084f708c6230c28a8329058d14561d9854d0b2e111c5f042c788c612ac2b082c689ef00dc208832b0ac203b43c1882910021c743b2827901be225453c86490b9e21740b540ed8b72161c07687790dda1dcc3bb874b02ea037c179827d0b9e17a430583a10efa2c7c2118a85184a1b6a1d0c0df02ea145c1f38b4113e624d436486d5130a2e04085814681db145c004858704f2225444588a70eaa1a32068c0e301a21fa407684b907221e920d6c3b70a9903b625c8391058a2c7444987d10a2e2b82068c7e901c600dc06887a501da1dbc2558463074206b43c543a183ca31d41e08486835b123427982790f8a1f1c37c806108221d440ba88951346192c32681ad0c5217cc10f852b07422a1a076c76f01da1e2c16d8c75020a03c43568a050a3e165c2cc8a6481db21d43e840d181c600dc2b080ed0dee1db461e851509ee118c2a683b30652034228ac5970b32103451944f78f5a01842b085870656) (ReplayFast.packedGroup 6 0x3b4096875105c21e2a014c05501e612dc02b80290f0e104413c805506260a2401b82ef0ed2039c44a8c2d109e19340d585170be6222424540298fd2015c01b89e30daa00242c386c90dae2a3c08f87730dda1854321886b023a1dac170874b02ea037c148828d086e00a40ae411f90d600dc44a811f111a1044374411f88221d5208ec2890496104417740f380aa00dc02b832f01c620c4404872510961e1c0df8279185a1fa43b482e10f4613bc52e85d7109e15842588223158617a42e8866f01e61a4c3588b890a560dc445540f3837e190c317828f051606e414285c881c700dc3f480e30ef21bb43b9878101da1d2c170812d0ed503b62c386090daa190c435817506e9038e100858d0e32209444686d5126a2ee4278879d01660b843b140b3965e225451e864901e6199a02bc40f00ae0154059805500ae02ac25b8435082230f43b6805506261ef437a80370e9e0bbc44a80e701c61ee2073c31312c2096448f40e38c9a17cc32586290a2e149429484df09e2122c0d589a881571ef402a80ab016711143d240ab8b0e1edc30486d510d600dc3b6889508221d3a02bc05500ae0c4c055829305322b4452840ab896e2fbc580829514a1015e3f4805505ba02ac02b87630ed209d462187510eca12c452940ab85b600dc02a8175015627043ce831d0ed611143c540ab80aa09d4179864910ee02ac162844503a224243e740ab80aa09d4179864d0be6192443b88e31772212c3c384ef0376038c2958af908fe014c1ca8517060a313c427409990ee182202ec0570e9e0b843c4405785ba0b6c3a640558fd2015c02a805d0132103c3e983b30ace22842ca82d309b629da04cc7e900ae02ac421809900fe1eec01b805505ca1d9c06f817505c61e842ca805d0766002440c87d30ace20bc450884d08aa0fb45228275154d02ae04c805700ba06c42b387d28133015c03f87bb006e0154172876705c61e84060884880ff015c03f809900ae01fc01b805d00aa048c05587e90766203c0938567059a2294298829a8157015c40c80370f0a018403f80ab1086060c02a884901c61e843f48595154901fe067805480bb1fa402b8819006e20ec1f380550b3a1654055884300ba203c3858037030610a421f86870c2a21ac4f682d50f4205140ac82f301be09b43dd80990f09017602b80ab108600dc40c883b105a1c84402805505be0b8c17287bb0f421d9c1f3842900ba037c0c180e7052207040d9844880bb060c02e8273073e01fc0bd80b30d01039e2148206819f0b7c3f4409d856e033a04cc0cf056e1f4a02fc67108ed015e02a80370fd2015c02f84b90132157c59f83b316ee0cac23188a08133191420787cd065212e411e846312be06b202fc03700aa1fa402b812300be157c04c809d059615f4449832b16ed02761d9855f1142118c207809c80bf00dc02a87e900be1dbc3e287cb0156110c3e640ab881e015202fc05700be02ac20e840f0ac20ca41638c3314ce0b0413c80e7101a1fb4408875901be30b444a897b14f206bc3258b050c0604aa073c2790582018456c80e70bda037c5a140e784f2299c41a87150ff21d8442080df185a145c34a897b035e1122055c7a5081e1ed419482c719b1021606f8a7480bf0b7c042405780ae02ac02f840f0bc60afc3e787a50f9a10743a887c501821e2c0c186f90f821f1c1f680e7035603b4179826b04ba3082076c0df0c92192c42e860315760932073c3ed01be26dc148805d0c8218fc341886d0bde216c5418a36818309d40e18c2c80bf015c05585950246030402f88150f8a158415f8bfd055e205c0b68c5d09a60b5202fc41d00ae02ac060840f14ce0b042ca812301da039c08e856100bd04763e787c70f821be43e587cd08520cd202fc2bf17fa0abc0b682d505c6017c3cd40e784ea0bcc4bd864b0c06039a076c75f0ea21d845fe8c0681cf037c61681310256070c0d9805d0ffa2094582883681831e942b082bf180233642be87b481571674162898d03a1015e09180570132039c09180570132157c20e83b30156030420780ed0b2a0ecc207855f078a1dbc3b582c905c6228416a832b093a0ffc246899d07ae04744b140ed84f2018453382f31346192c0df87170c0620fc06f8b84818310741d9855f13b209d4616874b0ec629741dc8764815716543d2876d0f5e1bd406080610f120c944508a05029a27b4237874f187a123444a864b0c0618a41538a1305f502664c68bab01321bec08f85bf07fe0ecc3e14099931a0b7c1fc4085865216544c683f90cfa0b4c2df85770af202ac4cb823d094a128c26d826680af015c042809901cf1ddc3d68815037e10743ac8279185902665a980e7083a03b41f68183026e10a416880990f021de43b9874b066b17bc343886b0c8607764fa824c826f1df409b875e81db03b41f38335026e077219ac77f0ed616fc201413780c204da0eec40f0ec104de5a881bf0e321ff4412813681db103c41a40e78b2a048c3d2876d0f120c942b08061029a0b543a78c3d02da225443882b4810b092c02b80850eee1eb413689df083a30b43ac40c18182060c076408580ae02141f3841d01ce060c21480ed13b207743a580df0522081e667864083bb018419b40ed8eda1edc03080e281cf1074207883f0efe018453380e281831db43db87b500c2038c20b81750e9d)) (q (ReplayFast.packedGroup 6 0xac0aa8c310b6a0db43f485970a9a2504236843107ae0c0a015c08500aa00d4019804b0f7a183c01b8123059605ec427884503061e1c392880910621da401580b3109500ae06f8a7508ae06fc0738b67185a190434982770bb22d8c23e85e902ba0ddc2f2802a8067021402587bd006e1e1c02a8035024600cc0b3884a8097021402583330fa9021602a8035006e048c04280ab0c1e0b2c0bd8037024602ac02a8035010a183c1658029020e106c05980e30eda1e043b986ed0ef200dc09687e90ed627b46088a8a81cf06fc14840e387660154618841b0abe293c2c38029006e1fa40738c11023a038c4158597162e15342368a9681c730441d9815b01c6047c0df88070d220bfc182801b02c20b5a08fc3af0f11047638a87f910421ed441f8bad025a27b43cd4107806e02ac0428a67023a041c3bc86ed0ee61db43c082230e9504760428055016600d2083c037010a299c09180ab006a183c165811d020e1d3c3aa875b0299041e1d9855f005200dc3f480e7063e041a08ec1490f6d041e08389e30d921b54439886b14de04744b787b8823b155c22b849503de083c10982b50212097a083c7150ff220845c787b481cf0ecc58f8a5b07fe281a055c08500aa00d405980aa81c71e7c46f865b0d3502ee3c588df0cb61ab2059c5c317f502ae02a8035010a0ccc5bb83270766157c014876f0f9e015401b87bf0f9a039c4d98a050a9a0b4c121846e810b015401a80370246012c0198085015500ce1d984b715ca2fec189841105960f0c223844d07ae0d4c0198106815700dc02580ab12620024059404b80aa00d4025808589620c9c1d0404b80aa00a401a80850096047a042c55f0766293c25b8ae517f613142238be1052e3052025c0350822157c01482bb114a0aec01489bf055a1fa465d896a806b021401a884500961ef402a80290faa158433d8787107a1fa401b87d50e4a20244188055024601e43b480e31862201c2da86c50b2e230203cc42907c6060c5b380518d0e10fa01ac037024601540428051096e00d4363873c806b0c4c1a7834b017601e401a80331601014604280550cf6161c042803700a21dfc3be818301e70f8c28540518096014401b40e38a920edc0d18941024101465a980510f722cd43db4085806e012c02a812301e60b2c51f832d0faa021425b831301c62bb2079c0f30f0e015402587bd0ac200a40b3884b096e0c4c4c880e303620cb2079c56100aa012c014811d096203cc18981b1923e01544b08313006e048c3f48c0f028e1cdc2cc840d082223f20a3cc0f05aa0b4c0b6819f04aa0922079c03700962d4c05580b30ef21bb43b9878101da10443a540b3806e08042c680f30e32223436a893509e202cc205411d80aa0cb404284b706262644071c44d0695021601b804b16a602ac49880518402163407987190d19012e02a80510cf6012a028c055005200dc0918057009615742588a3f010a2584231829704d201442594085809600dc09180550052015c3b787d50fd20154258855d006e09e43e7831d09d61b8c5d884050daa1b3c28881bb0c5e1a3c53e404b806e048c02a802900ae0cb408f84b706260d3c1a5804b01761314082807880af158452582bb11ee28fc1568a5f013629a44df402980aa038c0428029097a16b4577402980aa021407180370246096408e8029059616b445f402981c602142af82590052051c3f483b3006e015417182e51142132c0d88057082506c63db83250f722914590889a828f015404280e304b2097408ec5ad17f50216071802900aa0cbc01b8085041a06c41a482590f4a04743e681830f960f8c21487e905a21f3c3e382e305ca1e2c3a881c301be2d4461682910152190403285e90bb21a0c00080810c1621640a38156823b12f42d6811c83630154222808581c6015401b8123010a12dc2d6857b0b0615845a68bee810b038c0d882590f4a09743b780370fd2060c17182e50f1602143a841b181c600dc11e825d036207443c087e905c60b943b580c10e95074601b87e903060b8c172896504ce0f8c13c8c2d03a22e9202bc2e305ca015a133c799010a1d7a0d8c23d04ba00dc0c180e30eda1ecc1f184290fd206c4192425d81c600a401b877f107e1ed40df8c37185a1fa4172876084b3033c071423d931a038a111c0df13c6309436a86490c8618541798b0b0499074621481b1992a06b6667864e82f712c4152414d8dd21a3209bc9e301be27e2073c58702b61e2a071c02900aa170c07184b717f6039c08eca2b0626160c2bd832d069e089c5f740e780aa038c25b80290b8600dc09180e70512160c2bd85610595039e02a80290b86038c25b85830af615845f782930f49038e02a803701c612f408e839101ce1f5208ec05501c612f401485c30b060e4457a40e38052170c02a803714560474071884b0f0e213c13c81bf14ba30b43d187e905c21da208ec0290b86015451587e9023a055416e805d0f7a1edc3b68c3d0376315a08ec5c3023a231c08fc5b70f9e1f5459a87d0823b1ed43de87b7187a1ee43a78833166900a6207802880af259413c8c2d174a1d8c62e87648053015c02a811f0052111425e811d0f16076c58788f308ca1004532411f823e00a402a84450fa9047e02a8029088a00dc02b80e781ce1fa2079c587151e209404c86da81cf1f3c3e386f90f82) (ReplayFast.packedGroup 6 0x2e2a066c58f0cfd00ee16a803b02da0332068c1d718d5033e054826d00c9015e1508057053902ce1b780b2818305fc13e8650816700645da40ab903a1fd438888ba813b13ac4b64085951e161c41840798b9e2ae4651407583ee06a202ac3e50ad5012e0df8216806f1ccc36987e0806b2d9435b403380521f4c01580290066103c01a87a1006e106426a88d2806f00a40158c6f006b00a401b8055005600cc20788430306167412580350f76101c407870b1726037c4ae8abe806b00a401b802b0066103c4218183009602743c2826d05e6193c3418419101e01bc26a883b17ba159c3d54033805600a42ce870b0052212401a80330f761fa40158595005200dc2e280c1127d01be1f1889880a3159c4504033805600a42e280510052210c0158033105a1c8401b84ef0096027452287850c92192c32681bb0c6a18a42f982530156086444d819b150d01463d0880f0fd214043fb404b819e00aa01ac40f005500ce13c82750f0a24643d0402b80521f4c014803510a200dc01588430306161c3f480330ece03cc41d8bdd0ace106c0938c4880671fa401480330f7600dc0158055006a0c4c4288843030620b43908805171e04dc06f89e300961e140d58c250daa20ec5ee84bb0c92190c30a8567091623cc03c8159024e0e042a384670f420514411825705b100ce01b802900aa1c8c01a80330f0a214401588430fd2043c3d0826d173629ba01ac029109200a401b88050e4220b442880350f7604b43d0802b108601441bf87e8806b00a401a87d280af075c1664035805200d43d08851006e1fa435782db00ae1d9a01ac029006e214401588430b0e056c01a404b87c63262015c0290056012c3dd402b80aa00a4015806f062601d404287a10f0a076c315406f88ca01ba042c02910a220b439088050d1a00da03ac02900ea1b5443586430c7a01e601b8029105a1c84402817501be0bcc14882731295012e0148851005601543918037009610443d0876702ea00cc467878480eb00a45dc885080670c4c25d81df090e2c042a18547006500ae0148037100a1c84416884910a200ac3dd812d0f421fa43578029006e2014390882d01da1d9a015c0290fa600a442487e9005200ac3d08851006e0b6c0688057813a0c743c2404b80521fa416d89ed00dd00ae01487d30052214448486d510d600dc01580358f0a1c240cc402b84da0bcc0ba863c8053015401b8123005612f401a855f13920ecc5778029081e2ddc193804b031a1064203841d0b56257447e404b80aa00ac01a855f13921114014840f16ee0c7c19387a50b3a1f3c3e887cd05661a7c43586430f821be43e381dd0fe100a601a83b300aa012c18983c301aa00ac25e84450abe272401487d50f4a278c36a864305221fa40d5812711e6122c2a384670702208a025c03500aa00ac02584bd08b501460c182228097015401584bd006a111410683a1064e014201ac055005612f40258a2b00ae30bc01a87cf006a0154025855d00ae103c3e687c10df21f1c01589c90f4a1f2c2ce80370fe20f8c0c180e304fa02ca02bc035006e1f5403c802b0096157402a803512ee28ac02b87cf06262584113844d189d015e015804b0aba01544e480350f4a1f0437c87c7006e03b420887508097015401584bd065a015c207804b062608d41a5807506f1012e04280350f9e00d402587a50fa2145c01b87cb07c610a417687c10df21f1c0c180570b3a1fc4059c429040e0932042c057081e00d43e64057806a00dc02b80798f9a1f543e5818307c610a4511404b806a012a02bc055065a00ac25e8057062608d41a5807917de089c226858280f312f4226857a80af00d4015820d00a31f3c3ea80b50fa1012e0158029058a2294284829a806b0154222802b80a200ac3b7403388ce2d62015c055009600dc0918051005600cc1658ae5083a09e43e787a50ea206fc616403380aa012c0198b77064e157c1d98a4f005600d45728bfb031a0a5c2d580f10d4500d60198055009601445bb8327076600d2028c04b00aa00cc028817b147d014602583b30abe0154019802b006e048c02884b717f606345298419080e10742d487ab11f90146015804b0766157c01487e90b2a22840d382d2809700ac01b804b00a200cc3b7859d0f9a1f2c3d287c70df21f0403c87f080a300ac04287e90b2a015402b84b1005200dc091805101661e02028c04b010a1db4019877f0efa10a401b83e3030600ac3b986ed0ef21fa420e874b01be038c13e85cf08a20142071c18314de1924327885d0d06107c126408580aa015c258802b005200dc09187e90b2a0214059c31312c2051c48f4085806e0154019804b0056015c20e80b314ce09e407183e3010a1ff441287b70ec6037c616889512f606bc3258603152502165a983e308520b4413c8a6f16a6191c33882f90109038e3d988370ebe06fc06f85d2816730dc3da8761185a06ac0df8961107d015e0158561005200dc09187e90b2a0b540b681a28097015401480370246015c025876e815729bc46b8250810b10a4326864f0be61a0c54088591151012e01b812300aa00a402b80330056107453389970f961d441f18429035a225201ac033005600a402a80370cfa265c3df89b307f20b4c2bb81a7114100ce207802b810a015401a80330096183c01b812305960ecc393855f0052))) (q (q (ReplayFast.packedGroup 6 0x9d45af436b89e63112162c86300a9019e189807700ce10840e781e102760dac1d9826181d60f0a103c46706050506119854c820f041c078830c800700cc3f183970f6a2114001879b04ca0ba44f641158526045207cc2b917b1000e07c877f108a1544001856d0e821b0c435841d14ce325207cc3970f6a21140a08c9b072e1ed416188e111aa03e41ef4141872e1ed44228141132a1e6a0a0c141107e1d0413a820714ce09843f787fb05e6192c326889f0be615b457c85530f9a14440ff82c4840f21141cb87b505d6081c3e6426194ce26e20a0c3970f6a077c422826102820f040a687cc84c3099442240f9872e1ed407c8260874f13f44ae43a1851e0e7e12f854c80e701cc0268b08872f00a442286190fc6210c2e2815500120e841cb879b04ea15b4361886b073d0e8600487f70f36236413a815500120e7e179802714ce1d021cbc50104c90e4e4398517064229041994391857a0c7a077c0ef15450e3e3388873159d01d61228074825b097c15a400b801604b20d6c00b03590dfe0058890807b002c01e41a38016068a1bcc00b1769019e0058066861b002c1864377801613121bac00b16b10dbe0058bc286db002c59641518016054217ec00b05f90c0e005830286d3002c1b4436b801623b21b2c00b06d50c06005830086c7002c38243618016232a050c00b014101160228950868f037c59d433580160cb435e836b06560cd4013432d80160d841b4836b02460d24362802914420cb41a34349868200ca1a3c33712910d0619583b08027139c1008611128a168c2d2828b0026162c0da8b4a866f002c19b86c10d060c04181836106d20dac132818300de1a8451280510d590cde4a686c4866b10d413243338a2e27544c2432d881e1ffa195c551006500ee246803a834f12340d3411f8da2047a04cc099023d039e073811e83ef07dc08f4107820e047a193c709023d0c7e600811e863b2f5408f430f8d9a047a186c4b3023d025e04b811e85ff215c08f42fb891a17b2176c48d07990b965d0811e85af2d6c08f42d5905e047a168c3d5023d0b2e250811e80f701ec08f42c9939a047a163c955023d0b16253811e8583133408f42bf97fa047a15dc605023d0ace56f811e854f0c3c08f42a592c2047a14cc90f023d0816102811e83f707ec08f42038406047a149c327023d0a3e235811e83ff07fc08f42838ac6047a134c4af023d099e25a811e84bf159408f425d895a047a104c48d04110966254811e84af129408f4255893e047a129c48d08dd0926234811e8467118c08f413b891a0cb2027c48d097d0136246832a80831234261401d83ca11944ba4015830601ba009c0e11635002e37d804f009a0ad437d801d0ace1c4c2b0872302760fa44f88041056e1bbc20885750d8621ac00a800b002622543444041802a004c005872307d21c0c38680410dee08cc109868884670fa420e894d0e4d04ee4f885610e46153c381870d0082005400580130dce0ae415e86f70dde15b43618b6708221a2200ec54f003a009c373401d8df6159c38985610e4600540058013003a060c5d486c10d0601ba08fc11f0052213208fc2330d7221dc08f813a847b070c27c8282846b00240bd8032842f1b0c35c864311c6088a08fc11f042d088e43f81c309de282a08fc11f046a1d941118032846b08d420e884e846b04dc019411f823e1d12111c3ef0445083e1f780090306321208fc435023e083c3dc4223823e088c3dc4023851a0a141488009030604c40118650823f047c3e8409f820a0a8a01dc9930b2a2eac169803b1976027a074c0e913b5047e014884d0aa2047c1a3856c823f047c10b41cd91b2325208fc029109a10d42a880270e8a047c09b884e823f00a44268551086a047c0e680270e8a060c3c1802914f621320e6c2b7046a0414078869b039a2f6c3f34235856e202c3f3411f8aa22104013811e846715a462c417b82f615b2113c62f16d5088e41488010e3a084a10bc40f1081084e0ba80df001225244c386510d860a1432185db0522008c098420f8012009a103c1031315080606c866a83ef01dc25a822e80e701dc15e856702322c244788073027d0776004842d004d04561dd811507b107462b68032831b06343a241b1965e28f41b288bb168e2e420d6c315061a2ca20d1c067097610844af81cf05fd05261898009091206ac0a4419b83ea0c2c32c86208333195c336418d8132103c0bfc03302cf15441d8874881cf158c5e0409982ce00cc2b4809901ce158c1d98327121e2dcc442409982ce00cc2a8817f0e92161c2b786b910ee02642d0874309be118c256893c82ff1d0401989490d821a0c399841d02ba1ca4234817d087e10a439f8563089505ee31986b882cf00cc3f7874102ce05b64a6803282cf1ce43a4841d0e5205f4379803281631b0434186c30c2a190c2a8817d021a02c4328416186c614aa0aec40713c100a62b4802882b7144c1cb415982fa0bca0a6c2b71265026604c86b8829331042b641478d1e227c10a856c810f07e4043413787de2532052c5510ada1ae443b86c310d6161c0528a3d0466219a096c1e903aa0c02090c2b717e5047e1f78744823b060c64a410f8fc60fbc399410792c207540f482fe81cf1fec41d80e70e8d03fe0c8802681e70f942a9889d01fd03b627f87de81cf0f8c42140e3838e) (ReplayFast.packedGroup 6 0x9fe15e827f11d60fea13fc2bd027e01c40a7827e816f1f8415e82ad022603ac468813f016e053a156c009057a0ab408b83730d420fec036814302e603fc47f80a104d607f45e98229007a2b421b9c0090ada1f8436186430fea1c444a1879906e622c447f4373832e05cc19180d5051a0a4414381c107910c8e15e8143064601c4050432383f20af45e982450a8615140d481cf0b4d0ab615e827f91d61a841fd88fa829f053c0698545055d01ce2a9807301d6044c46482bd0fb6234407f814f829e33120cac0ff0329048613f8cdc80e7154c2b482bd0a2e01cc40883230cca01b407d81210f5a255c35b86bf0be6050c07f8373055a150c1ec81e103b2205462e879287b308a4117826b009e149418d88e686e707bc0fe83f907b10c8e03988110a2e1fb4383855312ae1adc35f86d70be61f6c4a1879304ea14a447f852506e602bc272832319c90fee07580fb0d410fe621480bc871f0f941908553071e323a1fac0fb0d890fb628d82ca87c70b8460843db89762c021ecc18b01410f4e1db830087a309cc0e443c98b960d5219cc077028502b621480ac866324344ab409f9462229434481e3013d098e36186b90c8621dc32a41c5897623ca0ddc26303332a441df4031848e280a017c031005e0a4205cc27d11fd00d61f183210069028e22b8553014615a427786b70d721afc43988e30be6254c23c852b035607140cc8331065e28ec02781ef01710096012856c828f255c012c1470d861ae4354862f11c613bc0dd8271044211fc2958b87004a0ce40cc43ad85060a4c1fa43a582ea29ea1c5c4eb173a1b3c2cf852d0a6611642b640a589ce02921c4c371080e006203fc283076601fa1c3c4f30d7221dc613817a804f2a442d84013804e004a109c0270425089e01382268047009c0114385804e2a320d2c027034906c601381b0814b009c05240cf804e033a1aec02715710936013824c86b7009c2fe4323804e0c8a1acc02716cd0d560138920869f009c1ed434b804e1732041c02701050d1e0138b04866f009c2f842ff804e22ea132c0270ca50826013835c83d7009c2f44093804e024a0ebc0270bcd072601385ce835b009c0e44065804e01920cec19d041104a618e81ff13360ca2083c2711225033620c85910b26033400c801b066903362c9859108320042055c0190036004419a4085803607aa015c3fb07f9009e0158551004e02145008956813309740838313054a0c341a7834b03be07a407e8be881230974119893c80ff0a4c1e9402b8056009e1df802706b60d641aa809107120e14019841d159605f4066844080bf09e44894027804e203409487af00be0b7c3ee405f8066154402f8b37068d017e013880d0066154402f81290f5e0a842b686b70ce21b5c54785350fba01fc1f880fd0e7501fe013880d0066154409487af06b60d641aa809107120e1c1e480ab05060ecc17f837480bf00cc02f8027101a15440d581290f5e0e241c5838500fe1de40eb879509de2bec530852280ff15441c583850749017e1ad809106aa0d645608027101a04a43d7832b00fe017c54d88db0d51017e13c82750ef20c3c3ca402780be009c3d7405f866e0f6440e805f0066026439d840704ca0f0c16b81ac84cb15441c48387075a15b435b867107a2042464887c68133154404c83be80bf0f6440e80330aa20e241c3810501e203f419a873b051e0fa404c894904ca1adc02f854c87b30a4c1d983d9110a05c420383df077d0f9e27583b882a7155c0a943938aae0e4a023c04719950f8e2ad8054832b10d40ca43df886a10c2001c453000506460c880028317062c00143dd889e000a1eac40100050ea61d48002879f103400143cd8822000a0c7c18f00050efe2078002874b15b435f85f304f214a21b8c4fd12790d1e1c4838b0b0a16f2153c503054d026604c83ef0baa19fa013c40f0052009c416433784be1f1a132c59104c907460ed811e825304a4014882d001215c436086830d6e1b5c1c4838500120214207843d000504a60048029105a0fac001856d0d6e1b5c207808481c30fac2b9409987de060c54a40278132000c01383ef030600242b786c10d062a5436185db0c861adc3388651040203843aa82f9068e037c1e28131015217f2070c0030012009c1f7856f0d8607440c185db153a1b043418a95013203841098753110e01e6004818307de15bc361886b0d821a0c54a85db153a01e2070c7691012084a04cc003004e0fbc0c180090ade1b043418a950d86176c54e886b03a2107440480e100f3026403c40e183a21074013800300120fbc2b787eb0f460b8419b40998012060c1f7865104e615bc3608683152a1b0c2ed8a9d0c86008c0708128804f074400480270e920264058c41d0e510266004802700061cd4372873b013202c42b740998012009c0e88749000621543f783b306e21ca404c83130786057406a84fd021f11940a44099800621541d980990e761b9439a8743142e1b0c43586431006043c0ac85670b2a228412681a704e60b4c171872c86e3002401381d1083a1d2219bc8df026a27bc6088337083600420e8c383001207421b0c31306c10c2e0828626800700a4421834100050a06140827f0141004e21286c30d72190c43b801283330dc4185819907490eee296853312350ee6239856c875f080c0d443978ada)) (q (ReplayFast.packedGroup 6 0xe42cb87ab0ace01a63cc83e904261d3420e8068807300cc00a8039019a01a63d1804780120ec201cc033005a1cb43b5801500121e3c37882d50ada145c35b86c310e6176c03a8069007207142a687930ace0fc43cc8985006a0c84085845f092e07cc023861f06ba2e8a01cc033001215b436186430d6e21cc28b878f08aa119c2498677003e00e2034c07500660054004876b05aa145c3c68289002e023c2a6806908aa2c5415a811b01961e6401a8070811f00cc00a80090ada1adc28b802d0e5a1e343b5878f0de2150c2b381c50f321e4c3f9898504260424077874c80eb00cc00a8009005a15b436186430e5a1e3c37881ab00ea159c3cc83e901822d3c0e44075805a1cb43b581cf03c20cb43c68033002a0a243c786f100d22c5415a811b0f320fa44a68213183501c61ed879280d3003416982d902a2052c514841905dd0176080806880730804023828516f900b602e81ef0ed6022c1e2802d0f3a0e4409d8033002a00242b686b710e6145c05e8497078e108401c405d8ed600b43ce839101160af401980150012017425d856d0f261adc1f2833280bb00b43ce876b057a1e3423a854312be017415581170226028433b81cf00e901763b582bd005a1e743c684750a86257c00a800900e203fc29788d10ced00b63b583910ed600b43c98077057a00cc00a80090de215b435b86c30d721afc439864311c617cc1cc8ba70a2e013c0d581b5045209ac47f8529015e2b540e4404f85162e345388285050e00bc1f9402d802a0024019876b01160f942b886b911c61e3c016853b050a0a1c184804f008e03ca016c015001200cc3b5808b07ca15c436186430d6e19c43c7828d051600b40da804f01e60c840628046809f0e443b540138f1e1bc40094015809e1e4c02e872d002a1e8c019806d87e2253202ec0150f46013c3c980330f120ae463c879907ca253200ac0150b2a1e3200ac04f0f261e24019801507661e641f2805d0ed6028c396806d00bf06ac02f406d8e5a02fc3b5405d876e151415b836f053e26241ba40158f12013c3c9803300ba159c3cc80a30e5a25cc3608683002a0efa02ec78900ba028c396405d8f121534019804f0f260fc404785750d86176c036805d08ce1eac3c6832501d602d43ba8419145101b601983f101aa040c1ba874d034205d44c7878d0ed60adc5ed405d8f1201740d0809b054101760d382530f1a0c94501404f8f12013c02e806d0ed61cb407d83bf155600ca075c595064a0dd415040bf817e03aa07dc0e1006503ae3a68a990cb903861f783be817f05d453d8032816b0754573406d813601b2052c467038901b615b88e100da262a02ec03306821e8a027c78900660ae407e8c79135e0a7c0af87990aaa028c3d1878d00ba02941898905009d0296019876b0ada1ae443b878f0de202943ce40a3857226bc04dc2df0f19023e12f8419080e0b5c514408785260a64442817107bd01b645281050ced015618a80bf0905013e07c81e503aa19da01fc0fd10220c3441b403d822e026c15c803d01fa0a7a01ec2ab055e067412f403981160e3c039400f8456076404583c5057a003c07d80eb0d5600e40708117010e00f401f803300aa15a403687b708ae04ec3c4804f09de0d341828c5b08f101b61d4804e80ab08ac04583c5007e04ec01e8039057a003c07d80eb0d56038408b80870f1207e43db81d9046204e413587ad07ca028c2b9403f807a00e415e800f01f603ac35580e1022e021c3c481f903b208ac3db808b078a097c15f828f05961eec288855509de2be435386a911c6227c02a87ad0752099c0fb836706a500f60ec808b04561edc01c82bd001e03ec07586ab01c2045c0438789078a2d4c01e80a08073003c07d80eb0d56065c11587b70f52022c1e282bd041a014c03b81330f5a0b945a98457064200cc1f2805502a61adc360842b10e6198451d8491067e146418381f30c460822007c1d9057a003c03880390142045c0c5813c8073003c0368077045600fc01c86ab076e169a01cc09b050207f40e5823b035200e457f403f8f12003c019808b078a2d4c03b87ad04561edc0ec83bf058a1ef2007c1d904561edc04583c5057a04fc0b4814302260644050800f0d56021c3c48b53007b053c01e83bf0f7900f6019820d058a1eb405a8266801f0af40ec816902860644050813f0226003c01f803d15a22f4a01fc2bd03b205a40a181910142063c11587b701160f140908789077e0f3c1ee87bd011e2d7401f8b530f760c5416287ac845700cc04583c5057a08ac19487ad063a0f941c986b70ae50766045842900521eec1f0855501c204242b586b70ce21b5c1e5853515ee145c1c8414f83fa0af41178231035609ac140878914b20e4209cc071057a25641a886ab03f20c42070c08b05a2156c15e88eb01c21aac0758139029e1e9a09cc07101fe04e2070c2bd00da03ec09f408b945a022a05bc0e10d762402045c0b70ebe022c41b822b01ee0ca418e87e1126e09fc08b81d90d42073c233807506fe0c8a0ecc033065608ac2b686bf0be603dc2b482bd00da0c6c0f08069014207f45e985170a860f62045c0b70ebe057c3d987e101161e6411e841d1079022e13f893705c2237c08b86a10502022c20d81d9182e096c2048bd6816f0af405b87b301fa0a7c526811304fe1f8205bc0b70065) (ReplayFast.packedGroup 6 0x27c106875301e206b40d5810503c60e2c3b141058ea6061c0c0876881e308c414b80fd01e2022416680e5031e0eba04fc26304b6027a044c0fd01e20414196808884c71d4c014876712ae098c4d788a5053a0a6c3948105065a067c1c38b9f0ed1098e014876712ae0b7c1c3876884b7061c3a94259830a0e12074c2b901d1094e0d78285129d024e36b85530a2e03ec0498529127609ec27084ed05fd092e07881e0803b006c00e4243825206242444241820a05fc150423f8a92061c11881db07a5007600c8011065a1af2003c01d000d04860908006847b2ef4003409f813e001a11dc929000d06ee0dd800684630c2c0034085849602120e8c1d1000d08be518800684570b24003404f809e001a02bc057000d04d609a800681a3034400340ed81da001a114cc17000d0826125893883fb0c3c00341f9939e001a0fbc69d000d07d648c800683e70bb400341ed93fe001a0f3cb0f000d079646f800683c731d400341e19342001a0edca05000d076628f800683af184c00341d386da001a0e7cb13000d072e58c8006838f250c00341bf93da001a0dac9ef000d06b64e38006834f247400341a586c6001a0d0c243000d0676125850c83371404003419189fe001a0c7c23f000d063612581ec8317141c00341898a0a001a0c3c2db000d05fe0f1800682db0b8400340bb85ce001a02dc05b04dd02362f58006809f11b4120403987c20fbc1f587310f961f141d98b6d02da1f0437c83eb0f8a0fbc398817f0ede013c3ea80670f9e08f400380390ea2106c3df83e3017500e6004856d0d7221dc11e808d09ce30942d28a3d036a071c01c40678976019a046c00904c615b2027c17f0ede1be41f587c50012107461083a70f9e15b436186b90c86238c027876f0356070c003808d0f7d05fe0b687c10df2285c36186b910ee278c1ac87f082f3285c0b8c3590d8505b61f087cb07d601c43e241678ada06fc0aec6c30d72190c471804e81d70bf41e1401d83ca03f4189814f0e6e007456880eb09110556063872e829f152c5b683608287212c20e8762827f0b7c61485b107ee303c415413d85d2001a09cc4ef143d04ce26f89d68193002406440b7942e1ae447186c30c8602dc0e1804e82530794003410d83d209744be40518e6604a43a4813300a200cc2b48a91083a1ca408685950b62303c0ae4129825200ca099c033077e059a094c0511299045e00e800680eb161c3d8803280a305fc399818d006615a42ca80750e861cc409483bf1522014408b85b082530b7c171872f18ba001a03ac075077d045e267815c81630ecc1db83d306520b04052407580ea00cc0bf80cd025221541d987310ace1eac0ae407580ea1d240b68033031a0fac28b87390cc60c4c25d800703b61dec2454075806615a4548807501620fac39c815d0b5e257203ac07502b902c6058810d80660cac0aa810d022d04a63958033176629ea08bc189000d04362b786c310d6042e13a8a4502b21ca2080c02912921eea07fc00f0f4903ee28b83a3073621cc36b81a50a2e0e741d1839b08520cdc22e8a3681e70f3c00c40ef83a6001a075cbe7076e0ed41c0837881cb0a3c18140db83b6001a065c4f30a49031e01487bb07de0efc01487bb07d21ecc1d983ef07aa0f3c51987a70f4a165c06385670f561eda063c7bd00520d7c3dd40c583ce001a03dc12903fe01ea05fca1d0e9d02f63fb8006816b1bcc408405190aa0ecc02840a98aa60eaa01dc2df0075029e3be8b090e55028e27484fb04c9026e0458b090ef902563ea876f11de1cc2049c42716f101f609e807d027d01162a5854507660edc1da800b090a122418c831306360d94194804104060114506408f94022bda043c39b033501d62c8865e80e30eb40094069862a04141e140138506004a003c0070f15018e13c88fe809703f41618338808b136412c403981b606b200ac0cd0281004e1d98086800f00cc00a8009002615b4361862f0c8621ac13c878f0de2001c1108ab1037a00e4561834a807300540098033001215b4361862f04f2001c11081ab0d7221dc32180390f3a1e3c37880450f26012c0e4816b14221d3406a8313083a0f0c3d18be30779012e01980090ada1b0c43582f1030a05e41e6874c808b00540098033001215b4361862f04f2001c11081bd035621ac10f8ab105e21afc2f986c10cc200e43ce820d0ad21e3c378832f008a17242e5861d03d60d540fa8185015e0584020852909be123c24583050679011600a80330012004c2b686c310d609e43178007043e2ac417886bf0be6190c3788287051a036c3a68045030a0f32022c385196e0d3a003c01500660024009856d0d8621ac17886bf0be6190c35b827900721e3c37880a706b207240eb80930bc217dc5088617004204940c3879101ca018c00380c7012a275c26385170b66118429f4039802600cc00a80090f1e1bc4016c1bf0ada1b0c35c886b0c8618bc47182791386012c178828b005e029c3c881c88027005400987a3005a1cb401c879d00d2107401980090ade1b0c2ed86430f1e1d3406f8175021a261c148812b0262194414281c7008a02a41a3401380721e74016872d0066004c00a406980721e74016872d002a00cc1f78009077e0f9c3d14039805a1cb400a80330f1e1bc401c83b300d100e6019802d0e5a1e3400a878f0de2)))) (q (q (q (ReplayFast.packedGroup 6 0x2e4642818b101215bc36185db153a1fac10980170396069418d805c8047002405c8c8500f2036c0c5856f0d86176c54e80050c8603040718547038a206c5d1880903921e4406c4005817200242b786c10cc21b0c2ed864310d603040c189fb153a037c011813105ee001417a8be500c9037e10780e301be04d2071c94d01730fbc03c83f101c2048c08782750012049203cc079041e02e203cc07901c60d7c09ac017083a005c3f581b50b69038e03c801700121c643fe80b903060fbc5d486510d721f94135887702da062c0f2884b01c624d409a878109be08a434240b980b601e606f8079031604e203cc18101721ff403c83be830302e43fe871902ea037c42589ab10d6190c1798291040207040c040b982ea002447f827502ea037c05c818b8246018a09cc17501720d2442540b980120d7c40487250171043e1ea8139079a0f3c00b801d01be043a09cc18b03220072031c407006604e420e801700a2209c3eb86fd00c6084a09cc419003a066c1df81390179020e0f5863109920634041835704710636128824f09ea020a0c0cbbb07a105ae0b6801682cb0b7400b416382d607220b0c009042e15b20a0c29102c60a2a071c03312ae1b0c4358643158605940e440b98172038a03cc0790065038e01984250d86190c0e4820101c60a4209cca9f0065049647f811d82ea016a089c46703aa23ca085c1910475040e01583d681ef0ed42c9839e811f161c2a8808f117903a6204801681c303841a0881a81b3036414640c5862e031206cc0df00b5018e1f883ef02461f943ed83d5077e0f341e787eb002e00740ba80d912ba02443b8855300c5036626f819104ea2bf2061c0290f7501f6081801680db030c06c806d00fa1b4c3b7407d8ee20b7c3c381870efa15542b686b900fa21dc48440d98ee2061c50d872b12ae1b0c058c86b041101f63c08031013101b63b787770ee20b7c3c380d90f0201b439580fd057203e4058811300f901b6036877681b31dc40c38a1b01d2036439540e98ee20b7c3c3818709f203f415c8c7f18f206ac3be855507ca0eec43340d987e22af2061c0290f0902c6112829e815f03dc00b40a58626241c0d1409f801222f204ec31d04d207fc119825f05aa257c058405b879a005a02bc057059a08bc044401f87a60f0a00bc01f0ec6016c04e80170d7e17cc44d409d8052255c3b3408783b6022202dc0290ece255c35c88770272169409c801f09d61d8a00fc01f0ea5014e1ce83eb0685007e014876712ae1ae443b801f03761f6200fc75100521d9c00f874f12ae1b0c2ed8087002e014c06a80fd01121ca40ea818307de04ac084805b0e960adc05288f10ace0bea02dc0290ece021c00f874f01fa1ca404481d508ce03544ab86bf0be61b0c2ed801704da2e143ac831316f61222029c01f0e9e00a43b389570d8621ac043814d0e96014c63f811d0e51014e3a5826d002e00a43b3801f0e9e255c361862f010e154c3aa86e9035607540f4821904421a240f8805301860274394805b0372172c0e4409d81d200f40ca4087877e06b43b440318aa605ea00fc0290ece005c2a9817b0ed20efc13a80290ece005c4ab86bf0be624bc014876712ae1b0c435810b04ea0cc400b862f0c861d54374839d08761d64033874b04a6027200bc0290ece1d5437480310e9e255c35f85f3002e021c00f81ab036e07040d981c30e961d8c08f82690466137c4af86890186172c13a83310a5602bc0e4401f8e9e00a43b389570d72238c3618643003e088c3b1401f8e9e00a43b389570d86190c3a9809f0ed216541458287050a0a4412d80090eaa1ba4119814101ce0f4c3af801f0f2217d41f48124813f00a43b389570d86190c145853704361ae2043c0d900621d3c014876712ae1b0c32180870ea61ae443b80f10caa1da2043c0870e96027c06cc76301b204e63a981f70ed1049606081c881b300a41af8766813f00a43b380310e9e00240e881fd09be0ee43b44087835600c43a7820d0e2e09e4152875900521d9c4ab86c30c5e21ac3aa86e9010e048c03082cf043e027c06c82f1180a0d7204fc1ef00521d9c4c081090ea2097c1584087835600c43a7820d0e2e0a943ac8233002e021c3a9809f01e300a40dd409f80521d9c018874f12ae1ae443b86c30c86308c3b44087841a1c5c0de81af00521d9c4ab86bf0be61b0c43587550dd217d406186890476137c13c82f113ae058200bc0290ece00c43a789570d8618bc321886b0eaa1ba40cb828f002e1d2c3a98279010e02740c781a904061d4204ec1b718fa220464a809d0441021e00b874b04f200a43b3819700621d3c4ab86c30c5e190c43587550dd206ac110808718fa220464a809d80420a1c09285f4810f06ac3a980ef0ec607dc014876712ae1ae443b88e3013a1da200bc0290ece07ec147801712ae1ae443b875304562ee43b48751025a165412f896901ce091412383ec8063027c0788753035a1da416f85950062022415081810e96021c0c683d304660e7c3a8408784ea00a43b389570d8618bc0d582190d7e17cc35c88e3003e07a43b184ef042a04e401289011552021c23f403181e21d4c0d6876905be00c4150819f173d096e12f8750835b00a41b587668063027c14a87530ed200c428740f1813e03c43a58181856e1d42082c23d04560222078c0290ece) (ReplayFast.packedGroup 6 0x1fac0b2855302fa0eaa012c0050f6500660308053022225ca009cac51035003e00287bc800300cc2a88001001e1c94404884b0f7a00143a487eb0ada1f5400c878701160af41e2801308ae04ec012810d0b7600d2012c2bd0e4a206c0ae80770356070c37f8121038e0fd4362816900aa028200cc0330aa200b2009c3910fa9003e000801300ba00cc00c87ad0f6e15a40078199001a1e9a007c0330aa215b435f85f304ea24040a388ff0eda05d43d2800f00a1006601985510ad20efc00c881507d61f94548800d1912017200cc3bf006615a40b08a91001a0062009c013077d00761ac8226802700040098051000a1e9c0c180330ad20074019855107550076548800c802700cc000801d00ba05f40128027002633d43d940138066009c02e817d078a004c50b80370d86022c2b3811910d61db464a81f280270ecc5b6801300fe02e414180e5005500de3d28027806601742a88027006e0ecc02f80490df200ea024c3b3058e012c2b684570d6e21cc024405f8e021f04025c08b058e159c08c80b703e500ee019805d02fa154401c856f00d61b0c321827d049900de02e80270f96009c3fa871100661544045856d02e21df2013c17d006615441e283e10852027c03586b70d861b0433886430d060be465480ad0499009602e80010f6e009441b8033013e1b04341842907c2228a012c0010f6e0f140a180250ffa1c64085878101161f3a00ec001003a1f92012c01305260a0c0ee401d80661544197801d0f4e1bf40b38770803b1efc0078019845a0172006c419017a101c0cd80aa8003000400680330aa2007402e80250f8a1dbc3df859505be2eac169856d0d8621ac2ed80370542067c1df817d192a05fc20c81a10031009602e8033004a165416f899300a202940ba802701aa02240ed80a91306042415d402780ba00944c9805102ea00cc05282df0542009c01d877704da01aa01dc03301621b0c4b9402785be1654169819f175605fc0df841900330cd40a88018804b017401985510fb61dc437e87d70ada1b0c43585db0c5e00dc013813d192a05f40124037806603f406d8050804f00cc1508c7b03560144052817500c2037410e8a3501c604bc0f7827701ae042409681c903e2172a00ec00d003a047403e898b0f7e009c5d5401d841a00040068289006600743df80950b2a0b7c0528abd010e08f200ec0330aa207d415b831f00761f6c054856d02ea1adc03d803680030034019855100020efc00e81f502be01440c183aa803b0034000801d077e1f3c019855108ae285c35b887300921b0434186b911c61b0c30a85db041a0cbc14487bf17561f0404a859505be05141f78183133e009c437804b01aa0224098815703b60204067404b847a0a8413981ab03d6028c4a9402780fa043c28482a0803b0efc19380330aa2009c02882c3009600740b983ab0279009e019818317521b04341807100de1f2a00ec8e1114a022447c8334800300341df8033001a009c0288ba903061b04341806f004e00042c8859308320072000c02700a200cc5d486c310d6060c070800100e21df43f08419080e02ac64a8249047e0e7c02b4001824a0384013800100a200cc1f7818317521b0c2ed8a9d0d7e17cc35b86710aa20be4049877c800301440198ba90d86176c43586c103060fbc19783b300be035403e8131025604fc0ac827306b60004067413f876601440c1803307de015c2b389d0824b0efc01985691522033409f87e481c3009c02880330aa204f408e806d02ea0732013c0330aa2009c1df80e1023a01b4079c17d039903861df802701fa00cc2a88c7b0ede09b42b686c310d6056402e4025804a1f92013c0fd080e00cc2b4813d034e09041df8335083200642c8819b004d00360198551109604943c3856d0d8621ac006814b00661544012806981fa27dc63d87d4801b00340198551024a15b435f85f30d821adc3c3884b0e9201a4070405f85420f0c0d5805e81c300cc0a387eb01c2061c11881d703b606fc362815101e503861e78b6080d31a0c01983ef030622643f587d50066206c4048725107a0ecc2b3806901260acc00980e50689017e18280e0801b00cc09287870aa215b436185db001a1d2402f80db81aa01f40ba80e280bf00cc2a881250ada1b0c3c3800d0e9218bc4258061124a27dc02f82a0801b0cbc01980fd001a036c0a9c2b90fa9052e3ea813981fa31ec3f589f7194a059209ac7d513ee0342092c84b006615442b686bf0be6083456389eb0fd6226c0e740eb82ca0a8206dc55101fa082c14f878703560df42b6826d0d8623fc317817313310036006837a80230f5407e80110036006418080ea818f036c0f380ed1466101c3de80db03ce03b451987a90dea00cc4ab86c30d7221ac43b81b101d100c60638031157a02ee02e87bc802f02ec00b411d85d6005a08ac41b002d043e0a5801680af00a402b40fb8aae03ea086c3e502a5042e0bc803280f70f941c9406b933e00ca032c06500f500d62ad803480ab01ac02a40ad87c202b2071c3f1131d03862a9890281bf08cc08640d988ca0dc2060c465021502e61418114814b0fc40704079829e0292032c08b063a0f14194402387a60982002c033000a02e4004856f0d8621ac011889500b5017620e80168047001408e80e301720024642818b0f0e008c07180790012)) (q (ReplayFast.packedGroup 6 0x1ac37c4005801a014400287a90dea055408086c30d7221ac43b87a701e206c4007400d801a006413a805d004a006c02d4025801200cc28b803512ad006600c808900fa00ac06887be80330024019800d00a20014018400d802e00cc028800d12ae1adc36186bf0c5e17cc02d80090aae145c4398ab5000a010c61e8018801b016c004805100ba003c0198517011e009400287a70f4a031c040800c805701f4075401b806601440c183ef13621e1a000c13d000100362b383b3018600340568053003500360048567009a00b408a80e914660034060806306c9007600485170aa605dc1f785750d6e1b0c35f88730bb617cc55a8a9d003303ec29440018076047c1208000802b2b440498117007100362a380930165002601480330012003400c8015077d0066004801904be00740224015802a002402e802b158a1eb2015c009001a017400a806f009205f4154401d819a019200cc25f0055005600c80790029003600483bf001a002400c801d006e017c3b7826d00ba269c59383e1007d00de00487a5006e1dbc024805c806f0034004801d003201e402e832b02fa32141f080b4803b002406680dd01cd005600680610011003600480dd02220424006825f009e0052006c7bf0012066400640098032048c004803306560154025806f00e21e1c3928809036e09b44ab803711fe1b0c142862f0432096400e407189e601d2037c3910031015601980090032012c1a48725101201544ab86c307221e1c1ac805a80ab00cc00c80090692012c3f583910f0e01240b5805480131f04004401980520062032c0a1015202ca027c3b507a602b410180ef009e006a00cc03300a200140328019077d00ae1da801480330064032825f019a037401580a1015203dc059402b803201441f7802b019a0274022876d030626c2022c0cd013a0114090402b800a037401d80cd00de02b410180ef009e00ac1d0406f81ba0444084825f07a60052031c3b300c6046c5e3807101a5018e081836880c3036c06b80e301b2018a01dc111021201bc08e4019806601941df806500c200640288077035600ec3b781070f8901de06e80db01c601dc07680bc80ef024405480e30076018e20380848033014403080d700ca00ec06e876f0f8a25cc35d839d003209c41828a2701290186031808900c1018e032809701c2037404c80a9080e02c201dc03b021e018201dc033077e03740888095021a0444048830501ba04240378063007501be09e811f05fa0f040d3403b8eda1cbc00c87ac8073025439b80ab016500263ea804b001208d437c803300b6311401d84df02161dba004c0330b0e012c00480390d950196025800500a1014e2cc80f8809700a4025807f00ee214412f806f00ca1e1c04f805300a203f407282b918fe028c592405384f2206c0528913157a06ac03e80530541027e087809f01fa31fa04fc78710a21d2400b80a50749019612f82b700c9015e036805680ef01bc03b80fd01ca0ae463c8c7f0652028c1e98121024a027c1e1407780ee0142037c09101ae036c089806f021e0f4c090838109a2067203bc033070601da092c25f01ba095c12a820509ae146a000c2070001048616a8000818f031c00040f181e20002060c0c10001031606280008227044c000411f8496000204ec09d000101e603c8000823b090c0004119829e0002003c0070001045e0e9800082230624000410f82520002086c1fd0001042e0e88000821308ec00040ef81de0002082c1170001037e5f3800080cb0194000406f81be000201fc06f007d03e65918000802b0054000409181220002022c045000103b61c4800081b30364000406780ce0002072c0f90001038e153800081c309a400040dd8466000206dc25d0001035e1528000812f025c000400b80160002068c14d0001033e0a48000819703b400040c3824e000205fc377000102f60c98000817307b400040b7877a0002058c319000102b60ec80008157064400040a989fa0002051c1d5000102862818000813f12040004099890a000204ac4890001024e23280008113077c000408786260002040c4bb000101fe3de8341018501c60b783de80971f54019855102f6012a02fc00101fa0b0c499404b80021e94025805101fa078c3df404b8faa00cc3d28123009601dc361886b00e20834166889700fa017c3df40778002252404c80a480e300042c386b910ee1dbc0ef86b3023d012e00081230096083416681f90f7d012e09187bf020a012a00bc017000201f40f0406f88e20002025c76d00961dc2016c07d017d0006016800106be00ca035c2b7039d018639880050f49017e0b2829c80af02241504055837e16d2029c1650fd5012e0c38056808f1f5c37e82fe80230f3c008403b801200cc1ac8540805b00cc01687b70076011c425404980122364679403b8b3a000201bc95710be220201ac6bb019500b6019802d077e0d04425402d805a00dc3a1402d805a1e040af87ce805b00d40be802d192a1f3c325889f006e1d0c15c8c7917fe20da01bc137000100d601680350e8600044dd805a806b1f3c15c89af02ca1f92016c7e5005a061c06887ce805b1f3c0148849005a1d0c01a83ef030629ec3c0403580b600a44248551005a1d0c01488490f022c342b6402d81fa31ec0c387e480570ed4519402380461aaa013c1530546) (ReplayFast.packedGroup 4 0x61432186370c5e2a8400681b7110231f411082850042020a006c009001e285c35f85f304f20d2402e8015001a04cc40d4015800a01740578087078603a42da8115076e0052009c349017500360048005001a0134007834900ba1ef439288091036285c1f586b70d861b0433888730c8619843ea8b09107a004c00d8305005e05042da81ab0126025200dc009001a0c8419d833f0872016407a82110281004e0048a1707d61b043418898801f00242a9801b02fa0eac00480130036003c00e801f009a1ddc1f5800d00121dcc3768a170d821a0c35b887302fa154c47f827d10b61dbc05385ef0642056c11b401f800a04440438119019e031405c80d5003d007600d80050012019c0be86f30031004e002800900360d243c380670025006e0028009069201743de878700ce013440d83eb0faa026c15e80c88033001400480730f89003e00280ff0ed900360918004800705cc00140058012155c0198051001a0e5c00680330ad201440078005000200643c387d5013e09e4043801d020a0f541e78aac80330024019800d00a205d4002810f001e155c2c388ff0c3609ac13c877109be023402b400f801a01440ba8005001e000409a400f801200cc28b85570b0e255c47f86b70d861ae430d827d10e621ac43b84e309e22ad40d88a3d008e))) (q (q (ReplayFast.packedGroup 3 0x37c05f85af076e002c05b4015800a003400b8013000209d400780fd164e00543bb4017800a03f403c806d017d004e002800d01fa0d240098787002b0224161829e80270024014834910a2154c007817d039a00141a480690019003e014834900ba2144002834900ba003c00680fd002a005c009881a802f0024002834900ba003c00680fd010e0f0c1db800b004d005600480050f0e0224013401392f21b0c43583490faa001400683490271003e00b800d806600242a9800f001a03cc006800f069209e40098b2700921eb40028111010e046406280b90045004e02487bc801b0024007855304f2004c50b88ff0d86) (ReplayFast.packedGroup 2 0x24005820d0aa600042b686c310d6190c317804300b6245400683411012058a006c3410f79002e00083bf0012154c2b686b910ee0e3400280090aa615b435b806700320d043ea808b057a01ea000c033000a002400680130002003c13a801519562c9c1f0800b009a204458487c480170014009800d01fa)) (q (ReplayFast.packedGroup 1 0x3c00083d50052145c2e087d50a5200f436983950866000c64a400780120014006800f000200a4003810f0082032c008400f80be0012006c001077e) (ReplayFast.packedGroup 0 0xcc00083bf0012285c00480050d7e17cc361886b0682002c13c8007001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2472505 : (runProg 6 (evenMask 217) (s2472505,get4 s2472505 0) p2472505).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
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
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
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
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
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
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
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
  intro h28 h30 h31 h32 h52 h56 h58 h63 h89 h106 h108 h110 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u95 := (R u31 Z1553 31)
  have u29 := (R u63 (R u32 (R u31 Z1557 31) 32) 63)
  have u27 := (R u63 (R u32 (R u31 Z1560 31) 32) 63)
  have u23 := (R u63 (R u32 (R u31 Z1562 31) 32) 63)
  have u15 := (R u63 (R u32 (R u31 Z1563 31) 32) 63)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u46 := (R u110 Z2329 110)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u64 := (R u63 (R u56 (R u32 Z3273 32) 56) 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2472505 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4093,(R u1 Z5 1),(R u1 Z5 1)⟩,Z954,(R u110 (R u106 Z2356 106) 110),Z3433⟩,⟨Z264,Z1220,Z2583,Z3761⟩,⟨(R u106 Z484 106),(R u101 (R u65 Z1703 65) 101),Z2788,Z3911⟩,⟨Z776,(R u110 (R u101 Z1939 101) 110),(R (R Z3102 u108 108) u122 122),Z3993⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4118,(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R Z996 u28 28) u52 52),(R u110 Z2379 110),Z3505⟩,⟨(R u71 (R Z333 u69 69) 71),(R (R Z1339 u89 89) u122 122),Z2642,Z3801⟩,⟨Z541,Z1773,(R u56 Z2875 56),Z3933⟩,⟨(R u65 Z847 65),(R u56 Z2030 56),(R (R (R Z3180 u30 30) u58 58) u64 64),Z4014⟩⟩,⟨⟨⟨Z88,Z4148,Z88,Z88⟩,Z1056,(R (R Z2459 u46 46) u64 64),Z3569⟩,⟨(R u71 Z370 71),Z1430,(R Z2696 u120 120),Z3863⟩,⟨(R Z597 u108 108),(R Z1843 u52 52),(R u121 Z2935 121),Z3953⟩,⟨Z881,(R u110 (R u106 Z2161 106) 110),(R (R (R Z3312 u96 96) u120 120) u127 127),(R Z4036 u27 27)⟩⟩,⟨⟨Z161,Z1127,Z2511,Z3656⟩,⟨Z454,Z1534,(R u56 Z2754 56),Z3885⟩,⟨(R u110 Z685 110),(R u101 Z1890 101),(R u121 Z3029 121),Z3973⟩,⟨Z906,Z2229,Z3353,(R Z4057 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4099,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z966,(R u110 (R u106 Z2362 106) 110),Z3439⟩,⟨Z285,Z1288,(R Z2592 u122 122),Z3773⟩,⟨Z493,Z1728,Z2799,Z3916⟩,⟨Z785,(R u37 (R u7 Z1973 7) 37),(R u57 Z3110 57),Z3999⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4122,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1017,(R u63 Z2388 63),Z3510⟩,⟨(R u7 Z340 7),Z1387,Z2646,Z3828⟩,⟨(R Z567 u28 28),Z1813,(R (R u56 (R Z2884 u52 52) 56) u64 64),Z3939⟩,⟨(R Z859 u89 89),Z2055,(R u110 Z3187 110),Z4020⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4155,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1072 u69 69),Z2469,Z3615⟩,⟨(R u1 Z401 1),Z1440,(R u37 Z2710 37),Z3873⟩,⟨Z628,Z1854,(R u121 Z2940 121),Z3958⟩,⟨Z887,Z2191,Z3319,(R Z4040 u27 27)⟩⟩,⟨⟨Z179,(R u71 Z1174 71),(R u121 Z2525 121),Z3670⟩,⟨Z469,Z1544,Z2760,Z3897⟩,⟨(R u71 Z736 71),(R u101 Z1898 101),Z3052,Z3978⟩,⟨Z910,Z2233,Z3384,(R Z4062 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4106,(R u65 Z23 65),(R u65 Z23 65)⟩,Z973,(R u110 (R u106 Z2368 106) 110),Z3452⟩,⟨(R u7 Z306 7),(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z2615 u52 52),Z3780⟩,⟨Z520,Z1751,Z2806,Z3923⟩,⟨Z802,(R u101 (R u71 Z1999 71) 101),(R u121 Z3136 121),Z4004⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4128,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1021,(R Z2432 u127 127),Z3519⟩,⟨(R u7 Z344 7),(R Z1391 u89 89),Z2681,Z3832⟩,⟨(R Z572 u28 28),Z1819,(R u57 Z2922 57),(R Z3943 u27 27)⟩,⟨Z868,(R u57 Z2080 57),(R Z3206 u122 122),Z4024⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4165,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1098 u30 30),Z2481,Z3619⟩,⟨(R u65 Z431 65),(R (R Z1494 u89 89) u95 95),(R u101 Z2734 101),Z3877⟩,⟨Z644,(R Z1869 u108 108),(R u63 (R u57 Z3000 57) 63),(R Z3963 u27 27)⟩,⟨Z895,Z2196,Z3328,(R Z4045 u27 27)⟩⟩,⟨⟨Z184,(R u56 Z1195 56),Z2541,Z3716⟩,⟨(R u106 Z476 106),(R u32 (R u31 Z1614 31) 32),(R u56 Z2767 56),Z3901⟩,⟨(R u71 Z749 71),(R u37 Z1906 37),(R (R (R Z3076 u28 28) u52 52) u58 58),(R Z3983 u29 29)⟩,⟨Z921,Z2243,Z3390,Z4082⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4111,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z992 u28 28) u52 52),(R u110 (R u106 Z2372 106) 110),Z3472⟩,⟨(R u71 Z322 71),Z1331,Z2624,Z3787⟩,⟨Z529,(R u106 Z1755 106),(R u63 Z2817 63),Z3927⟩,⟨(R u1 Z814 1),(R u56 Z2023 56),(R u121 Z3150 121),Z4009⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4142,(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R (R Z1049 u5 5) u23 23) u29 29),Z2444,Z3563⟩,⟨(R u71 Z366 71),Z1423,Z2688,Z3859⟩,⟨Z593,Z1831,(R u57 Z2926 57),Z3948⟩,⟨Z876,(R u121 Z2102 121),(R u63 (R u31 Z3230 31) 63),Z4029⟩⟩,⟨⟨Z157,Z1120,(R u57 Z2493 57),Z3639⟩,⟨Z443,(R (R Z1499 u89 89) u95 95),(R u101 Z2742 101),Z3881⟩,⟨(R (R Z675 u30 30) u46 46),(R u37 Z1879 37),(R u63 (R u57 Z3011 57) 63),Z3968⟩,⟨Z902,(R Z2220 u108 108),Z3337,(R Z4052 u29 29)⟩⟩,⟨⟨Z188,(R u56 (R u32 Z1200 32) 56),(R (R Z2562 u52 52) u58 58),Z3756⟩,⟨Z480,(R u37 (R u1 Z1677 1) 37),Z2771,(R Z3905 u27 27)⟩,⟨(R u32 Z772 32),(R u110 (R u101 Z1933 101) 110),Z3096,Z3988⟩,⟨Z945,(R u110 (R u101 Z2311 101) 110),Z3424,Z4089⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4094,(R u1 Z6 1),(R u1 Z6 1)⟩,Z958,(R u110 Z2358 110),Z3434⟩,⟨(R Z269 u5 5),(R (R Z1233 u96 96) u120 120),(R Z2588 u122 122),Z3762⟩,⟨(R u106 Z485 106),(R u101 (R u65 Z1704 65) 101),Z2796,Z3913⟩,⟨(R u32 Z777 32),Z1958,(R (R Z3104 u108 108) u122 122),Z3994⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4119,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1000,Z2382,Z3506⟩,⟨Z334,(R Z1340 u122 122),Z2643,Z3823⟩,⟨Z546,Z1787,(R (R u56 (R Z2880 u52 52) 56) u64 64),Z3934⟩,⟨(R u65 Z849 65),(R u56 Z2031 56),(R (R (R (R Z3181 u30 30) u46 46) u58 58) u64 64),Z4015⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4150,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1058,(R Z2460 u64 64),Z3570⟩,⟨Z387,Z1434,(R Z2698 u120 120),Z3864⟩,⟨(R Z598 u108 108),(R Z1844 u52 52),(R u121 Z2936 121),Z3954⟩,⟨Z882,(R (R (R u106 Z2167 106) u108 108) u122 122),(R (R (R Z3314 u96 96) u120 120) u127 127),(R Z4037 u27 27)⟩⟩,⟨⟨Z163,Z1128,(R u121 Z2516 121),Z3658⟩,⟨Z457,Z1535,(R u56 Z2755 56),Z3886⟩,⟨(R u110 Z693 110),(R u101 Z1892 101),(R u121 Z3039 121),Z3974⟩,⟨Z907,Z2230,Z3372,(R Z4058 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4100,(R u65 Z19 65),(R u65 Z19 65)⟩,Z969,(R u110 Z2365 110),Z3443⟩,⟨Z290,(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z2593 u122 122),Z3775⟩,⟨Z497,(R Z1734 u42 42),(R Z2801 u120 120),Z3918⟩,⟨Z791,(R u37 (R u7 Z1974 7) 37),(R u57 Z3111 57),(R Z4000 u27 27)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4123,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1018,(R u63 Z2394 63),Z3512⟩,⟨(R u7 Z341 7),(R (R Z1388 u89 89) u95 95),Z2675,Z3829⟩,⟨(R Z569 u28 28),Z1814,(R (R u56 (R Z2885 u52 52) 56) u64 64),Z3940⟩,⟨Z864,(R Z2061 u120 120),(R u110 Z3198 110),Z4021⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4156,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1076,Z2471,Z3616⟩,⟨(R u65 Z415 65),(R Z1441 u96 96),Z2722,Z3874⟩,⟨Z631,(R Z1865 u108 108),(R u121 Z2942 121),Z3960⟩,⟨Z891,Z2193,Z3321,(R Z4042 u27 27)⟩⟩,⟨⟨Z180,Z1182,(R u121 Z2529 121),Z3689⟩,⟨(R u106 Z470 106),Z1545,(R u56 Z2764 56),Z3898⟩,⟨(R u71 Z740 71),(R u101 Z1899 101),(R (R (R Z3073 u52 52) u58 58) u64 64),Z3980⟩,⟨Z911,Z2240,Z3385,(R Z4063 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4107,(R u65 Z25 65),(R u65 Z25 65)⟩,Z976,(R u110 Z2369 110),Z3456⟩,⟨(R (R (R u7 (R Z317 u5 5) 7) u15 15) u23 23),Z1325,(R Z2616 u52 52),Z3783⟩,⟨Z522,(R u106 Z1752 106),(R u56 Z2807 56),Z3924⟩,⟨(R Z805 u96 96),(R u101 (R u71 Z2000 71) 101),(R u121 Z3137 121),Z4005⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4129,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1022,(R Z2434 u127 127),Z3521⟩,⟨Z360,(R Z1392 u95 95),Z2682,Z3833⟩,⟨Z574,Z1823,(R u57 Z2923 57),(R Z3944 u29 29)⟩,⟨Z869,(R u121 (R u106 Z2093 106) 121),(R u63 (R u31 Z3226 31) 63),Z4026⟩⟩,⟨⟨Z141,(R Z1102 u30 30),(R Z2486 u108 108),Z3620⟩,⟨(R Z436 u89 89),(R (R Z1495 u89 89) u95 95),(R u101 Z2736 101),Z3878⟩,⟨(R Z647 u69 69),(R Z1870 u108 108),(R u57 Z3001 57),(R Z3964 u29 29)⟩,⟨Z897,(R Z2217 u108 108),Z3331,(R Z4047 u27 27)⟩⟩,⟨⟨Z185,(R u32 Z1196 32),Z2547,Z3718⟩,⟨Z477,(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),(R u56 Z2768 56),Z3902⟩,⟨Z758,(R u37 Z1908 37),(R (R (R Z3077 u28 28) u52 52) u64 64),Z3985⟩,⟨(R (R Z938 u23 23) u27 27),(R u110 (R u101 Z2304 101) 110),Z3395,Z4084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4112,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z993 u52 52),(R u110 (R u106 Z2373 106) 110),Z3488⟩,⟨(R u71 Z330 71),(R (R Z1336 u89 89) u122 122),Z2630,Z3789⟩,⟨Z535,(R u106 Z1758 106),(R (R Z2856 u120 120) u127 127),Z3928⟩,⟨(R u1 Z823 1),(R u56 Z2025 56),(R Z3155 u127 127),Z4010⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4144,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1050,Z2453,Z3564⟩,⟨(R u71 Z367 71),Z1424,Z2689,Z3860⟩,⟨(R Z594 u108 108),(R Z1839 u52 52),(R u57 Z2927 57),Z3949⟩,⟨Z877,(R u121 Z2106 121),(R u63 (R u31 Z3231 31) 63),Z4031⟩⟩,⟨⟨Z158,Z1123,(R u57 Z2497 57),Z3645⟩,⟨Z446,Z1531,(R u101 Z2745 101),Z3882⟩,⟨(R (R Z676 u30 30) u46 46),(R u37 Z1880 37),(R u57 Z3013 57),Z3969⟩,⟨Z903,(R Z2221 u108 108),Z3339,(R Z4053 u29 29)⟩⟩,⟨⟨Z189,(R u56 Z1201 56),(R (R Z2563 u52 52) u58 58),Z3758⟩,⟨(R u106 Z481 106),(R u37 (R u1 Z1678 1) 37),Z2772,(R Z3906 u27 27)⟩,⟨Z773,(R u110 (R u101 Z1936 101) 110),(R (R Z3099 u108 108) u122 122),Z3989⟩,⟨Z947,(R u101 Z2313 101),Z3425,Z4090⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4097,(R u1 Z7 1),(R u1 Z7 1)⟩,Z961,(R u110 Z2359 110),Z3436⟩,⟨(R Z270 u5 5),(R u57 Z1244 57),(R Z2589 u122 122),Z3763⟩,⟨(R u106 Z486 106),Z1712,Z2797,Z3914⟩,⟨(R u32 Z778 32),(R u37 (R u7 Z1962 7) 37),Z3105,Z3996⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4120,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1006,Z2383,Z3508⟩,⟨(R u7 Z337 7),Z1375,Z2644,Z3826⟩,⟨Z557,Z1791,(R (R u56 (R Z2881 u52 52) 56) u64 64),Z3935⟩,⟨(R u65 Z853 65),Z2033,(R (R (R (R Z3184 u30 30) u46 46) u58 58) u64 64),(R Z4017 u27 27)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4151,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1060,(R (R Z2461 u46 46) u64 64),Z3613⟩,⟨(R u1 Z389 1),Z1435,Z2700,Z3866⟩,⟨Z599,Z1847,(R u121 Z2937 121),Z3955⟩,⟨Z883,Z2170,(R (R (R Z3315 u96 96) u120 120) u127 127),(R Z4038 u27 27)⟩⟩,⟨⟨Z164,(R u71 Z1167 71),(R u121 Z2519 121),Z3663⟩,⟨(R Z462 u42 42),Z1536,(R u56 Z2757 56),Z3895⟩,⟨(R u110 Z694 110),(R u101 Z1895 101),(R u121 Z3040 121),Z3975⟩,⟨Z908,Z2231,Z3373,(R Z4059 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4103,(R u65 Z21 65),(R u65 Z21 65)⟩,Z970,(R u110 (R u106 Z2366 106) 110),Z3445⟩,⟨(R Z295 u69 69),(R (R (R Z1311 u28 28) u30 30) u58 58),Z2594,Z3776⟩,⟨(R (R Z514 u15 15) u27 27),(R u106 Z1749 106),(R Z2803 u120 120),Z3919⟩,⟨Z795,(R u101 (R u71 Z1988 71) 101),(R u63 (R u57 Z3116 57) 63),(R Z4001 u29 29)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4126,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1019,Z2409,Z3514⟩,⟨(R u7 Z342 7),(R (R Z1389 u89 89) u95 95),Z2676,Z3830⟩,⟨(R Z570 u28 28),Z1817,(R u57 Z2919 57),Z3941⟩,⟨Z865,Z2064,(R u110 Z3200 110),Z4022⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4159,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1088,(R u110 Z2475 110),Z3617⟩,⟨(R u65 Z418 65),(R Z1445 u96 96),(R u101 Z2729 101),Z3875⟩,⟨Z635,(R Z1866 u108 108),(R (R u121 (R Z2945 u89 89) 121) u122 122),Z3961⟩,⟨Z892,Z2194,Z3322,(R Z4043 u27 27)⟩⟩,⟨⟨Z181,(R u32 Z1193 32),(R u121 Z2532 121),Z3691⟩,⟨Z472,Z1546,(R u56 Z2765 56),Z3899⟩,⟨(R u71 Z742 71),(R u101 Z1901 101),(R (R (R (R Z3074 u28 28) u52 52) u58 58) u64 64),Z3981⟩,⟨Z913,Z2241,Z3386,Z4079⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4108,(R u65 Z26 65),(R u65 Z26 65)⟩,Z982,(R u110 Z2370 110),Z3458⟩,⟨(R u71 Z320 71),Z1326,(R Z2618 u52 52),Z3784⟩,⟨Z523,(R u106 Z1753 106),(R u63 (R u56 Z2808 56) 63),Z3925⟩,⟨(R Z808 u96 96),Z2011,(R u121 Z3138 121),Z4006⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4140,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1023,Z2435,Z3528⟩,⟨(R u71 Z362 71),(R (R Z1393 u89 89) u95 95),Z2683,Z3854⟩,⟨Z575,Z1825,(R u57 Z2924 57),Z3946⟩,⟨Z873,(R u121 (R u106 Z2096 106) 121),(R u63 (R u31 Z3227 31) 63),Z4027⟩⟩,⟨⟨Z155,Z1109,Z2488,Z3632⟩,⟨Z440,(R (R Z1496 u89 89) u95 95),(R u101 Z2738 101),Z3879⟩,⟨Z652,(R u37 Z1873 37),(R u57 Z3002 57),Z3966⟩,⟨Z899,(R Z2218 u108 108),Z3333,(R Z4048 u27 27)⟩⟩,⟨⟨Z186,(R u56 (R u32 Z1197 32) 56),Z2548,Z3719⟩,⟨Z478,(R u37 (R u1 Z1666 1) 37),(R u56 Z2769 56),Z3903⟩,⟨(R u32 Z770 32),(R u37 Z1909 37),(R (R (R (R Z3078 u28 28) u52 52) u58 58) u64 64),Z3986⟩,⟨(R (R Z943 u23 23) u27 27),(R u110 (R u101 Z2307 101) 110),Z3412,Z4087⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4116,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R (R Z994 u28 28) u52 52),(R u110 (R u106 Z2374 106) 110),Z3500⟩,⟨(R u71 Z331 71),(R (R Z1337 u89 89) u122 122),Z2636,Z3791⟩,⟨Z538,Z1761,(R (R Z2857 u120 120) u127 127),Z3929⟩,⟨(R u65 Z840 65),(R u56 Z2028 56),Z3158,Z4011⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4145,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1051,(R (R Z2456 u46 46) u64 64),Z3566⟩,⟨(R u71 Z368 71),Z1428,Z2693,Z3861⟩,⟨(R Z595 u108 108),(R Z1841 u52 52),(R u57 Z2928 57),Z3950⟩,⟨Z878,(R u110 (R u106 Z2148 106) 110),(R (R u63 Z3232 63) u64 64),Z4032⟩⟩,⟨⟨Z159,Z1124,(R u57 Z2499 57),Z3651⟩,⟨Z451,Z1532,Z2748,Z3883⟩,⟨(R (R Z678 u30 30) u46 46),(R u37 (R Z1888 u5 5) 37),(R u121 Z3027 121),Z3970⟩,⟨Z904,Z2222,Z3341,(R Z4054 u29 29)⟩⟩,⟨⟨Z190,(R u56 (R u32 Z1202 32) 56),(R (R Z2565 u52 52) u58 58),Z3759⟩,⟨(R u106 Z482 106),(R u101 (R u65 Z1692 65) 101),Z2784,(R Z3907 u29 29)⟩,⟨(R u32 Z774 32),(R u101 Z1937 101),(R Z3100 u122 122),Z3991⟩,⟨Z948,(R u101 Z2316 101),Z3427,Z4091⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4098,(R u1 Z15 1),(R u1 Z15 1)⟩,Z964,(R u110 (R u106 Z2361 106) 110),Z3437⟩,⟨Z284,(R u57 Z1245 57),(R Z2591 u122 122),Z3764⟩,⟨Z487,Z1724,Z2798,Z3915⟩,⟨(R Z780 u15 15),(R u37 (R u7 Z1971 7) 37),(R u63 (R u57 Z3106 57) 63),Z3997⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4121,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1010,(R u63 Z2385 63),Z3509⟩,⟨(R u7 Z339 7),Z1377,Z2645,Z3827⟩,⟨Z564,Z1799,(R (R u56 Z2883 56) u64 64),Z3936⟩,⟨(R u65 Z856 65),Z2048,Z3186,(R Z4018 u29 29)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4153,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1067,(R u110 Z2464 110),Z3614⟩,⟨(R u1 Z396 1),Z1436,(R u37 Z2703 37),Z3868⟩,⟨(R (R (R Z625 u5 5) u15 15) u29 29),Z1848,(R u121 Z2939 121),Z3957⟩,⟨Z884,Z2188,Z3317,(R Z4039 u27 27)⟩⟩,⟨⟨Z178,(R u71 Z1171 71),(R u121 Z2523 121),Z3665⟩,⟨Z467,Z1543,Z2758,Z3896⟩,⟨Z699,(R u101 Z1896 101),(R u121 Z3041 121),Z3977⟩,⟨Z909,Z2232,Z3382,(R Z4060 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4104,(R u65 Z22 65),(R u65 Z22 65)⟩,Z971,(R u110 (R u106 Z2367 106) 110),Z3446⟩,⟨(R Z297 u69 69),(R (R Z1312 u28 28) u58 58),Z2613,Z3778⟩,⟨(R (R Z519 u15 15) u27 27),Z1750,(R Z2805 u120 120),Z3920⟩,⟨Z797,(R u101 (R u71 Z1997 71) 101),(R u63 (R u57 Z3117 57) 63),Z4003⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4127,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1020,Z2415,Z3515⟩,⟨(R u7 Z343 7),(R (R Z1390 u89 89) u95 95),Z2677,Z3831⟩,⟨(R Z571 u28 28),Z1818,(R u57 Z2920 57),Z3942⟩,⟨Z866,(R u57 Z2076 57),(R u110 Z3204 110),Z4023⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4160,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1097 u30 30),(R u110 Z2477 110),Z3618⟩,⟨(R u65 Z424 65),(R Z1446 u96 96),(R u101 Z2732 101),Z3876⟩,⟨Z637,(R Z1868 u108 108),Z2999,Z3962⟩,⟨Z894,Z2195,Z3327,(R Z4044 u27 27)⟩⟩,⟨⟨Z182,Z1194,Z2537,Z3696⟩,⟨(R u106 Z473 106),(R Z1552 u96 96),(R u56 Z2766 56),Z3900⟩,⟨(R u71 Z746 71),(R u101 (R Z1904 u69 69) 101),(R (R (R Z3075 u28 28) u58 58) u64 64),(R Z3982 u27 27)⟩,⟨Z917,Z2242,Z3388,Z4080⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4109,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z991 u28 28),(R u110 Z2371 110),Z3469⟩,⟨(R u71 Z321 71),Z1328,(R Z2619 u52 52),Z3786⟩,⟨Z525,Z1754,(R u63 (R u56 Z2811 56) 63),Z3926⟩,⟨Z811,Z2022,(R u121 Z3149 121),Z4007⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4141,(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R (R Z1044 u5 5) u23 23) u29 29),Z2440,Z3534⟩,⟨(R u71 Z365 71),Z1422,Z2687,Z3858⟩,⟨Z580,Z1829,(R u57 Z2925 57),Z3947⟩,⟨Z875,(R u121 (R u106 Z2100 106) 121),(R u63 (R u31 Z3229 31) 63),Z4028⟩⟩,⟨⟨Z156,Z1111,(R u57 Z2490 57),Z3635⟩,⟨Z441,(R Z1498 u89 89),(R u101 Z2740 101),Z3880⟩,⟨(R Z673 u30 30),(R u37 Z1876 37),(R u63 (R u57 Z3010 57) 63),Z3967⟩,⟨Z901,(R Z2219 u108 108),Z3335,(R Z4051 u29 29)⟩⟩,⟨⟨Z187,(R u32 Z1199 32),Z2560,Z3722⟩,⟨(R u106 Z479 106),(R u37 (R u1 Z1672 1) 37),Z2770,Z3904⟩,⟨Z771,(R u37 Z1911 37),Z3085,Z3987⟩,⟨Z944,(R u110 (R u101 Z2310 101) 110),Z3415,Z4088⟩⟩⟩,⟨⟨⟨⟨Z35,Z4117,Z35,Z35⟩,(R (R Z995 u28 28) u52 52),(R u110 Z2375 110),Z3501⟩,⟨(R u71 Z332 71),(R (R Z1338 u89 89) u122 122),Z2641,Z3792⟩,⟨Z540,Z1765,(R u56 Z2869 56),Z3930⟩,⟨(R u65 Z843 65),Z2029,(R (R (R Z3179 u46 46) u58 58) u64 64),Z4012⟩⟩,⟨⟨⟨Z87,Z4147,Z87,Z87⟩,Z1054,(R (R Z2458 u46 46) u64 64),Z3568⟩,⟨(R u71 Z369 71),Z1429,(R Z2694 u120 120),Z3862⟩,⟨(R Z596 u108 108),(R Z1842 u52 52),(R (R u57 Z2929 57) u58 58),Z3952⟩,⟨Z879,(R u110 (R u106 Z2150 106) 110),Z3302,(R (R Z4034 u27 27) u29 29)⟩⟩,⟨⟨Z160,Z1125,(R u57 Z2503 57),Z3654⟩,⟨Z452,Z1533,Z2753,Z3884⟩,⟨(R u110 Z682 110),(R u101 Z1889 101),(R u121 Z3028 121),Z3972⟩,⟨Z905,Z2228,Z3351,(R Z4055 u29 29)⟩⟩,⟨⟨Z261,Z1209,(R (R Z2567 u52 52) u58 58),Z3760⟩,⟨Z483,(R u101 (R u65 Z1698 65) 101),Z2786,(R Z3908 u29 29)⟩,⟨(R u32 Z775 32),(R u101 Z1938 101),(R (R Z3101 u108 108) u122 122),Z3992⟩,⟨Z952,(R u101 Z2317 101),Z3432,Z4092⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2472505 ok2472505)
