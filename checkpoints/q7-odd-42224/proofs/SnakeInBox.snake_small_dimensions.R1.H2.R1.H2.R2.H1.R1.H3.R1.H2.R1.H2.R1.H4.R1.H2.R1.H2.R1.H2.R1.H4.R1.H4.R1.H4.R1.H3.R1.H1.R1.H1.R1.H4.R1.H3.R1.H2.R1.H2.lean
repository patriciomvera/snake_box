import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1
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
private def s2479496 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 14362001472) (lf 286725) (lf 286725)) (lf 97318390292621) (lf 68725987057741) (lf 3162371)) (node (node (lf 1187857) (lf 125359358771296) (lf 1187857) (lf 1187857)) (lf 1396149973036613654) (lf 1062975421309026468) (lf 3522871)) (node (lf 120407194820755) (lf 125908377215173) (lf 130307497500845) (lf 3416479)) (node (lf 6644080675) (lf 132505178546321) (lf 9224480056518695862450) (lf 11543273516))) (node (node (node (lf 2483200005) (lf 15301640259) (lf 2483200005) (lf 2483200005)) (lf 4228259887) (lf 140202833862875) (lf 3244303)) (node (lf 10134659219) (lf 9224227824150619963546) (lf 1108012517094375590) (lf 3244363)) (node (lf 88521223397517) (lf 114912455614661) (lf 140203907735727) (lf 442375)) (node (lf 15369281699) (lf 51132995624981) (lf 16980599019) (lf 548916))) (node (node (node (lf 1237127) (lf 126457259802696) (lf 1237127) (lf 1237127)) (lf 35737416622125) (lf 12986944728738600452128) (lf 3490077)) (node (lf 10537312403) (lf 35738356211743) (lf 16040960235) (lf 3318163)) (node (lf 6375596059) (lf 1679555) (lf 132507192107185) (lf 15033491552)) (node (lf 11879637157) (lf 12617996332616565440534) (lf 1153060609606975724) (lf 1597494))) (node (node (node (lf 112711552966797) (lf 16913129596) (lf 112711552966797) (lf 112711552966797)) (lf 3959857203) (lf 15369789603) (lf 3457325)) (node (lf 1237141) (lf 175926223028256) (lf 68726792233005) (lf 3309935)) (node (lf 53330676293663) (lf 13758931085) (lf 1666398938913718322) (lf 13087506460)) (node (lf 129205167055019) (lf 794709) (lf 140204310257855) (lf 12482895930)))) (node (node (node (node (lf 1204357) (lf 16107044928) (lf 1204357) (lf 1204357)) (lf 130303739125901) (lf 68725718556701) (lf 3285391)) (node (node (lf 5436088337) (lf 139653010145376) (lf 5436088337) (lf 5436088337)) (lf 11585104751532957909018) (lf 1892455) (lf 3522875)) (node (lf 981871590655615122) (lf 117111747289221) (lf 1957999) (lf 3539325)) (node (lf 11476967587) (lf 1728595) (lf 17114783975) (lf 13892943916))) (node (node (node (lf 11074084997) (lf 16107044931) (lf 11074084997) (lf 11074084997)) (lf 4228243495) (lf 140202833862815) (lf 3178773)) (node (lf 10403111059) (lf 139100906021037) (lf 843877) (lf 3457357)) (node (lf 6936696433977169445004) (lf 936859236700815496) (lf 140203773452463) (lf 524295)) (node (lf 15369281669) (lf 12544200348022960848916) (lf 17114816731) (lf 1695796))) (node (node (node (lf 13490004101) (lf 14227767375) (lf 13490004101) (lf 13490004101)) (lf 62126769446929) (lf 123709957996704) (lf 3293473)) (node (lf 14295474325) (lf 69823216705591) (lf 16040943787) (lf 3514795)) (node (lf 10805829787) (lf 1925315) (lf 141303419347121) (lf 15436144742)) (node (lf 1368201) (lf 999917328870719638) (lf 1139548161054703804) (lf 14227767350))) (node (node (node (lf 647185) (lf 123159530176596) (lf 647185) (lf 647185)) (lf 3691405347) (lf 1876069) (lf 3309873)) (node (lf 1319061) (lf 680003) (lf 132507057873069) (lf 3457393)) (node (lf 10625756950164884652048) (lf 1712335) (lf 2007251) (lf 116558702215196)) (node (lf 1053944579064422562) (lf 1794139) (lf 9445881521099733975230) (lf 123157785346106)))) (node (node (node (node (lf 1335431) (lf 13423370312) (lf 1335431) (lf 1335431)) (lf 8707709976289488486564) (lf 1826911) (lf 3350935)) (node (node (lf 11879587985) (lf 139653278580836) (lf 11879587985) (lf 11879587985)) (lf 103916399648923) (lf 61029808365607) (lf 3440961)) (node (lf 51129237069845) (lf 8412634141899923931268) (lf 69826438324327) (lf 3441023)) (node (lf 1351717) (lf 14698586323) (lf 8523849851) (lf 125355869110316))) (node (node (node (lf 13221601413) (lf 17046683715) (lf 13221601413) (lf 13221601413)) (lf 11745452199) (lf 9371954918371161129118) (lf 3227927)) (node (lf 1220629) (lf 138551150198940) (lf 827465) (lf 3211609)) (node (lf 846763051944411276) (lf 114362699776136) (lf 1974385) (lf 13422878792)) (node (lf 56628540137507) (lf 134154714497172) (lf 2072701) (lf 15301640244))) (node (node (node (lf 13490069641) (lf 15033172047) (lf 13490069641) (lf 13490069641)) (lf 16174686383) (lf 140752589553824) (lf 3227943)) (node (lf 1237015) (lf 140200551866543) (lf 68726792478821) (lf 3424613)) (node (lf 12819095707) (lf 6241755205) (lf 9445818464107209818288) (lf 16912539772)) (node (lf 58827831877675) (lf 9076798001593970114710) (lf 1720444884832075838) (lf 15435874358))) (node (node (node (lf 9961593105864873607174) (lf 138552693194836) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 102266595197074) (lf 7315693605) (lf 3473717)) (node (lf 50031738724379) (lf 1728707) (lf 139104396091621) (lf 3424627)) (node (lf 10805813393) (lf 1712209) (lf 2023635) (lf 126454307012636)) (node (lf 59926403964965) (lf 14967070931) (lf 141304359002353) (lf 138550948364346)))) (node (node (node (node (lf 873787397950718084) (lf 14362001475) (lf 873787397950718084) (lf 873787397950718084)) (lf 8707709976289488437388) (lf 69825364418591) (lf 3547567)) (node (node (lf 1204243) (lf 138554572243056) (lf 1204243) (lf 1204243)) (lf 102816351084699) (lf 135805189808295) (lf 3547567)) (node (lf 10478164982626875817996) (lf 7896134315035445444742) (lf 140203907735787) (lf 11543085063)) (node (lf 55528894341157) (lf 14698569875) (lf 8523833451) (lf 139649520484396))) (node (node (node (lf 7231862348606289805445) (lf 116561655005256) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 16040452263) (lf 6510338129) (lf 3244315)) (node (lf 46731190509573) (lf 35738356244527) (lf 8255283307) (lf 3277149)) (node (lf 2214846487) (lf 876623) (lf 7584194609) (lf 14228185172)) (node (lf 15503515811) (lf 1761367) (lf 1711436586065690716) (lf 17046683700))) (node (node (node (lf 95117487743109) (lf 15436734566) (lf 95117487743109) (lf 95117487743109)) (lf 16174686353) (lf 6913024035) (lf 3244331)) (node (lf 10671546515) (lf 139650796044446) (lf 68727060930605) (lf 3228009)) (node (lf 14966841503) (lf 100344827939109294114897932) (lf 1007699) (lf 10469408796)) (node (lf 102815948431523) (lf 6510272585) (lf 141304358953151) (lf 12482773050))) (node (node (node (lf 1302663) (lf 126458199326806) (lf 1302663) (lf 1302663)) (lf 169328347742228) (lf 134706081079493) (lf 3408183)) (node (lf 120407194837147) (lf 97926681115941660810297348) (lf 139104396091565) (lf 3187075)) (node (lf 1008894837821505680) (lf 123709085556881) (lf 2056371) (lf 11543150636)) (node (lf 11068532859376786292748) (lf 68725987057755) (lf 141304291885296) (lf 13422362688))))) (node (node (node (node (node (lf 286739) (lf 15033172032) (lf 286739) (lf 286739)) (lf 103915460059301) (lf 68725987057693) (lf 3195139)) (node (node (lf 2214731789) (lf 126458870415456) (lf 2214731789) (lf 2214731789)) (lf 1531963) (lf 1099004218327990436) (lf 3359035)) (node (lf 120409073901723) (lf 117111478853765) (lf 139104127393965) (lf 3441021)) (node (lf 2886000675) (lf 132506252353681) (lf 16980549861) (lf 13087637548))) (node (node (node (lf 4630683653) (lf 15302418532) (lf 4630683653) (lf 4630683653)) (lf 7449485359) (lf 123710025195679) (lf 3260687)) (node (lf 10403094675) (lf 9224218816401005428890) (lf 1108016365720617126) (lf 3260747)) (node (lf 103914386186389) (lf 110514274869385) (lf 140203773485287) (lf 1105974)) (node (lf 125905692565667) (lf 6241820741) (lf 16980599003) (lf 1597492))) (node (node (node (lf 1368199) (lf 131954818023496) (lf 1368199) (lf 1368199)) (lf 62126769446959) (lf 141302345490641) (lf 3522845)) (node (lf 14295408787) (lf 69823350956087) (lf 15906726115) (lf 3342687)) (node (lf 4228112407) (lf 1794253) (lf 141303419363537) (lf 15301640199)) (node (lf 1368229) (lf 135804653068487) (lf 9445872513900345131196) (lf 13422362678))) (node (node (node (lf 918820095555379332) (lf 17046683727) (lf 918820095555379332) (lf 918820095555379332)) (lf 3557187619) (lf 15772475619) (lf 3178801)) (node (lf 1319063) (lf 1441187619047604256) (lf 110016382146554406048989228) (lf 3342703)) (node (lf 35736342732817) (lf 663631) (lf 2023669) (lf 109961632350236)) (node (lf 129205167022243) (lf 696393) (lf 140203773386943) (lf 13893058618)))) (node (node (node (node (lf 1335429) (lf 16912449600) (lf 1335429) (lf 1335429)) (lf 130304812916909) (lf 68725718491165) (lf 3293443)) (node (node (lf 5436219409) (lf 126459138850916) (lf 5436219409) (lf 5436219409)) (lf 105016045559987) (lf 7449927779) (lf 3350935)) (node (lf 981886983952621714) (lf 125907840311429) (lf 69826572574827) (lf 3359103)) (node (lf 11476983971) (lf 5839167571) (lf 17114783959) (lf 116559775957036))) (node (node (node (lf 13221568645) (lf 16107724912) (lf 13221568645) (lf 13221568645)) (lf 7449468967) (lf 140202699612375) (lf 3227925)) (node (lf 12013723795) (lf 139100906021021) (lf 925799) (lf 3424597)) (node (lf 720662262378037388) (lf 936859236700815496) (lf 8855513644349823500462) (lf 1105984)) (node (lf 125905692565637) (lf 117112149942421) (lf 17114816699) (lf 14227767348))) (node (node (node (lf 13490004101) (lf 14228774996) (lf 13490004101) (lf 13490004101)) (lf 11216124826914795126800) (lf 140752589668512) (lf 3178789)) (node (lf 14295408773) (lf 69823216705583) (lf 9224444023324234498218) (lf 3539297)) (node (lf 12819112095) (lf 1925339) (lf 1153054011731837136) (lf 16107044871)) (node (lf 1450149) (lf 1108007568553951382) (lf 1153060609204256956) (lf 14362001462))) (node (node (node (lf 385055) (lf 125358553464916) (lf 385055) (lf 385055)) (lf 3691405331) (lf 7315693667) (lf 3375413)) (node (lf 1220745) (lf 811075) (lf 139104127639781) (lf 3482023)) (node (lf 10805829789) (lf 1695943) (lf 2007219) (lf 117658213859356)) (node (lf 1417261) (lf 6376104027) (lf 9445881521099197104318) (lf 125356808634426)))) (node (node (node (node (lf 1335443) (lf 1597519) (lf 1335443) (lf 1335443)) (lf 8707655931444491223180) (lf 69825498701915) (lf 3416479)) (node (node (lf 14027071633) (lf 131956831289446) (lf 14027071633) (lf 14027071633)) (lf 138001394393259) (lf 13208364209366475784230) (lf 3473729)) (node (lf 18143888187405) (lf 8412670172895966150788) (lf 69826438291503) (lf 3473791)) (node (lf 29140078338083) (lf 14295916691) (lf 8389615723) (lf 126455380754476))) (node (node (node (lf 11074183301) (lf 17047249022) (lf 11074183301) (lf 11074183301)) (lf 12819226795) (lf 9371950412022486253726) (lf 3277079)) (node (lf 29139004465171) (lf 138551150084252) (lf 925769) (lf 3227993)) (node (lf 846764701413179532) (lf 647245) (lf 7584211053) (lf 1105999)) (node (lf 56628540203047) (lf 1098995421161226388) (lf 1711436586065690716) (lf 15435874356))) (node (node (node (lf 1646729) (lf 15301640271) (lf 1646729) (lf 1646729)) (lf 11879686289) (lf 1859683) (lf 3309863)) (node (lf 47832446984211) (lf 140200551866527) (lf 68726792478765) (lf 3457381)) (node (lf 14966579355) (lf 7315497029) (lf 1153054011731607728) (lf 17046683655)) (node (lf 10994736874783114616866) (lf 6510272597) (lf 1720444884831944766) (lf 16107044918))) (node (node (node (lf 1187975) (lf 139652204838996) (lf 1187975) (lf 1187975)) (lf 169328347856932) (lf 6778560549) (lf 3506485)) (node (lf 10404368998033204142098) (lf 1859779) (lf 132507057823949) (lf 3539315)) (node (lf 15100813469) (lf 123709085556937) (lf 2023603) (lf 131951865233436)) (node (lf 26941055082509) (lf 16846151899) (lf 141304359002337) (lf 139650460008506)))) (node (node (node (node (lf 1089541) (lf 14362894422) (lf 1089541) (lf 1089541)) (lf 1433647) (lf 105784551419033653416149022) (lf 3383707)) (node (node (lf 1543675923) (lf 139654083887216) (lf 1543675923) (lf 1543675923)) (lf 7010609527555859234970) (lf 1108016365720846534) (lf 3227973)) (node (lf 10478164980977407000588) (lf 8486430125394151096454) (lf 132507192090799) (lf 11543830572)) (node (lf 55528894275589) (lf 1744981) (lf 8523833435) (lf 442420))) (node (node (node (lf 188423) (lf 117661166649416) (lf 188423) (lf 188423)) (lf 16040583343) (lf 6510338081) (lf 3277083)) (node (lf 46732801187861) (lf 35738356244511) (lf 7315742763) (lf 3211615)) (node (lf 4228128799) (lf 745539) (lf 13577312605488510795824) (lf 14362001415)) (node (lf 15503581351) (lf 6376054867) (lf 208915598770268) (lf 12482723894))) (node (node (node (lf 95118293082253) (lf 16107044943) (lf 95118293082253) (lf 95118293082253)) (lf 1080961229026328720) (lf 106993846205060452603936802) (lf 3309867)) (node (lf 14429642899) (lf 139650795946142) (lf 62129722466349) (lf 3309933)) (node (lf 8191210140627843104918) (lf 14027432133) (lf 1007667) (lf 10469425180)) (node (lf 129204227498147) (lf 794711) (lf 141304358887647) (lf 12482797626))) (node (node (node (lf 1433735) (lf 131955757547606) (lf 1433735) (lf 1433735)) (lf 1396149973036711974) (lf 130307497435301) (lf 3424567)) (node (lf 102814874558611) (lf 117111747322053) (lf 132507057627309) (lf 3219847)) (node (lf 1335331) (lf 132505178579089) (lf 1859795) (lf 11543167020)) (node (lf 11068532857727317475340) (lf 68725718605909) (lf 141304291885280) (lf 647232))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 15301640256) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 95119232770189) (lf 68725718556749) (lf 3227907)) (node (node (lf 3288473613) (lf 131956428636256) (lf 3288473613) (lf 3288473613)) (lf 11584834533905444192282) (lf 9003074083391570215076) (lf 3391803)) (node (lf 120409073868947) (lf 125907571875973) (lf 8855504637150434525356) (lf 3473789)) (node (lf 6644097059) (lf 8855378520966094717072) (lf 16980549845) (lf 109962706092076))) (node (node (node (lf 4630814725) (lf 15435874371) (lf 4630814725) (lf 4630814725)) (lf 3154468903) (lf 140202833862871) (lf 3293455)) (node (lf 12013707411) (lf 9224227823600260169882) (lf 9076870067985174806694) (lf 3293515)) (node (lf 103914386186381) (lf 114912455614601) (lf 131407411994799) (lf 12482723847)) (node (lf 11611185285) (lf 6241820693) (lf 16980598971) (lf 13422362676))) (node (node (node (lf 1630343) (lf 138551887888456) (lf 1630343) (lf 1630343)) (lf 35737416605713) (lf 141302345490593) (lf 3178785)) (node (lf 117108525670547) (lf 69823350956079) (lf 15906726059) (lf 3408225)) (node (lf 6375596055) (lf 1925325) (lf 141303419363505) (lf 15301927012)) (node (lf 11208532105) (lf 122609976533143) (lf 1153060609606975676) (lf 647222))) (node (node (node (lf 918828891648401540) (lf 17047347326) (lf 918828891648401540) (lf 918828891648401540)) (lf 3557187603) (lf 15504007331) (lf 3244337)) (node (lf 1237129) (lf 175926222913568) (lf 132507057873125) (lf 3408241)) (node (lf 53330676293661) (lf 778319) (lf 2056437) (lf 10469629980)) (node (lf 837765199746654370) (lf 794697) (lf 9445881521099734106334) (lf 116560715481146)))) (node (node (node (node (lf 1597573) (lf 17046683712) (lf 1597573) (lf 1597573)) (lf 130303739076749) (lf 105180088500219139439820828) (lf 3318163)) (node (node (lf 10805715085) (lf 131956697071716) (lf 10805715085) (lf 10805715085)) (lf 105016045559979) (lf 6913024039) (lf 3375425)) (node (lf 1286173) (lf 125908377182341) (lf 69826572574823) (lf 3383707)) (node (lf 12013854883) (lf 5704933395) (lf 16577781975) (lf 117659287601196))) (node (node (node (lf 10000375941) (lf 16912449603) (lf 10000375941) (lf 10000375941)) (lf 12819243183) (lf 140202699579551) (lf 3162391)) (node (lf 14161207443) (lf 139100905906333) (lf 843849) (lf 3490133)) (node (lf 846764701413228692) (lf 110514207752328) (lf 9372026984762365821102) (lf 1597575)) (node (lf 1026915284114751620) (lf 134154714497220) (lf 16846250171) (lf 14362001460))) (node (node (node (lf 1187977) (lf 14362001487) (lf 1187977) (lf 1187977)) (lf 11879702701) (lf 1153045214564843680) (lf 3227941)) (node (lf 117108525670533) (lf 69823216705567) (lf 1941613) (lf 3309923)) (node (lf 14966595743) (lf 1053962173398220994) (lf 1153054011731837104) (lf 16107233392)) (node (lf 96768164659336) (lf 1108003719927611542) (lf 2089087) (lf 15033172022))) (node (node (node (lf 647199) (lf 126458065109076) (lf 647199) (lf 647199)) (lf 12550824099) (lf 6778806309) (lf 3391797)) (node (lf 87970997764232) (lf 1614019) (lf 130307900350637) (lf 3359091)) (node (lf 123705863954589) (lf 1827023) (lf 2056439) (lf 123155772080156)) (node (lf 26941055131685) (lf 6241869851) (lf 9445881518900173848766) (lf 126456320278586)))) (node (node (node (node (lf 1597587) (lf 14227767363) (lf 1597587) (lf 1597587)) (lf 8707709976289488486540) (lf 69825498701855) (lf 3449251)) (node (node (lf 14027202705) (lf 138553901154406) (lf 14027202705) (lf 14027202705)) (lf 105015911276699) (lf 127008828350631) (lf 3506497)) (node (lf 51129505521685) (lf 1630279) (lf 110620845065368920025317422) (lf 3539327)) (node (lf 55528894275619) (lf 14698602707) (lf 8389615707) (lf 131952938975276))) (node (node (node (lf 13221666949) (lf 13422420040) (lf 13221666949) (lf 13221666949)) (lf 16040452267) (lf 1843297) (lf 3293463)) (node (lf 46732801122323) (lf 1564735) (lf 1621357445350457416) (lf 3342681)) (node (lf 1302559) (lf 876621) (lf 7584211025) (lf 1695879)) (node (lf 10847144907794593103878) (lf 1098995421161226388) (lf 208915598884972) (lf 16107044916))) (node (node (node (lf 42334217805837) (lf 15302516836) (lf 42334217805837) (lf 42334217805837)) (lf 16174686381) (lf 6913040483) (lf 3326247)) (node (lf 47832447049751) (lf 105015844126878) (lf 68727060930661) (lf 3457383)) (node (lf 12819095703) (lf 7315628109) (lf 1153054011597390000) (lf 17046757502)) (node (lf 10994736881380318601250) (lf 5839167561) (lf 1720444884026638398) (lf 16912449590))) (node (node (node (lf 1302673) (lf 123159664394326) (lf 1302673) (lf 1302673)) (lf 169328347856916) (lf 13134568224772871192612) (lf 3522869)) (node (lf 10404369013426501148690) (lf 1613893) (lf 132507057823917) (lf 3252619)) (node (lf 123705863938193) (lf 132505178579145) (lf 2056419) (lf 138548935098396)) (node (lf 59926672416805) (lf 14967070875) (lf 141304358904033) (lf 548928)))) (node (node (node (node (lf 2483134469) (lf 15033172035) (lf 2483134469) (lf 2483134469)) (lf 3288719403) (lf 105785658223678075989245982) (lf 3162383)) (node (node (lf 1812111379) (lf 139654889193596) (lf 1812111379) (lf 1812111379)) (lf 9224227824150620029098) (lf 1108016365720846502) (lf 3342661)) (node (lf 10478164982626875768844) (lf 8486466157489704943750) (lf 140203907735783) (lf 425991)) (node (lf 10773348923200854310916) (lf 6241820755) (lf 8523833403) (lf 12482723892))) (node (node (node (lf 319495) (lf 123158724870216) (lf 319495) (lf 319495)) (lf 8781505959783715651750) (lf 6510321697) (lf 3326235)) (node (lf 46732801122309) (lf 69823350956091) (lf 7449960547) (lf 3277151)) (node (lf 6375612447) (lf 876635) (lf 141303419363565) (lf 14362402902)) (node (lf 127005338427555) (lf 5839151127) (lf 141304224768237) (lf 524342))) (node (node (node (lf 95118293049477) (lf 16107823216) (lf 95118293049477) (lf 95118293049477)) (lf 1466419) (lf 15504023779) (lf 3326251)) (node (lf 14429708439) (lf 35738356162593) (lf 68726792429645) (lf 3211631)) (node (lf 1318945) (lf 15906513101) (lf 811059) (lf 102265050841116)) (node (lf 129205167038635) (lf 712777) (lf 141304358887615) (lf 13087752250))) (node (node (node (lf 1433759) (lf 138552827412566) (lf 1433759) (lf 1433759)) (lf 1396149973036711958) (lf 1099008066820260036) (lf 3473719)) (node (lf 120409073885339) (lf 125907840344261) (lf 139104127590605) (lf 3375485)) (node (lf 2617548835) (lf 132506252353737) (lf 1859763) (lf 102266124582956)) (node (lf 11068532859376786243596) (lf 68725718605853) (lf 141304291786976) (lf 1695808))))) (node (node (node (node (node (lf 1106053) (lf 15435874368) (lf 1106053) (lf 1106053)) (lf 103915460059277) (lf 51132995575837) (lf 3252619)) (node (node (lf 3288604689) (lf 138553498501216) (lf 3288604689) (lf 3288604689)) (lf 11585104751532957909034) (lf 1099008066820014244) (lf 3440955)) (node (lf 837756402579759250) (lf 125908377247941) (lf 9298240007368015970476) (lf 3506557)) (node (lf 11208532131) (lf 8855446076609906966672) (lf 16443547861) (lf 11543371820))) (node (node (node (lf 9463472261) (lf 15436636262) (lf 9463472261) (lf 9463472261)) (lf 7449468971) (lf 123710025162911) (lf 3326223)) (node (lf 14161191059) (lf 103916399599773) (lf 7584145509) (lf 3342667)) (node (lf 103914386137229) (lf 114362699792580) (lf 140203773485231) (lf 12483354682)) (node (lf 15369347237) (lf 5704818709) (lf 17114816747) (lf 647220))) (node (node (node (lf 1122437) (lf 139651399532616) (lf 1122437) (lf 1122437)) (lf 62126769446957) (lf 140752589668560) (lf 3277089)) (node (lf 10537312389) (lf 69823350956063) (lf 16846282987) (lf 3490145)) (node (lf 6375858207) (lf 1794243) (lf 141303419347153) (lf 15435874311)) (node (lf 1450151) (lf 1108007568553951430) (lf 1153060609606910140) (lf 1695798))) (node (node (node (lf 918828892453707908) (lf 117661971955796) (lf 918828892453707908) (lf 918828892453707908)) (lf 3959873587) (lf 15772442787) (lf 3260721)) (node (lf 10805747849) (lf 565315) (lf 139104396091627) (lf 3441009)) (node (lf 53330676293649) (lf 909391) (lf 2007267) (lf 13892812828)) (node (lf 1053937981860438178) (lf 1549291054145634376) (lf 9445881521099734106302) (lf 117660227125306)))) (node (node (node (node (lf 1204359) (lf 13422362691) (lf 1204359) (lf 1204359)) (lf 6936768500368374268044) (lf 105181121517887267174711324) (lf 3326211)) (node (node (lf 11879456909) (lf 138553766936676) (lf 11879456909) (lf 11879456909)) (lf 103916399648939) (lf 7449927719) (lf 3408193)) (node (lf 51129505521691) (lf 7822338331541218279556) (lf 69826572574767) (lf 3408255)) (node (lf 8338730055520019054755) (lf 14430150867) (lf 2056315) (lf 123156845821996))) (node (node (node (lf 11074117765) (lf 16913031292) (lf 11074117765) (lf 11074117765)) (lf 16040468655) (lf 8265145767599913156766) (lf 3211543)) (node (lf 7748434236364146507923) (lf 103916332482716) (lf 925797) (lf 3490135)) (node (lf 846764701413228684) (lf 114362699792520) (lf 9372022478413690945710) (lf 13422362631)) (node (lf 1368103) (lf 117112082825364) (lf 16846119099) (lf 15033172020))) (node (node (node (lf 13490069641) (lf 14362992726) (lf 13490069641) (lf 13490069641)) (lf 132503030849709) (lf 1153045214564843680) (lf 3211559)) (node (lf 954848892909928580) (lf 69823216672815) (lf 68727060930667) (lf 3342691)) (node (lf 10671579287) (lf 1679437) (lf 1085498367919390896) (lf 16912449543)) (node (lf 1400875) (lf 1108007568553853078) (lf 1720444884832075870) (lf 15301640246))) (node (node (node (lf 647215) (lf 131955623329876) (lf 647215) (lf 647215)) (lf 12550824083) (lf 7315693637) (lf 3424565)) (node (lf 1269787) (lf 1630403) (lf 139104127639725) (lf 3391859)) (node (lf 15100813471) (lf 1958095) (lf 2023651) (lf 125354795368476)) (node (lf 59926672416811) (lf 6376087579) (lf 9408965512754617893054) (lf 131953878499386)))) (node (node (node (node (lf 1597603) (lf 14228676692) (lf 1597603) (lf 1597603)) (lf 8707709974640019669132) (lf 69825364451415) (lf 3514795)) (node (node (lf 7674638256168252833928) (lf 139653412798566) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 105015911211163) (lf 131407143297191) (lf 3522881)) (node (lf 10478164982626875818004) (lf 127008023060679) (lf 132507192090855) (lf 10470088732)) (node (lf 29140078338053) (lf 14430134419) (lf 8389615675) (lf 138550008840236))) (node (node (node (lf 13221798021) (lf 13893173320) (lf 13221798021) (lf 13221798021)) (lf 12819226791) (lf 6510338141) (lf 3195163)) (node (lf 29139004465157) (lf 35738356244535) (lf 7449976939) (lf 3244381)) (node (lf 2214846491) (lf 745551) (lf 7584210993) (lf 14227767303)) (node (lf 11745419427) (lf 134154714382484) (lf 208915598884956) (lf 16912449588))) (node (node (node (lf 86321394720901) (lf 15435874383) (lf 86321394720901) (lf 86321394720901)) (lf 132503030833297) (lf 7181492323) (lf 3195179)) (node (lf 10256777031044682629126) (lf 139650796044462) (lf 68727060930637) (lf 3178857)) (node (lf 14966579351) (lf 6241755149) (lf 1007715) (lf 94568469331996)) (node (lf 102816082665643) (lf 712789) (lf 141304358985967) (lf 17046683702))) (node (node (node (lf 1433745) (lf 125358687682646) (lf 1433745) (lf 1433745)) (lf 1387137825643986964) (lf 130307497681093) (lf 3359031)) (node (lf 102815008792731) (lf 97926090784102505085681668) (lf 139104396091597) (lf 3449251)) (node (lf 15100813457) (lf 132506252353741) (lf 2056403) (lf 139648446742556)) (node (lf 11068262641749675245580) (lf 1126021967331868826) (lf 141304224686305) (lf 1597504)))) (node (node (node (node (lf 4630618117) (lf 15033983072) (lf 4630618117) (lf 4630618117)) (lf 3288719399) (lf 123710025195735) (lf 3211535)) (node (lf 1812127763) (lf 9224227824150620029082) (lf 1071983720075411622) (lf 3195211)) (node (lf 88521223397525) (lf 1646665) (lf 132507192058031) (lf 1105972)) (node (lf 11611185315) (lf 5704933397) (lf 17114833147) (lf 524340))) (node (node (node (lf 1122439) (lf 125357748158536) (lf 1122439) (lf 1122439)) (lf 1450033) (lf 6510223393) (lf 3391773)) (node (lf 10182981046450943836164) (lf 35738356211759) (lf 7449960491) (lf 3293535)) (node (lf 2080595991) (lf 12175328519692063703106) (lf 132507192107217) (lf 15033171975)) (node (lf 1035923583015338118) (lf 6376054807) (lf 141304224653501) (lf 548918))) (node (node (node (lf 112710479093893) (lf 16912449615) (lf 112710479093893) (lf 112710479093893)) (lf 3691421747) (lf 15772459235) (lf 3391789)) (node (lf 963857191810515078) (lf 175926223028272) (lf 68726792429613) (lf 3285391)) (node (lf 35736342749213) (lf 15906480325) (lf 679987) (lf 10469507100)) (node (lf 102816082649251) (lf 6510256201) (lf 141304358756543) (lf 109963645616186))) (node (node (node (lf 927837191354318982) (lf 139652339056726) (lf 927837191354318982) (lf 927837191354318982)) (lf 1396146124410372118) (lf 1099008066820260004) (lf 3506487)) (node (lf 102815008776339) (lf 112713432342661) (lf 139104127590573) (lf 3391869)) (node (lf 2885984291) (lf 123709085524113) (lf 1728691) (lf 11543248940)) (node (lf 103915728511147) (lf 68725987057749) (lf 141304157569248) (lf 14227767360))))))
set_option maxRecDepth 524288 in
private def p2479496 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d5c3ac825f11f2278e47889c693bf15c42bd8393072200641a681b90a2e1272263c45d0b0e0c0423e84f309ca0d341c883ac87871db43b387610e2e1dc425584a90ee61dbc1be83c30ed60c741eb832706021da21e1c76d09561dcc1be84a90ede1d9c3b0871700a60cc417e8305078615a42bd8395072e0d3400c84e508f3068423f43c38eda0df40298331060a0bf419787610ece1c5c26383c30ac6160c23c87750eb2277c2088425084e0f143bb89e30b2203b4058875f0eb60b0c12f85d313cf09d44f2c70b0e1a19aa4efc37d0796038c224495791ba1bf2263c56f08c2117c00c834d01b6107c1e543c38eda0df40298331060a0bf419787670ec21c5c4ab801901b6277c213841f07860d34272847f13c603b40e580a50a9e131c2c049e3888a05dc2aa89e184a201fa4efc37d088e11242fa89c902ba1ddc3af875b05861d6412f82e10d1a186c33b870b125609ea4abc1a108fe13941a6841f088e11242a4816f02ee255c0e649dd871e22a62c388a893b7139422f847c93af1d8438b83e50ec60f841ed87690ed60e3c4eb877109521dbc4a885870602276606583b293af0e3c3b08717062e16344b680db13aa006423281b9094127560248303065925ce2cf897293a700b401880ed06530f1419448b98aca15dc45c89d185f60eb24e7c091045e01fa4e6c26104e5272e37d8602939317dc2fa87750b221dda4e3c5910b69271637b87029317171c2e284e709ee262a4e1c31712da15ec25049c182a60fd421849bf8b3a0a1a4dec55b0ba5259643785f710d11ab629082510aa51aae0b988028c2f1bdc35546158cde19cc30a86170e061ab44b245cb859209f22e3c5c70aca172a4ddc55b0b6d268e0eb89a293730c0423e49b7862e0f424dac46108fd26ce34f833e9363099c15b82888c83185c32049af841204ba4d6c2d105a601fa4d5c80509e220224d4c3e11005269e2f989a5884a162c2f449a381ee01fa4d0c47f0aea17224cfc1d905452676064899b8b0a26661c783b0932f05cc0764983853e0a8c0a58982932b093403f499385561712091c29d02460a920fbc1f703fa12ec0ea49918af60ec24c7c37308a126362d0898b8b460d324c4c1731269261e48c86fc930b09bc1368018930708cc03f498188ba11f24bfc4ff08fd18fe380863e92fb13342a7497b89e211fa4bcc25509f215524bbc35f0b8125d644c889b0b3e13fc4b849738a3a179a4b8c5830b81080e1528203053d25be1eb87ac92db0c5c2c683cc92d7164426f85b492a30c042c38951034200644b4c0c307260eca4b3c5970b6d25961d485590b6d1c160fe87050b69258e2c389618602120a4afc19f049a25760db81cc92b70f5c4004959929e00624abc1b700fd2556116814b00fd190e1b4836b065d186630c86428e0b1c14330c6eb0cc1254e0dd807e92a3161c18089330905253e17682ef065918d61c883b08c1b183431a494d865e0cb41ad8312929716142e249338b0e15ec23089330765252620485ba928f0c5c19749458b160f2a4a1c59f0b8118de31786fb0c6d197e380865e9283160c27f85c2927f069c0e6493d917e1a3a32bc6fb0cad108e21183f6902f205c00c493b86fa0cba49cc57b075924de39c884b00fd24d61be84509267030c00c4931872602ba497c30106591b4637b86d08fbb1f743938018925b0efc2e9492b891e1742248c4910ba118b637c862c92531c2c2e8492782a60422492c2c90ba5248e038833f0c3e1bec34f492191be09f248fc47b0765247647482e48dff0b0c47082de8d8f1b2436346c58dfe1c04362491b871e0f32487c90f0e151a0630c868092331c34385491788ba127248ac4110b9d244e1c783ca92231c4433dc6f70cf5243e386868c921b186433a490b871e0f1a484c4cd0b69241e2b085b70dda240e38686fc91ab030c1c983b0919f0f5c41d48c9881216da1dec8c911aa211446785210a3a1fe43d287c304be2104398883710220c6c2f482b512060ef430d868d05c212360ae844a877b240c15a8731106e19dc376827d04f6034424683cf10760ef42b085970fbe112c169890582ee01fa481c83d11620f841e3838f1071240630d838911ff1bb42b0462780b60862308c0710c22189a47ec19104e523ee02d809691f30664139418b831606fa47bc1af039923d614385b503de0b7a479c4f508fd23c6465870291df185c35648ed84c209d2475c2e111d31a3c473c7010dfd235646a8563119e14742c288390ad21cc441b881106360f5c1e3883a91cb0e642c048e387c220f2470c27b11bf1a3446ec70d0ced236e00280710c061bec30f4607800a181630386048da71bac36948d984be09d234bc6190d2d235e068827c91ab233c28e8841095220fc469c4f10b812346002833f0c0a1bd435048cf8bca23262c585710ac62322466c69104be09cc465c6150cdd232641d88b107ae20e422588c781d20ec2462c38304b2154a461c0050c22183a460c5970b6922fe380866c917b09542a648bb80e2092c30e86f90cc522e62d385a9069922de0ba816d00fd22d60c481e706930d2400c48b1916222ce1ed83e5107522c643a83dd107922be43383db10d122b63e884ab0fa522ae1ed83e51076219c454c3010759229e3e583db0f992296451888b09562232451c4af0952224a450c7cf095e1f4a44fc24705bd) (q (ReplayFast.packedGroup 6 0x564029837d06fe202403f84af046e24fc4024a9388220f1a521c7e314852a462d681dd053927164e2866e951f076400c4a8d89ea121a545c3e30f092a262d684c1098a2a242f3418d831a1602544c573053910661f187c2882f173c20c841712452a165428070950f02c407648e387c6238a542c61d0df21912541c4f51503069c2434a7f8a46179a524c0bb149129f606e8427079129ee21383c6889f0db41b4844e87930f242b883ce941716345054a798b1a0c5c1e74a7781ee0a6c0ec8201142604a2311c6df0c450a860eb829b854215e414d4a7583220732539c3e1149527164e2896694e3268c10a48fb870223ea537c05b025129b62c8825f149129ae27d855086270bb41894a6987ae1e32533c51d0aa529961eb87ca94c70c5c1e348d7856a235a530c5910b6d297e2d6834c94bb036c1e54481834e11742404a418b22290252dc4ab0966210252cc58d062e117424d83cf122b142448a4a5786fe113a4a3c053128d17b602680968bd717b42b685ea94ab0f8c3fc4a5386fa10942274a518ac6179250bc703142d121e24385670901293e26f84d9111929360dd85290939292e1eb88749493290413a4a4781a20f2a522c45d1449290e393807e948319bc4e285b6947f034420883ca947b13240f34a3b8b0606a423f4a39833e07641074a3783b2063a51ac5630ace06ec28f849c9467158c2b38a318a3a1272517c5910ba528b602d8171026528ae37c860100091a6e37a869a9453158c2b3849a944f014c1984a258b12147424d4a238b1211942c04a218ada158c50fc4f70b8128762cb8a1b880616da353c6a7067d28662608552942f13342dd4a1584be09fa1dbc57f07650ebe1d78569076d284e06380c100312846029832c88b3115c22c88d094170c5c463849b08c60d32504c25f04e50f46068841107a1280e2d685af069926362cf85bd10e620cc432898d14120bec50588468e2f167c43288330b7a21cc2b287168c3f187c038461b8cee186c34682e08d47167c4198865131a1a8c42385bd10e6283c1f2888901d2280a507c5770aca0ec2351c59f0b7a1a8c4394a0d81920ec2505c59f0b7a21cc4198865131a12c45058307112128262cf85bd141221ca505c59f106621944c685750aca12cc258889b112213dc23e4a098aee15941d64a038aee1594228835b0759042e0a9810a93ff036c05746a18d420cfa4fec0a913f9184e1f088888b7b280c2cf883310ca184c4c685750aca0f84444837302e611442de89fe940f15d42b2847e9407167c336c3e3108d184e2cf87b90eee16942cf87f30176098413a866d0c261a3c4198865131a280c1f083e31112211c4c7880d02ba0b8415b87d6940b12bc44d4a038b3e16f44198865131a15d42b283e107c6222442389ff8bee226c25788910d730bf423e46a38b3e20cc43289ff1319182635c833f0c121a8a500c061043127fe2bb856513a127f60a7810a93f7160c2ba85c093f30c1424142178552077410b49f788ba11e2482c16f120927d622e858d062e12824f9c24709b227c62cb82b70b6a27be47482de93db00ec01e827e93bf0f5c43c49d78aae16d237fc25f0dfd272646f82de92c30534048807e8c53001405f86010df218a23b5c1ab0346006238bc5770e2d1d9e18383ac8ec30e441da475d88ba258238bc3ad0b42168c183834c87871d8438b83c30ec612cc25884ad0ee61dbc3b8845d0ece0f8c1ee87690ed6161c2c6892d0eba00640d081b908fe14f424e475d871e1d72496c58703520c34241476787861d8c256877109621dbc22e84b30ee6275c3b687670ec21c5c496837707060f8c1ee87690ed60e3c2c689df093a06ec4e449df8a2e147c1a6807f083e05bc225492d87861d8c256877109621dbc259877313ae1db43b387610e2e0f8c1ee87690ed60e3c2c6892d04b209444e4c07f084e254606e83ca925b154c2aa851709e60d3420f84468787275c1e144c78a32131a45cc4e70a2e152a263c4e70a950f0e3b683c3098e1dac18b88b90ee6240e1be8053065d23f628b84630935231e20f8395078d22e62c683170ece1d8438b84af0ede117425081b90376014c197832d06fe0c1403f8019084e0e5c1e344c787861d8438b83d70ed2131c3b984af0ede11742c3830112a206a424144c787ae1da41e1876d0ece1d8438b837d00a60cc417d830313be131c2b3846500321d7606183b0898f1c5c3b0876707ae1da43b6837d00a60cc417d830313be131c3ae834d11721ddc463875a9173162428e88b90bea10842f248c78eda0df43b383d70ed21d84029832f06620c0c38b82fb13be1d7c48188c7058623f4386892c918f1db41be89c90b2211443ba8585118d23f6335868d11fa11440ae82e0925b19dc38585d3077e09f412f875891fb23f41d880b111b21d6247ec563093a1d642a2825f11fa0732481c7610e2e06bc0dc84970eb6006406183b1038e16142a9854f0eea17d44e484cd0eee1d7c161892d1206271a3aec76f0a2e1d744f6849d035e1d6c0e385530bea27243bb875f058624b42a785f70c3613343ba86fd0b6924b633b870b125a0a024f6c0c30ac60ec24f4c2c305bd1d7628b87610e2e00640dc849d0ada16243bb875b13d2152c2a784cb0bee09540e781e30eea1d7c3ab875d09be0b0c13389bf138e27ae481868293d3133427384e90eea) (ReplayFast.packedGroup 6 0x1d1437446d98eaa1b6236ac71b0da91b0639886c08df7168c47f434d8e6a0d32345c7330d150bbe02282ee8317010c0c5431d86d60c7218cc36b06310c6e1b5831a869b1cb41a64017802e0d32006c00d0699005600a834c803320ac00c46f9903e006237bc82f00311bd63e080188de71fdc00c46f18f460062377c81b00311bae41380188dd3208c00c46d99066006236ac78300311b0640880188d17204c00c4347868e0062177c2ef00310bc6178801886830d0400c42ed85da0062179c2f300311976345865c8cab1a2c32a463d8d1618f219fc6c1067d01c63608070800b1b0400246498d82192235fc6c10d7d1b3637a86d88d671bd435946518dea1942326c6f50c9918c637a86308c571bd431546c98df626ca301c6fb0c05187637c861c8c4b1bdc31246218e021882342c7010d091abe36486ae86b31bac1ac46a98dd61ba2352c6eb0da9158637985608c4b1bc42b046218dde158222dc6cd08b50d663548358867f1a9419f40718c4a01c230ec61d00e1182e3108070800b182c0024955804e274a34fc3670d3d11661758458929f0bb44c5493385e624ca4a6c94f129922ae1f088aa928b16344e149298b12293247fc39107ed085e2778216898f17c426345cb84ce172a0dac03d0369116e175845a8a2b0d9c28a441d86ca107220dc36508350bde17382f685f30b9c17c40d78076035a1b7c36f139d1d762c3875c8ec30db44b043858b0a1d82187c2ed061d0da61b48384870f0da41c340df8082037a0c5c231031514ae1b7852a837f010c0df48af94e622ba218c36d08610c4617683108a5b0dbc296443386da10ca217c36d085d0c76177831c86330bbc18c452f86de14ba18dc2ef063523ee11a8a3c8ed70db44e0470d86fe01fa385c42508951bb62c6831709351b3e18b8a108c47188c03846ab81ae1a6600289cb0c5d1a262048a488d0714242f74677837608f2301c603000914ce3868533125119d634287010e1d19be058812c8ccf1a6434446398e1a1a0a300c09112a917761298994841311840c742018aea12720f4c005033a180437c864a838f1ef40e3875f0176097c13a866f0dee1c0c20485bb0c2a133423782f5150220120edc37d088d071e3de81db03d208043ec820907c60f5c2ee87f91002202425784ab100a201c0e389f48bb31c3447f42018fee1ff439581e904021764048816b1329080615380610402017433345d98ffa1cac0f487f7054e29dc10288090b6204cc097863901fa16ac2d685f9069a26a44c784b30ff1081612b824f00fd07a612f82050fb20f8440185d90e1620240f4806107c60f5c3fc88010d56259c37e87090e1a1a6433b867511da12bc25580b1100a201c029899713ea03440d7827e8d570f5c40083e30ff20f84401859704be1cac3fe87f7074a0e74476866b0cde1c3437b86ed0e0615842da845308d612ac2668805100e069c50589f5062e163423f82390ad229ec03f460f800a116c307868b0d9d07a63ec870b10120f84355880307c60f5c3fc880103d2259c38486990cea23b425580b1100e014c0958997062e163446389fc83d30f5c40083e30ff21f642cb825f074a0e74476866b0cde1c3437b86ed0e0615842da845308d612ac2668805100e069c23f89f5062e084c51481bb037213240f4470b87c21aac2eec3e110060f8c1eb87f910021b7c2088425101a0b2451787150e161a6438686750dfa23b41d289668bb30f84355880300b60f8c3fc837f009e025a102c20504130f843554205854e1cac3fe87f70b62177410285d90bf216ac31c8a2d026608341044639854e03040638019130a0c960ec829c840b0a9c19286390ed6018402e82050ccd1dae1538a71025d18e6153805b145a085406080c7151d17761f088030bba1dac40442098c720184104476b8e561ff43fb83e3095e11443fc8805034e0dcc1bf8209854e0c9431c805d0412199e4c2829b053a03f452f4639854e04bc4d1820e8bbb0f84401893514a9176615384fb09d20d3407e89af05350c96153821900b60c921e7c5ad05390c9615382190422280402e81d703b207744c2807f00320d3407b80c105af03641cc80ae852f013c47d41db852e08b439587fd0fee177416b82d5029605640aa83e110060f8c1eb844b08921fe440085d906e625141e7857b0afe0e5c1ca8325069a03b406381cb038e00640ed818e8bbb08b439587fd0fee1774302c25300fd1776153814b02a204bc030820100ba261450182a285b300143028638852f1ff43fb8667052e0b5c2ef85dd07c60f841eb87f910061aac40086df089220241b984ab1416201a14bc6670e561ff42d8829702e605c44d685fa852f0a9c16c86670e561ff43fb89a912be17d44d6880900b628b414b80c10ed62a56257880492bf0ad42d8880d0bf216441f187f906fa1b7c20881590ba60b6c385823b0e1a1bf44be85b285b3199c3fe87f707fe200c355895f05ae17d42ef85dd10120f8c1eb84ab08921fe4400880706e6282a16bc2d900fa0b5a4afc3ff0d56200c333872b0ffa1fdc2d883e307ae1fe44008a9512be17e254ac5df135a284e1bf844892bf014c1be86df11f60cbc0ac83c500fe265c4af8a128d3f0cfc28a869f0df61b7236fc37d0891199e4d4817315290a5e153812f052e083a323c6670dbe191a54ac72b0ffa0f8c22584510ff2))) (q (ReplayFast.packedGroup 6 0x3744a24b4f86fa1b7c2288411085217dc3f987f1058628ba5a6c4a90fda2d2c02984af0fde12a43f687e30e4e27845a6837d15de241417a851f12fa11d25a6c7e902f20e045a14b4b82de05343f483db0fce0c5c5a4c58d12152d1e02987bb01da262c068827d05861fcc28e858912be12724a3c94704e52d1617a83ae935f194430549738b0a17024a3c25f0f7511b623687dd89621f7a236c4550fda114c23687e907c20f6c3f287e70b1a0c5c250891b13aa06e406d87dc917317c42c4897288db12bc3f7837d08da1fc422a87ed0fc617dc4a38b45117226ba5a2c46d0fe217dc08684f70b8e25e4157494788aa1fb423687f1021a25e42d185f7055e17142c287e507ae251a5a1c3db128f251c3f3446d8aae11b423585b488db1574384890d08da09ca4bcc5f712f12d060ca819b0f82180c0598274967f06543034b3d88ba2cee2c1847c967313dc2e44ae38a2e118c37643d18b1a127c25085090a3a15ec3f982c315c60f442ea4b378a2e118c24e41c5838a0caa59ac9f50fcd2cce22e84f5034e120423f82190062161c1b0830e9607160c5814b318b061712597c4250bea17924dcc5871371265628e85890bca05642f34663930e174230ec2bf0582184430e8663132a0fe42008b1f0d4e092c596c59309a616d24cac61d0cc616dc2dd85930b2a265449184e104952cae124899589ae265232dc3170cb52ca62e889110501280e250849b035e14245018734964f03241d74a1788fa232c50b4b2587f22c8e2ca85b696430b7c1728af9057e059c4914b1d858a0b1c49144cf899e2c7258fc243132a248c58ec5930b692c6e47385ba9633261c4e34b1781620ec258ac9c7058623aa589c461090611fc27e830e96172c2c23e4b0f8b322c3a588c38f07592c3e2cd8922961b0c0c4ec4b0b806e0c3a584c16508812c1e11d852a960b168c2e24b0389e2170c4a7857508f92c0622e84a095ff0344208881a95fb15fc1d84afb8c4a1c0a57cc2c115ef0584170432584da0c9257ac26f01f60a7a579c0bb15e5278612c89e095e70b0c4134af184be0b0c13e448d88221232577c37d06612bb61d683b115d700d41884ae986ee1142573c0ab01bd1c36225845108521c32572c42108952b8e161827d15c3156c2e84adf83c6063a535c26904d6180a1bdc25706f629aa56ec58706022b642414adb8b1610944854ad98ace2b5e2bd83b295ab24742dd4ad38a4e179a568c5b511e209ca567c289013e03ce1438289097603cc31e86a6959b239c2db4acb907a0c5c43a46dd85762b2c17046578cae1b7428a4acb826e0a22564c2230d3d2b1e421887b13ea224a562c5190b4e179236dc2c90ba1138e271833f0db52b0e3a9883112452b0644688810bea2242304c50b0ba11036304840c957f04fc1444abd880a135c2d94abb93da1c8255cc45d08fd2ade42988210e86248a55ac3950b0126de2c689b69567017401c486190c2005c00680150ded2ac648c844b0822174a396c84b0e59234e2c188d290ab28a442a4aaf8ffa13dc4044aad89f2140c42e4a2989e213f442ec85d002e003400a801890ab223442a84f7002e00345144a9d89f22a72555c79509e21e4238dc71b0efd2aa63e086a0954f09841444aa582ca0b82551ca8f04ce1efa550ca9f113617dc4444a9f8be617c44424a9d89fe223254dc2f105e6160254cc8510bee216a54bc4ff0b06172253bc59d028a29da09dc13b027a174a548c36706ca173a547c2e905d61762543c59d082a29da540c59d0596143c2e84a7b857a174a286c2bd0a19243e48782e094ef0b342e94a7381de10441fb4a718b4213ac2e449cf927a09ca396c00d0e591ff63fe89ce94bf23b415e893d05c1282e16282c70c151ea63d48a0a8f8f1f1c00b800d002a1bd2286c59d0a19292624d84a1047214b251ec59d057a0b7c487850d8a1a17424d7c00d135d28b63c4879509ee272e00689ca945300543744a118f52171c2e284e709ee168c505c017002a003437849cf802e005400686f28e3717142d185c70a0613bc3fe89cf002e1c6a501c9110ba119be077866e8cb70f241e685db0cb5280603889ff8dc214524e9c57b0795196e2bd849a800b001432d81d2939f17142e385a10b46140c00649cb802a005c36a463781e618dc06b49c3862e126c4e0c57b078d26ce48c85d0935f005c00a87dc8e5b005c39649a98b12148c24d414f829e02a406f49a3854e016c10740eb81d6073246dc881032a2074428873f11b5265612184cf124526461c185f50aa9262e0d7827f01a207260e480ec8c4f0a9c31349858c221b0a4b0c52308c6132a4afc567132123fe0688a86906711442ef8448905f07641e78016905709bc5488014904f097c39c8275117e19e2411c5af07ed207e44483db10fd206e1e483cb0b1a0c6a40bc3290891204e137826d068d20460278381012d1fde06189fe8f83098c1328606884716bc399829e82070e442d78103084503fe137839301b203fc05747a38b7616d41fe840b0b261a823c1c26d05450ede2b583b68e73097c13e473584be09ea24fc49f0ade128a399c105068d1cb600a87008e5700c4031464b9456181c32586a109ba067238dc0150de500663a680188df31d0437c46f78ea21bda37ac7230de91bce39586f28de31c7c37847018e72205a377c73d0ddd1bae3a486ea8dd3) (q (ReplayFast.packedGroup 6 0xcae1768482805327d4021831708ba0e541cb82f10e5a0c145b4835d090600a41954be5861a0c1c5f1c34d17c3005400b82ec97bf005400b800d0dd52f7627e894297b70c1c280848697b314745974bd597aa21b25ebc51d0a952f56433886f062e29125e9c303075d2f4600b86c0955f20242738aae979f17c44694bcd8a4201fa5e5c6a30b892a4e22e81a709052506438878b0ed2167c156894091e70c5c549436b834e1174479420d86d60832233c36b08cd1c9e1b5872696070dac58149e186d62782006c36b001900561b5801490570dac415401786d6005a300c36b0c0126b61b589ac840b0dac102494f86d6253a482c36b1209260e1b5898280ff0dac03f48b786d622da591c04b05fe2c8a511c5ab04da288a184c309075d2f261558946978f0eb401a83b095d70eb41d8897715d50fce1f98580948329041394b7388c616b45b94bc5872a208a5e1c58707612f0618282ec977f272c3cb84f51131273e4e782e4977b0c041d74bbb8f162a5c4354bb9857a0b82050c04101412ede15485c8976b0adc16f4bb3962e23625d8c16704920b925d7c53905bd2eb607d82a702592eae02e8130972b135c4cfc40b0b75216626c85b4909f2e5413c484b84ce09ea41bc05d018e04ca321c39305e10dae1b5884b07c6267a1b5c643106e0f74427836b095a21625d4c2b715492e664e084a49713059c3084b49834a2e221b6c26717310dae1b5836d16912e9e04d827e974b09144914ba384be0b0c13d4ba1921a27325cfc5cd05b52e764f488e9138d267e41b864380a6190a3c1c3ff15a9177649e88d8841b0a9c008800b133e076410680170bba1e0a51fc70f0ba128e62ae827a946f237448c8af1105f28fc2e9420d8022002c4cf82a700c2083441749a3837228da233c1d90022002c4cf82a708ce20bc14d80610bbb03dc00885dd1471251e2d2894a8c0b127418e4467802208344d18601045a119c0a8860488cf0a9c097420d83b20044005899f054e09b4030805b002e26b423387830b5a054416d89470476083426549a383b20044005899f054e09b40cf8a391346018400b84670f06251c0a8807e9737097c4e789e897330b2413d4b97917e239c4dd8274972b02dc3e04b93855a13fc2d185c8933f0a9c07e85af1026267a5c8c55306ba15325c7c1970f812ad64658ab4971b03f40974b8b93c609e25c4c05d04312e1e1f287c2970b0f843e447838b5a1e0a5c1c4e508fd2e060eb820e879f13141e74b7f884a29761cb8a5c96fb224416187ce96f710042dd4b7989e613944304a85950a05a251bc26d08ca067c51b4b7789f613a44304b7581fa04c25b9c1dd09d2145c2654b718b5a1314152482381fa208a5b7c58715b211f25b6c9b906022b62599c6a312e502862b380a0963f09545994b138b062c4a082c00f02092b7e2338ade922b092458f470d8b1a2452227c44f0e1902862bd80a09627002c589465b8b12196a561c863158520be136882e95af161c56b49a18b062682082c5af02092cbe2c58b2e96d7160c4bd4adf84da2b7a5b4c45d0d712ab627986b88fef0e5c3fb4a2d953a28b2555c4f1167929c62c18a70953b13bc5564a2989d628a24e5ca9d155525862d389609353118c4d447898f12272a07fc0c301fd254e2d689528e570d84395431d808a0c7218dc04506352d9e2b6856f046608ec2654b5f854e04cc096805d01f61b6215cc2df05ca0ae40b3860a90cb21940068b5e96cb07741514b63856e209a30dc61b0e692d8647885ba96bf219400b80150db1108e2b885631419079e0ac83f108610416082826f002600241a5842303ce0a8a5aec089010e14ea5adc56f0ac611fa5acc4eb0b850c66022831881430eb41d8803501420bca5abc57f078d2d5623281b909392d4e15380fb02612d4602b812895af0c3449680cd15ad2d3e1c980a107692d360c98606969713644e34915862e1bb448a83c68a270b1428985d0968f0d741c34b458ffe091c3c54b43900e091c3c94b23862e0cb255ac70312d5079e11981e6948714842f34313884216a42f4402b80560c4a50dc5911435255e22e81a903420bbc25044a38b1a0c5c25149538b4a16bc4304947846608dc0c747e38b52162c55a4727802e1c9a3eec39901460fda393c015001a0d341388a9a8e4b164c26885b488db02c45a242d985b203d21fec3fd16450f463ec83d109521fb21e8c7dd00a60f443f283e10fd20f5c25787e70fde105e18b893a87a31f743f18727082e06440cc877d09521fb402983d10fd20f6c2578b430fce1fbc1c083170b1a0954485891b039a055c4a943d1882e06540cd87250fb6064425487ed0fba1eec12f81990efa0f4413a80b30c0e02c402981910fc61c9c3ed87e1095e11c43f7825506fa07344bc81bb0fe224143d18957168d0f4602987bb0fc61c9c33588dd095e1fbc12a81cd035e06ec39a82c30fe6147423683d100fe1fa42fa88c488db2d2c5a74417928e1f74236810d095e1fbc25487ed0ce21b4c33589190fc61c9c39287db0fc2014c5a68b4f13c20f443f4837d15de0cbc17a831708ea1f9c26685550a9e17dc2fa85090a3e1fc43f9807f0b22137426885d1058a020420b43d18cd6246446e83db0fce2d0c18b838114861eec0dd83d0969f014c335891911ba1c9c3dd825f168e030c065895903722d3c3f483db0fce) (ReplayFast.packedGroup 6 0x27640618933192a120a131c1650f8a1efc39082630952022c3e884410b1a23ca209c3e50f8616441c780c9170e1f3c4af8b2706060bec16c8c61182a1bd4106877b12d61bf425489190e1a1f4216cc43f138e2984238843d086e311200ec1e7003a1e6c16182d90eb205941ed82e10f5a1a341c788dd12320f943d28b990f6612a445487b085b300740f3899d189d007616c801d03ce16141ed88b10e76206402982f907862834593857107220e4c180830305f61bbc43b8be9095e12a443d887903722cda16cc1e7133a0e3c00e82c30b0a0f0c552868f117e2eca00ec1e7114e16141c7899d0eb60f943e18053161a0074630899b01861bd416c87cf0952323c3e842d9992a11844b142638c3e182c5a0884e803b0f943e18aa50d1a1a3c48c88bf133602c413a801d086e26f200ecaa50d1e22fc13a826504c6059452f82790d2a1b1c31f868d12321efc3908acf0826105408e8117003a0b62567cc45137a11040c8827506e202c41978add062e1f3c25487d083cf079c1f087c90ffe21c4487c591058623de21f85b7086e10f44878a2e8d3b31d423386f28c6f1c34403443f8dfa1c2448c8697186e28ba1acc25f0d1107ce63a84670de1079e1f083e51072014c1ed87ff170a0b0c40a87370f560be43b481e7055607ca17cc2c3021a0594552861b0d1a1a3c0d788dd117e2bc450488d901a2026c0c8802102fa02c40768603039a18bc04880d7026a05e20f3c3e10f560f9441c805307b61ffc5c282c30ed2079c0f9c7e50c6e19ac34689cd17722ed40c8843b047e23dc64041e787c21eac1f28839115e1ffc5c282c31092205439b8c7503ce034439c86790cfa237433d88bf0d1a1c44567878b18f6282457c82e105be065c0cc81f503e610ec21e843f0482174c3088b0f0d3a0be41ac4acf80a6119c3808acf034a017401c821705fe1cb45d5c0fd1755079e2d281e710da12a4614886a993b06843804c9b895221aa543c46116d528de02980ec8c6f167412f82c311ba18e448c8af105122a1c2e9809f07de18da40dc76b1035240612f8901146d32660c88a0886cf06a40d0879d18ea1bc21b2c36706ca1752633c2ab18cd32560d48c94992f069c5ad4b81849a2e0264ac1a10de9324e2738be69923155c2e84a6d9016032453684030ebd29b60588a6c98af030c62b482f91ba24644178738991f16346444c8d905a16445474151853a05441514c8b8f1229c43c84a37858628da644c46504da30ea57fc8dd123209f457f8a2e990f05942018c70973325b418b8b98970f161c1d98301170d32161828486871b0e2c1c680d68367097c46e85d9174606cc587415182a20422641c0dd079132062ce836d1222174a472c26f11c931fe273872c98d3169415580c104de03ec57a82a303ae31a40964b6584de03ec5b2801498fb16941558a9695c3087c1118ae104f5177605d85dd05c131ee0b382e3848a0b8a523c573148d31e648c88dd18f1291e12e857f148e09f263cc31714f22e660688b9898ef08ac13d4b998b1a0a0413e81af0ab626f42e884110a122e620f3ca7912da1dac2bf81e69757031c5d54c05809230125abc57316ad31d60608c1498e702ec46c4b8982c22e22638c8eb14c131be01d803d050131b62c28c2914e215dc2d18be5076931ae0188310982b09bc06d8c1498d3052c16d4c6781fa04b2044c0891509319600a800d0d8128061b38a0098c701740994c6185860af43dd4c15872e305262fc26304ca18a2602c3050356301262ec0c301961be262dc509093931661ed880098af032c3794c558b0a2832629c3e10ffd3146029892e989f0f6c3d64c4d87c221aa625c3db10ed312622f84ca988f0aa43bc4c4585c21a343478919117e26f41394c4387020cba620c1cf031d30fe1ed887883cf079c14f4c2b81ee30aa61ec301064d30ee2d285850b0130e61818038986f10ec1704c358b06120a619c93d177130c617082df010e09045424c2f818e030437c4bff930e25aa51fc16b17fd14462ce8a7a88af115c2888621147d30b627a820504310a5e2d28296985705ac0944c298b0617242e284f10bf9309e12282e497f300fc5fc4a6f801e03ec537807e984b058c3084c23895e1ec25e5c585055a2f2a610c09b0c51307e0af81630c1530761548a96909f213c1394c1b8b8a172427c85fc983303245674c1780be04ca5ecc5fd0b8524f649e89cc959f0304063870086170c2c01c4abf957e2b3a4a8c3e110d90806212851d0bea2f6410088c50bd615dc11b895100fd2bae2c28aea982b03ec0574c1387ca20e2608c29d053e075c07b807e93b3161c18689d8981f0e045334a7f8b4e29fa606c5a9085617ba605c5ab15e9302606e807e980f16a421585e4980b031c559497f8b06069c4bf4bc1862e014c4fa865b065a06e406d8bc098070afc12182de98030c141cb82f097ff05c403f4bfd813a18a25fdc00d002a005c374468383ba258214bc2a90b85095e12b8171052d02562a580950a990f7e341853a87b306a402b803887a70f641e983df10750f6643383d910712fe6027807e97ef12dc5644bf58b3e17cc2f242018a3a080459744a58a46118c2524bf38be217125f8cbef111a12c44214bef896612bc41f4bed97ca120a5f5c42b104527461c789d097bb160c5ee4be9801a005400b86ee97cf005400680170df1)))) (q (q (ReplayFast.packedGroup 6 0xf9421e820d071e211c448876b057e0adc3f982a70f3223e446586910e0618da1ecc25f1112207c1f2838f108e0834448864b07b21e6430982b70fe612a444b89a30d9e25b406d83030db1184e1c7870c841b161c3094059911208342b585650ad2161c448805908061ddc064881f07ca10f41d7884705f60c0c3b582b5056e1fcc14f829d18ea03f436c81e310c91dae170868d11ba1c3202cc889041a161c44885690aca158c2b5825f0c96207c1f28799108e0f6402c870d8e7203444b684a9112d01660298755056a0adc3f9829f053a0c943b581d714ba0f2c36c80dd01960694181807f00b200e21ecc81b0cf10836444820d08061ddc06483d8841b184c448825f1112207c1f2884700a6192c3cc870d041a1a3c40dc8bf11ce28243acc4710b751c3612f864b0f320e3c58682b70fe612a444b89a312da036c36c420d871e2c3455282e10eee057406489d101da034406d87390db219e410688e712ce1fca325c8f909be2d8231bcaf9165a2e94590461391121d5440f83e5071e211c4ec830112660ecc24180c303421b621ecc999103d07d600e888907c221ca070c0cb126502be00e8889015e21cc40f85850eaa0e3c1f2884700a62c340fa80c312b203844b68897095212ac448889b03422a1a0fac38f0b0a11e41d982fb0602219444884af0952226c5718896815f184c00ec01d0f5e0f6400e80af110e200c3e686371106192c335868d0dfa28244f489c70a7211c40fa888511021e3c2c3836a8c97097c161874111ba246439c8a2f01a2192c1df88748c970e3c4b68afe8c6f124433586fd11b2271c05884ad0952133441e8b6d110112462c8821687b30074057880307b21f3222cc2c311ba24645d185d1035e316a22bc59104be1a241618457092219ac34686fd141223640d689c714c2008405a83fb080a192c22c817d0ac21a045d1449184be0b0c46e89190bb212445d143d9910e21a445787af11c616441618263123228bc2088c79042e220a131c66b0dfa23641d28a60842f0b0c46e891912562e8a0d6c2c305c230c409c813b12222bc2057c01d0f5e00743e68803015e1614161826300a6085c3f4859d07b2220425784a9110a220c31b876d082606b412a863f0d2b235437c463f833e06e40e646378b0a03245068b2708f215ec2b8857707260bec1818a030e4e2cdc229c1b905dd085e1318053015e007440185850f9a169410b876d07b222042548413035a0aa460d41ad91020b0c39f88510f1e0664504866b119623743488ba305be0b840d7823f043e09140af81cd0c1606b4328817b0369104e0658bd287b3014c2c28301125e0cc41ec88830eba260455581a903422d1c37c809301862d3c07643d98912277418e4263803a02bc2c2883d04c60f6425684b10966220c440888508ba24b4278836b13ee0abc37c80c318d90f66057899d1161098e00e883d015e16143a084ad096212cc4418881110a1174278892d13ee1be413188b0842f16942c280c90556251c23c85c90bfa13dc64940af803a1ebc00e886910061f34161825f0826085c3f4859d115e02bc3b680bb15e609d4068866b11ba24645d185d1035e123c31f40af803a21a440187cd042e1fa42098053115e0f5c2ce831f058602bc44084a911062b2c2c686cf129a280c018803508a615ec48083c70d1a1dac170815d025502be40187e90f9a160c45780af0f1e0ab44bf84ff034e18dc2ba8bd8815f014c2c1810d0b3a097c16187410e7e21440f38a0904ea064405883d90d2a2214278897b16b615ec2be846105e6036c52e876b015d1a5612384ab0dfe220c0d789f48c6f13c44d043d9860a0cc41ec848709e22d1a10bc01d08261f3412f8869100618dc44082170eda02ec579827501a222bc33588dd174606bc254863f928a220a10bc01d10061f34161873f10a2043410b878f0332282433588cb11ba1a4439c82e1027230c210bc2ab00a631a42338c2f0df2069402e821700720bfc5ba8be68c6f014c3e6825f10d2200c161873f10a20f5c31b876d01762bcc2ee827501a205740af866b119603b446e869117460b7c0d7823f043e073460f81a90c62033c04c80d68c6f16941558c2888270074471886883cf19ac46586390d221b74618401d803a1ef40f3879f08260f6c536880b0b22097c400838f0c7e0b243ec83e50ff226642b38587100a1c3434a875f14361bf448c84a90c6d1c36405877f0d3b2ad447c469580a61a740d28303156518fe400880b0b220b6431f85670ac6161c40284a9100e0c5c501463f90020e3c53683b0882700742098c5888f3161431a4413803a079c1c785850826030c06580e10de60f943fc896d100e12ac2548805135610fe23084788827266c0f342d987ca1fe2131c38f04de036c40d87f6803b00740f38263189e229c16183db116221f4643843f05b20f0c4e38877019213345b642f987b621f2131c01d04c61edc487879a84c7079c00e826305860e3c1dc841300a618fc643882d0e9e0be231fc2c30c7e164447b463f80a60e3c3a884150b0e223c25784a91132225418b896d146a310c6044415878603244cc44138586104c64382c688270b0c1e180c907ca211416c8bc3107d0b1e1f2884484c70e3c39187d507ca1f0c209875b0806059450d8c870e121c1c16382c50d2e243436382e504c61f3c2c38b870602) (q (ReplayFast.packedGroup 6 0x12c441c40ef81de045a2aec55d08e92ede5e383ad05f62f8a5ccc79308ce26ac3754b8d8162236249ec2bd033224f444f4b8399122e0a5c2c839011e210a31dc5770b42168c31d4b8398762cd613782ee962713cc2434aff938e29841aa83eb17ed2b3e1fc84d389c2134c3534abb89e611f2558c0cd02652a8e1d883ad178e03141764a9b8586321a331c663138d2a5e22f8b8294ef23fc46c40e18602258c0708adc94d716945db49d18b4a3072456c5f711a5228618680cb075d00de01b82ec906f1a3c33c870f13d20b8439a8087043e19d21d0c049060a2bba1c4c25f0b220e2457f866b0dfa0e823edc5910586097c50486890cd6232c46e89190d221cd42e985d1045604f20c2c25f058616444e38b9d162a1bf4381808711ba246439a8af113a2087c0c2471f94121b8623889c68cab15dc2d685af0c772f941d64633816211e2312c59d05862824619866b02ba2ac225ecb8702550e360658018871712b4254883e830b188c03886330ca60e340da81850c49046e13388dd0c7224641b689bf0ba208ac25f89850a2a195437140b98b22240421a808f07b21024464815f02c61bf4384870312321a5c30c86170ba2174c4f482230c4601c430f86bd0c761b8428a833d097a106c1c5890704d629ac07a80b90752007c08d470d8fb61674551460d81f61baa26dc41f1789041600680171535023e29888ad011e041434688dd0c7224641eb84db095e0f8c255871f174606bc306866f8fda1fac59a87de820b023c4508901086a14c44568a590786227c082817309b62e1412f8a770b3a20dc601870d0e2a19ac333866e94ef2f643be48378b3a2b3a386c91906ca237463782df05c2092433ac9d11509041615682df05c21e1c3be87190ef6092412182670b3a2a1433a8bd2811f228429888ad14b224041cd84db011e1a3434788dd123222fc1e183d7095e05cc1f184ab0e3e1ce4068825f0556282413a8191016204b407680fb008e014c5f88b130d81023e2e689010a62296445685a514ee05cc15584ab095e12cc44f8837055616943c987910f0a1c34132805318ce2e3408280c70daa06840dc8065011e073253bc53114b222b4450889f0eae12ac257877116ca1dba41bcc6908ce2a5c41b86e893a304e409d855b04f91836133859d0b962a044c28a770ca61834144809f01ad2616133859d13a20db2450c531115a2614346868f11ba246445f83d707c612ac25784db18e61c7e38f87b10f5a1e943d989f517321b3c0dc8c0089b714c4450433581de046202ac33509b601540ea81f8930b14c44568bdd01760b7c170815f130a1c5448688d91141261612182490176240421a8531115a0d9429b85d50ba2156c2cd82750cd60f5c46e841b157626125eec531115a0b7c2988a59048e2e165c2877897b312ac25787ed16ca1faa337c8ed0cde0a225e9c3650efa1c645e94b85895612bc5c24bd38b3a2f4a33ac6750db92f4e2e9813d85c20b7c043813c8c2709043094029871e00a25c9c583172526f61ae85c686c70b9c4de40298ad200a2044c36301112f461648c8094df0a9c53742018b1608025afc46716bd2eae1538baa94af05dc52b4059855a01625c6c2ab17192f0e22e8c3493570a9c4d54bbf8b3e2fca5bfc58b16fd2ece2f98bdc975f162c6064ba58b16301a53fc58914fd12962c484a4971f11a45df4b7789f22dda5bcc4f116f12e1e1b08c6a970b1ec43d98b6588ba25fa53ec3e30f491c36645879104cb160c38640b5816a099413a48ad85862286391890107ae12cc45088ad0f9629f43e14b4f84922d1e0b182e4937b213c4de827494b3296444c8901095622541eb887d0ea212bc259888f108a29f602989f5062e0cbc0dd8a7d121d2d061f1884496530b0c3ea4a5994b21ed4594859111921dcc2e685f9120205cc5a0844b082228bc48c82630fa52d0652c8b1c965329643da882910b61d2c2c88901086a1bf438489190d2e243458e85d105be0b84111808702762a1430588bb0d122e3c4274b1d85861f4a587c3e3108529662c88b0f05860af415a85910b9a1eec3e287bf0e421c8c52c89c711922d2c55e84cf14c212ac26684d50eb61dec1fd87d116fa0a9c0d38b1d08ba020423f856b0aca304252cc2c30b221bf448c83d70966228445687cb0f861b3c4fa8a59060a06e406d86f4961f2c3c2da8533175d2c3e37e870912321a5c567c5d10a6e0b7a4f7c24713de2d2a299c5330d192ad61eb887a956713fc4fd897e955714e44e34aa98a0213b43d4429789f20a5a543c6c90c9e06d2536c4fd0f11283600a800d17a104f609e8a8493a30a1c4e1c183036926f601287c0874323641d085b693572d942d68014933713645ce49938b1a270a4bec31d127524be2fb892e92f70abc2e249478b0617dc27889fb08f90b8e0b182e2925f13c44fd8b6a92570fec2db491187ae21f2487c37f00fd07be2c8868511ce26fc0f785b49203173400e48f780620c3a479c21f04462ca2453c4f50aa921d6284897c903f261420d481b862e1f2a3bbc2eb05ce11d4410476b8b5e03f4409829e8e1b13f42e44613965a2e92106c8e7165a08321ecc40918e1083645f8b9704ea0fec55441f58b4a264a057c45f08fd016628185c8803b00743dc81f5003a20343eb8889015e227443188310ea6097c02c83d9080610041fc8777103e) (ReplayFast.packedGroup 6 0x46c0d7866e8277164439087bb0ef60954316879b0d2e199c13082df05c21b744df8689010e08745424109920201ac52c81690abe0f5c0298aef05fa24ec1d08125011e17340848185062e04ec0d68bf30dfa105c38441ad878607cc3bc413b8b220d6413183c31232085c5178b9908222f12084c0531276011457782fd07421dec3e584f5034e09540848317039a08dc0c581bf05b6084c233807500c5049609d8b41027604943f8859d0e9e217c52c8901086a014c49d87d507ae21f418b88950f6e04d610b866b0d1a31cc0d6412582762d0409d87b702762964480805312761f541eb887d062e225457782f50e9e20b442f8169024a02ec63985dd0cd619cc0b1815f042e23bc2ab85590752101c0d9412594b22404029893b02761f541eb887d062e01ac57782fd12a60e843a8874f10be05a421a877502e631d44ac81a1024a1a3434788dd117e29dc39c412584da014c2e682df186208fc09a81cd036e062c16d807f054a0a740928810827705a4480843507c6157c248890102d210d42af83670276116438e8901086a05a452c855f06ce04ec22c805312760f5c1ec84350f3a0a04133820d0e2a1c3c34b81ef05bd08362c88a2f0ba2144c24788e1027904ee48084350abe1c843df87bb0f36164410682610d1e1c3c34482e1027630c21b3c3670abf164454887c51232098c3d34367920210d40b483e306ce12463e184590f490d9e480843502d22964035859100a624ec18a80450922061418b845906ce0f0c1eccbf307b21bf40ae8919145e104436f436780a62bbc17e83a106fa0a0c0b98c7506ce1ecc37886df083e109c322801713c21c5438984e515be153c34086a5035e142451c849288b316441ac825f04c62a3c46e8c6f106e083645f820c830b0f5c2c8806b120210d418e873b091211743d687db030a098c22c8191099a2d6a248c05315de0bd41f183d70b221c843cd84910eb610245f980bb0d121c0c2af8617075105a615e82c30f76240452c82c30faa05a415a806b0b9a1c8c3bd8419021309540d384f506fa014c503854f127624fc11c8497120a06fc297831d0316004c136846706960a9436f842702110d8e1eb82c587c620ea0b4c2c314b21f143cd859105861c84162864708122fcc05d86890e121c0c2af8697121a185c1d4836302d2282a323c2c3057a01ac48083d707c61eec3ad84918f8605cc2c8837d0742014c577893b05fa01143df87cb18ea1bd422486450e2a124438746458822107c21385cf002e278428484e50a9d18c62d288ac8c5b16443848715138e21d42e8462188d602f40cb827889232434106446b8c0e1f040c98272841b239c4e38a6109c20e9413c8197041909a617e8b1282d3307c61340b9895e21aa035c06b01721da40b4886b120212bc4378989022d05a60358871017221ac39b884916fa240421a87ab0f9220dc45f88e70e3d02e60358b7d120202e443581690f1612bc43784b112f20df441c416990d602e4257886f0f5606642588839126a23343e440b990d621c42c880b90f1612bc43782550f5612a4258886d1072014c49d87c902d228240c88471039a271c24c849508b21bf205cc87110d625ac37e870912321a5c51784110172045c170815d0dbd02e6257886e80d72404047806b0f9e223405c876f04d22f8c4474269811e22341eb83e310ee20fc029893b062e222c3d8849104c502e6047806b111a1f3c5be89010172223c3d88c7311960f8c3488935107d02e62c883590f6101ae05c806b120209a42fb83c3095212c41eb817313122104225845110761cc420f842707060ddc2c6807f0376147c59b8b5518c909a605c806b011e24043b981730952224c5f883d700a621ec2c683170d9e231c4a680c70062265c099812b055627f205cc06b10362df40478901017209a425484b107ae05a463987a506fa014c4bc832f0f260c5c3c6441791ba246434b8bf684d302e4035881b16fa24041f184a904d20df4029832f126a1a3c45f83d705020cee0cc8bd885031ecc18b87ac84d320d439787a504be02ec2ee8af311b2057c33588cb07ae2374348827b05be087c60f86310ca2035c00181b4849723640b4c66b1196237448c869117ed02e6047881b0952224c1f18b850f6a02ec57988d901a219ac1eb88dd10f62e8c0d7894480d7206c5be890114b202e452c806b095212c419d406b886a0f0c258817300d61a343478919117e239c5178a6108220e9436f88d90f4901ae1eb84a90b22023c16f82e1010e105c32387150e1e1a044738a61138e0e74235862104d209ac125806b11e605a406b862d0c89092e043824b0cca19a43288649036a05a409c82808c8f021c2e8813b0446191a20bc2df05c2021c4b582410dfa237448c8c6f06ca19d205cc4a90962105c21a82df05c2058c0af833b0b222fcc05c86fd044626ca20bc68f11ce2fcc19dc895108a0f5c029841710f902e65f983d70dfa237448c8c6f06ca28bc31180b90d7a0cec20d4bf786ca31bc16f82e102c6057c57088ba9037023c40d890097e7164446440b98b22023c46486fd0952046c05c4be393122f761f1883e97b302ec13c49358bee0b840ae89348c8f092c323816896fb2df416187c896fb0b0c48085cd16fa023c40dc7d307c6206c3e149898bee26225e9c3e31709206e25487d100a60f5c40d893a822f))) (q (q (ReplayFast.packedGroup 6 0x263e2c785770aca13342da8709121a2c5c4764979873603c24b0c5af0b5a2f7a4a9c301164d253e27284f30019251e1f083e510da2db442049358b6e2b3c2da492f8a621d2452d88a5034e0382495c2fb164d249e06e80ec922b2cb40d9818f0d41231e1ca83c7118e10ac00e410b87ea042a47bc2610b3a1762477c39701b60f320bfc27f04f6050c06b4005844e00844df82890ba212fc0bf809d00090d862c58425053a17a42f785f506c11d566018b950e160b04158470b899e0ff45ca8923122a2d1a302c49104e5178618182fb17c1129e2d38ad288ab079c14d43a981c2314449681a105dd09de4c682770752129c22a44c3835e1cd2253c95f0b0a0ec42b88393075e0c0418182fb0afe23bc2f989730982114e45289a908a6127222ac3a9075e0c0413b84548753263413b87550752226c2c284af112222a42bd89b9094b13ac27e834c886716144bb898f06e60eb45888432875316142f989730b8a0ea406488d5055e12941a68977131e0dcc0738330894b17cc27580e90982130c385845108960dfc0f388f70bc226b43a680430e8a181425384a50e9123de26085e70ae62dc21d4c5f30b0a0ea4277834c8eab10d41c888a90eaa2a842f988f5895e22423aac391115216141a5834304ee26344b985c50a0a0aa45e5845508422b9437d87dd02de041a22aca05112109de4c685850bee25cc50f84e7069a09dc23c434d869a005c006801505da0bc41d64277816226342c285f706fa11444b984f9099a111c0a688ad072210841d6875511221e6417a87d70f72066412f82770ce21b4c23a8455112e27842a9851f120923be2c28479076223ae2b881048db7167436d42338bce08cc26541ff853e07fc15248e986ea0cc2051c0a3053d238647888f8919b13642dd48b78702154a427c5ad0b011b8623884d109ba213c350464388ba1d74454892d0342190a264c66b0dfa1b841394433888e0534219424b8586092a166c2670cce1a0413d8287035e31020a0c2cd051205042e942498492090c5424313903e2c1c18942b187fa0b7c170815f12290a4e0d3825509ea229c546854d07062d6c39582130432132411a82b105260a340f7852e90eb098447c483782ca0b9240fc42117e9157626f896b0e121c0c48686d10aba09ca40dc59f00391fc60f1829c8fb7258453f8189051a08cc0f247c1895e2022165c3dd1001089e1658287044e17423c1c589146113b628084ed00291dd61a1834b0a09081e1528207053d1d8e37584a90dd11d6e0a287388ea305dc00e472385021e921efc2b505ba0f7a38fc2bf04820b7a389c4f30aa91a9602e86a4815f13b4057432b834e2b5c179832a8daf146439646bd883a1102352c04b18711a260d38301151919d615b8a1d11d22a92337cbe5157519a64b388f111d919960cc8a088c93167c5e7464782fa07a2322c5970cf2237434288e70d1a23d2318c2e111be1ce2312c19b167d188e21088228c2f04c4046812c8b370b4414e82350bdd157e54e8a2d09ce1e52295c39508560f2a289c3f5025110ce1f8843289b701fc4d68a42892715a42b18a6286cf0e042aa40f98b1607d44a1836709ce1c9c5d2839508560fdc29085e901f20b52248c25f04c21eea22cc5210a7e22dc226445797ce139c442441794522154273888c8297052c16a44078bea294a1ecc8eb0b690ea62818942874325dc27e8b3c87131fa415b87cc86cf13dc4a14361899208d42954105869a0054082426388562f1211bca1300fd072e42681ca841b0adc3e941f389b21e0a0f7c5f50bd2179c2148bcc83cf0fd449341cb90321cec49141b3880a06b627085ba831f165449541859522164442f4169836e063a09dcb5300c226aa092c36111ed0426585847e81e303c45e98125021a042403589010c6204d62fb8583128e2acc157894e81e30494084808f00d6240409d81350fde023c42d874b086a0f5c3da859d057a098405d88ed14be19ac465816302be18e448c8691051226fc2e982df01e2087440f4135811e2404035810902760c7c2c1846902d21ed409a89cb14d61e5209ac08f10b61d2c092806b120210d41eb87d318e62bcc2ee866b119604e40b188dd12321a445d182df035e087c5638623026a123c35e859b083617520b4c08f163904ee2c184f10bee0df44fd8555039611fa092c109011e01ac48083d707c6049441d8b850ec604ec2fb892f0fbe1e940c886250f850496084808f00d611a44808125139605a43b98795055a069c4d041698bee26245598756824b2404035808f021204941f183d708d210d41e1898910521d2c42d887b0f6a04ec3f7859d04c2079c05a88ed139a02f40c98a2b0dae1f4c09a84b48277160c2d282ab0b92136c514412585861f4c4c4875a8237119c375410994b2023c035890102d204940848b8f0f2e2d0412a837d00a624fc2a7893b0faa1edc0d78509092e0c545d188950cfa19ec35287111922124a084c12502d22964480810907ae0f8c41d878502761f7c3d283e30e5e20d4047880f0e620f5c41d8591086a1f0c1c4826308ae046a09dc7a5120201ac39887c30e5e20d44078591086a0e241ac8457078621041538b1e821304940b48a5900d611a44808435063e0df4029855f021204ec0c287790f3a069c12a8267039a18b40d7868104f506161eb8591011e098c46e82171746) (ReplayFast.packedGroup 6 0x17d41f183d7108221e45bf8361114a1bac2be856b034e27e2150c313112a1ecc077888310ae20943a382a110da03c420480bb112e2e5c2fa868f11261f443aa88f118e50a8615a81eb01de220c11182938bea24bc4494223862622543d98857104a1d1c44b85f90b2214c40ed868d0d1e246445f88e70ba20ff453089c7096e102c37084e283b70c4c44a82e104460b7a081c96101de220c211892f1126076c14982a108aa040a150c0ef11061d240ac8205054211560bb845085431d2403f823b0aa50a4e4b0842301de220c497889306fa0a4a081c0ef11061d2422a810307ea0a8403f445597be20ac0ee845483b72584211892f112603bc44181db05270c4c07788830e920c6c48182931115108e07788830e9221b4078889707c60f5c4208879084a108c4d2431381de220c246856d01de220c18985a50dc61dac44984af111626ac43c87f707ba21023fbc0ef110625cc275843311520e445ef476b862603bc44185a512e616143a48a1f115a139c5ef8391075a2bac02989fb12f91b8e2b680ef1106173413b86ab8636210456d86de8adb21b40788897062603bc44185f30b4a1d241f183d7108221e44d384250847295c4d643138fda1aac0f586e30626108c43680f1112e162c4ef44238ada158c211897a8dc703bc441848d8be617dc44b8893114a1b0c4d5831d18a2296a189c7ed0d5607ac0778883062612343718841114a262415785c68dc71234258888a891b160c24686a30c761b0a246c94312e61b0c44b431381de220c24688930dc60c4c4528bb3135d0c4e1a583128dc71ecc3f686ab112e1b0c49e888b09fa13ac5ef8391134112363d987ed0d5603bc441874909ce13c427b8bdf111621d40cc866b12321b8c44b859d057a30cc24685d28dc7108440f85210a7e241422646ab8dc61aac44b80ef110617cc3c98ab311491b8e35588970f2603bc44185f30b3e13e44b9886d0c8b03bc44187490c8a0f5c48288790a422cba355c7930f6603bc44186c30b0a1aac44985f709f217044518a0f15d202c40ae8a5e8d571b0c49787928ccf165c42c4641847614ba002c59d00090cd615383348c1b11ac48a40ef81de254208dc0c1018e046a077c0ef11260f6c1f2887910822774257888a8a2b1614535433588ce04b44fe860c8433161c05880cb04f224cc50b40ef81de201a07cc5850b9103be3e887b3104a1d1c12f80f901de1a3434788dd117e236450483e107b602c4010819110da0f9448f8841111619940ca879304aa014c0e681af04f609fc160809b0d5503e621a890081df225c1f0886d01de16142cf85f104321dc407c8c3e843303bc2f8859f07c221b455282b50e920f6c1f288791082162c37180530bd214642158bdf0bc223a2077c3e110da1ecc57c825f10ae20943a48747112a08643b8883708062a941f2884101de0914325861d11161c24070890d193103be3a388570f662254166877102ca0f6c43c82bf056a100c3f685ab04be14c43c9851501de199c0c888bb04e606940cf80850ce61bac320826f066a1fda077c7b30162032c06182750dd619cc13681d90c8203bc15246678f260f94420823f0a62215c3a388bb00a602040e6818b04261cac1d74219859a1fb41f0886d0f66215c4128747019208643b5891f111619944788666923f0f9456e88408ed71ecc12f8857104a1d1c0c8827311961c0c1ed8879071e199c4458587123e251a333c71f04be137c32585b3080218da10cc79300c208641ed81a50cce21e2030c793054e1d2402e805b00c22e644d6876a84330a9c064874916ea30ac102821909f613a45ef49c398061c2a4dac5f11285240e2588903108116ce2ca83f90b6524962ce8924935f13ac5ef48c987ae21b2451c5a30b422f7a371c58b0bcd1b7e1ee88788d8703c4436466798ea046a28ac58b09d213ec5ef842b175e14f42f4433d89ea2322111c5cd003a10d416e815f02c605742c8888310ae1d1c44986670dfa246451785d10822088c30886c30dc6145419e841b07ba1b7c420466782be164442b88250e8e0ff42db85b506aa133430987930cce1c54464890d11161c9445148c98b0e228446a86eb034626d2451c857104a1d1c27186e10f65199e2c88a2f15fe1742322c39b07ae0f8c07888791082101c44b42cd90ae20943a38267056e165c1128561067e0f84322870911061e4c46482cd0ee115862cb82b704ce0cfc38485b70b6a0d54112867911ba1a143468289050e0b841f684bb087a043c20642258b2e0cfc38485b50b6e0d5415b826704f6116c346863905120a1c1f68225030612ec543445b856e099c13d827d0b2e16d42db8355176a0b8410f8539010e04e421e88bb150a0ff4309433f856e099c34b86810cce2ed4170827b050e1b7410f8087135e270a166c173073603c444b859704ce215c41283d707c621e4420842516fe101c44988a51146069c60286eb02f6118419f8681148e0b3219fc5970e12259c0c78abd099e0e7419f845b0ac127ae14489eb0b69195e32b81d293fb017455849ab8b0a0e3c31d88ad135527ee2fb81db083e17842d084e712e526ce2d28895100e16ac44b85770aca25e443683ad068a0d0c4c7888b0e9217842588840931f263c3f685af0b5a25842bb85650aea19bc4d5c893134322a452d498f8aca15d43a4898f08fa11fc0d088d5006d)) (q (ReplayFast.packedGroup 6 0x1c2274747800e2782399c0070e651d16003881285db001c17642f3800e0bca1a3c007068d1d06003895885e3001c1784341800e0d02300c0070c011cf600389ac840b001c102436f800e0dba398c0070ec11bb600389048dd7001c4c146e3800e24ca03fc00700fd1b8600388b48dbf0f7442143498372048a032c00706820d1c1a480650c8716141a6404d8c860132367ca4d00991b0e3ed804c8d6b1e0c0264493892601321d0c3a100991ace5c1804c8d6323f402646ab93260132341cb55009919de5b2804c8cb72f0c026463f8c7e0132322cc89009919065e0804c8c47245c026460d8d0601322eecc0f00990dae1b5804c805300a4026458d930201322c4cbd700990806100804c8adb2a4c026455d8d9e01322a3cb23009914be53c804c8a53288c026452796e60132292c9b70099148e4d1804c8947128c026451f9602013228ec9570099145e501804c89431bb4026449f9492013224ec65b0099126e571804c89332cdc02644979172013224ac99500991236522804c89132b2c026448196d20132232cab90099118e4d4804c88bb28d402644598cee013222ac9290099108e240804c87cf299c02643df944a01321bcca3300990d864fb804c867b1d740264335928a013218ec9f500990c6e4b6804c837b06f402641bb8376013218bc497009906e60dc804c86270c5c02643098a3e0132166c52900990a86291804c8527145c02642378a4a0132111c465009907be24c804c83cf162402641bf8b1a01320c5c4890315056e24481be8247127c026411b893a0132077c4a10099036624d804c80f7122445240798a3a0132039c49500990116231804c80871174026404189120c7201fc4890a5d0046244831a801f1394624400780f601e40398045008600fc00880070082003c06c893701de1be41ed83e50e7a1cc44a2832d06021d8a077c07300f601e406c8937008a010c0778731095a12c41ee87490e8a1cf42c68b0081df011401f832d060224ec3a284af0e9903660228043007e01041eb83e107c61cf43a08731065e25141be804d09561d32032c0f10e010136026880680c302d4306404d8626225402687ed059a1f42026c7b3062622540778883009a05cc03088970d8603241d7833505ea1e4c032888b015306642ae4065809a018444b86c301922ef42c3884113321b7a030c06501de220c02681730e9216ac054888b00c207ac091811b00fa01d4169842901ee07bc0ad857316b6036415281a91169048e07788830bea16ac3a484e509e62f7c31184210ae211642f2411b8bea27844c88bcd0a9901863a4879300c20a9c08d81a7185630b2054c0ef11060194026817301de220c25889031082101c18e4065912603bc441804d02e61d244528a5b0152277443680f1112e10940328a131359019644988a514b602a44ee886d01e2019444b40a9863a21e462888c880cb16ac44987470f6603bc1898895009a043405487931686296c44188a509b2048c03280b1019221b43e888d90ce2232c1eb86a90d2221e444f871f05ca162c21282c101120f7a032c05301de220c0b9899703ce088c18e814f01be0cbc196807506e60192111c0ef110605cc2128bc517be0dcc17e881683cf03bc4418c75015a0c74311832f06e62f7a091c5ab112603bc0268a5b00a6220c3a48123018203ec63a826f132e0c7415280d9065e07844874123868a16ac44980ef009a02a452d8053110622940b98123132e079c03a80f701ba0c741968065860a01940954123818e1bac13681e30245079e2d5889301de013452d8053110605cc3a4899701be162c21285ef0a4e08da0edc2c1011102a602680ef110605cc153811b08ce2eb463186ea809b0c4c02682b30ee202a43e881db062622543d9886d01e20d6444b858f0c89076e1cd81db067a222a0edc7b301de220c412874703b61c2448688d9141202dc05981950962240c461831d0d6a0ee41f341db86262254077888310ae20941fe87250962240c18e83b907ce1ac435986c909ba1e8a0c4c72507fa236450480b701661d640ca840b11a102a644987d10626225402682b30ee21ecc42b88250e8e02a4497886d081202ec63985dd172e232c0af868f0e06270a054c7b303121a3c45f80a883130afc1608313112a1ecc42b88250e8e1c2c384890d015331cc497886c809b1dc43d98313112a03bc441804d0f2602a443680f10812225c2d584230bea224c4668709121a31cc3e8410383ce0a7a054c771009a1e4c05487b30626225407788830fa2097c0ed810311161a7444b89030b5617d44d2831c82071dc4026879303b61ecc05480ef11060c4c44a8749131e161c11188d504da118414e829f0312077c0f389050896040c22441db8e92224c4528a5b0446068407041038a8e11fa054c749056a02a444b89ad01de220c0bb883306fe1aaa054c313112a27bc0ed868f11ce25ac4e3888b099a161c21f8222809b1dc407788830e92040c1a2804d01520a841498641125e224c27d88bc852726b40bb83791065013602680a990da03c444b85ab06c2108a026c0ef11061ecc3a489b3064a0a4c37580c301fe09bc14e829f03ae02a4482807f009a03b2149c0cb0611088e2c388a111aa1baa081c1eb0ee2258408183610526225c11182c30fa10a4e077888305260d86150832501de220c43680f1112e) (ReplayFast.packedGroup 6 0x124e257885a8913125c2f885dd0e79101e257885b092e0b4c3a3427781a20cd4426424d8ff609dc429806b0b0a101c2b883b10f8a02c412f89e70499101e09a8835086a10cc209858511aa1a2c2e68257080e12bc54c44338aee16842d18456880f1a0c2c28053086625cc2e284c10c860e443228c55055e082e105863e87bf06fc18980ee84ef04d441a827710920f5c4268135106a09dc02988630be6167c12b81e70626157421289a7118e118c4a682ff14ae124c39e8726826b12cc09a42018b0e069c232413587ca018418f825710b604d443180790bea2314100831907be048c2ba81bb092a01fa09ac85b07ba0f8c4268849071e095c09a885f030a164438788e70b6a133425888530b0e27641b088d50d1504d63fd838f04ae06fc1f2806118aa161446a8bc700ca191409a84b110a50f6608a827487130f9441a425784ae12a4429425784ae12ac42d437987c2212212bc25700c20f8425688490d2a20d212bc257095a20d212bc69500a60df4197804104ae218c3fd836581e2212212bc37d0bea1ab43768406849b0b0c1b241c3968a21ba0acc253049a01fa088c1110511018603088028287185c375812c80c31dac3d7806104aa0e240ac801d0286069c54684f505ea070c43488e3060a1f34403876d08ce062437c41c380c2069c2c380e10fa20daa0c4c2a70c4e1cf46054143803a01844408143033e06940e186f9094612a41bc88d5115d050e44087cd02b2007403082550712214440e873f02860ad439e84b107b220f40d782570e6a1db433c88bf11ce06220a1c88100c209540a183d989620734029883c828722043e6825f071200742d58531035e12a40f3837500f2204c0dd85ef096220f40a182750cd6237413f83d901a2127462e88ae82872204258883d0e7e20740ac85310f9a12a40dd806110a202c40a18679117e239c0c4876d0e9a095c0e4815700fd050e0588881035e12a40dd825f0e6a09fc0a182bf01360f64504802111b6020403f814d13150f660d78735057e097c13f814300c207ac428873f11961a444c5815d0e9a05341728179010222ea09bc59713e227ac1ec813704910e260ac87e90b2e0184428881d0e7e1ebc3e6845f095612b42548885107a220412a868900a621a449f81af071219e445f88e711da0e942db445f8b2e0cfc11285610e1219e42db88bf074a23b21c4c7e90f9a0e24425406180c21eba1c0c04313710dd611181b90d6901863e6876b0ee2018415a8159091221a445788e300a6117c19883750f1e206c3b683a318e6232c3818a611112162c5d7842b0b52150c2f4437580a60cc41ba838088bf0bd417e881b07032f9c272845f003a0ad42c585190b4e17bc265842d0e8e200c2a783890702078403f481b82b21e3c3b6880798e602ec20486148f1f0e54401801d17d60e22244c4890fa21dc424486958602161c02980e118a206840d480410e820e3c06183b289131dac3b880430f1e222403c81e70d0612242c3892d0d29122624488688f1f018416188028ee31e3c030888102b2137c0cc825f11f2232c38186910ce21b4c428881d0e7e2cb42da864b0aae165423a835107461a9c206880305820afc3098c2505c91dae44284ab0ed61dc23fbc46105e5018612f878f100e09f439a81af103612a444087f70322065c401806105be08fc0e680530fa101860ac8851103a1cfc34788bf11ce09d403080b110d212b456e883c8fef05643c7825f100e09f4428881d0e7e1fdc504481b835e206c25784b3110220f418e804d115d207e0c880e0903706bc442801d04be0564428881d0e7e205c44088f90fef232c34887030fee200a40bc0430d691a7e2c88a2f0ba22cb453089c707d60d5434f48078cf222fc473878f04be23e44408275016209cc0cb88069027079c03c85e6900f0564428881d0e7e01844348bbd0b0e266445847f785be0b8438f8b2d010e04e43088c3107fa1a9c269899e8fdb0c4c477476180f21792251c4a9096201e4251883c88af16145db41df855603e20acc88702b2077c00e85cd0ec2192444441df910e05640ef845709f200742988a9f0b3e1e0a22bc4570fd91e0e0f387828fdb16144da801c88af14c42c284f708ae1fb400e85a30a622a7c03c8497092a2efc5d28747055e1cf42ee88b08fdb13dc2988457072216143a481b904461ad400e415983be05643b5c8850ed62204259804d10791f6e2d289728fa312b441e47b38576057c1704793892e125439e87470bb91dc643488850ed612ac440848987c612223b0c4a91101077e44381df0ec22404444881b0ee2158c2c188810ed612a43c1c07901291dc6480894311111d8644381df0ec22204480888909521dac27b807909ce2f9c5d288ae8ed712bc442476189e222143b081598956221204ac5e70bca153404a81590e7a08b416a47638b062d623b0c4b3091320f443483d7115e12240df855d063a23bc18281b90df1077e43488871202222455081df0ec22204259883d0c82292a3b0c887120212bc55041df910e24042558aa082d309b40ef81688ebb004c0ec846702a11d661c781bf0b011d56136826f003108664f18b8c800f001c10c404d800e01322f0c0070bc11d360038a3e806f001c01b43a9800e0ea226dc00709b50cae003832a8e93001c55140e1800e0382320c0070c8108060038200889f))))) (q (q (q (ReplayFast.packedGroup 6 0x20d2420c251047e1eac3a680530f920adc5da868d0d1e237445f873911fe23b2088c8330f561f94130810d10921a343478639117e239c4e688ed032212b4254883910d6210412a82af160621c43e4859712ce0adc088484180a61eac42081cd035e1f2415b861a909320cc3f284ad1072210441282e0908305740b2883d86fa114241acbb50f9120ce255886e904b0adc3e4417582ea01fa361c06f09d6170c3618464903b11f41ad854a8f9b134c5bd46bf8842117a20dc59f092e117c24a84210f461d1c3e643ef84ce16742ee82890ca60fbc35f841a85770aec57b44bb856e099c2cb868d0d1e18e4473828707fa16dc25584bb06aa12a4271410f84ce165c15b8225067e19e446e87090d0a1a342db828705120b841aa83ed097610f4087840c840b08142a8481b90e2200c035425786fa095a401c06f11a51fee27b8c7e8fd3113c2e247e187b6219a3e8c37d065d1f361bb838300fe1cb428d84e70a991f161c1844c8f5f109422647a78b1610942f447a38852178c3c7c7470aa51e1e504867111961b4c38189d708e91dc62018a408edb037403f476b86aa12dc27141438b5e03f40a1476580de1d8624488d2837b11441c1838f13b2161c0df844b11aa2c4420f84270db22f9403f81bd09311cfe2c38a9717d91c5e1c888a88d130e3c0df83130eca0f1a22fc1e70ec10d960df838f0d110cde17b869b09250c7652885c2849b181c1f9406f849a01bc3ff85a10b461c5c09a831d0aea160c35c8a54849b1c5c037824d01e21eaa126c7170b42168c09a834f049a01bc2d2858f06ca064419b8261057a2734078866b1196205431c89190d22069c14382890ba6174416f83ef097e2d14564402b8056117a09bc02b026d1c3e0158934867f00ac19f42258056089222dc02b08b5092601582488e1700ac48a46eb80561c2a158c02b0561134e01584d28d9300ac468413d805604f2309c02b0c251ad601588ba8c6f00ac31b46a7805630c2350c02b17111a2e0158c1e8c8b00ac54242b980560ae2320c02b16411876015861c8c7700ac55f40f3805603ca30fc02b1245138e01584e2881b00ac206461780561b22308c02b0d4d182e01586108bfb00ac30f4071805601c2249c02b0d410fce015860a87e300ac595438980561e8a1b2c7170b42168c09a831d00de15d42c180f10d720ce62568838866f03c43f2433386ee114218ec5a30b4213f400a800d002e1c5c234885500de1cb404786f284af0574228424d849a168c2d087fd09fa281a126c57516d601bc38b85a30b42160c078872d10de13f40e5c4ab08c9061652a87fe826b1ff400a8017001a0192037c5830c7501b61f883f280d310941e3402b84ae00ac42d831d049900ae18e8185026a212419c8337066601bc036806907ae0f841f181cb106a0c4c1be8365065e00ac1af844708a2152c2aa842706dd0d9609a884906720cdc199806f00da01a41eb83e103960c4c1be8326863b17f418e884d026a185a0c2c13510920ce419b833300de01b403483d707c6072c41a83650712061455b4389826a21241f08365093a124a1b2c7fb026a0d94431431d837e0c743f681b90aba0c14345418584ae190209ac135071204d432281850af6095c11180a1063506160c2813506720cdc199806f00da01a41f283db106a072c1818257037e0f7c3f681b90d1509de181857107260e4417885e105261a0a0c2c135030a0e22126c4af10a5061609a8339066e0ccc037806d00d20f6c0e5838f04ae0f7c2508313063608e419680dd17f104d613b813510c612743754135849a061438788e71232217c3d3813504ae271c41a84cd0702214c264825f0f8909de126885f04ee214c39f813504ae1ad441a885b06fa1dac1f3855510c6133458c81848ed709543c3824d10be1d1c214886317fe06123b2c37d083e0c4c24d85e1064d09de375873f0bfa161c18089db0eca09dc49c8aac8ecb0fc41d6473f8bfa1bac37cc37d088d1bb61bb84468dd7216c35ac339066e0ccc037806d00d204d412b8835095e013455b468986260f1a049c44b0126111a337c58b084a2b12322c3db1099189e223837d09e214fc57585710bc9185e1eb88488bff0df42aa45fd826a20d2126c24d0f4d17ee11181b907bd17de197832d06b600322fac4250bc917ce18485528bbb0b244c242278b3a089a0a0c59d028115861a1866e886b10d42fd4179886a05e2251c4350bf9112621a85fe870f10d41c34431886a10c2217c435085d01862248060889b1134030444b88960182223c44700c11146228806082ef05dc030416d82da01820b7c16f00c1107e20f806087070e0c030437f86fe01821bec37d00c1109e2138060888b1114030444388860182214c42900c110862108060884b1094030437786ee01821b9c37300c112762fa806082e705cc030417582ea0182244c5f700c1113e2f98060880f0c4c231401d8be217dc00e43798b0613f4240424d826a20d43fd840700c2095c126804d06f1101e12b824d026a20d420385f3089d101e12b824d026a20d4203844f90c601341b24407849a095c0218135106a1154376844e84ef005c00a800d0d15093612680610f8a1fec20387e1056e09dc5d4876507b60f84426899d109109de09a883504ae1a3446e87350e720f6c0d78276880f04d441a824d04ae007442984070912) (q (ReplayFast.packedGroup 6 0x161c1c4860702f60ec446a88a105e101ce03d8bf1065a01cc3f78203139a064447680b110521d2c0158899056e21ec3ca825f00a604ec0e681af04f619e433d86850e220f6c3ca88290e9600141eb820b10dd04ee11f8159027603b406889c90e7104ee1ed816e80e70cb443d8bf100f62234101879504be20a43a5852300a604ec3b98c7311b209cc43780b3032211c4312841300320e4c07f8159039a06bc0dd807f010201cc50a873501aa0afc1f94073905219e447383db06fe0cbc0f780730d660e2444c413b80a60a9c09d806b11360d4c3a081a5018e01746158b8101be1d3407643538b560a9c0608af50e7a0b44169817114dd04ee1a982a704be236413980b103221a9400c814302750d4e2b5857f0eaa0c0c5c683b2866b087c35a432d80f62fc405085fb0af60e541c7839705e212842a3800d00d60a8444d40a180f62fc42fd8313037e0c6c1e38157066a02841ef84a1047201fc028832d0606036c00c433590de0f84212806b1135080e3ca820310f60cd41f083e510de210c1c7835300f606fc189831b0fda014c4ea80dd0032056431f43538b0e038418081a3071a0eca19ac20310f619ac48c88dd0f2a0d4c1618af1174603440d78335097217442ea8591082222645c78458897306bc284848f037e188a22cc87b034e25fc5ad89d286a7080c43d866b11ba1e5444d858b084a11641a98899154225d222cc07b17e20c4c4e0845886a71d2c46587030d2219ac46e882908b61fbc101887b0f2a11a428a84ad10862774437818f14ba14bc00c846707860d642048949017612e427183530c2914be0d38c05190a0f0c26689488a2b148c021845910860f8c437838f0b0e0e341d8445987be14bc0d780d114290cd603d833517e1080e1ed879507ae0f7443788430a2a082c44c879507720f6c1eb886f07ba210c28a889b0e96232c38186910cd62374414845b0fde209c42085ab00a6097c40f88070a460ad41c6820308b2262c0e6482780a6053c41381770e7a207c22c4841904a16ac11f82df05ca0ad40ae81ff029e014c413c0ed071a207c29148258ad615fc5868754840706943aa820288b305dc0b7807f02b20b340eb8458871b030c1c6481f8d2a01ea403c8cb0d2219ac46e87390e6a035416f82e1043e021c35a420b80a616c4550858511aa10cc4ba85c50b82104c00c807b04151456335891911ba1e541618af1077e28bc49288990fde201c28a422b858608ac1e183d707ba21bc42186df0192206a36fc25f0cca09cc40f888c84570b0c12f874b045602c405d886f10361994139888d0322038436f481b8cd6232c46e86910e720b84068815d07ba03b402988428457097c161882704ea03541df866b1196237448c86910e6a174c2ea82e30b32123c1158a00900f201c2af83910c6a3154058824b07851a2e13a827305be0b8435380b703260904303868a900f16142c1806a8ff7105c332855e825f0df42a540a5808624b41a48346805b04b4016812e814702940514769835227e23a8c4f10b910a5e00e82968aaf0ddc187447589ea22f2239c37d02e61142237c01d094508a62d8880d113a1fec3cc847309aa226c238846f10e612c42548229108e1da42ab86d888e7227423a84b1108e12bc44d8191113a20c43a984a908e61f5c01587f30ea2201c43947fb8332137c23a475180a609542938523039a06ec3fd84fb10ca1d442d786d90e8a1ccc06180ff126201fc16d80e3040e20423fdc0530ff610d41be832f062e153a3fdc1bb00a615341b3831700fe0cb44ea80ff05d9155e12a85568ed3012c3a8c30308760cb41ed831310fd155e029863e88df02ec204827908de1852114c47509be1e6426e84d1095e226c2ab866b119623743488703095212c442383fd10621d4c02987d704521fcc015880c84531f5c12f80c3072603fc406875101da034413f873904520b0456180810762117403f475184aa05743a882e100fe0ad40eb830908b111d623a855784e6097c3eb44758962211c257889b0ce2232c36987030b6a16ec2ab840308ea18861be82f5144d145e1d8838f10fd10ee1be8330804b0f5c43f4023804a008c13c4217816a1882088c0c701821b6204ac7e50222025410b8873012a1eac412886f0e6e205425984af107221ac029804308aa1f24015887112fe1e2c44f868d0d1e237445f87350e72273447681af01a2064405880ed039a024412d421790de1f943d5806b0086167415e8737102a12cc41c821710ce1f24015833f10e21c544bf85d30f160efc44f88df15e1085e02181bf0626145c3e44095842e025443983db07ca219c0358839037e106e02183df0fda15740dc83050e0102563e4807903ce085c3d58737102a00ac438859f012a1fec5d287e0842f085c43887ab0e6e2054142c02b0f91085e2d8841b103621ca09ec7470aa1044608888330fca326c19c876910821eac39b8053050a21cc15e859d0f92085c335868d139a23b416f82e1032202c40ae81cd01da06bc0688bd111e610ec09e4285904a014c3b487ab050a273433588cb11ba1a44170815d109230640d081cd09861f22424c0ed01a21ce43e4428580a61eac39b8815032207340d787c90e6a186c33c88dd117e1a14473868d11da0b7c142878b128213d44b3843d0bfd0a16010826103da064c5fe82849083210419c48358d2e) (ReplayFast.packedGroup 6 0x12ec1f6835501e50abe15787788a530f643c242af8ef60adc157879705c205743c08719005612a425684ab0f221e143ca86950f1603c41f083d70f3212741be87af0f190abe3bd82af17521d5c294858507b203243c2895308262c9c31a83b111aa1e4436a85e10ae212bc25481b909321e52294c2af07c21e2a157c2af0f3214a43ca8489100601ac294879509121dec15b83d90f0a095c1704529855e1e64047878b07b21e14047878b095612bc0268790855f0abc3c5844f0ef60adc170815d0896109453442af855e145625784ab09661e440268784855f113c2cf8795055e157c21085150c4e1e2a28ac14314d10abe3ca844f0b3e0a0c2e389730f160abc2398a8a890f319c063874488ef0a842f744598ca20fca229c46104da160221fc56b15f90f9e00e880287b30f743c6838f096612c425687950f2206fc2c389d91332235436a81a10d0606e41b083c98a8203aa1d5c3e30f160f743c683e5063e10942c5890b00220eac25987948757162c212849d158a01e43768ba50f1109ae1358ba6874b1044030439f86fa11321cac06f16610e3600e81f4865b12741f342e387ae1e2a159c78d13ba1e12120c49d102508ae022884e841b13ac536420b8b460e44575420182e6112a0fdc8d5006e0eba0fbc0530fa107561ee87a4831f1eac07887b882a3030c49840b58b3a0af455340a187b61e3200cc87101961bda000c7d300320adc12080b510de000444c80730b0a02844cc847910f608ac40d889b15421fec4a140a18032098412082b70e9602d443780b101920e34476877302f619ac46588dd0d2209ec3d982df05c606bc10f8071047e194c07581b5034201ea00cc241016a21bc000889900e616143f785a5003225cc55087d3045621ec1968999087e0e3200cc0011132169405a886f0b0a006444684170e2e0e4442183ad178e11dc3aa83dd10f612b43ac40198fa611a405a886f00022264039824117e212a42d281eb0b0a0cb443d822b11362a8446a841300a6079c10080190a521a0c1d584c106620dcc282407387b6028405a807310dd00060a88001014302d443783db10f60e3c0504151800202d443783db00e70f9442189dd10f5000605a886f00e6161c00088431142235400c84610fa605441ee87ef10f612b432a87550eb10546414874b095a00aa081c17702de01fa039cbf1000302d4437800101922c9c5de82f5111a1f4c0398a4f03321e1a000c0010fa5007e1c982f0800302d4437807300021c2448686de800301cc05a886f003e0004212889b12d627744464001803e16c403981eb05661dcc18f80b510de20a43a5887b03ee08ac015889b0fde079c41285ab0002161c02181510b020b441c9810280032cb41fe825f1052000200fc073165a1dcc1fe85b103d60acc12f831f016a21bc414874b031e21ec115889b03ee00ac0f387ef104a16ac2cd815100032234527864b11f206641c4840b0ce2232c3c3869b0c22198434882f70cba1c7c000801f03aa07ea0a8c5870e2e0cf402185810726054420986e083ef02d443784a900823144446418f816a21bc1c781f7031e06fa0fbc0b510de0e3c4858313031f12a4454888c816b082c44c8a5911360f841eb887b0b16109452e80b50ee6102405d87d318e60cb446586150e060bd44a484cd090e06840d48018816b082c52c889b07c222643a5882904820f5c43d84250b160f8c42180b50cd619c446588dd0cc21a44381818f03661c2c59686cd0c22197410687ef0b561f4c196871f08d2014c25a839501a2037439c8a15056a0b040d781b10bde184c30f82e50102020c03f81f7045e29d21cac05302e629741e483cb01da15ec2b480c700320684241821786420182106c0b511961c0c348866b11ba082c44c874b1052116c3e940b587c2082c44c874b1052090405a82170e161bf438486390d2e0e543f782610b2e1b74106868a872b082c44c882904821d2c10b870b0e121a5c37e88dd07c205cc0868a5911360f5c43d84250b160f8c42181eb0b561f4c12f88d914121c7c05881911316014c0e6823f05be0b9415a82c10c8a17bc040822f04b50cae47382170e15090603987d284170904105897907c22a82120c39b0b7a01bc035420b92f20f8444d820b084a2ad2105c89b156a050e2c587a70bca024c0a1844a840707ac1574201911a161423c83af12be0ec44bb8571072612a442e8bf105420c0c22941ef86fe2fc20c0c5630bca17a40a1c73d0476052a09dc17706fe1132070c24504820fca039c8290e961e54101807308d203844378c730ee604ec3f788ed139a02d40c88143113201bc2c18059172602bc42e41438042097c2cb81e903020e941cf89068277080c070886f18e61dcc039879508ce31f452c889b06a600646028b0e81c3080c12f813b01c209d209dc203141103860588073032203843f7813b095a2b74421413b80e61e54414874b040200ac5c740e1832202c4070879500e60a9c2338587015e2f6c195885d04de050a070c021016201cc23482030f2a097c414874b0ee602cc0f480e102fa226c4e882c31746226430d86790b220f6456640e18ee601cc3ca80e113a22262070c74b105201cc23481e902fa064407088430b0e1e540f7813b0dfa237450a80d1095a0f7405781e70ada21ec2958be483df064407088430f2a133425682008277))) (q (q (ReplayFast.packedGroup 6 0x45626684df09b21ec43da811506020df4020832685030b8417282c10c25063e3d684bd0f3e14f425f850b0f6a063c1c782810f4a0f9425684b1083e1ec402189d90e7e0ec40d080c30de10a063cf87ad097a12fc0c7828109521a543d8418f8f56063c1f0842485031e7c25e87ad0a7a142c3da87ed050217ec0fb86f107c227543d5450b895e12ac25987b10f4a010c3b485fb0fda1bc225fc7ad0a7a12fc28587b48a7b06fc2c584a9095a063c3d886950f49142e3d68a5d0a161e941f284ad09620f8c3d887ab071e276437883610d0614fc29e83090aaf040c226450b8a1612a43d886950f56063c1f08515893a0df422686ad0205142e3d682810d56242c03c818e897f12bc25584b30f6206fc02187a514ba1da42fd86f0897b1e7c2d885630ad212f429884bf14b21ee428583d70a2a0f1c3d6452f8a122d7228ac4ab07c61c8a25ec79f0a2a15a42b285630f6a14bc3d684bd0f56063c1f18425093a1e942f283cb027614843b644bd8b0e12f42a0c7b109621e92297c51507ba0f5c3d287ab06fa161c3d884a908ba040c15780610f721044161896b130e28ba294c7ad07ae1eaa28ac3db0f5a0f843d5858707ca12f43d244018e3e06b631b84010359142e25f83e1084a25ba25fc7ab0b0e308a25ec7b10ac612a42fd855d0fda0c0c37844a58b561cf42f74407951a02821ecc403161108c6201816515a908b611685e683cb23ec0f2823102350eae4b985a10b4604d4351417582c2059c2fe416d82da05d2171c37d0aad0ace15987ff05c61fe41d585bf003a202454a8585095604521d5c4330b0a25cc1d588050e2e12921d5c43312e6032423c84af155d0b8e15987f90ffe161417183ab129616842d1834c87571ffc00e8953152a20221a1c99918b10b8e49587fe85670acc3ff42cb8b421d8a085c0c90b0a08040b988d5021612f459342b3933a0b2a0c1c5ad04da1fc2050c0a10efd054e13382c90b3a0a245398924827f0fd40a9842e822b0c042c640a18ef604fc3cb81830f2202843cc82c30b2204543bc825f099212a446e891903a61ce451783bf0f19074e1c781bf105d0456050879901e21e2a050c11507561e1405081830f2212bc3ca849d08e504561d5878503061e441f083db0f161e3425782b30f29028605081150ef6060c3c8813f0f2e1d5c257879507b21e140e98a9b0f320ace2c584a906261fb403c89d50d061b520e9c0a107b21e1408a81830f2212bc3ca84a90d11028608a81830f2212bc3ca80a10efa1e2c1f183e101e21e143cc85ab093a109415941158f1a0b8c050877d022a15942bb85ad0b5e0f645db8784822b1e340c18791095e1e541ec8785022a1a3434b891907b612a40e981830f2204fc3cb84af0f2a0df41578799145e18b4208825102060182157c37d093a1ab4081883c83a71dec15a82c304821e6208ac75707b21e143bd81830f2204fc3cb84af0f2a074c2018115056a0b0c3cc849d0952204a08ac77b03061e4409f8797095e1e54201837d05c2057408a883d00c212742088799145e1c5448688d90ef1074e3c683d90f0a04fc3cb87190ef6060c3c884af07b6074c16f82e1010e057c35a821f0ef2201c39a8a090cf211c458d41d38ef6060c3c884af0f2a0ad41618799093a204c02081f68307060c09f82af0f160f8c1eb87850f1a101c3ca8a590f32074c1a1878883a70abc3c581d307c61e141b984be880f0abc3c583e30f0a074c0c1837d080e1e2425fc2fd144d101e157878b07ae1e340e9840701e21e62203c49d0cdd0d0e2558406855f14a4125c587115223542bd83a883a70f84125878a8307074c1f0878b07220f940c141d3855e1e541a181d30f150d0e050877d0b5e0e6c1f180f107ae1e143cc878d093a1084159c7a702761cf2157c34b068604fc2988507095612cc021878513721e2c52c83d70f321e340f38313118d083615f8c76827f0acc09f82af011e1e64050877d095e12ac1eb83e30f221e343c28583008608343b487450fc50ace09f82af011e1e64050877d0b4a0acc22784af12e21e4225dc2c104f90abe09f8a8b0f2a04fc1cd82af00d61e642f8879107c20df425483d7098e01e42c4878d174a28b2159c3e1027d0abe1f38794827f1e2c09f82af003a1e52157c5150f15092e1ec83db0565074e1ec8391030722a43c2413f81421df42d289730a5204fc0c1820d095e1e420c1c13f0a620d0c1a583911152141209fc0a10efa2f243ab85850b4a1dec09f87990306157c2e28c470c66092a0c1c0a10fb61df209fc5cd166602843be87950b4a272c1ec878509521e4a050c77b055e0adc133868d11ba09ec48c8639027e028425d87990db6089c4df850b0306074c32c86510bb912ee09f877b055e0284257879100861c643c080f30f2e160c15b82670d1a237413d81af04fa03440f384bf097612cc08d87850d720a843c444bf83ce083425dc4b30a561e143c683d70e2e1e2a050c13f0e321e043bd82af01e61e5c15b82670d1a237413d89190c721e5425f87990b3e17c403c845f0976157c2108ba5014112fe13386db044e26fc25f81830cad12ee2cf85f10f050896300844c827f1dec15b8267055e1a3446e87190f0203cc3cb827b123212ac254848f0f2a1e4436d86490f3103ce15b82670d1a237413e868f11ce18e42cb8225051216d42db813f013e) (ReplayFast.packedGroup 6 0x1f4a196c37d0659045633c88dd11ce1a3438f82e102be0452207c6bf00490ea62348025073601ac4048a5507ae0cde40084a9065f014c24d81bf06261a2c46385f685b716441ac87bc856305cc1e14155829e0a8c14d815515cd08a602382ee8437100c0dec3af019303241e14183843606d2088c6910e06039e6018b950dd60b04158402581ce00940de833703e20cbc43983e307ae103c423887f0786014c0fb837d02e604440b4c0ed078a0182088c7b9004a227419b81f1101a1f5c1148891065e21cc1f1884700a610ec17e840f078605cc1be83d710fe20c43a980b1022223640d084610cd6232c46e86910e06116c03087f3084e107c0b4874700fe0b6c4328097024e060a197c33701ce07c411488910b0e0cbc1d488470186032c25686d9034206e41b0854901d5103e19b81f1004a22743dc87d707c602ec6398409108e188430a43a9866e07c411488910b0e0cbc42383dd0a2d08a611484b1108d08a619b87d70f72009444e8229078605cc418875300a60ea40f881f70876203417a84a900560c4c3f9887f07ae21cc06485bf0332137c3c343a9804a039c0dec5310bf1039e07381f111ea039c0f884b301ce211c11c8043037a21cc1eb887f06af1a2c182855c847312ac0f841bd8b0e0c044b483a881cf1ee4012889d066e06f40b9816f02060f0c3a38229112208e442383e310e6161c207804701ce0d5c0d0801f095a0ecc184847b0a99103e19b87b9004a22740de8173078608a4448810302de1d1c11c884707c621cc2c38407081e06a446a86d8881f040c0b787470472211c0748356880f06844ae423980a60df421d85ff0aa611ec11c81cc837b0cdc41e81bc83a3239c0e841bd837a211a1abc3e3080e21cc2c38a970c6a21920dec337096212b41f183dd112221cc0de887e804b0cdc1ab8aa103e2009444884a90962211c1be844708a2053408187470be50d5e47a8025881e07c435084eb09fa219401287170d350096439840f03e2160c2558043004a1da43364025881e07c43508873095613f41ab865b061e1a2c01243578d42103c0f8847b095612cc1ab88468d43103c0f885830d4221cc1eb81cb095621fc1f181a9037e19dc42346a18b06103c0f888d511421b6425583608d3712cc423468b837e19da207c06f066e1d821abc55d00490cde19b83db07c212a443f887309621684423433791220f841ed83e510e621fc4ee884685ef0d5c206419d86a20bdc19b869b0d6e2cb420740bf938e16442e88a2f07d61daa001c19d000602fa344c44f12e51a1627a846486370e3c18d467780a617ec3f68740840b0ddc102466f84aa17fa32ec1a1037207320a2c145083912ee18481bb0c45101e1bb8712865f0df42c38301187a1c5c4ee89db10ca0104279848085770b0415f825f0d6a238430e41eb8a120aea019c4f5080e11f45b780330dc5035606a84ba834f1a840d3413b80fe10a425f404f809e04ec19784250081028664b80a083cb07ac0f2465795520282329c1eb0ee911d623a80a08ca307ac3614205840a02821a9c35301410a5e14b80a08c931d7405041ff83fe02820e1c1eb038505660ac80a083130624050456d8ada0282211c423014118fe31f80a08a47148c050460d8c1a0282293c527014118de45e80a0840f081c05044ed89da0282319c8a7014118b65c080a0815f02bc05046259506028230fcb490141182e33b80a080b30164050460997560282300cc05014117d65ed80a086d70dac050446788ce02822eecb77014116fe5af80a0864b0c9405045b9905602820e3c1c70141141e49f80a080b7016c050424f849e0282033c1eb00cd07760ee80a08a0b07ac28344ef89de0282281c1eb0a09017602e80a083b3076405042ad855a028212dc1eb04b5084e10980a0842b085405045018a02028227fc5030141084610880a089d313a405044fb89f6028227cc4f9014111ae27f80a085530aa405041a5834a02820cfc19f014106ae0d580a084a7094c050425584aa0282153c2a7014110162c585f4851302c44cc41f18f6a000440441d184e6064c0cb82750b2e0a1c14481d103e202742dc862908d60fec202849280e701cc3da41d783ae02822dec38f162223545e382ec828f051c3ad45a38b460f843e483db0f960f943e189dd0b5b12a43e745a387c21f241ed87cb07ca16843e1420f841e02822d0c1bf0fda0c4c02985fb13aa1d022cdc5990c1111ce3af84730ff1127e4358877111e26743b743f38626127a15dc1af02450ae64e880a084872ec415d82b904860fca2c4c41f0895089621282250f4d087613382b70b2e03cc1708bb5010e157c14386dd043a1ad22afc6870c7219ec37e845a8aaf13cc40e437b86f6028229fc49d084a117a29ec4e709ee04d2285c06f072a1d4425144f589ea0282269c7450b0112fe1be8556828710940a144bd84be1dc224cc4d915a10e9624c8293037e0c6409141a383460282193c017001a005417742f389b22d8450442af938a27320d3cb2d034d075611182f2834f1c3c2ca87cd0c81063e0d380a0809b063c02681d4822b0b7c1228b2d0d4e182c1fe84d3133e1842026c79f031e0f6c1dc84bd064e1bf448c83d70f56045402687b506fa0abc3dc82c3162a28bc0ae83a4864f063c1ed83b9097a0f5c3d58115138e1ee415787b5009b12bc255804d0f61)) (q (ReplayFast.packedGroup 6 0xbc1bb8a2106660164081402f805e015c027859f00721a24396842507ae2fa202cc521045a1542027c0390b3e122402740578072167c2448421009f112c0498181136900e627b802f007214542128421002e003400a8be905e20f5c22b872c807313dc0178039084a10845f483dd141900e62cf84890c4e0ef41ee83e30286219a017c59f091200e428c84e70d1217ac18e85e50ade132c1468049005e2d9c0a5844d06fa0f541de4049812a1ffa01cc4e70a321224214813d0852139c2cf8489070626d403f85670ac608ca017c4890b3e1014162837d098e14541be84890b3e10142108be9091213dc2a88333144208b4398402d893a0df41968553009e148409d4027917e0caa00dc80107ae1ffa000c56b0afe09b413780010e921c0400d802501e21bca00dc26d000209bc00d856b0afe1d2438082ef07ae1bbc2128b56803709bc136800105da15fc2b583e10e0230641d940018002006c15983e10002006c159839b0072121c06382ab182e00342bc856b0fd217240f980250a9200c41f187f907ae1574400401b84da15fc2b58749018e00e4013801b0afe208c0f9805f0019006e01684cd018e00e40b980270002006c0128057009215ac12e802f0d3a271c384890d04e606442fc8a97100900be000879e805b00bc01c85790afa132c14782990059015e000880a8093009c0008048805f009c000802f00931ffc1f08200805f031c01c80270002006c21a85f90a86018200dc5790ae6072c23b85ef0a32146a000c173003601342b5857f04da1d240138039018e15cc2be882303e6017c017803100ae0034024848509ca13042528001004901262bf882303e6017c00680570af215cc0358025039611dc252851900f5006e2b5857f04da006c3a48039018e15e41558487182e1fa40068a7100d6009200dc039018e006c1db803103e5006e01c801b090e031c1558c17001a0124012806b08de0b2a024c0390036121c06382ab182e003401385790ae6072c11b84770be212ac039401b804e05cc01c80c70af215cc2b5857d021a013402c80df004a072c2f485ef0892150c00d83e107ca168c41c819d00920c1419840df80d603c43b48c1280b3031c21f40278ad615fc136874902e6009c02680c7007201640e5801b04de04340c2815501be06762bc825d10e22054435819911f212a426f864b096212bc3c388cb03e21c0c12085b30339037e1f084250852037c1eb83e301da014c41d41558072031c2b5857d02aa07ca0c2c7c907c20f5c21287ca82ab00bc018848280b3009c02c81730072031c136857f0ad615f401281550522061403581a9090600c409541858afe15ac3a4400180021d241238a59084e266c4384155804a1d24078815510e221bc3e482c313dd0556063806b0352011c1318a97090600340188512804f016401c80c70af215ac2be82ab090e305c006802709ce077c2e185f1004a28ec035402780b2031c01c84870556305c006857f0ad6009c0128a710a2d009e06380390556055409982ab0072015c013807e82ab0aac06380390396121c60b800d046e176c2b585790fd215f403b807d03c20e1c21784cb09d604cc4aa8bf0804f031c0ab8c2b004e03b202cc03904de09b42bf856b00b205541f087ff161a0b620aac047018e15fc2b5810d02aa07d43a4818483eb15ac2be831f0ed2201423987c082ab10fc07687ff02ae037c1f18425078a1fe40fb85f880b3011c01c80c70af215ac1558487182e0acc006805903ea17240998443098a00c407683e302aa0ca43fc42378af215ac54485c283e704cc148812a83971cf4145829516a105ce153805d018e00e40948299185605640d2820e80731d342df874d02e6031c2bf856b039600e40f881f309520f8411b41f38612129a01cc1cb007201340b980c70afe15ac0f987bd1016201413283b10ffd09960cc83ff05e507ce01c804d039605cc0ae825d048e09944e7819903e6223a132c247018e15fc2b5825d139e066411bc3b110d5072e01c8047046e031c2b581a904c609940f88505039509960b9857d0ad608dc06380470352098c00687690e9a15cc25d801115ae231c1e9426380be0c2a01cc173007201661f082b2807315ac11b82ab0af2172402c874d02ba15cc12e857d04c6099459c80390b59098e2b582ab046e05cc063857d001a03f40988031070a0d7c3b4850b04c60f4a1afc56b055615e411b85c900b205c40b585f6807307c41238047018e140c02f835f007206444e787b109521b3a2fbc5ad0bee140a02cc5790ad6182402c800c8bef15e42b985f109b517ce280872c809b1e6c02687b68b5b031c2bf856b004a145e1d8806a894f15cc2be8516846f1d342be8237094e15cc28bc1bb0235129e3a681710ae6145c012873d094e16b42f882388b5b15ac3a681e102e2145c012873d018e05cc0b5834b0ae608dc252842f1332129c2bc857d0b5a132a2dfc2a700ba069431645ad869611244a784a91899145e3a681e10af215f411b84cb069605cc28b85ad129e01ac62945ad8a92314c52c88328a9313ac273806b0a3712ac4044517869605ac0b985cd08621d340f085790afa08dc265815d0afe15cc2b58b0d0022242c28b8bc909ce128a28bc4cd0696145c4a78c590b5a0f6c58a887c8a2f0f6c255887a846f1d3428d8239046d109e3de87c9011e) (ReplayFast.packedGroup 6 0x1eac2c1887100aa009440a87370f9200ac3f2846706a618043804069812a00a43d5858310e2205439b81ab022e02ac0f880950382024401487ab0b0621c42b4856b01a6010c02a8025102a1cdc22a852300d2014c08187c904be04440d1867b01da262c068814f0a0e1ce415a81fe80d3079c1898068822f070404a8055004a079c1ed88670aba0c1433b40ab812a070404880d300aa009429884f517aa02ac3c14091812a034c02a8025012220e405c83e5022d024604880950052160c43887ab0e6e20540d5c2850fc9024604a8055004a079c20d809500521eac2c18055004a1f2412f805300861154438856b01a6079c40a873710ce1f84081809103e2070c05386230a1206ac06a81c51196236450480b10322064c07681cd01a2096c39c8a1501020afc22c81b4838b136434886e702220b9438f80890a7506ae26c867d11ba19ec354868d022214ec44f82e50e3e076a053c4d904be06bc0dc80a7056a068c0e4898b029e19e433d82a50cbe239c08881cf099e16d42dd81f90b2a0bda0d1c0b1183223641e188cb022102b612f868d0d1e237445f8b8d1315029e44f88df0e69024624e824106fa1e8c22f40298f560154012802910ce02440f880a7009202ae1ed849c814f02440f880950382034c0218055004a079c05384f50d0a02ac2c681a311ca00da053c055004a025404881f10382010c55680d303ce029c39688e500861da41ba8700815702ac0d581a30e0213b4240860d0e5902ae23280af0be5024604a81c101a6010c02a802503ce1da405580ad0e5a024434187010732134c11640ad812a029c0c780ae814f025402a80250052219c05381c50ca1029e0e0809500861da402a802503ce0a8434187010f92115401488150e6e21c43f0802b02061f94029826f045602b405380ec815702540e0848105fa0d74513409180aa00940f380950156147c0e080430ed21154298802910ce034c11687450b0201b41cc851d0e02120c29183230642197412d809107b60182116c0490fca00a44338055004a205439b822d0f9102ae02a80250542070404a80430ed200a443380d303ce205439b831703721c043e480ab0e5a0e642c0826f0fca0124116c02b10e207161ed844e8157010c24082fd06ba07142414029812a0704069804300aa00940f383130942118c3b485fb0e0200a42c0826f015601242ed8524838301540128095182620e406980b9022f123429f831881a7025402a80250aca01bc2d385ab0b52012439685d701a6112440b84f308ca16341ad81c10a9d034e02a80250b56012404a806f10e2169c2d4872d0fca159424e80d31072120426685011182070c41a870881a7015401285ab0092127405cc4b303e1025664d87ab0f92034c04a886b10e2137c05c81f103321e1c25882f510720cbc02987e10875025605c81f100aa009403c886b0b3e17c424b8095092a1cf43a388b7022d083613c8c5f04e5034e43584a901a505062c5807f085a1292069c86b022e034c08ac4af03e1034e02a802504aa0cb419787e080ab01ac06987ab08d2015440a87370f9202fe2c882c302761c2438a89c70b6e17445178355017e12dc1f58141086e045420641418b220b0c2e8825f0e6a0834247869e82770b0c34b890d0d0227a417088d914121ce439a80870136008409c821f02fa0932069c0550b221f2416180570a6e14e43314057858616444f4853317390156438805500ae00bc0f880d303861eac03587c905861bfc4f481af096614d4255868d1072010c46e891907be1ce411685d481a705043f28871055216941198bba80af05043f2805710e20aac2e6846f072a01aa02bc3c300d6015c41b868d123201543d583db0872219c3e482c30dfe12e42ea405580aa01ac02bc87102821f9415c83e70385015603587ab0b9a0504438823709e213ac27e872d03e212ac259883900861f24161813b10ce0fa423584cd102a1cdc4f48b9b0d1a1a3c34981970326237448c865f117e1aa439c859b00ae14ec06986c90c52143c303865900a908de43885830f5608dc01781f1095611940c88b9b0f9108de43881410fca16942e6846f0b8108ce234806a845b0efc4334141850601242e6887108de21c403582830092259415e81410e2a1a5c16f82470956182a0a0c06b050601240178965057a167453d850d1502182c123842705be099c34688dd0c72172c0a083bf07dd089e24e802480bf161c38b830106fa30f44ed83270ac215ec02f420195f616d20fac5910bb213220f9c425004907862cb868d0dfa0b8416f85b7118209241fc83f083bf168443b41cb87ca20fa0cec4170b8506161f0802e8303053c076413382660f0a0b9c0e31021055626c8b8a8287105c5bc8898827b2424232413b837e0fca085c02f108903a64b984fd09d6190a06fc2c90b960db40a082270db624941df848f07dd024e3a381cc80e7164453d82611232132202fc5870ecd015e3d588d90f91013e1ee8876805f00bc244804f0b0a200c105863501d220f2017c07300be00bc012853d0912013c4b985a50b8e015c3b2810b0206080c1274073805e009429e8489009e0ccc1d5405f891200bc012853d009e0eac1bb8554809f00bc0128765009d01663418349037e0c62027c531009e00941d4803880af10cc4b9404f80d61ffa01cc06b100900be2cf84890072)))) (q (q (ReplayFast.packedGroup 6 0x194017807b027212bc0dc824708f20ebc2f08adf03222e6c3e74147895e091c0a388cb0d2227a43e7414791b21f3a09cc07b0a45037e0178c2303e102d601781f101be308c123806b095e1d0c3f5814108260af451e8065113e05ec346868f0d1618e448c88bf10ee02d4288859b139a23b404e83bb032e069c47b40df805e07c4035806d0e861ec43f582bd0b3a09840a0841309560194029863f047e1f3c16f833f0d1a1c5446e863901bd01b60178114805701ac144802b028e313c035858509520e3c586815706ca04e40df874503aa01b20a3c14702ca06c42d182c30c6212a4068831a8363051c1ed85850f960b0c55284af0d1e07c445f8665052d00ae0158c4a828f16942c280c90c6a093414885c880571ec4035839b0772127c150816510421d0c3e782c30c362a9424781b10d1a1a3c46e8919117e23642ea80b3016e051c34c802a851301ac2c2839b052a1ec43f583db093e21dc0b2828914bd0a5614a806a8543055c18981bf118d0a562d18585052a03241d883af095e12a413b81f0852b0f6c630816505c21a3434784a911ba18e448c870d117e168463787e70f5a2734476826110ea0012148c5c50a7a090a147caa505be00bc12381f0851b0c9c0f981b5078d0a2e0e181c1141908ce0f981b504650a1e0f981b5121504061138223081e07140804285838607045fd4223838a15d40e181c102030c9c06c4015802a040416b418d844606320abc31b02ae0d92141c585160909ee2c28a10824701e40914269836a07cc48941d981920ec20b6c06903b205b407e82a284730f340abc15704710146028837f00b6025a133c37305fe0cc2132c1f3078d030606380c10de5098e0f1822a84b7078c03f414d86fa20f4223814d00aa1d1c50c85e08407089c03c854a821b04341014179821a05e2067c10d019d041e0868106825304a41e1412b82560f0a098c131078504b609683c284b30ab41e1416b82d60f0a02dc05b0785017602e83c2818f031c1e140cd819a0f0a08fc11f0785049e09383c282e305c41e1424d85560f0a060c0c10785031606283c281fb03f41e140f781ee0f0a090c121078503ee07d83c28487173425142418b9a10d211cc5cd086100fe2e6803e846f173429640258bde0092119c5e5004908b62f480248457179c01242258bd6009210fc42900490826150802483ff0b4401241fd85a600920fcc42b004907b6166802483cf177c01241e38a4200920f0c519004901e603c802483b7178c01241d18bb600920e7c5f1004907160f38024838716a401241c18b4e00920dac58b004906ae2d5802483530b3c57041a785d6183a019c587006500a6133802881d301bc07441a38b2217420c4c583074105d62d788e482e7096445b416d84da19220a7c2550c65050e2c38654814313d405041418b0a235209cc1bf0fd9045e0d48c8481e303c400040e580021ffa070c80b005e07c2069c25f0326227c346868f11ba22fc013827d1842236204fc25f056e165c04f868d03c20b8436e81390d0e19ec13e409f8b2e0adc12f88dd0c72034c13e809f1361020e50488cb0d22300c38186710cc2097c123889f03fa273c1608083034e191206bca0911961c0c335863911ba097c15b8597055e26c4460827d07da135c31d40d3805227cc3234095881202ec63988cb0c2a0b9c088400384c21a5c486824304ea09cc315864d0042000a046c16d0785018e2c3836a80ab108401240499696091c48e403d889e009201dc587068a1582016c03b007a2854390402b87b6035c5784029856e09ea00bc3e10001003e4f6827b043e05d2000c737102a00a401587c900021f940248267056e1eac25581f1003a21c433a821d00ce002c346868f0c7222fc0e8400b8b2e0adc133855f176a116c143870903da2e82000c0290472002c04a8055004a00b400084f504aa119c15381890c3e1c02000c0950f56002c031802d0f9221c4015802900aa009440a87370fc2000463a8067001e025401582691825003e046858b0b561f24007818b039a011c07287010a56078c00b400f801e06bc0e68209008e1c02033c67911ba239c3468b250801003e2c58735142a0ad4068800f0a561b5a016c02b005a1f82031c583071900b6005809518ea06a464e400b8f921eac12f8055004a16ac0158029012a11a440a873707860594016870909560f6c0f883e510ce20e42c58063011a002c0c881a9034228244e787011196091452e8691085610b4552861d10e2050c2f8836709b5002e0298055004a162c1e1802b02ca1f24014809504d207340d7818b0c360ad400785210a32034c0ad872d001614ac0338172801f2ebc007872c81a7162c290851900fe1cb406e852a811b162c2d582510e8e0964169842d028215142f4406380561f24014802d0e6e20543d583c302ca0f9441c8053095607c43848095031e13d412a850704d232140d7818b0c36084410982a900c621c4040808d0c3a02b4172402d8e6e2054014802b0f921eac1e180950d2e243441b8aa515f22364504823f057e02cc05b8191005a12ac25681f10d6a20e427a86250102014c39585070157062c109402d969a0382015c055004a00ac2d58029095607c419c849d03ee0df4016822500810246017823880d30a9c1e1402b805201540128049093a08e2014c0690786070404880950052) (q (ReplayFast.packedGroup 6 0x21ac62682b10006031c1eb83e310ee20fc0f9868b00f6089c1cf4003900a21ac3d887cf04be0084447800110421d0c158802707ae0f8c347867910ee20fc005898b036a07cc02987eb01da06ac0688739056a08b456084ab025215ec1ef40018f6220140008021111e20843a1800307c2075429880f109560f6c0ef8bf08007026c02e87eb100a000400b839b0f62008444788210e861f3c15b80f3176a000c170870901f9026e010888f00ba1fac0b0880480bb20140008017004201a402e817102d601fc0ff81d701360a6c127836f089204fa02ec8050002005c0d5826700b9026e0d5832503ae021c14d826f0242047c1db8037041d017602e80c5019a1ba2000c7cf100a0ac400080c9087e283c04d87eb056e008444787b1100a0ac400080c9087e283c04d87eb0b2e0984410874301e62ed4170855f043a1b74124409b82da0172000c8050072026c00082b100d206ac192805d0146031c374405d80d204b409980fb00b9027e5f784ab038a112c228822b00aa0dcc112409b813600063f587cf00021ec4010888f10421d0c0258160813700e415881fd03fe01fc02d82530bda0e0c0f7404b856e165c13080d7026e027c26b80bd11da2d8c334866b07f618e431d402180420074025888c80431f3c2d88805000a26340108017009602d4144809b021a02b205ac58505060672056c8050042005c1cd85b10521026e402804b111a008400b85b1000a26343d880b502ca0f6c1f28877107e06d41c7809b056a07f40ff863100fe03440b981db0795026e2d88805000a06d40258021002e16144c6822d03f20992025c805052a00863e7804b0fd62014144802f111a091c3d888210e862ed415b8bef09561a34347805311ba22fc014873911b228240be80d10162008404d80ed0c06040c327818280971f3c1268805051200bc44682470b62001401e898d0f622fbc2558053008a012c43589730ca6140c2f0835d0661012e3d88c7311961a441eb82e5009621dc0ae858917f501160e28209008a08ac08d82b503fe227c08180ac849b201414485b1000a00f44c680b500022f7401e898d049a17142b585c7056200bc2258451043e26f41bf850300fe07fc1e74289900a0a2400b8297003a0a4c4464297900a0a2400b85850b6200144c682971396170214bc80505120a5600b829397de12ac2d08c4a85130a242d88805000a263401e829310d605044a58973055213bc27f8bfb072201541fb844b02de041a149c02f111a16c44028005007a26345f784ab07ae071443b82330d160c4c1048547118e0032144c5b1100a0a2400b839b05230f6c24f428984b216c44028005007a0ac42e384ef09fe2fec142c0550895099e136816c809722341eb84ab17e221dc345804b04cd08961048bfa827f06ac112822b036a04fa02ec05d0dd1085643b81f3042a08ca139c1030f8a01fa132c98d111a105c0e785c0842b1bb414240e78b2e087407980e709560cfc38441dd844e06ac03c81c50a4e103c1158bfb03fa09ca0b0c7cf10421d0c10e4129807200041f184ab07c20f5c41f812910ed03de0d581fd01ed021e0d581ff010d04a6189826481fb10f4592816502c208fc41087430b6e16ec2c785970b260fc43f583e110d6032407e84e10c2503f644684cd02ca057441080690512138c192834f01fa04a414f805d04de1ba207ec06901fa03ec5fd86e903ba017410a428982ca057414481fd03fe01fc02d881103950a2621e8a6081ef01a407b829e82cf022c0b381ab08220f6422083e507b601a410d883f10ee0c9417d8053082607e42dc874084fb016c03f427386f601fa105c20b100a0a4c25887f9093620041ed802f04e6202a105c06b000a164410584b1051209f441d81bf071e1f0c12f82c3105e132213ec5b1052609f412085a304be1a7427486368513082c002829307720f6c139806b068a0c6435885630ae22bb213ec29304e70df4029843b05ea02a427482550a9d082e002806b073614c43a1882103ab02fc3e741b1843e320a0d4c22703e608942548078834f07cc116413180ba03340d28255041e0a64098415784de09b4378414780f208aa09cc0d904660c6206fc05d018e04ca043c1d7053901c6447884500e221f412583d710e101c61ab888e80cb15a41cb876905e100ae2598845095e223c125887109560d5c4884005800a223c3db874f095212c4257884503e20cbc43e8b2900561c5434b890d0d020b8416f80870faa097c06a87350cca0cd2015c7b7095212bc0f884b1108a0cbc43e80530e9e0f6c1be81f7062a019417082df02ba021c3ea80710056174a038c25f0ab2166403886790cfe22fc35788d9016203b403080d108220f02038c0d504fa06a41df807113fe1752032c68d0d1e237445f80650ab623e413982550322073426187d480cb174c1df8af10fa900ae20883bf00c2057431887d4800b00ac2a08065000a072a05ac58501bd001625781f1016a001206fc24d0b8902d6035801d0b4a161406f400580ca12bc0f88005033202d40b28c3307a102d603584af03e200742c280c9016a037e2e0820b0a7902d6507806a800b007427c85c704b205941e88bb914be30cc1f282bd04c21a34407872f0c7224640024065805e2fc2015c02b005e07c405a80df00d600bc209814100ca04e40ab80b1028d055e03584130282) (ReplayFast.packedGroup 6 0x2c94066800e810f19d41e881ab03e201e40e28231018e0f6c37e87090e0e033446e86970d8e00b455282b50576009404580bc807307c4043871d0f361e8410e8038810f12c4254809908e2168c04c839b141219ac46e802d07b603340878086801f185c32086bb001e1af204cc5a304aa0264460808781920f6c05b895f0fce021c3ef409987361bf438488dd121a00b446c8a0907b606440cd8195013218a4066c80f0b42206204cc1c500f21a0c04c826b035e048c11481cc818f100c2dd403981921e7403480390262055a062c21b05ea1e1a007c2dd001d02f620883d8816f01a4064843f007102d60008003095e07c4051c3e507b60cdc3fc409f865e200204bc0c9068502560e28146810f01e42504039807205c4043407780fe2fe404b406d836a069a033c1c3072218d43ee810707ed00a60e281c1041208aa001c00100da000400184af03e2089c25484b100f201dc3e1402189621f0a001c0bd00060e6c0008021009a12bc332825f03e219ac11388dd0052019c43e83dd012a01dc422406784d2235c0d440298002199433588dd005a232c38186910ce21b4c0cc84df0e3e1c942dd85b50eee1e1c2ca8351081a0a0430b8163018d008600080a30006000425781f1013e00840f9828700ba1bb40088029064d00860f88255063212a40e2809b00f2019c1ae80d90446159c2be840f038a01e43588b910209000e000806d00420394000800303e602d41f18845022a089c37c40b58002000c26f804d095e066425483e303e20cbc3e1825f0f0e0e8c325407d844e02da001c001095e07c4113800306c501de1be80b480070df400181f70f1e010403c406780f2154a010c001017a019c01080a303e612bc0f8807700fa03140f1807900fe00440d840c782be17f2010c067014607cc07284af03e21be4062802107c61f0c397880f043a1f7a062c1770f89019e05180e500ce244203bc25506fa01dc2ff4067818a10241f184af03e212a403388ce818b0ac425781f1095212c404d84e909f620f4145840f1419021e03480f7010e01fa028c069056203dc043815900a201fa05ec001014602cc00084af095207c405bc37d00f202d6001878e8167000425887f8804307cc0da81ab0466008411640ad895e0002051c2270229026e03c8636812b089c01781e307ba040c41e884480fb01740f981b5046615dc0e183cb0bba0a3406e820480ef177402a844680cf0df403c812f0aa6133411f825715a901760e081e10465000e03e8002809f06ac133403981ee021c13e81328053070c2074021847607f403f400180721ec44028029002e1d0c4108021111e00041f2883f00a61f3c027888d00ba0f6c0338877036a0e3c03d88cb11b2282405880b3016e01dc04d407b8d221c0c41b8aa5048a187203bc25f0322064c301862f02fe06bc0e680e304a21cc41e5405d8f9e1ec403b88d900ba282203bc02900422014447804f111a0f6c43b81b5000219d43f581ab0e86208400b867311961b1c3488703154a20dc30e82b50102059c489802501ba096a02ec7b1000202dc05980b1100a00a400b87431042008444783e5107e1f3c027888d07b621dc2d081b504aa19d43f581ab00a606440f4805d039a05ec03b807d03fe078c0bc802503920f1406d89d50dd101760c881e9039a05ec0ad4057835607fc131404f852a00a601480398f9e008444787b110421d0c4028039073604ec05f80570e122aaa014c7cf100a1ec412f8021111e0004410874300522b041138111012a12ac465867b10d6071446c8a0900ba039c5f880b1016602dc3f5805303d206ac0be827f0e6a034415a80ed088a040c0f68024805300a4435804f00ba01ec02981f706fa10ec05180a7808207cc22340a386fa0534101407b907e0e2c014886b009e017403c83dd042901763d88021111e097c00088210e862234527811100f6232c33d887711b2282406a80b3016e064c303860307121c2434b8b4f180617f2027c02910d60174027809f8cde014c0a6843a809f20843a18021111e0174298821d0fd606ac41f809f014606d402740a3845a07cc027409f90421d0c010888f0a6208743f581ff095a077202ec7b10042223c12f800110421d0c44681110956232c33d81c511b228240738bf1016202cc05b87eb00a607a40d5817d04fe1cd406882b501da08ac0f6810280531ec4010888f00021d0c04a83d706b2223443b858f07c607cc119883f03c612fa001c21f097d000600187cf00021ec4010888f10421d0c402803905860e6c4f780be80071ec43e78021111e0004410874300060324402805d07b621dc03d888d0396014c04d80e3000220144108021111e1d0c1ed887700f622343d880c900a6026c0b5817100fe078c3a3815d071e06d403383cb123610440fc809f03ce03241d7843f08260c842f0854f098a08f40d781b700521ba43f580fb02a1027e3a3854d0f1e13341b88321043616ec36284408137019c12f898b01da034406e87390e8e0afc0e681911412232c3488703164a06b203dc531095616845f8405d8006032415881bd00ba2234560883d0666112c5c3831103e604ac023818080bb00043e78003100a008444780c9087e283c4af81bd05620e6c3d888210e8614c412384d9010627cc2558bf1032e1fac0e285a101a6029c15a811b01de027c0e882168007))) (q (q (ReplayFast.packedGroup 6 0x97c1ed8151027e064425e8a09028619ac46e8415005a02fc400413f84be1644021803901da04fc0a780c9028e02f401181f1093212cc0cb87f90e5e0b0c0694151825e03b40a7814d819205320a7ca9b05b1053602180af028f00e431a40b787b621f405b82c68137010c01c80f70152130404d8504828b00e40cf81a5003e235417683ac815f00e405480af0179050e2c88498823b16bc08e413f807202a203fc07f043e0092000c7f700010196032800080e30d5c0004003800601c2025c003009504f609e8000807700ec00040e981d2000202fc05f000102fe00180be826f1a14000413384960002019c033000104c62038000825f063c000412d8c160002095c423000102860508000825317d400041238ada0002090c36b0001047e1f38000823b114c000411987020002037c06f0001045e2ab8000822b11d400041118e2e0002052c0a50001043e39f800082171da400041098d2a0002082c9db000103fe4b1800081fb0de400040fb8c46000207bc4650001010e021800081eb0d8400040f383120002077c51f000103b619e800081cf2cec0004007800e0002071c117000103860a78000815f02bc00040d78c4a000206ac109000103464508000819b325400040c796d60002062c9d9000102f65f28000816f277400040b594e20002059c92d000102b627580008153120c00040a38342000204fc3050001027627e800081370c1c000409988f6000204bc30d0001025623e8000811711fc0004087800612d2042c461000101de455800080e713d4000406b89e20002031c5830001016e18080008073161c000400d809a00343d280010b0e0dac05c4023952e000200ec001038a010c01d80790d62040200ac1af0749003e00080430b0e050c3ac400d80021c5c32b8380800b018c000400388d2000600080030b460052001c003000a003454d80148003016c00a800107b6200425484b10b421fe2006c0150006000400782e905d61fd400287a1001a07d2007c03901ca00540078003004616c412c8585000a1c6c00e824280470004254806b002a00e40728073004601dc1ed808480ef005400189c70dfa1c2446e802d0276168a039c02300d6000426a81f1099a12c4238806b00060054120800f0c6e14241ed808b00e61f0c19787ca80e70b0c50489e50345008e00a803901ca15041ed802280d7000c002880a80b7021c00a403987c2005600a80e5000600e400a806b0f3e003c0e340398006005403580ad01c100860858842802b02b401c81f1001e000c000825500420df402981f708760bec1818095095218fc17680c3012e082c1938635087e283c22e801502062e7c03f806100ee016c20883f500e6081c1e84097804207c4029843b0606003c12a80010072000c04a84a90c7e0bb406182fb06fa1e6c3d0871d043a1e74293815701fe1ea431a85af0e6611740818b9f040e01da04ac05308760c0c17d837d001e000c12a80010f7a1e7c12f8097099218fc13b820b0c72246462b82ed0ffa18d421f8a0f08ba00540a98103173e01dc3ec8733040d008601c80b30006000404a8319012e150401082c304be132446e8919174607ac0d140958006164400080970a820084161825f03a61322010c0210001021e1f080e480af08e41e3403f846a00fa011c5a10f59003e00084af0046003c3da802f0099003e0078087000600044b58709121a0664054833b00ad021e0118039800600140704023807202540118039801e00e400081990006286c384890d1412168a01cc003000a202400084a90071003e0078087012b16c40264087801e008e00180050f3d003e011800e80af09e423680e480470004001819912d61c244868a090e42000426f8199000625ac38186d10eee1c2448680a904f2008c1d3820c8073000c00283db10020cbc16c400f83e2000c002880b005e061404380e4801b097c2d140038006003416c800d0006003c25583e101ca168462c400f83e2003400180a3000100360078003000212bc0f8809903e2073c4c68003002e0004006800f007209ec0868097038a01e404a805703fa1d1c03f88b70a81025e25480008073168c0cc81cf131a282446584a90d22025415a828e801b003401c809a810f161404b400d8002045404d8003002e1614064898d039e170427b84e7010e027418886350019027606486350bc1026e0008003001e02b40f880b50133005c0268099095212c4422832f05f102662d184df0332097c062864a8117027c3fc400f8002003c05681f109f2073c254809a810f16141c283b711d60ed2042c8010b420b6201cc03901ca161404b800280730f84001400f80060004007803909520f9442285a105f100e600180170169003e05a8003000202b400b84b1095207c412a8039001e1e6c0b281f100f2095438e808b099a134426e854f06e20f6c06680850e121c1c34b86190d8e2a9457c808705c9021620183db164a26ec30886170c7a1aec04286cb07b210740a28af905822482042cb250cea059420186970c322a9457c82e50c3a021408e8119013a03d2045c231018e1c2438386970c321b1c5528af9010f0ad411086b502ca100c0e2808b010a0f6408e84110162283c012400f8b46100c0f884a900f212c412f8087099a134426e84710a9e28241b8866b0ce6232c46e86c70d221c0c1ed802d15f2) (ReplayFast.packedGroup 6 0x12ac01c8007014607ea00cc003095a0062003c1f1007218d4011810f017a2b62002c003095607c408f8003000a04241634005800612ac00e83e50192100c06580b10b62001400c804d000e203c39785a300f6232c46c40078196030c000805b01fe0644003401d80060f941ed80390212266441d4019800604243fc4005800607c4002801100e600e41ed83e5107600cc00680a111de0bb200ac1f3036a0f1c2bb806c801f06c4139400d810a067c045400580b600ca001c00d0006006401e8025001e001400f82d50296087c2254005807a003c002802500c6010c00e80d5015a039401283e3141a0f5c0818014803b0014072801d14ca007400280e500520f5c007812d007a040c01781f1004a01bc4008045050a2fa2014c0050a5100960378063013a170200fc03d038a01bc031822d00520154393401d8bf6007200cc00d0006001401780e503e2023c52a8005005e03940f8808f00c6010c08583d70d16200200ac5891075000e00c8015003e0014001401f803e00143e483d707c61f2c03887c2803f007c639802518e6232c38184090176185459683fd119a06cc1f1808705ce1b34249402591961c0c20480bb0c2a252417a84cd0255007e00280e4803300143d5801914f90056002800d002a007c072802d00562d0400280e5004a06ac01b81f10092295201bc565008601e411381170445009600280e5038a00dc0f88a5508320f8c12384d90e5e203c4678027010607cc34786e5032e034c38f82e5056a0b04322852f004900de0e2804300f2089c09c402b807607c40158005007607c401680e5006e071c024c3e30f861cbc3ef880f009500ee03c8227022900de002852301ca003c04683e300d2001407281c507ae20ec0f98a5d01be1b02016c00514fa0392001c87107c6000a00fc015000a03940788a54802b003418f80150032007c038807d03e2000c00280e514ca0014072895b07ae1cec40c804b0fcd007e00c800f063e010c0d58071003e01f40f88003000a039400d8a65048e13640e283d70e7620640418027032e1a3c37280d30e3e0b9415a82c10112191429d80810a1201fa00fc053009e01442b5826f02161d0200ec1c5008607cc1898065078d006600280e500e225ba00ac00501e201c400d400d87c20032007c1c503da0162006c0050fc200140388c12800b001401c8043001a0714007803d01d20a1402a805d02de019c158400f801a071402180b3001e04cc18c80ef0372007c01c8076801f001400e8043001a071400a8133071e031401c806f0eb2003c00c810d00722c4405a80bc803b00e420a401984da09bc1f286c0802b0e3c01c81f900ba105446a802d0df50036002800d003a00ec18c80d1005e050401c8043002a006407b80f5006e039a00ac039069618d41a380a50372028c00a403b800a0504007806f0072010c0df838f0eb210542de826d021a03e400c841f07ee00b61e580dd020d006604e80ad02690036006813311650036002800d001e01bc01c811f048603cc00c8135015a170200cc0390506043420a4015846e08bc075400d808606fc1c7805d018a0032007c12d0009003602181bf0d66015a002c00f007600640f8802b001e00ec016800d000a00640f881330922012400a84b30f85005600c81c5141200540c88103013601660dd80fa8093232c381866709661f7a00ac043016604cc00c81c50072282413a81910162026c00a80a901f61a0c18c82ed01b60722016c005001e00b201dc005001e0124016802b113204cc01d4049801a00b4024803b03e20f942d187f913e61f7a01dc1c50072010c03c803b01b2046c1118319071e1d640c681e504e2030c52e83b303f2043c3938099099500b602c81ab038a00e402180b3005a026c10480a3003e16043a2826f017a0d04282809480b306ac0e28079005b010c06c8039026602cc341802d0631012602d811901da086c26681910b7623c430240058092001401588988093003c02c804880bb00e41c88175023a03141a34049838a00e40218133025e04840248129015e05341c881c300aa019c1fb807502920da40304059801e04cc02c803907ca168c1ed87f90fbe20ec33a841480b30714024c039008602cc09781230a4602bc0ba82ec805b2cd43ac400f801e1efc416859105d60ba401c87a104be3234100866b099a28240c880f68033017c00c401d8072046408880fd015a0d3200cc043007601e4113801d0202017418c4015838a010c00e809b01b1003e00680430072003c3ea880b005607c401d80b700be02cc00c81910146282437b866b0186237431a8ba3002a218200cc05f008600e41cd80f7021e18d446a801903720f2402c400f801a04fc01680b9001e012406180cc809306443de8591007218d409b809703e21364024824702aa044c3824097808600e401d805f0f8e04141d28097030e235437a4137807207641c980cc801f00b42c88043007203b43e184b303e204f408787090c6a243405883dd11da09d43e587bb04ba003a05cc12f005a00e4076813701721f0a016c0390736097c0a2813b032228240a1866b1196237438180d111aa00b44e380bf099a03d4379413b808600e407680f7099a271c37e870911ba243401688d9027602c43fc86350966043c0f84145808600e40a280af01ee18d42668218827f168c00680390736)) (q (ReplayFast.packedGroup 4 0x400781f08023001400380030f3e1ef412f800d1016000405881f111b2007433588cb019e246438182b107c61fe41be802300c216445308411073a173c24585d8801f000c0028073025e095406b80eb006a062c0678211024e084a000c00503e2003c0178017000e295403580e300021bcc05180c6801f001400c804d003e005c005c005000e03c40f8802300160f8c010400b800e003c0f8800b07c6203a007c00707c61cba005c0050006001c00880f1044e009c1f1868f0cf2233c3e1800b03e6005400781ff0fbd007e00c804d1016001c1f0801903e2007437980a3003e009652a80238006089c1be80a703ed007e00280070f7a097c39487f505b6295400d80270562014c49386791316024a00ec007008e295404f843a8033000c00281f100e604bc12a80d7001a006417682e301c2153c113801d00a607dc0988041020605a200ec005000604941878213068a00fa00cc003025e011c01880ab039900361f0800781ca001600e80030956001c06180cb007207c40068003000a07c402f8019095a008200cc003095a006400281f100be001c06480c301960004058803907361f0c407872f0d82236405f80a31196089c045810f0d221c0c266807307d20a142dd815d08160a02006c04d0de201cc006401d8006001404840078006) (ReplayFast.packedGroup 2 0x425580028003000408f81f0800300140038017001600140038017000200240f8800d044e001406b82e301c1003600280f0800f202c0068007000207c40128005000e1e7c00982db0036295415880c101b628da000c1f1023e001400880170002002e005804c8003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2479496 : (runProg 6 (evenMask 217) (s2479496,get4 s2479496 0) p2479496).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1.H2 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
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
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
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
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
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
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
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
  intro h30 h44 h52 h58 h59 h60 h64 h76 h84 h92 h110
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u28 := (R u92 Z1394 92)
  have u91 := (R u92 (R u84 (R u76 Z1428 76) 84) 92)
  have u90 := (R u92 (R u84 (R u76 Z1434 76) 84) 92)
  have u96 := (R u92 (R u84 (R u76 Z1437 76) 84) 92)
  have u124 := (R u92 (R u84 (R u76 Z1440 76) 84) 92)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2479496 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4071 u96 96),(R u1 Z6 1),(R u1 Z6 1)⟩,Z1105,Z2343,Z3317⟩,⟨⟨Z334,Z4147,Z334,Z334⟩,(R (R Z1366 u28 28) u59 59),(R Z2590 u116 116),Z3579⟩,⟨Z638,Z1752,Z2798,Z3875⟩,⟨(R u1 Z821 1),Z2056,(R u121 Z2945 121),Z4003⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4091,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u7 Z1137 7),Z2411,Z3385⟩,⟨(R u65 Z415 65),Z1497,(R Z2644 u116 116),Z3665⟩,⟨Z680,Z1845,Z2841,(R Z3905 u91 91)⟩,⟨(R u84 Z894 84),Z2124,(R u121 Z3136 121),(R Z4020 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4109,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1184,(R Z2459 u64 64),Z3456⟩,⟨(R u76 Z467 76),Z1559,(R u101 Z2729 101),Z3756⟩,⟨(R u7 Z720 7),(R u101 Z1890 101),Z2889,Z3926⟩,⟨(R u84 Z997 84),(R Z2196 u59 59),(R Z3205 u110 110),(R Z4037 u91 91)⟩⟩,⟨⟨⟨Z293,Z4129,Z293,Z293⟩,(R u57 Z1242 57),(R u121 Z2523 121),Z3531⟩,⟨(R u92 (R u76 Z575 76) 92),(R (R (R Z1629 u28 28) u30 30) u64 64),Z2773,Z3824⟩,⟨Z768,(R u101 Z1938 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3967⟩,⟨Z1064,(R u60 (R u44 Z2235 44) 60),Z3256,Z4054⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4075 u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1112,Z2348,Z3324⟩,⟨⟨(R u7 Z343 7),Z4152,(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z1470 u30 30),Z2594,Z3596⟩,⟨(R Z647 u69 69),Z1756,Z2806,Z3879⟩,⟨(R u65 Z843 65),Z2064,(R u121 Z3036 121),Z4007⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4095,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u7 Z1146 7),Z2418,Z3412⟩,⟨(R u65 Z424 65),Z1535,(R u60 (R u52 Z2649 52) 60),Z3675⟩,⟨Z699,(R Z1866 u108 108),Z2850,(R Z3909 u96 96)⟩,⟨(R u84 Z906 84),(R Z2142 u58 58),(R u121 Z3143 121),(R Z4024 u90 90)⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4114,(R u76 Z182 76),(R u76 Z182 76)⟩,Z1202,(R (R Z2483 u108 108) u110 110),Z3473⟩,⟨(R u76 Z479 76),Z1566,(R u101 Z2742 101),Z3763⟩,⟨(R u71 Z733 71),(R u101 Z1899 101),Z2900,Z3930⟩,⟨(R u92 (R u84 Z1004 84) 92),(R Z2218 u108 108),(R Z3209 u110 110),(R Z4041 u91 91)⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4133,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u57 Z1250 57),Z2541,Z3550⟩,⟨(R u92 (R u76 Z584 76) 92),(R u37 (R u1 Z1677 1) 37),Z2783,Z3829⟩,⟨(R Z780 u12 12),(R u101 (R u71 Z1988 71) 101),(R u121 Z2933 121),Z3971⟩,⟨(R Z1075 u69 69),Z2276,Z3260,Z4058⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4080,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1124,Z2382,Z3328⟩,⟨⟨(R u71 Z368 71),Z4157,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1479,Z2607,Z3616⟩,⟨Z659,Z1761,Z2817,Z3883⟩,⟨Z864,(R u121 Z2096 121),(R u57 Z3106 57),Z4011⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4101,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u71 Z1167 71),Z2432,Z3425⟩,⟨Z440,(R (R Z1549 u90 90) u96 96),(R u60 (R u52 Z2661 52) 60),Z3726⟩,⟨(R Z703 u110 110),(R (R Z1870 u108 108) u116 116),Z2859,Z3916⟩,⟨Z932,(R (R Z2166 u108 108) u110 110),Z3158,(R Z4028 u90 90)⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4118,(R u84 Z186 84),(R u84 Z186 84)⟩,(R u84 Z1215 84),(R (R Z2487 u108 108) u110 110),Z3501⟩,⟨Z493,Z1594,Z2758,Z3778⟩,⟨(R u71 Z745 71),(R u37 Z1910 37),Z2909,Z3936⟩,⟨Z1032,Z2222,(R (R Z3233 u59 59) u64 64),(R Z4045 u91 91)⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4138,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R (R Z1282 u90 90) u91 91),(R u52 Z2554 52),Z3568⟩,⟨Z609,(R u101 (R u65 Z1703 65) 101),Z2790,Z3837⟩,⟨(R u76 Z795 76),Z2011,(R u121 Z2937 121),Z3975⟩,⟨Z1083,(R u101 Z2313 101),Z3292,Z4063⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4087,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1128,Z2401,Z3339⟩,⟨⟨Z387,Z4163,Z387,Z387⟩,Z1490,Z2640,Z3620⟩,⟨(R Z676 u30 30),Z1813,Z2834,Z3901⟩,⟨Z882,(R u121 Z2109 121),(R u57 Z3116 57),Z4016⟩⟩,⟨⟨⟨Z87,Z4105,Z87,Z87⟩,(R u71 Z1174 71),(R u44 Z2440 44),Z3445⟩,⟨Z458,Z1555,(R u37 Z2708 37),Z3746⟩,⟨(R u7 Z710 7),(R u37 Z1880 37),(R u52 Z2872 52),Z3922⟩,⟨(R u84 Z947 84),Z2170,(R (R Z3183 u30 30) u58 58),(R Z4033 u90 90)⟩⟩,⟨⟨⟨Z285,Z4123,Z285,Z285⟩,(R u84 Z1227 84),(R u57 Z2503 57),Z3521⟩,⟨(R u76 Z520 76),(R (R Z1602 u91 91) u96 96),Z2768,Z3795⟩,⟨(R u71 Z751 71),Z1931,(R u57 Z2924 57),(R Z3962 u90 90)⟩,⟨Z1054,(R u44 Z2228 44),Z3244,(R Z4050 u96 96)⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4142,(R u71 Z327 71),(R u71 Z327 71)⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2584,Z3574⟩,⟨Z629,Z1736,Z2794,Z3866⟩,⟨(R Z808 u96 96),Z2052,(R u121 Z2941 121),(R Z3999 u90 90)⟩,⟨(R Z1100 u30 30),Z2332,(R (R Z3312 u96 96) u124 124),(R Z4067 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4072 u96 96),(R u1 Z15 1),(R u1 Z15 1)⟩,Z1107,Z2345,Z3319⟩,⟨⟨(R u7 Z336 7),Z4148,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1447,(R Z2591 u116 116),Z3589⟩,⟨Z641,Z1753,Z2799,Z3876⟩,⟨(R u1 Z823 1),Z2057,(R u121 Z2977 121),Z4004⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4092,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u7 Z1139 7),Z2412,Z3386⟩,⟨(R u65 Z418 65),Z1498,(R Z2645 u116 116),Z3666⟩,⟨Z684,Z1848,Z2843,(R Z3906 u91 91)⟩,⟨Z897,(R u44 Z2128 44),(R u121 Z3137 121),(R Z4021 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4110,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1191,Z2469,Z3458⟩,⟨(R u76 Z470 76),Z1560,(R u101 Z2732 101),Z3757⟩,⟨(R u7 Z722 7),(R u101 Z1891 101),Z2893,Z3927⟩,⟨(R u92 (R u84 Z998 84) 92),Z2213,Z3206,(R Z4038 u91 91)⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4130,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u57 Z1244 57),(R u121 Z2525 121),Z3545⟩,⟨(R u92 (R u76 Z578 76) 92),(R (R Z1631 u28 28) u64 64),Z2776,Z3825⟩,⟨Z772,(R u37 (R u7 Z1962 7) 37),(R u121 Z2930 121),Z3968⟩,⟨Z1067,(R u60 (R u44 Z2237 44) 60),Z3257,Z4055⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4077 u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1117,Z2349,Z3325⟩,⟨⟨(R u7 Z344 7),Z4153,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1474,(R u52 Z2595 52),Z3613⟩,⟨(R Z651 u69 69),Z1757,Z2808,Z3880⟩,⟨(R u65 Z849 65),(R u57 Z2067 57),(R u121 Z3037 121),Z4008⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4096,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u7 Z1148 7),Z2420,Z3415⟩,⟨(R u65 Z427 65),Z1536,(R u60 (R u52 Z2652 52) 60),Z3710⟩,⟨(R Z700 u110 110),(R Z1867 u116 116),Z2855,(R Z3910 u96 96)⟩,⟨Z909,Z2152,(R u121 Z3144 121),(R Z4025 u90 90)⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4115,(R u84 Z183 84),(R u84 Z183 84)⟩,(R Z1205 u20 20),(R (R Z2484 u108 108) u110 110),Z3488⟩,⟨(R u76 Z481 76),Z1568,Z2748,Z3764⟩,⟨(R u71 Z739 71),(R u101 Z1901 101),(R Z2906 u116 116),Z3931⟩,⟨(R u92 (R u84 Z1007 84) 92),(R Z2219 u108 108),(R Z3210 u110 110),(R Z4042 u91 91)⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4134,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u57 Z1251 57),(R u52 Z2542 52),Z3563⟩,⟨(R u92 (R u76 Z586 76) 92),(R u37 (R u1 Z1678 1) 37),Z2784,Z3830⟩,⟨(R u76 Z785 76),(R u101 (R u71 Z1997 71) 101),(R u121 Z2934 121),Z3972⟩,⟨Z1076,(R u37 Z2278 37),Z3261,Z4059⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4083,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1125,Z2385,Z3331⟩,⟨⟨(R u71 Z369 71),Z4158,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1482,(R Z2620 u59 59),Z3617⟩,⟨Z663,Z1763,Z2824,Z3884⟩,⟨Z869,(R u121 Z2100 121),(R u57 Z3110 57),Z4012⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4102,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u71 Z1169 71),Z2434,Z3427⟩,⟨Z446,(R (R Z1552 u90 90) u96 96),(R u60 (R u52 Z2664 52) 60),Z3727⟩,⟨(R Z704 u110 110),(R u37 Z1873 37),(R u52 Z2860 52),Z3919⟩,⟨Z935,(R Z2167 u108 108),(R (R Z3179 u58 58) u64 64),(R Z4029 u90 90)⟩⟩,⟨⟨⟨(R u84 (R u76 Z187 76) 84),Z4120,(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,(R u84 Z1220 84),Z2488,Z3505⟩,⟨Z509,Z1595,Z2762,Z3780⟩,⟨(R u71 Z746 71),(R u37 Z1911 37),(R Z2910 u116 116),Z3937⟩,⟨(R Z1046 u5 5),(R u44 Z2224 44),(R (R Z3234 u59 59) u64 64),(R Z4046 u91 91)⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4139,(R u71 Z319 71),(R u71 Z319 71)⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),(R u52 Z2557 52),Z3569⟩,⟨(R Z621 u5 5),(R u101 (R u65 Z1704 65) 101),Z2791,Z3841⟩,⟨(R u76 Z797 76),Z2048,(R u121 Z2938 121),Z3976⟩,⟨Z1088,(R u101 Z2316 101),Z3293,Z4064⟩⟩⟩,⟨⟨⟨⟨Z35,Z4088,Z35,Z35⟩,Z1129,Z2404,Z3341⟩,⟨⟨(R u1 Z389 1),Z4164,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1494,(R Z2641 u116 116),Z3635⟩,⟨(R Z677 u30 30),Z1814,Z2836,Z3902⟩,⟨Z884,Z2117,(R u57 Z3117 57),(R (R Z4017 u90 90) u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4106,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1175 71),(R u44 Z2442 44),Z3446⟩,⟨Z459,Z1556,(R u37 Z2710 37),Z3752⟩,⟨(R u7 Z713 7),(R u37 Z1882 37),(R Z2883 u64 64),Z3923⟩,⟨(R u84 Z950 84),(R u44 Z2171 44),(R (R (R Z3184 u30 30) u58 58) u64 64),(R Z4034 u91 91)⟩⟩,⟨⟨⟨Z287,Z4124,Z287,Z287⟩,(R Z1232 u96 96),Z2511,Z3524⟩,⟨(R u76 Z523 76),(R (R Z1604 u91 91) u96 96),Z2769,Z3816⟩,⟨Z754,(R u101 Z1932 101),(R u57 Z2925 57),(R Z3963 u91 91)⟩,⟨Z1056,(R u60 (R u44 Z2229 44) 60),Z3245,Z4051⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4143,(R u71 Z328 71),(R u71 Z328 71)⟩,(R (R Z1363 u28 28) u59 59),Z2586,Z3575⟩,⟨Z631,Z1749,Z2795,Z3868⟩,⟨Z811,Z2053,(R u121 Z2942 121),(R Z4000 u91 91)⟩,⟨(R Z1101 u30 30),Z2335,(R (R Z3313 u96 96) u124 124),(R Z4068 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4073 u96 96),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1108,Z2346,Z3321⟩,⟨⟨(R u7 Z337 7),Z4149,(R u7 Z337 7),(R u7 Z337 7)⟩,(R Z1468 u30 30),Z2592,Z3591⟩,⟨Z644,Z1754,Z2802,Z3877⟩,⟨(R u1 Z827 1),Z2060,(R u121 Z2978 121),Z4005⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4093,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u7 Z1141 7),Z2414,Z3388⟩,⟨(R u65 Z421 65),Z1499,Z2646,Z3668⟩,⟨Z686,Z1851,Z2845,Z3907⟩,⟨(R u84 Z902 84),(R u44 Z2130 44),(R u121 Z3138 121),(R Z4022 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4112,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1196,Z2471,Z3469⟩,⟨Z473,Z1562,(R u101 Z2736 101),Z3759⟩,⟨(R u7 Z723 7),(R u101 Z1892 101),Z2894,Z3928⟩,⟨(R u84 Z999 84),Z2214,(R Z3207 u110 110),(R Z4039 u91 91)⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4131,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u57 Z1245 57),(R u121 Z2529 121),Z3547⟩,⟨(R u92 (R u76 Z580 76) 92),(R (R (R Z1632 u28 28) u30 30) u64 64),Z2780,Z3827⟩,⟨Z774,(R u37 (R u7 Z1973 7) 37),(R u121 Z2931 121),Z3969⟩,⟨(R Z1070 u69 69),(R u60 (R u44 Z2240 44) 60),Z3258,Z4056⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4078 u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1121,Z2351,Z3326⟩,⟨⟨(R u71 Z362 71),Z4154,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1475,(R u52 Z2598 52),Z3614⟩,⟨Z652,Z1758,Z2811,Z3881⟩,⟨(R u65 Z851 65),(R u57 Z2074 57),(R u121 Z3039 121),Z4009⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4099,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u71 Z1163 71),Z2427,Z3422⟩,⟨(R u65 Z428 65),Z1546,(R u60 (R u52 Z2655 52) 60),Z3713⟩,⟨(R Z701 u110 110),(R (R Z1868 u108 108) u116 116),Z2856,Z3914⟩,⟨(R Z915 u90 90),(R (R Z2164 u108 108) u110 110),(R u121 Z3149 121),(R Z4026 u90 90)⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),Z4116,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,(R u84 Z1209 84),(R Z2485 u110 110),Z3491⟩,⟨Z484,Z1569,Z2753,Z3773⟩,⟨(R u71 Z740 71),(R u101 (R Z1904 u69 69) 101),(R Z2907 u116 116),Z3932⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z2220 u108 108),Z3211,(R Z4043 u91 91)⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4135,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u121 Z1279 121),(R u52 Z2545 52),Z3564⟩,⟨(R (R u76 Z594 76) u108 108),(R u101 (R u65 Z1692 65) 101),Z2786,Z3833⟩,⟨Z788,(R u101 (R u71 Z1999 71) 101),(R u121 Z2935 121),Z3973⟩,⟨Z1077,(R u37 Z2285 37),Z3262,Z4060⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4085,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1126,Z2392,Z3333⟩,⟨⟨(R u71 Z370 71),Z4160,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1485,Z2636,Z3618⟩,⟨Z665,Z1765,Z2829,Z3886⟩,⟨Z873,(R u121 Z2102 121),(R u57 Z3111 57),Z4013⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4103,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u71 Z1171 71),Z2435,Z3428⟩,⟨Z450,Z1553,(R u52 (R Z2670 u20 20) 52),Z3732⟩,⟨Z705,(R u37 Z1876 37),(R u52 Z2865 52),Z3920⟩,⟨(R Z940 u20 20),(R Z2168 u110 110),(R (R (R Z3180 u30 30) u58 58) u64 64),(R Z4030 u90 90)⟩⟩,⟨⟨⟨Z267,Z4121,Z267,Z267⟩,(R u84 Z1221 84),(R u57 Z2490 57),Z3506⟩,⟨Z512,(R (R Z1600 u91 91) u96 96),Z2764,Z3789⟩,⟨(R u71 Z748 71),(R u37 Z1913 37),(R Z2911 u116 116),Z3938⟩,⟨(R Z1049 u5 5),(R u44 Z2225 44),(R (R Z3236 u59 59) u64 64),(R Z4048 u91 91)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4140,(R u71 Z320 71),(R u71 Z320 71)⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z2566 u58 58),Z3570⟩,⟨(R Z625 u5 5),Z1712,Z2792,Z3854⟩,⟨Z799,Z2049,(R u121 Z2939 121),Z3978⟩,⟨Z1089,(R u101 Z2317 101),Z3298,(R Z4065 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4089,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u7 Z1132 7),Z2408,Z3382⟩,⟨⟨(R u1 Z392 1),Z4167,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1495,(R Z2642 u116 116),Z3641⟩,⟨(R Z678 u30 30),Z1817,Z2837,(R Z3903 u90 90)⟩,⟨(R Z887 u20 20),(R u44 Z2118 44),(R u57 Z3118 57),(R Z4018 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4107,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1177,(R u44 Z2448 44),Z3449⟩,⟨Z460,Z1557,(R u37 Z2712 37),Z3754⟩,⟨(R u7 Z714 7),(R u37 Z1885 37),Z2887,Z3924⟩,⟨Z956,(R u44 Z2174 44),Z3186,(R (R Z4035 u91 91) u96 96)⟩⟩,⟨⟨⟨Z290,Z4125,Z290,Z290⟩,Z1235,(R u121 Z2516 121),Z3525⟩,⟨(R u76 Z526 76),Z1614,Z2770,Z3820⟩,⟨Z758,(R u101 Z1934 101),(R u57 Z2927 57),Z3964⟩,⟨Z1058,(R u60 (R u44 Z2231 44) 60),Z3246,Z4052⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4145,(R u71 Z330 71),(R u71 Z330 71)⟩,(R (R Z1364 u28 28) u59 59),(R Z2588 u116 116),Z3577⟩,⟨Z635,Z1750,Z2796,Z3873⟩,⟨(R u1 Z814 1),Z2054,(R u121 Z2943 121),Z4001⟩,⟨(R Z1102 u30 30),Z2339,(R (R Z3315 u96 96) u124 124),(R Z4069 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4074 u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1110,Z2347,Z3322⟩,⟨⟨(R u7 Z342 7),Z4151,(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z1469 u30 30),(R Z2593 u116 116),Z3593⟩,⟨(R Z646 u69 69),Z1755,Z2803,Z3878⟩,⟨(R u65 Z840 65),Z2061,(R u121 Z2980 121),Z4006⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4094,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u7 Z1145 7),Z2415,Z3390⟩,⟨(R u65 Z422 65),Z1534,(R u52 Z2648 52),Z3670⟩,⟨Z695,(R (R Z1865 u108 108) u116 116),Z2847,Z3908⟩,⟨(R u84 Z903 84),(R u44 Z2132 44),(R u121 Z3142 121),(R Z4023 u90 90)⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),Z4113,(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,Z1197,(R (R Z2482 u108 108) u110 110),Z3472⟩,⟨(R u76 Z477 76),Z1563,(R u101 Z2740 101),Z3762⟩,⟨(R u7 Z725 7),(R u101 Z1898 101),Z2899,Z3929⟩,⟨(R u92 (R u84 Z1001 84) 92),(R Z2217 u108 108),(R Z3208 u110 110),(R Z4040 u91 91)⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4132,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u57 Z1248 57),(R u121 Z2532 121),Z3548⟩,⟨(R u76 Z583 76),(R u37 (R u1 Z1666 1) 37),Z2781,Z3828⟩,⟨Z778,(R u37 (R u7 Z1974 7) 37),(R u121 Z2932 121),Z3970⟩,⟨(R Z1072 u69 69),(R u44 (R Z2245 u12 12) 44),Z3259,Z4057⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4079,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1123,Z2354,Z3327⟩,⟨⟨(R u71 Z363 71),Z4156,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1478,(R u52 Z2601 52),Z3615⟩,⟨Z656,Z1760,Z2815,Z3882⟩,⟨Z859,(R u121 Z2093 121),Z3105,Z4010⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4100,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u71 Z1165 71),Z2430,Z3424⟩,⟨Z436,(R (R Z1547 u90 90) u96 96),(R u60 (R u52 Z2658 52) 60),Z3722⟩,⟨(R Z702 u110 110),(R (R Z1869 u108 108) u116 116),Z2858,Z3915⟩,⟨Z917,(R (R Z2165 u108 108) u110 110),(R u121 Z3150 121),(R Z4027 u90 90)⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4117,(R u76 Z185 76),(R u76 Z185 76)⟩,Z1212,(R Z2486 u108 108),Z3500⟩,⟨(R Z491 u90 90),Z1571,Z2755,Z3774⟩,⟨(R u71 Z742 71),Z1905,(R Z2908 u116 116),Z3935⟩,⟨Z1023,(R Z2221 u108 108),(R (R Z3232 u59 59) u64 64),(R Z4044 u91 91)⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4136,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u121 Z1280 121),(R u52 Z2553 52),Z3566⟩,⟨Z599,(R u101 (R u65 Z1698 65) 101),Z2788,Z3835⟩,⟨(R u76 Z791 76),(R u101 (R u71 Z2000 71) 101),(R u121 Z2936 121),Z3974⟩,⟨Z1080,(R u37 Z2291 37),Z3263,Z4061⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4086,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1127,Z2394,Z3337⟩,⟨⟨Z386,Z4161,Z386,Z386⟩,Z1487,Z2639,Z3619⟩,⟨(R Z675 u30 30),Z1799,Z2833,Z3898⟩,⟨Z881,(R u121 Z2106 121),(R u57 Z3112 57),Z4015⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4104,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u71 Z1172 71),(R u44 Z2436 44),Z3443⟩,⟨Z457,Z1554,(R u37 Z2703 37),Z3745⟩,⟨(R u7 Z707 7),(R u37 Z1879 37),(R u52 Z2866 52),Z3921⟩,⟨(R u84 Z944 84),(R (R Z2169 u108 108) u110 110),(R (R (R Z3181 u30 30) u58 58) u64 64),(R Z4032 u90 90)⟩⟩,⟨⟨⟨Z284,Z4122,Z284,Z284⟩,Z1224,(R u57 Z2499 57),Z3519⟩,⟨(R Z515 u12 12),(R (R Z1601 u91 91) u96 96),Z2767,Z3793⟩,⟨(R u71 Z749 71),(R u37 Z1914 37),(R u57 Z2923 57),Z3961⟩,⟨Z1051,(R u60 (R u44 Z2226 44) 60),Z3239,(R Z4049 u91 91)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4141,(R u71 Z321 71),(R u71 Z321 71)⟩,(R (R Z1313 u30 30) u58 58),Z2573,Z3572⟩,⟨Z628,Z1734,Z2793,Z3861⟩,⟨(R u76 Z802 76),Z2051,(R u121 Z2940 121),Z3979⟩,⟨(R Z1097 u30 30),(R Z2325 u110 110),Z3304,(R Z4066 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4090,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u7 Z1135 7),Z2409,Z3384⟩,⟨(R u1 Z398 1),Z1496,(R Z2643 u116 116),Z3663⟩,⟨Z679,Z1818,Z2839,(R Z3904 u90 90)⟩,⟨(R u84 Z891 84),(R u44 Z2121 44),(R u121 Z3132 121),(R (R Z4019 u90 90) u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4108,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1182,(R u44 Z2453 44),Z3452⟩,⟨(R Z462 u12 12),Z1558,(R u37 Z2716 37),Z3755⟩,⟨(R u7 Z716 7),(R u37 (R Z1888 u5 5) 37),Z2888,Z3925⟩,⟨(R Z969 u91 91),(R u44 Z2177 44),Z3199,(R Z4036 u91 91)⟩⟩,⟨⟨⟨Z291,Z4128,Z291,Z291⟩,(R u57 Z1239 57),(R u121 Z2519 121),Z3528⟩,⟨(R Z545 u91 91),(R (R (R Z1628 u28 28) u30 30) u64 64),Z2771,Z3823⟩,⟨Z761,(R u101 Z1937 101),(R u57 Z2928 57),(R Z3965 u96 96)⟩,⟨Z1060,(R u44 Z2234 44),Z3247,Z4053⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4146,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R (R Z1365 u28 28) u59 59),(R Z2589 u116 116),Z3578⟩,⟨Z637,Z1751,Z2797,Z3874⟩,⟨(R u1 Z817 1),Z2055,(R u121 Z2944 121),(R Z4002 u96 96)⟩,⟨Z1104,Z2341,(R (R Z3316 u96 96) u124 124),(R Z4070 u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2479496 ok2479496)
