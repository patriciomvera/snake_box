import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1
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
private def s2484983 : Store4 := (node (node (node (node (node (lf 548869) (lf 102816283967642) (lf 15906676909) (lf 102264782405656)) (node (lf 1220629) (lf 98530627489893313900199942) (lf 17249018089) (lf 13893058618)) (node (lf 53328528777241) (lf 972894631594852500) (lf 3244331) (lf 125358687682646)) (node (lf 3288719399) (lf 15772442787) (lf 3506533) (lf 3288719399))) (node (node (lf 4630814725) (lf 69823350956063) (lf 140203773485231) (lf 10469531676)) (node (lf 117108525670533) (lf 8560262142083443753096) (lf 1153061708850118846) (lf 123158187999296)) (node (lf 8338730055520019054755) (lf 136903762043081) (lf 3506487) (lf 139654083887216)) (node (lf 62125695688749) (lf 1892455) (lf 3457393) (lf 62125695688749))) (node (node (lf 40133852209157) (lf 140200551866527) (lf 13577312604388730732592) (lf 11543273516)) (node (lf 10404368998033204142098) (lf 909391) (lf 3187075) (lf 16107724912)) (node (lf 10847144907794593103878) (lf 1745053) (lf 3490121) (lf 10847144907794593103878)) (node (lf 1466419) (lf 15638257893) (lf 10200743943) (lf 1466419))) (node (node (lf 1695919) (lf 46734412161093) (lf 1859795) (lf 13087719478)) (node (lf 6375858207) (lf 5704933395) (lf 3260687) (lf 15034081376)) (node (lf 10994736874783114616866) (lf 1843297) (lf 3539287) (lf 10994736874783114616866)) (node (lf 1396149973036711958) (lf 15906726059) (lf 1105999) (lf 1396149973036711958)))) (node (node (node (lf 1204357) (lf 483373) (lf 62129856929895) (lf 10201194520)) (node (lf 1946361877) (lf 8486430125394151096454) (lf 8523833435) (lf 125356808634426)) (node (lf 53330676293657) (lf 1540278906820018198) (lf 3244337) (lf 125359358771296)) (node (lf 4228243495) (lf 57731139018789) (lf 3424615) (lf 4228243495))) (node (node (lf 13221601413) (lf 69823216672815) (lf 1974385) (lf 13892812828)) (node (lf 47830433718291) (lf 1794243) (lf 17249067249) (lf 16644571200)) (node (lf 6778363941) (lf 1827035) (lf 3375425) (lf 6778363941)) (node (lf 62126769446929) (lf 9076870068535266394310) (lf 3252619) (lf 62126769446929))) (node (node (lf 13490069641) (lf 4362592289) (lf 9445818464106941382832) (lf 13892943916)) (node (lf 120409073901723) (lf 1958095) (lf 3326211) (lf 17047249022)) (node (lf 8486322024707295297670) (lf 53332690034775) (lf 3342667) (lf 8486322024707295297670)) (node (lf 3959873587) (lf 16712016103) (lf 11543085063) (lf 3959873587))) (node (node (lf 3288473609) (lf 55531042021381) (lf 17114800375) (lf 117659958689846)) (node (lf 10671579287) (lf 14295916691) (lf 3227927) (lf 16107823216)) (node (lf 102816082649251) (lf 193520556818464) (lf 3318163) (lf 102816082649251)) (node (lf 16711688375) (lf 1941613) (lf 14362402902) (lf 16711688375)))) (node (node (node (lf 1335431) (lf 532509) (lf 69826572574767) (lf 126454038577176)) (node (lf 5704458261) (lf 12101532530700077023300) (lf 2097388) (lf 139650460008506)) (node (lf 106113677893785) (lf 8191327264458147414166) (lf 3424565) (lf 139653010145376)) (node (lf 12819243183) (lf 13134550210374361710628) (lf 3359083) (lf 12819243183))) (node (node (lf 73735) (lf 106115691405471) (lf 62129856913457) (lf 125354795368476)) (node (lf 84023517546408279781031942) (lf 1712333) (lf 17249018097) (lf 14227767363)) (node (lf 11611185285) (lf 14967070875) (lf 3506497) (lf 11611185285)) (node (lf 12953460911) (lf 9076870068535266164902) (lf 3416479) (lf 12953460911))) (node (node (lf 112711552966797) (lf 565315) (lf 1007667) (lf 125355869110316)) (node (lf 10805813403) (lf 53331750363153) (lf 3514795) (lf 123158724870216)) (node (lf 1908901) (lf 69825498701855) (lf 3473749) (lf 1908901)) (node (lf 12550824099) (lf 15638241481) (lf 12482723847) (lf 12550824099))) (node (node (lf 11879456909) (lf 117111478853765) (lf 17114783975) (lf 131953610063926)) (node (lf 14966841503) (lf 1744981) (lf 3473689) (lf 17047347326)) (node (lf 1417261) (lf 1859683) (lf 3473761) (lf 1417261)) (node (lf 2040001) (lf 62129722662957) (lf 16107044871) (lf 2040001)))) (node (node (node (lf 873787397950718084) (lf 69823350956091) (lf 132507192090855) (lf 94568469331996)) (node (lf 117108257235091) (lf 8560262142083443769540) (lf 1720444884832075838) (lf 12885549120)) (node (lf 2885984291) (lf 9076798001593970114710) (lf 3359031) (lf 139653278580836)) (node (lf 12819226791) (lf 1062977070778040484) (lf 3285391) (lf 12819226791))) (node (node (lf 1237127) (lf 105015911309487) (lf 13577312605488510992464) (lf 139648446742556)) (node (lf 1261025489527685140) (lf 1679501) (lf 17248952513) (lf 15033983072)) (node (lf 1026915284114751620) (lf 1843413) (lf 3227975) (lf 1026915284114751620)) (node (lf 132504104607917) (lf 57731273498697) (lf 3441023) (lf 132504104607917))) (node (node (lf 1302673) (lf 1630403) (lf 1666398938913718322) (lf 139649520484396)) (node (lf 2080595991) (lf 8855446076609906966672) (lf 3211529) (lf 16644636744)) (node (lf 58826892337187) (lf 140202833862815) (lf 3408215) (lf 58826892337187)) (node (lf 169328146415636) (lf 16712016073) (lf 1597447) (lf 169328146415636))) (node (node (lf 10403094675) (lf 7822338331541218279556) (lf 16577650871) (lf 12482797626)) (node (lf 53328528793625) (lf 14295916693) (lf 3359007) (lf 126458065109076)) (node (lf 1062946280693907596) (lf 15772459235) (lf 3375461) (lf 1062946280693907596)) (node (lf 102816351084699) (lf 16175177957) (lf 17046683655) (lf 102816351084699))))) (node (node (node (node (lf 548883) (lf 532539) (lf 15906480301) (lf 105563317338136)) (node (lf 46730922074131) (lf 98531217821735768159698950) (lf 17249018073) (lf 116560715481146)) (node (lf 53328528777233) (lf 1761367) (lf 3309867) (lf 131955757547606)) (node (lf 4228259887) (lf 8634112179769926238370) (lf 3539301) (lf 4228259887))) (node (node (lf 10000343173) (lf 69823216705591) (lf 8855513644349823500462) (lf 13087506460)) (node (lf 702645114753925252) (lf 12175328519692063703106) (lf 1153061708849987774) (lf 125357211287616)) (node (lf 1351717) (lf 136904298930389) (lf 3522871) (lf 17047683198)) (node (lf 62126769446959) (lf 13208364209916567371846) (lf 3482023) (lf 62126769446959))) (node (node (lf 40133852274697) (lf 9371810785588483047582) (lf 9445818464107210014928) (lf 13087637548)) (node (lf 102815008792731) (lf 1712335) (lf 3195139) (lf 2031683)) (node (lf 11745419427) (lf 1679517) (lf 3162443) (lf 11745419427)) (node (lf 450611) (lf 136905372803303) (lf 10201653272) (lf 450611))) (node (node (lf 927837191354318982) (lf 55531042054213) (lf 1859763) (lf 109963377180726)) (node (lf 86441664369572614550798358) (lf 6107619411) (lf 3293455) (lf 15302516836)) (node (lf 102816082665643) (lf 53332689952801) (lf 3211615) (lf 102816082665643)) (node (lf 1396146124410372118) (lf 16040943787) (lf 1695879) (lf 1396146124410372118)))) (node (node (node (lf 1335429) (lf 483357) (lf 69826572574827) (lf 13892780056)) (node (lf 46731190542357) (lf 8486466157489704943750) (lf 8523833403) (lf 126456320278586)) (node (lf 53330676293649) (lf 1540282755446259734) (lf 3309873) (lf 126458870415456)) (node (lf 7449468967) (lf 59930162274341) (lf 3457383) (lf 7449468967))) (node (node (lf 11074183301) (lf 69823216672799) (lf 62129856946257) (lf 116558702215196)) (node (lf 30238650343447) (lf 1925315) (lf 17249067233) (lf 139650862661696)) (node (lf 6778298373) (lf 1794259) (lf 3408193) (lf 6778298373)) (node (lf 11215908654132681342992) (lf 9076870068535266394278) (lf 3449251) (lf 11215908654132681342992))) (node (node (lf 13490135177) (lf 1441187619047604256) (lf 9445818463007429755056) (lf 116559775957036)) (node (lf 120409073868947) (lf 1712209) (lf 3350935) (lf 13893173320)) (node (lf 1368229) (lf 69825498701915) (lf 3375445) (lf 1368229)) (node (lf 3691405331) (lf 15638257865) (lf 11543830572) (lf 3691405331))) (node (node (lf 5435957257) (lf 117111747322053) (lf 16712130791) (lf 123157516910646)) (node (lf 12819095707) (lf 14698602707) (lf 3375385) (lf 2031695)) (node (lf 129205167055019) (lf 1585320401457250336) (lf 3375457) (lf 129205167055019)) (node (lf 1499289) (lf 62129722712165) (lf 15033491552) (lf 1499289)))) (node (node (node (lf 1335443) (lf 4362444829) (lf 69826438324327) (lf 131951596797976)) (node (lf 5704491029) (lf 12101532526851584983048) (lf 2089087) (lf 12885450816)) (node (lf 123708011454621) (lf 9076798002144061571222) (lf 3473717) (lf 126459138850916)) (node (lf 11745452199) (lf 13134568224772871192612) (lf 3391851) (lf 11745452199))) (node (node (lf 188423) (lf 140200686117051) (lf 62129856716849) (lf 126454307012636)) (node (lf 118209782145171) (lf 1679557) (lf 17249018081) (lf 14228676692)) (node (lf 15369347237) (lf 1843419) (lf 3522881) (lf 15369347237)) (node (lf 12953460909) (lf 9076870067985174806694) (lf 3359103) (lf 12953460909))) (node (node (lf 918820095555379332) (lf 581699) (lf 811091) (lf 126455380754476)) (node (lf 10537361549) (lf 62128917192721) (lf 3547567) (lf 125357748158536)) (node (lf 1908913) (lf 105785658228184424664121374) (lf 3490133) (lf 1908913)) (node (lf 12550824083) (lf 136905372803273) (lf 12483354682) (lf 12550824083))) (node (node (lf 14026940553) (lf 125907571875973) (lf 17114783959) (lf 16644489270)) (node (lf 18144022470681) (lf 186922681647124) (lf 3490073) (lf 117661971955796)) (node (lf 7315267629) (lf 6913040483) (lf 3490145) (lf 7315267629)) (node (lf 2039961) (lf 16175177963) (lf 16107233392) (lf 2039961)))) (node (node (node (lf 1089541) (lf 35738356211743) (lf 140203907735727) (lf 100066027552796)) (node (lf 117108525670547) (lf 8560226109437932765320) (lf 1720444884831944766) (lf 13893107776)) (node (lf 2886000675) (lf 119311441764553) (lf 3408183) (lf 16644882534)) (node (lf 16040452263) (lf 1044961022799544484) (lf 3375473) (lf 16040452263))) (node (node (lf 1368199) (lf 105015911309471) (lf 13577312605488510992432) (lf 100067101294636)) (node (lf 1261021641035644936) (lf 663631) (lf 17248821441) (lf 15302418532)) (node (lf 1368103) (lf 1843405) (lf 3342663) (lf 1368103)) (node (lf 12953460881) (lf 62129454243913) (lf 3473791) (lf 12953460881))) (node (node (lf 1433745) (lf 1728707) (lf 2023651) (lf 102266795671606)) (node (lf 6375596059) (lf 1728595) (lf 3162383) (lf 139651399532616)) (node (lf 58827831877675) (lf 140202699612375) (lf 3424599) (lf 58827831877675)) (node (lf 1499191) (lf 1925227) (lf 1105987) (lf 1499191))) (node (node (lf 12013707411) (lf 8412634141899923931268) (lf 9372063017957162926262) (lf 13087752250)) (node (lf 53330676293663) (lf 14564368581) (lf 3522847) (lf 131955623329876)) (node (lf 1062944631225090188) (lf 15369789603) (lf 3391845) (lf 1062944631225090188)) (node (lf 104466155454634) (lf 16175177933) (lf 17046757502) (lf 104466155454634))))) (node (node (node (node (lf 9518817198302440767492) (lf 4362559533) (lf 8855504637150434525356) (lf 10201096216)) (node (lf 46731190509587) (lf 127008023060679) (lf 1153058410315186392) (lf 117660227125306)) (node (lf 35736342700049) (lf 1540282755446358086) (lf 3457327) (lf 16644751446)) (node (lf 7449485359) (lf 1876069) (lf 3359079) (lf 7449485359))) (node (node (lf 10000375941) (lf 69823216705583) (lf 9372026984762365821102) (lf 109961632350236)) (node (lf 1237015) (lf 1925325) (lf 1153061708313116862) (lf 126456722931776)) (node (lf 3020202019) (lf 136903762026697) (lf 3359035) (lf 3020202019)) (node (lf 62126769446957) (lf 13208364209916567371814) (lf 3506545) (lf 62126769446957))) (node (node (lf 9740205138888510980100) (lf 1581121) (lf 9445818464107210014896) (lf 109962706092076)) (node (lf 102814874558611) (lf 1695943) (lf 3227907) (lf 2031811)) (node (lf 15503515811) (lf 1008926177527169180) (lf 3195211) (lf 15503515811)) (node (lf 417827) (lf 16175145191) (lf 10469212167) (lf 417827))) (node (node (lf 1187857) (lf 46734143692805) (lf 1728691) (lf 13893025846)) (node (lf 12819112095) (lf 5839151123) (lf 3326223) (lf 15436734566)) (node (lf 102815948431523) (lf 193520556818512) (lf 3244383) (lf 102815948431523)) (node (lf 1396149973036613654) (lf 15772442795) (lf 14227767303) (lf 1396149973036613654)))) (node (node (node (lf 1597573) (lf 3959791645) (lf 69826572574823) (lf 116558433779736)) (node (lf 1677893637) (lf 1646665) (lf 8255266875) (lf 131953878499386)) (node (lf 88521357631641) (lf 122610110882003) (lf 3375413) (lf 131956428636256)) (node (lf 7449600047) (lf 13134568226422340206660) (lf 3506535) (lf 7449600047))) (node (node (lf 13221666949) (lf 96111964126363120197550110) (lf 62129856946225) (lf 117658213859356)) (node (lf 47830836387863) (lf 1925339) (lf 17249067201) (lf 13423370312)) (node (lf 11611185315) (lf 1794203) (lf 3440961) (lf 11611185315)) (node (lf 11216124826914795126800) (lf 8781695141208057757862) (lf 3187075) (lf 11216124826914795126800))) (node (node (lf 95118293082253) (lf 1153027620231053472) (lf 1007715) (lf 117659287601196)) (node (lf 981871590655615122) (lf 62128917192781) (lf 3416479) (lf 116561655005256)) (node (lf 1908903) (lf 69825498701911) (lf 3391829) (lf 1908903)) (node (lf 12550856883) (lf 136904835899593) (lf 12214255623) (lf 12550856883))) (node (node (lf 5436219409) (lf 125907840344261) (lf 16712130775) (lf 125356540198966)) (node (lf 14966579355) (lf 14430134419) (lf 3408153) (lf 2031823)) (node (lf 129205167022243) (lf 1585320401457250336) (lf 3408225) (lf 129205167022243)) (node (lf 2039991) (lf 59930565189677) (lf 15301927012) (lf 2039991)))) (node (node (node (lf 1597587) (lf 368669) (lf 69826438324271) (lf 16644243480)) (node (lf 5704425477) (lf 12101532530700077023240) (lf 69826438225983) (lf 13087801408)) (node (lf 8264866511433774596240) (lf 9076770979996205891734) (lf 3506485) (lf 131956697071716)) (node (lf 12819226795) (lf 13134568226422339960868) (lf 3441003) (lf 12819226795))) (node (node (lf 319495) (lf 140200686117039) (lf 62129722499121) (lf 131951865233436)) (node (lf 6715326495144419672198) (lf 13758931085) (lf 17249018049) (lf 14362001475)) (node (lf 15369281669) (lf 1794261) (lf 3547567) (lf 15369281669)) (node (lf 11879686289) (lf 1908841) (lf 3383707) (lf 11879686289))) (node (node (lf 385041) (lf 680003) (lf 811059) (lf 131952938975276)) (node (lf 720662262378037388) (lf 132505178546321) (lf 3383707) (lf 126457259802696)) (node (lf 1908873) (lf 105785658223678075989245982) (lf 3539285) (lf 1908873)) (node (lf 837769598262853778) (lf 16712081641) (lf 12885426183) (lf 837769598262853778))) (node (node (lf 7674638256168252833928) (lf 125908377247941) (lf 17114783927) (lf 139650191573046)) (node (lf 53328528793629) (lf 1531270608053633044) (lf 3522841) (lf 123159530176596)) (node (lf 792728653582860428) (lf 7181475939) (lf 3514795) (lf 792728653582860428)) (node (lf 1531963) (lf 15906726117) (lf 2031623) (lf 1531963)))) (node (node (node (lf 2483101701) (lf 69823350956087) (lf 140203773485287) (lf 102265050841116)) (node (lf 86321931657349) (lf 8560262138234951729288) (lf 1720444884026638398) (lf 116561118134336)) (node (lf 11476983971) (lf 136903762043093) (lf 3424567) (lf 139653412798566)) (node (lf 16040583343) (lf 1062975421309026468) (lf 3408241) (lf 16040583343))) (node (node (lf 1630343) (lf 140200551866551) (lf 13577312605488510795824) (lf 102266124582956)) (node (lf 1261025489527685128) (lf 647239) (lf 141303419248833) (lf 15436636262)) (node (lf 56628540137507) (lf 1843357) (lf 3424585) (lf 56628540137507)) (node (lf 16174817457) (lf 62129454227529) (lf 3506559) (lf 16174817457))) (node (node (lf 1433759) (lf 1859779) (lf 2023635) (lf 105565330604086)) (node (lf 4228112407) (lf 5839167571) (lf 3211535) (lf 14228774996)) (node (lf 58827831894059) (lf 140202699579551) (lf 3473751) (lf 58827831894059)) (node (lf 34638307581975) (lf 109412288176133265261609002) (lf 1597575) (lf 34638307581975))) (node (node (lf 10403111059) (lf 1630279) (lf 17249018103) (lf 109963645616186)) (node (lf 18143888220177) (lf 14564368533) (lf 3211559) (lf 16644735060)) (node (lf 1062946280693858444) (lf 15772475619) (lf 3424613) (lf 1062946280693858444)) (node (lf 104466155454618) (lf 16175177901) (lf 85772107743256) (lf 104466155454618))))) (node (node (node (node (lf 1106053) (lf 4362559517) (lf 1957999) (lf 13087473688)) (node (lf 5704425491) (lf 7896134315035445444742) (lf 8523833451) (lf 123157785346106)) (node (lf 53328528744465) (lf 1540282755446358038) (lf 3178801) (lf 139652339056726)) (node (lf 4228243499) (lf 57731139264581) (lf 3408231) (lf 4228243499))) (node (node (lf 11074117765) (lf 69823216705567) (lf 9372026984762097385646) (lf 10469629980)) (node (lf 30238247673875) (lf 1794255) (lf 17249067257) (lf 131954281152576)) (node (lf 6778298403) (lf 136903761928345) (lf 3277119) (lf 6778298403)) (node (lf 62125695672337) (lf 13208337187768711561254) (lf 3391859) (lf 62125695672337))) (node (node (lf 13490004101) (lf 4362592305) (lf 8892402629997261095088) (lf 11543371820)) (node (lf 120409073885339) (lf 1827023) (lf 3252619) (lf 17046683715)) (node (lf 15503646887) (lf 1826911) (lf 3244363) (lf 15503646887)) (node (lf 417811) (lf 136904835915977) (lf 10470088732) (lf 417811))) (node (node (lf 2214731785) (lf 55531042086981) (lf 135255098540210) (lf 116560447045686)) (node (lf 14966595743) (lf 14430150867) (lf 3211543) (lf 16107044943)) (node (lf 129205167038635) (lf 1585320401457250336) (lf 3277151) (lf 129205167038635)) (node (lf 1581239) (lf 1071986469458690218) (lf 14228185172) (lf 1581239)))) (node (node (node (lf 1204359) (lf 532525) (lf 62129856897071) (lf 123155503644696)) (node (lf 46730922074117) (lf 44535120437257) (lf 2105581) (lf 16644522042)) (node (lf 88521223381137) (lf 9076798002144061571270) (lf 3391797) (lf 16644833376)) (node (lf 91277957943850287122169894) (lf 13134568226422340206628) (lf 3539303) (lf 91277957943850287122169894))) (node (node (lf 1105927) (lf 106115691405487) (lf 62129856913489) (lf 123155772080156)) (node (lf 47832447000599) (lf 1053962173398220994) (lf 141304358969585) (lf 1597519)) (node (lf 15369281699) (lf 14967070931) (lf 3473729) (lf 15369281699)) (node (lf 11879702701) (lf 9076843046387410583718) (lf 3219847) (lf 11879702701))) (node (node (lf 95118293049477) (lf 1597507) (lf 1007699) (lf 123156845821996)) (node (lf 1286173) (lf 62128917192777) (lf 3449251) (lf 117661166649416)) (node (lf 1351817) (lf 53332690001951) (lf 3424597) (lf 1351817)) (node (lf 12282388627) (lf 16712016101) (lf 12214919222) (lf 12282388627))) (node (node (lf 10805715085) (lf 125908377215173) (lf 16712130743) (lf 126456051843126)) (node (lf 14966579351) (lf 8043744303020015894674) (lf 3424537) (lf 17046683727)) (node (lf 1053937981860438178) (lf 193520556703776) (lf 3440993) (lf 1053937981860438178)) (node (lf 1581209) (lf 62129722662989) (lf 15436144742) (lf 1581209)))) (node (node (node (lf 1597603) (lf 1564735) (lf 69826438291503) (lf 139648178307096)) (node (lf 86321931657363) (lf 12101532530700077006856) (lf 1720444884832075870) (lf 109964048269376)) (node (lf 2617548835) (lf 9076798002144061472918) (lf 3522869) (lf 16644866148)) (node (lf 16040452267) (lf 1062977070778040516) (lf 3457387) (lf 16040452267))) (node (node (lf 581639) (lf 140200686117023) (lf 62129454063665) (lf 16644276252)) (node (lf 1253401) (lf 1941709) (lf 17248952545) (lf 14362894422)) (node (lf 125905692565637) (lf 1794205) (lf 3211591) (lf 125905692565637)) (node (lf 16174686381) (lf 62129454243941) (lf 3408255) (lf 16174686381))) (node (node (lf 9961593105864873607174) (lf 1614019) (lf 679987) (lf 16644407340)) (node (lf 4228128799) (lf 8855446076609906966728) (lf 3178761) (lf 131954818023496)) (node (lf 1044931881714614408) (lf 140202833862871) (lf 3359063) (lf 1044931881714614408)) (node (lf 417829) (lf 16175145161) (lf 12886007872) (lf 417829))) (node (node (lf 10134659219) (lf 125908377182341) (lf 16577781975) (lf 105565599039546)) (node (lf 35736342749209) (lf 186922681532436) (lf 3277083) (lf 125358553464916)) (node (lf 1062946280693907620) (lf 15504023779) (lf 3539297) (lf 1062946280693907620)) (node (lf 94905178124557991190806554) (lf 15906726061) (lf 2031751) (lf 94905178124557991190806554)))) (node (node (node (lf 4630585349) (lf 69823350956079) (lf 131407411994799) (lf 105563585773596)) (node (lf 117108525703317) (lf 8560262142083443769480) (lf 1153061708850118878) (lf 117660629778496)) (node (lf 15235113123) (lf 136904298930391) (lf 3473719) (lf 16644964464)) (node (lf 1450033) (lf 1062977070777794724) (lf 3441009) (lf 1450033))) (node (node (lf 1122313) (lf 140200551866543) (lf 13577312605488242360368) (lf 105564659515436)) (node (lf 1261025489527668744) (lf 778319) (lf 3162371) (lf 16107044931)) (node (lf 56628540203047) (lf 1745101) (lf 3457353) (lf 56628540203047)) (node (lf 16174686353) (lf 136904835916005) (lf 3539327) (lf 16174686353))) (node (node (lf 1695903) (lf 1613893) (lf 2023603) (lf 12214362166)) (node (lf 6375596055) (lf 6107603027) (lf 3244303) (lf 14362992726)) (node (lf 10994520702001000833058) (lf 9371954918371161129118) (lf 3490135) (lf 10994520702001000833058)) (node (lf 1396149973036711974) (lf 16040960235) (lf 13422878792) (lf 1396149973036711974))) (node (node (lf 7748434236364146507923) (lf 56630687899719) (lf 16712130777) (lf 12482895930)) (node (lf 35736342732825) (lf 14295802005) (lf 3309863) (lf 139652204838996)) (node (lf 1433647) (lf 15504007331) (lf 3457381) (lf 1433647)) (node (lf 104466155389082) (lf 15906676941) (lf 94568200896536) (lf 104466155389082))))))
set_option maxRecDepth 524288 in
private def p2484983 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x74c0e882a8838b07140e384c48bb317640fe45db88be07f2196c32d0bb617860e882008bbf070c0f045dd8386077a2edc2a90bb2074c10043ad875a116c1d845d981960aa22e7c6dd02ca059c00685cb802a168a2e3c02900a516d634d8167001a1a6c0b28167002a169a00cc5f3003116c62f585b48b5f170c2d845ab8bee16ba2d4c5cf0b55169e2eb85a88b47179c35945a18bd2169a2cbc5ef0b4516562e385a08b2717b42cb45758bf616522b4c5cb0b25154e2ef8574855f178c15745458bc215a2017c02f0a89096601e8258849f176c12742d9858a0b6201dc03b0aa50a2e162828a850f0b141434289858a0a22141c2bd05050a0615e82808507094c141428184a60a02157c5dd055d005e00b82ae801b00341574015802a0aba00cc6c1003116d635c80188b63181c00c45af8d8a00622d5c661003116a634a80188b4f1adc00c45a38d7a00622d0c6230031165e35d80188b2b1b2400c45938c8600622bac6ad003115a635780188a8b176400c42a98552006212cc2590031093e127801884b7096c00c425784ae006212ec25d0031015e2b4805689d316a427445398b5214e229ac5af0a89130e2d784c281c714d4071453d8b5614f222cc5b108b113e62d884f88abf15d42af45418aea150227dc5a309f5063e2d1818e8b23168c2d0458b8b46162a29fc5a30a7d14162da850489c716d427144598b4e11621eec59507b914162c883dc89f7165c1ee44f98b260f720c7c505031d038e27d80e289c713e4071405789c6015a26fc4df00ad1e4601987c28f1f0b243c844db8062136a3c4c3210f1d1dae1fb879c828307243c44035806a05021aac2bf06a90d4e15f8352808b00c40224283806e0a0a140c037050102c601980b085b309643b5427984ae09e216bc2c305b102d616182d6807300e405a45538326154a211c2c90845052601d814886bf0b1c1af42ef84b60bba13dc25704f510961648424884f0b24213438384ba0e0a145c25905150a1e12c8286851309641444793832e1f4a076c2c701d901f601c807c8a4f11dc14283a889cf0b74057830689c3138402b4005800a1e4c273422d8a4e08b23b7c3c10edd130e26180048a4b16d42924239839a08e23f9c0c503f91fc60b281fa8fdf06d403147ed8652128a3f5c1cd0fd3059c0fd47e787be0f84250845f03f516661a38364862f04cc1cf43118622117418b45278a4e015a270c59909c11f9619681fc8fc71a1c348834d0d091f8602680d48fbf0a14187417b809e04c40bd47dd85660ac414c41b1837606c23edc2dd06111f661bb83a88faf029418947d5814a0d1c18947d387c605ba3e8c135073116b6096816502e912fe2d684bf00091f3e0c081de8f9b060421d479b84b61244195879a8a93098c38c42a38a920a8a3e5c1c303c51f2610786588f8f0b4414a47c5889e0bca3e1c0ab014e131a3d6c2630f591f060ec845705e51efe19083128f7b02bc0f047bb879e0e6a283c1ab0a0e015a3dcc2cf0f6f04041b744ef89de16ac3dac56f0e751ece2d584ee89eb0f2424244d389a613d226ec4dd00ad1ec613f872986e60e8a26ac4d5015e1ca23d7c4b30e211cee167836e8a8f151c151454d8e7615323d6c37307191eae13183bd07291ea608480b88f4f024c3d1475d8eba0e423d2c3d909091e8e13182f68f43024417a44f38aea13ca3cfc27307351e760b3817a8f1f11ac1e3878e8aaf16d42ab479b856e0f84157452789c216642934799826a09dc1cd479786f20e5a2a1c37f028a0eba1ebc3d708951306260854305451e56206834d09391e4e2d784c28f230f7c212819d032e07ea3c7c2850eda11841d7478d80d2019c12540ed81da0cc41af4293852601ac148478b88a2126a2a7c5ab0a9d1e2611181e0847308e403180c3047607f211cc16304711e1e13783968f0b103421c4783850a0c622a2c545054508e611c81fa8f0308fc12080628eff05941004765845e1d923bec34d09350f4e1e984848ef7083c101863c8ef31d6430181f10c291dde39c82f48eeb11a425384848ee70ddc1cb477188020e623b7c37707351db6142847706291cd639a83908ed711ac236828a8ed3116c1cc4767838607623b2c23100c51d8e16182c5053d06c60d880628ec316742bdc5b10af513362bd84cd0b3a11023afc3fd09211d7622982f48eb7100424846b38d6600623acc1f30eaf07bc354457d8b5615f233dc67b0ba60062224c1bd08911d5623583bf09091d4e2d9856a8ea303b4066474f8446126a3a6c0b90a3314642da84ea8e97015c15184dd0b5e15122b9c5750ae51d262d9859a8b1316ac2c4452389a6148a3a3c3cf073116ce2da85b281d30ddc1e083aa80fb03a403e80b48e8b0d341b4474385ce0c4a3a0c5b90a3b16ac28e455b8b7216ac2ad473f87d2124228bc4d30a2d1cf6173830e8e7716c4276473989a2145239bc2dd05e5136e02b804509b616b426b44e58a76132e02b84cb09c9154e08e814889a313442a947358af216162da85848e6714a4398c5b50a31131e0028057098616bc26e44c5800a131c262457f8b4615fa299c4d30a651cbe1fc84908e5b16c42a6472b84ce144600282a3098a16a42a344cf899e1442264c00509961322394c51903c1143e2d8850e8e4f015c0d6850789b616b428342ab85560062207c13f081e0e92392c2cd06dd) (q (ReplayFast.packedGroup 6 0xd1c41b836d0ad615dc39885170bba076408b88328ba71d342ef453d83ee129c34881f10cee07b432d821d09020a34258868d040a1a1c2e9827d05120e843c4868904c60ef429e467b862a0c3c0778077007114f608482cf10ba0a4441e853d0ade0db2321c091011221c4341463d8d0e0b3c34886850fc607cc0f686010cb60424057821d06da177c2918576890307dc253869109621a340f88677040a1a1c43181f303da180432d8109043a120434287e3015e217c1b684370d0112060f6865b038607dc253869103e219dc10e82050d0e07cc300810910c619f423e848309621a3433f84810d120edc3458643050a146c29087310a3a21bc28784f30ae614a42dc86830496216c04881a9100620d405f835109b512060fb84a70d2207c433b81ed0cb60874102868703e61804084867d090212c434688470d1619ec0d281a9034618f42008133073e097c1378683012221942aa82f68cf707dc258868d094e1a4420681f10cee07b432d821d040a1a1c0f98601021211f424184810ba219e433f86810496029405585290a5e1cc42d985910bba13dc24e813f090e12241a38661062610f423082ed07d20e643e8812f0cf5211e0f886770f12211a431c8630cfa07dc24184a70d2212c434681f10cee081434385d10cf219fc0f981ed0c02196c084821d038621cc341809110d214a4295852d0e6216142d9850f0f6617742ef886b03b202fc0528117003a0c441a3883290d30874084824b10b606a4434487383e219dc108887186821872437c2e710db0c540c980ef066a0d7a435c27d050a1a2c20684f7089a0e8a434c5d10cf219fc43285770b7e200c1a8834b06de219e2198661090e1262432c1c30cf219fc28b84d30a4617742ef86430d1604f43c8808d03b2007405f486383ee129c3488685040a1f8c0f8867703e61a1c30081ed0cb6070c10e80af0f7a20a6290851d0abe16e44144861859e0db242fc56b0aee16cc299849d0862092a3c4c4010f11217608482cf03521b0612586c10a611d2610f841103461d2424e4855890e215242cc2dd060920f633f86790ba220f41678351069a21642b8836e8f1304cc3c4485b843e068c12548598a7e1644148843f0346081a41ec2cf06a20d3420684110816081c35e826106de20f4148480787d6201a42bc40d09ee127424386bc90ab12243a5485386fa119a428c489092d19861698660909f067c21f484d815e1ef422b830690530c1c227877c8e6709f418541f783e219dc108877b0c3a12441fb81f68d03092c39985de83ef1a0420181f68b1b0e8c2c685890abe16e4182844f1051212e39c87a28d2b11b434a484983c6146405d41f7866e07da102c1f10409211e107863c840b211c33b868106760cf419981f707ee0812423c4b30921211623484669087040405c48418abe163241fc4a7094113d623584f4907b14fc2b8483b83e6180241cc377075d179e05283470bcd064e236831d0e7904760c9811c906f02343bb80bf09da143c39681d900421e8241ac12b03b11dde00e801f0eed1fc60e887f09067042405384c309b220cc125852d0a621ecc2b980bf06da01ac1678044906706040d48790904b1ef441284e6823b04740b74831838608740f047778eee0762417c4f30ae602e43ea8368905b162c28f40ad88a21262054c0ad0152131a210c421094120ae3d9856e90530d3424b482785ee2004130874a8a9b0bd42a680ba904b157c29047498e9210fa411c09105e5208629f85508e83088c0e4879d0e821ef240fc22309312076205849890370aec15f8364806300c407b874a8f0711dc3c1440988120e8a404c37510120fbc29a481987de0fac1c582a309920b8404182f4902f0d1c24d44e58dba139240ac6af07f61a9a409c3fd08061ba400b800d002a0062408c22b04521372081c10306dd172e22085cb05a61372407c4ad09761c42406c25b04ba119a405c2bb057e0db207bc25504a20bd206fc0f701be02e2002c2dd05c20014058422789160d4411345cb888210ec16685ca844b122c1128411093120261ba839504ce14d2403c3ef0a8d1f4e08082cf0fa52016206849690070db4219849c86eb0fac1ba838e90030b7c17947ff88160fac21d4227844e126a3fec03f017d139600684e48d5f1a6c3574595801a16523fdc46908de19d2018c033006202ea0e2c539038a0a040ec83a30b16144a3fcc21f0442137a3fbc10901fe18ba3fac665002e003400a85a88fe71d8421d47d38b4a10fa3e1c08b05e51e76245877c8f130ddc1df83988d931df4334419b87520ebc0cd84248d8b125c2ad83048b4b1694360c57306dd172e205853489ef103424c42bd85ba145426882f283ef00342e54161801a0af2060c05709c2140c27b8161018207da35ec34b06a21d2a35dc6490caa0fec2b4c00d0ad11ae617082f28d6f12d425386aa8d670c8434b46af802e005400685a68d5b1d0424c469586421212278c53f09e11986166874a8ad3005400b85688c871ef40ef81e10c461a122e5c017002a19ea2cac017002a1652272c0170b950af600b80150b55099625a84b30d41084e13282f6840f0af42728282840b081c30c82050c39081e10382130c790f0e23584b107861212311c0a502761e22303c04d02e917ce0e987e9002917b60e987f28bd3143c28d45e786220c4c23b82888bc7) (ReplayFast.packedGroup 6 0x5440b280b500ea1c641bd812f079e119c1cc83ff07ea0cac00b407582a200b40e880110026129c29d834109220cf419b8017070205b41f083df0bc2119c3c0849f01a2034c177830d090a0f640a9815500e9054601682c9058e1bc4253849e829b083c32940b5870a00b40e8842900261f24253853b06821244202833707020f7c23380b5093e0bbc186814d090902d601681d108ce0e142148013041e192443186590a760d04248879b080a0cdc09083df05de054424f830d077101d605a807487570fc43be83b70fe50cb60978746859b0b3442b400b88520dfc235814507920e6c1d581f103da11ac1bf81d10022002c233841f094e14ec20e879b065a005a20fc1d10f1e0dfc0e8832b0686005c0b685e107ce107c0fd80c30485171e06e80b88b5b1f5424d442b812218520b2c7f1002210ac0c8816501d61fba0b2c1650bc115a60e187bc88570594008800b0856074409685ad0c0e014400b83810bc2066407580628a9b100c1fb80168a931b24335453b894e0ade15b84908a33088c0ef44f1866a0cfc3fa442b818e178c3bf438b812220d41c581d88107020c35c436589120d2c24b842b06c908be11781fe89ab06f412644c78e5a1f021f0c3e103f512062488343066e0fcc3fa447f87e61242219c719043a19b2204c0bd0a32079213dc2e70e7a19ec077827b001200e21dcc02d09090aee15d8866800b095400240cb801e032a1cdc2c505920eb21a9c2bb08650d2607b8826852f0ef414b42e3858219e216fc2bb0cc10b6615f8348815300cc05442d1857e1af2002c03300090a561db848085270ee43d6420788d618f201bc037040d0a2e35d828987ee204a13bc6490ad10586376816084370ad42e3403d807a0a2a070c03d0511037e378800d0bb1020616f82e1099214ec1518281081100b6234887d0ff602040708469005a1bfc2368707015e0b74235871d0dde070c04881d90a1a1454398855709e6078c2738685017202ec06f813f00ce1ddc26d40e1810211a401686ff08da1c1c235871d0ff60384377821b07b20f3c2a486da81c30204234802d0dfe02443fd81c3024611b438380af0bf60b64235871d0dde116c10d825f00420e6c38c82630db60384424803f04ed038623486db08d61c74040802d0dfe02443fd81c308da1c1c05785fb05b204fc13b803f017613ac26a808108d200b437f809108da1c1c37787fb01c21cda13bc47f0539038604880af0a9615542ab84d309ce02e407080ba843702440e180af05ba15343d0801d0a961554398855709a61ef40f184e70d0a02e409f80e181c2019c26d40a189621d7a040c46903e6185a016c47f08d209dc38c86d3003617ec16c846d0e0e11ac38e87fb03e6185c057821b0102028401680230c720a4c39885570bbe0a5436d83d905390a5605786ef0bf21b1c13f83b9074e04fc09e830b0612038417182e50986158c26e835305a2010c38084f105290a4e275870106721c4210dc7fb08d211b438386d303e6185c05782770e32006c235871d0dde17e4363845d0602097c13886db04fe0ee41d3813f027a11f40f886ab0f7615e42c087310aae15042ef83090526086c17284c68f7711a4235871d04ee1c641dc83730e7e0e3213bc6d3026a1b4c13b845b0f7521fe0b3820090fb07c435546d3868211a43698638904b0fdc2484701815e210a369c4690422085432c86b709220fdc19a833f0bb31bc400b80150ae910d6369858d0e0110ce21a8432865f1bf4173870481e303c4197835e832b0d3441240cb8196074c0098009055a17640ca820090f710040be472981221ca243cc26f10ef0f443cb4839878220e243ac3f509210e2e093838a90e70fc43be87610f090a1e01e82868efb04a41f888368b1b0eec206858c89f713ec2dd415b82b61412182c34d0efa113c182429784c60b3c14b87a2840b09fc0578205074509ee18082b304f521c612f82cb007e0a6a20bc21f082e1262437c2230f3921ae03584da90d312c437d48658d3e06943264863894e1962423c69d034a192a420c6a5034a194a41ec4b509621a9a41dc4b50d3906560ca816e9023204426e8351093520de1b983b7071d20ce200839e886719842198504811b023402080be9043151c0ae84de8127024c044860c8b2b18a42ca46c5889e125a2c6c27f069a163422684530d89112625c84488fc71bb41fa83ff02c11ec637683fb07e605821d8c47707960a141d84199832a066409041d5802e07523bdc015001a028a0eac015001a0abc0ea880c8ea70bd4229838c87170e2c40c82df05e91d361a58368874b06140c083a48e53098c17a46ad824e1312347c4b90e5d1586034806b088115760fb868e88af01ac033836c88ab029413e8314874f02bc13f84550612115c22981e3105a0e9a22ac5610aba148c2c581e308aa0e9a346c4d30b7d1a2624d875306d11a1e18e846d10dd1a16057827f0fb519fe05d8083011e130a33ec3af075204ec20386ad0bb90d261a783490e950f4e19283d28cf31044205874a8cb70b744114643859e0eec3c2463d87920ec214bc821052d17461dd827f052914f61db840d0e51120620687b0840b210418541f7907607b432d81c303ee129c34881f10cee087410284b10d1a120431e8687059e11f424185d10cf219fc08486430ef621cc341853d0ba6029418a831105b6))) (q (ReplayFast.packedGroup 6 0x92c036836e8e7b025441a47158d52039638a81eb042218dc0cc816501ca16ac098804f05831dac27842bf85820afc24e472f835a0dba38ec20f0c951c5632b8713841e1aa2384c76b0a991c1e236830104de038443646ed83a6119a2d6c7310b6616b42ef438187021bb22f3c5e7093503360fd80cd04011bc61bf86ed83a2119a164c46305911ba619b86e5842a187a371c0750bbd1b8617188550931188e418862301a51ae6401824a810f021c35c40cd81d6033236fc2b709220cdc1f984e48ca31c5405086508033142c32a8165026e0062072c09703a603142f6820102ce058c07280d500a20cdc00a46dd8caa12c4248833707e60a2a36dc3370dab074c062887f002904de19b8343009e04dc3b5800c890312c4240450b89621cba15dc181030a02b40ef41ad80da015c15d850b035903c622f81c108ca1f5c0f040ed81da1194078447d866a11f2072c0e50485154e1fb8015001a154a369c40702760eb2365c65104c61912364c2110c69017e02f83068d7b1f4413c839684f70cd413d40f181e207f2332c0c30cc91aee108863882a7054c38a46b5841e193a34dc2110c5d1a3610a863e8bc30844315410d821a1782342c20f0c991a0e16d844f102e0c6233dc0a10c6919e612483688ccb043406a462d866e18b2330c34301bd1926108820f0c3118f600780c50fc2018a182c34d10b10b362d9855704a60c1435a41cf809e168a07dc0fb06d102ce2a787b480ff073c17680b3059a01fa2f9c00d002e17ca316c34300190a9e15782a68c53185430ec2450eb1182e27886368c0f04cc3b845f3802a16ba2f0c10f00c517660068015002e164a2d8c64f07ee111a2d2c3c907b20382177c211041e0adc248863905de19622d0c3f702c1147e28f8211040618722cac69d04061a0a2a6c33706861fd228fc6770416187a28cc1e70d5113c619b834302c10e761fa839c89cf124431d83f709e1133633d830088fb0cfc2234449801a005400b85a0888f005400680170b61110e00a801704ad10d600a8017001a165a20fc2b7066a0582204c6a707e620521f0c211028d0efe261856306a90eae19e862a87530fdc19b84e48737129c3d7427b867e1aba0d8c2e704f60c5201bc03703610e1601b854c82cb00dc0b2432d806e1dea0eac03703a9003601b800c802b00dc00a4327806e17ca00bc037002d0c7e01b8780847300dc11c430d806e1d92031c03700c50bbe19b83f701bd0b360768312859300dc3f28015001a0abc40642c7856e124419e83330b2a0fdc30c42c584121572161c20b0ab90a9e01b87eb0be600344064207868202f40b38618839702443d441c9868e12720dbc0b90faa21820d2c335067e05820ccc2030ab905fe108861a82a30844316414780961bf205ec341066a0cfc2ca404b868218da01bc6ed006e1b840f8869b04220cf43144037806e07cc305403780961b940a38665006e02bc0f8869b02a2012c37281470cca087416282c9040e04ec01b817f00eb0d34414404b806e07c434d815100ea0b14161858d0d960f64025860b0212066436e8325053e07b401f8665015e087405e868d0f29066603a815103e21a6c01b858d0d96012c305819903da19920ccc34d043a139c2ad879480970f64193804a806f07cc01b414d852600e63b08438806f07b40a683e90c161b7c236815100ea07c434d803906421b2c18f86e102120b3c01b840d0776169421c4039858a0b1c01c414d8dbe11b416282c7092207b42418038806f01d4167860b058a0b1c36f81930dba07c434d810908da054416486e5029a051c10383c90dc6199409d83a904c60ef410e8461063202940f284090a3e148439880430a7e15cc294829110c2216c1a8803682ff19940a880d30d35040e1698102828f051c1e4839a80bf113c4024039861e0b1402f82c7007105361df814c82db0fbc151403986220bb401c40758dda1ba41ea80750dd20b0c1648447088612e40db83850d3505560e4851880eb0a9c14480748097012c3b1414d858a0b2423587d881a7070c10e81de80eb1924374807507aa1bb203ac2c305921124107869a80c3072c05381e28017002c030807503e21a6a03ac42903e2034c03a86aa81a707b40f8833d0d42059431f814d0686034a0a6c6a5081a124c34986990baa0744214838102da17840fd80c3042e0bbc12183e702fe06641f483f502461a8c41b83b7075615e443981a70b660b3205ac3370d5d01860058245016a124c0aa846f029a017c03083e0829b05540d2814d065a0ffc1fa80d2834b07442ed81fb018e05b400b847d056d0536214849305de085c0b2815508da11bc22d8245067a07441a18337002e05b42f083e701860fa4121819902460c340a68245081a20dc1db85790afa16cc2cf849d08760694432834d0c9d055624981d1085205541a1841f01a60e040b683e705de07ea196c37b0659055619e8155083f018402f8493048a07b41f0c2430fe20e16107864885df0674213415583a20d0c069838108ce0ab40b2801307d20fd41a082ef061a05541ec848f0d290cae0f68242861b083c3284155848a05541db840d061a06944238645052615f42cf864f059e1e12186c3b7087616742bd83ab0c960a4c32241558ca6210437c870b0daa04a43d583bd059e13320a9c713086a1c22069c337002d02d60e88429005a) (q (ReplayFast.packedGroup 6 0xb8c24d40b385e61cdc16d844f0d3e126c27b8321068e1f7c35240698ae61344179873706d20b6c34f83470f7d00ce05982f68037034c000801b10d21bec36f85e0803700042f0800101a6006c0348217043a0864333803303ed01a6000859500021bd4188860d051e199c03486f3016302bc37140698622034c000801b051e199c1a1860d00d2067c0b2833709ca1b540e7406988da1bd4084824b0d0214a429880a50e6216142d9857300d21b341ec862306421be4076840d04fa127429e83470dee0c4c230860680d3042439d401b8e3a000600080d30422083c101864f03ee18bc1a18337003500d62aa85170ecd006e0b285eb088e1b5400d81310555006e0b285eb088e1b543b5804f055500161fb816702ed000e1c4843a8003000410e821701a6080c0fb8211041e000c002867b0c31001600284810ce100160e6803303fa195406384b1068611fc13b40038002091c10782110442087406984170212080c0fb8091062200d42ac84ed0ada16740e587a9017e202c07d87f909d2000c00280548007094c00183050161001610b85ed021203ec405874d043e088410e800502ca00cc2d4801b026e01a421940fb85a60dba034c4cb00d2172c3ff816c80d30ef426d40358002083c108821d01a600d402ac1ed0c3500d60698417040607dc00082170bda0874048800502ca00cc2d4804f0826048c38440338686059423781cd0fd607f406382a6800b07b431d400181a6105c08480910422083c00086270c4218640508635000a16fc2db853309a6148c42d824b0f5202fc0d4845103ae00740f680fb0c3500160848619014218d431086270b8a0014295856d04961d340d484c6800b042430c80a10c6a18842e280910a1e1cb40f6861b0ece00cc04881090ba6029c0e181188003034c20b8001021202440c280050a5613b41604005830a0154084820303ee083c24480050ca2028437386bf0be2024439684131002075c093812b03da19c42e980a7098a130c27e810b0a5200d4034410b82121e3405f87b30ade042a0c2c1090912028437385f1041e02440c2852b0a3613b412587a903da19c40e180ab03be060439341858212080c0fb820f0912001432880a10dce1afc2f880910e5a104c40081d7024e04ac0f686710ba6029c3c884c5047201a62a3801984ce0bda002c3430db60062000c4170212024418880010b7e16dc2de85bb0a66134c291872d0ae6216c12587a9017e0954405806908a2075c00e800501f7173c0ef4005821202440024001882e04241478001006706a416986c080030afc04881090066000407d40338066174c2e6400182120244129800104a2197c07b81c30ba602ac2a585550aa21cc4299851709a614fc0ef885b04961d9c05f813b09b6067c091803f02ae0b3c1da829081f70afc08484f1041e0424048850f0e5a1f040eb80fb0ba6029c08cc1850a5214b429887310f6615cc0ef80bf022e007426184d90e76011207dc09102120614296852f0a621ecc2b980058f5202fc00e8091000a03ec08c8117034610440c741858212216c15f8091030a0bcc17b8577089e00842698499093602fc20583510692136a147c1ed01a503ee084880b01f60a3a278c52b0ada1d34263c725098d122610786dd041e191c3208109012207b431d81c3032a174c326846d0912143c27881d90b7e14cc269852310b6092c05f81df00d219e2244c109091113c604881090ba602940e181950c9a02ac39686470b920bcc227868309ee1264329841108160a14322885d0691131e42d824b0dc20d4440144898c8e1724320852b0ada16dc42d824b0e9a200c1a8872e88a30244209400581f6001417942e386a20b8a20bc0d30622080c0fb820f0bfe084420ac6050bf9104e28784c6851f007404882f706de0a3c435418581222004084882301f6113c0c242c18f1a02fa01ac4870e6216cc0ef8499082600d211cc487043a105424c85bf0a66148c3e7824a838f13ac3d985b30a5a15bc35c41ad8986136402240d38622185437e870f0212080c2ae85f70bea1b0c108820f0c6e195c2e08717038e048c20b854b0aaa153c39885b30a6615bc24482c1047219cc10e81ad01a50b0602682c0882f04ac09383110c2a02442fa86c30dd6200404182f7098a099c2a383db09e1071e1088637041e195c2e087170622185438786fd012204242fa86c30dd6105c2a585550a9e16cc299851709a615bc244876703b21ea405f80fb06de0da422881c700d60d3405884e90ff206160c28498882f024408486eb10461cdc17b87a30f820b6c227870504d21b6428685150b6613cc2b987a9017e03ec1b78369014a01ac1a387830e36105c26d4679803a173e08b8790835b03ec40d81ac89cb0d0c19b84e50b9e0fdc0bc460582ca0d0c19b86d50be616bc2f2c3f702f7059c0bd425584aa094435887a10c091706101855d02ca04dc1a183370daa16aa0e5c0330bca072c2e0448989120d2c33c849a8a870f242a14661866e19823b2c211068218ba1cec37907391d8e1bc83f50fa119be1fb81670ed605dc0da80528cd319bc33886690b1a198a38ac34102a1090e0758242862307cc38a40ed862a03b4188476186f20fd41cc4747822e00d20d6c24b0e8e0dba07dc35101f50616125836f030a06b204ac09504d21cf439c82f68e8f06040d6410b8216) (ReplayFast.packedGroup 6 0x341b4875b0b2615b42b8872d0826164400182f681ff0acc1ff877281ef084431b8337041e195c101855d042218dc10b85ed02ca16ac0278343001a0396098876a803f042428a857309a213cc28680910096007a06dc4a10fda0adc24883df01a5035e1f181970845034e157801503ad007e2708567100202fc07b835506da218426d801f05ea113c2298352815b035c2e3408386621d4203ac143024100a615a802880ab01540e78211075501562498245082d012e02a804b0003015437e8493048a036c00040558106039405b849307b201d4190821f05ce1a5419c8687050a0154383833f066a0d0424788790659015604180750642087c24983390d0e0a1413e846d015a015410880ff01a60d0431840ff86821b22069c46d05ce034c1a0863281a7087429e840d0b1e162429185b903ea20c203ac055043a034c07280b10e2a01d2069c07506721d9203ac1ed030e039433386f3043a02bc06e8227069a01d2060c65302ca1b542cb40238542008c05140ad89620f4a041c083015a034c1f040ad8106073c19c86fc80eb01d43de80c1109902a637882248107039410f808306720c7424981ed0d0e03841e184f508da08840cc83410fee1a6c0bf82e70682084410786350c4a123c10380bd0e760df41f388530ad61cc42d98407039203c2041c21f0442039405480dd0332142c0f68083079e0a1c0568377031e1e640d580b10d6902b6041822d041e02c4057864f01fe04cc0b680bc81071a14041813304ea05b419a84488153087c11080e501ba0bc405484b103da072c0bf8151015e02c407f862e81530a1c0a981ed015a02a4381870d016219c2056c2530cc502a60f683c90e2a1d9408482cf069a21840e3856b0aee15b442f85570b6602b416685330af61d2415f8549093a19b4082824b089a113c04680a882a7054c0f6822d04a6094438180b10e19094e36780b10da1094638a80af01621c2c2ef882d052903fe07f80890ba508e617d8796845b19a43354227830e1bd2054c42d071e0c1c09380a8844b119c0e982588443087402ac21f04220d0402a421f8926091406e800a835711ac0d585a905d21bb210cc5b30e62122c2f3814083cb0c7423681b0815b02bc39880ad0da60792025c2110095039610c8493048a039430a40db8422036a10cc1f30406083c1088601082a17fa0fac7d50939047e1f2811f070502b639885b3015a1ef20ebc00d002e20320e7c211030e034c06dc33d0c6d03662d9873101b603643c581e0804b1dac01281ce831f0f040c7408185ba02020a6c3bb0299073e152866e83970d0436f41ab88d6150a0cfc33908f90656234883e831f0ddc3034105820a06a4125418781ba034a0c2c4550a790576287872d0715046632283850aa503a620187f481bb12cc108820f058d034e249824505e2002a014c02904f103062ad878a81070f3c200831680ff11e403f4035818e178c0fe402187b21a5200dc74b045a00d4400400b8036030400580210622006c0c780d30d42180c34e80910baa1a4c34c81f5032a187c08080e90d46049c095812901ba143c0eb808281bb1a64276856d017202fc1b780dd05a60b3c08c84da81070244396880105e60bdc041838b089e114c13384c50a02151c20584f9030e057a074c123042e03a208cc22901d903a60b683cf042a18fc07484010c0e1fc415987690591042e20186ae8017006c005806981661aa2005c01b00420c44350869d0c061aa404884130ada13b4005861f020202e41b78369014a0b3c1a686970d3e11b40f680690cba14543b3400b8d52085c00580d38cee088c076400b8c061aa406986a30122104c2c385ed0016169c08c85550a2e042a08cc2f70e6e1e8c12f869f0d2e0f640238321053a09f4142853d0d49034e0698677041218fc099816d0169034e1e785ed0016169c3b180b48043006c01080c1831e02ce41e81848043063c00d81190d3a075c35083110c061754349869901a619dc2458209041600842a5854f0e6214942d9856f044e089424c81ed0936102c32e834b05be05040ef80a706de045c08380c0804318fc245812301221754349869910020bcc17b80830e6e02cc16d845304be008434f85b70b7a16ec236859101d21a8c09387a31032099c1c484c9098a1a5c15185090642102c27c87ff105e057408381aa81d30f3c41940d38622180c35080910baa1a4c34c80e90a9615542a785b309a615bc0ca861f02021d3405f836f0e4a007416982cf01a6011424384c109ad0656005812306860cdc05a816d0d4604a431f876b0daa013c2d3416d879e1d82074c3110c061a840eb809110020bcc17b80830e6e0b6c34f846d016616f42b980e9016a187c080836f105e0b3c35940e98042097c09185d50d261a641ed839d0d46049c39540b38e6e1a7c23682f3089e0bdc27b849903da05b405986a5080e19742b586970e62098c0ef86a3027603a205ac3430169063e00d86a8830b1a9c05084910c7e1ba4204411980360c4430186a10d3a1aa404881190d4e20f428583d503da1a8c32e81c3032a1d9c34f85150d2a13443d186968233046428685150b6613442b983110c061a8404886a902db20042ea86930d320bcc39b844f0d3e126c24c846d06a2104420580b305be1a5c1b781070691046618886030d520244085c76701db07b432e40d38932)))) (q (q (ReplayFast.packedGroup 6 0x68c22240fd845210443e685dc817702fc05d80fd0f21067e10c81fc80271c3c00986f503ee000c0f9860e8027004c0258265033e20943278341042a18ba0fbc1f10d41004e1cd823d0736004c0fb82090c9d004e0168711068208f41168233002508b611686a0847b12441fb819e845b1c440f980330c1d05a60f881f30d4e184c02580330e4104e602187c680eb07440b48074800f001c09c410d800e04320a1c0070285089e0038256844b001c12e4221800e0aa210fc00704b50876003831e8433001c1864063800e018a01bc007006d084e18d830e840f02244214205848a047c2d781f589260c4208fc2450b4e084400385a70006168c15580bc81ff0e8408f40d78742035a01ac0ff0069079627a8034831f063c01a41e38ede00d20ebc7830069073e1d88034839b20e401a41cb8cfa00d20e4c5270069071e3b98034836f1db401a4145828a00d20d5c285006906a620e80348347106401a419b86fe00d20ccc4710069065e23b8034832b11ac01a4189878a00d20c3c3c1006905fe1e4803482f70f2c01a416d878e00d201dc3a1007505761d0842282930e840a44153876600d20a8c3ad006903961d7803481c30e8421340d186fa00d2028c377006900f61d0803c80230e84070400f874211ea003c0070bf6012c02885d6800f17dc0088007001e01442d3803303e6170a060c0d103fd020e25c875e80a307c42fb40138942128c009879303f607fc0e980828027004c0e8808303f900d601a805102a500d602886110d4a0c4410782110406194c319868b066e0d0c01a80c101ca10d2028c71b00a218cc1a0815080a30844028415182a21be20a9c1ef0c210546001805183e21a9201ac6530bde013c026805101820c7c01a40f389161d3a056c0ab01e602e2033c4b90921015e1de8068803b02bc04881c30a96155439885570a2e134c2b481e30fb6076405d80b9015a062400e806709b6015c13f84ff0e8d04e6138826b088503c609d85dc8153042c31f405f8aae16cc02f408d879e02a43ba808d06720542054c0a906f209ea054c78707ea09ea046c1ed0cba1dd40f9875506ee180c132808d091e1e1a046c37708d61a5c05982cf0d5610a42eb879902a60a1c173808d08ce02a433b8223028613ac09c851d0b3203c20a9c37708d620e40cd814b02d9054634b86ab0d4202cc35280e10b1a1a1c34f408d88da124c1b083110d0e0384059831d0c061a5c17386990d2615ac2bb851709a60d0430f8101011202e404680bf0086054411487910ece049c09286a30f1218fa0a8c0a506260d1c2d98731038612740ef84110b9e07620a1c223043104e6059831d05ce11b42b783410c3e040404481b6826f122c40f412d8966129c005412181121c02085c3f70215046e04782128017002c35540a38e82197204fc1cf0c1900860f680208137012c37f80030c2d026604880890d3a01e61a0861e805701e404c809b005604e40098341014502660158099013e169c30f812d0d19026e0158133025e18fc2d3809b0dc901ee2c6869e80f300ac09685a700f201ec04d851f04020cd419f85b480470d0417f80230c3d046624b849d0306215203bc0af01d9008e35084930622180c08085770e8a1a7c06785770d4202dc080873b0d2e11b417c82fd0b1e15dc350836f06d20b2c1a38193062609f414280770d4a14f435183cd004500ce01981050232129c24883f7042202f208cc003094e178408bc34307521242010c31d004213d41dc80e1079e0792082c10500650426099839c820b050c0cc40dd8806168206dc825083d00ce0198648814311fc20f40338006083c1a0864a805f0d1c20382048007012c01780030e45007e09586ac800700bc025800303da19d2001c02f0096084431c820f0cb2080c348834300661c6419e871101421c8408480910d8e17e400181c30ba6054c05380ab003e092c295852d0a62143c39687b30ae61d9c39e8801017e049c08b84c5097e159426b835508ae011200fc02f0096084431c833d0e22024408480030ba602ac0a981c3041e19641018691068600cc38c80a10e421b1c37785f90352068c00f80570a06057c093811b020a0762019c165066e04dc36a8574805f012c00182f102ba00b429d84a701220844107820301ba157401786210b8a189c30c862f0fee0d14050875b0fda18d4318823d0c36070c0a981510042189439d8263077a0482017c0dd041e024425384910a76000c19b80db0b620424017802100660fdc2a68153089100ce31d81530c9900be0848337041e0244248811900661d6c1fb81650daa0a242ec800d0a9a00bc12785450e76098c1de81c3024304842b64033823209dc1f983f50caa1b2c019415d8406157410786570287084431b8343066e050a0a9c0af0ba5050e0b285f702c21b542f282aa82430244396857b02ba1d4a08bc5290a5614c4398850f0e5a15cc2ee87671002218408b83be803f042404880030ba6029c05581c30346007c26f87670e7a1ab2082c5e90bb903de16a83d681b711d411e80da81bf04a43d5400381ee123c001804b042e084410782030c7219643488343066e17b43f880df02f615d207bc04b00060bba06dc1cd01b5000e02580f7005a085c25384a3068e06542038091048e0924107820301ba14ec06d849103ee1fb40e981d107d21f9c145844704ee) (q (ReplayFast.packedGroup 6 0x90c05040f7837e03da0a9c1531075047e12187b0817b054c34e40978db2090c36b40558bea090c2f8404f8c2a090c309404d8d86090c35f40038006012c0c54003809a0844019820f00060a941508337023d000e1a081530006025c30a404d842200cc101820f00aa0164026855d009e059c15281b502f1025e2538490809f08440198337048a058c1078203042200cc2ae8097066e013c0b283430c5a089410f884502c1015610180550ab9028e051818a80ab02dc1088033041e013c05e82af043a0d0402a818a817b0844019804f041e091405e80c70186018c0ad816383160d0c10240bd842200cc02780b703fa08740c580bd00a9056e0b1823e82a71bf4122819a822306440c5410f87da056a086c3370065035622e84610916054a060c189089502761308270809f074c0e8804f03e616aa027c1f30eae083c027809d018203540fc8665036a04c40ba40c18c5a04340b5846301820f9c087811108be07d40c5821d0842129c38982a483eb04440fa40c1821a05ac0ce80c085ab012c35442cd88a60e1c17a42c980260a2e054849084ef088c24585b304ee0a2a0c6c04b0d2e1634133407380e608b20c5c2c903160b340c68616859b000c164c87d0e4500960568181004a158411d42c7820e158405f4289841e085414480328317084437f8183868200ca085c10b006501fe03f80328303062c21d81810306177207ec0fd04ba11020fbc2e703ed00ce31b81f303e217f430f8033009618e2160c4ef017d090e160842903e202cc02586bb085207c405982c10096090a160c1f1085202cc257820f0569090616e8240823f005c08f408585c20214179408184d20202047c269011e1d7215fc0af00bd09e6080874510561c0208fc015001a047c2d7417182e209e210cc87b043102ee05d8218812f025c10c42b58ebe08620dac1b504310abe3f482188557209410c40838106086206dc0db0431037606e82188213042410c418f831e0862002c00504310aa6303821882cb059410c40cb82e2032a08ec17102390a9e2da8218809b013410c41af835e08620b3c16704310a961fb8218854705c4202404f809e08620d9c1b3043105be0b8816e82f305e410c42a1880608620bbc177043105f60be8218852b0ff410c427f88020862098c131043105760ce815c82d305a438f42598eb608620c6c1f30e45058e0b182188317062c0c685dc82eb05d410c4231890e20720ffc0710921055614a828282a71cc42d98155093204ec0a9409f83fe028c0388617013e180a0ffc10b03fe17f44128215043107fe00981130be5027e013809e819308c406441b7802e003400a825882db0c840d5816d036e07fc072426788da00b4025869e826704cc10c413d84be11b418e82e7099904e6080808b0f6e20ac05c404184fe150409c83a7015e04f409f8040837306e410c423f847e07ea040c37304c6099c04042958a7209d2147c34b10a10a2e3ce869e85130d0437e81f10d390a1e0828672850b2004138427981a2124415b840481c703e411580e284ef0b9c0cb85ac81c702ac06c835101c501b621d843900da09720a2c17b0289007600e865a8483007439442198cae07c40f9863f0bfe012c01986588013002405041eb8a2a144c268857f0ea504160f58615020a146204bc0970bda087411f8241021e18f20ffc13b014a1f2a066c0cd09a9032606481fe83bb04d410c4151827607743998150849308f433f82488487002423f8660847301240ab419b8d3a012c37f84a70d3a083c10881178c96045c315403181f200c2074c19705ce066a05dc3f701d101e604d80790909010613f82cf0a82157c2e8830906160104172834f098a090a05ac0b50176100434640b581760fd405a861e81770f3c05d808d047209ea05dc12d0921009601280ba803b009400e4275804a201a08cc025023109c601285108037009400d426b804a2152040c02501010996012838a84bb0094283425b804a208212bc02510210956012881884a700943a54251804a2022018c0250061092e01285348493009426e4247804a151a121c02509bd08f601287908477009426d421388561bf2096c4b5025905ce167840d0c8605cc21f42058d5e005400b800d0409066e0d58212828b066c0a2805a81bf0fc406f40098972002208ac361022908b61b082d684370d841af40138666004a0e0c359002506461ab801282270cec009410b867a004a066c4bd0025028e255801281370c8c009407f8226004a03cc4b3002501c625d8012801312a425b800880b7065c0d580e4804f0ce400940258dd607cc37581f10c121a6402580330ddd0026004804b0622026c10883410c71002e03d86968013002c004821500f1002600583410011008e237846d01461a7a004c63f0016147c00483350215002600586a9067e0cd413d85b5001200140bc802700a6016c02c802303a607442d34023865607ea004c6a90016004c18886ab0922120c19a833f0b6a09ec301861f020202240598009004a145428b857300461cec3a286970d3e0b9c2368301070209c411381d3064e01fc43f8191048500960ec8767038219740fd823b036900262da81230ed601c410d8053004a00241808465019906d60da81af00c5054e203815284330f443cf420980a2119a0fbc31b036d06f61fa88788347062425c81bd07e6) (ReplayFast.packedGroup 6 0x4fc055810f04a502a60c681f50229027e248810d023d01ae0f78066808b13642b1804506aa01ac1b3409b84760922031c191037e06d408f80f700c501fe0bc82eb037e06ac18c40678006026202ec08105ed016602c805d013e042a02ec09b0152016410a880f00ce017403f40a9813601640cd82c4813f08342ae40598136203c04f8059033605b40f380130151027e0f7802703e2079c04f80b18bea1c14339801d0df902a608980a8815f124415b83df054502a615581d4811b0adc0ea405982da0162033c80f011a083c22f8066814707c4314407f80fe093204ec1790352081204dc00300f6028c1644099800e1aa2046c07f0336033203ec0f906a21a2203bc07700061a8a03dc215021501e6048859b0b3a16cc3968413051e021c17b811b024a027203bc1f10e2d01ce15c817c80cf080c0fd820f01ae05e2030c19f0186018a02fc189092101760e0803680b30444107405785da077410f404983a603140fe404183f207d4031403d8ffa0a6a01cc2ad00ba05bc064403389720282011c2f1051100860108067052a085408640218346090c0b084b907f600840dc82b10181008610a803280230d1c05281d680170a7414c80490459001e03080bd016600840208057000e0c9418e800a800f001c011804100c202f4046802100ae07b43ac80b30b4a0f6434b81b100f5001e011804100c202f404680210d4607b432e8759016600e434f82e7007a19dc0038011036100f620681370b7e16ec291858b030a0502003c02300721a7c0208061017a0234010805703da1d64059840d007a001c23180ff03f60804075807d02d60cc410d403d80c2060c05e40398082018405e802100ae07b432e87590c0600f40c140238082018405e808d0042015c35181ed0cba1d643018039025202cc206845b08be099c0ad802301620f6433b8217000e176c0fd833f018e0a9a02bc061004e02f2020c061017a06540bf80790042018405e80b30eb207b4301865d00ae19dc3a080410d3e15ac017807680af07b432e8061017a1d64301805f09d6015c02c869e80af017c2868061017a0084017805680bf05fc0f6865d00c202f43ac860300421cc402f80730d3e0b9c0b280d104f501ce2d9855700e5017e02f805780ae1a5a039c0af069a01cc18384070d89015e05982cf016a1a8c02b81ed0cba018405e87590c06060c19f833504f60264080821501a21d9c39d82a70152048c2b883e7000a1644203884e80bf018405e87590c0602cc28a857300be01de34b87b9030501ce2ab8731015e0d3405881510f95017e279873103da197403080bd0eb2180c0c1827b0242034434f82e702c901062d981ed0cba008403080bd04ee21bc18e869e805f07dc07480ef066a086a010c6b700c202f43ac860300421a7c017809b03da197402082170ad2148427980598242060a020c04100c202f435b802d040a06a413d404180b200be03080bd0eb2180c35b80210d3e00b402f869701661a4c2ea808d090a079435181ed076a0dcc32e802f042e15a42908041004d00be107802f0409017e19287a480b3018405e83250d2e0c7434f80b30136163414486b700b100e6030828900b207b432e86b700c202f43ac8603016601cc34f834d015e017c2758039030501ce0e181db00e602640ec407386e60edc28685130b0a15fc29e839104fa04f202cc28b00c20cd405e403d816600ae1a680af00be13ac09040078eb2018405e8325000e0394351837301660edc1d1827d0c06040401584850056018405e83350d6e00f434f82e703260c54077821a807b02cc3a2834d0ad601dc02f402b816600b4133846f069a1d1432e82bf0ad5001e2c784d3000e039435180390d3e1a5405985870af61df403080bd048609ec35b848f041619dc0028167035e03841f3400781ca1a8c1b980b3076e018405e83250486048c015803d04be001c13e87350745001e03080bd064a001c0a7829e807307b40f9865d0242180a003c24300c202f4192802b007a0acc12f812301ca1a8c1b980b3076e1a4c2ea82cb045a019402c803907de0e442bc85810afa16142d985730b3e10fc1d28335000e1a7c0c9869504361ada003c325000e0f6c16c836b01ea046435b83b8807300e41ca403d86020b9c01e829d05321f7403940e580c202f4192808c80c302cc05a86a303321a5c131805701da1d64301809103d60bc4030812d0591018617881990d2e02d435180b3025a0b3c2ea80ed0eb2180c12082670122070c02b82630d261e8c04a854b0aaa154439885170a7e15fc3b38291024e1cfc13e826305260e340bf828306e214dc07284c3027601820f5c3f1025207ac3b3419987b20bc42ea812d03e61a54301869f003a03b20aec18b02ba083a08ac199040900960448024819f033c08a4053819e014a019c3430065031e06380328187030c01940c5818a00ca007c493001d086e249821a81c3124c070421d892610920c5c49f0315083e251818a840b12840c54203894a062a0e0c1c1031506a60d4818a83f308dc0c541f5846a062a0dfc35b031506d61ae818a833708cc0c541998836062a0c8c4a903150636256818a8313129c0c541798332062a0b6c473031505ae18d874282cb11b40b6416384520aea087c48d021d056e0c6802c8047008c01640d984560362004c2430011026600180988143))) (q (ReplayFast.packedGroup 6 0x2028c1870001013e0288000809b071c0004035806a0002025c1cd000101160f18000807f1af4000403d85520002019c877000100c63f18000805f0fd4000402d825e0002015c1350001009e1398000804b0e5c00040218732000200ec39f0001006e1bd800080330de4000401587f20002009c26d00010046137800080130f44000c0090036004c00c80010d621b0c25a833f066a0aac00b800d002900060008009008a0062000c0010022007433980090032006c25a84e6803b00c40048019014600bc0048019002600cc0108705004a157400e802d0db1008600480010056008200ec28d0002008408080770036002400c801300660edc20681b30bea012c18180270a1a144c2c285b30b2214f414782810a7209d400e8351045602ac06c84e2804f0084044801b004d00be01780310ce500be01082c30062002400c80a3001200040108089005e09e4382402f8002002400c802f00b600b600080090032006c00980330042022408081b30e7615dc28b80278ece048c00281a4804b082c0104015802a093a010c1830026006c37e8153022d007e086808c8027000417880108003002401380010132007c0f8801b0026037200fc009004e00040ff8098803b006c004807706e61034207806c8033012c04c40118012000404c81f10012000404c805f0d8617d437e82870c2a009401081690022002403b801d01220b3c1de826300361e8c14b854b0aaa15442a780430e6216cc071853f0b2215bc07e829106ca0552008c6d902f600240008099004205a437e805f0c2a0a1c2fa86c300ee02440e1801d0e0a06ac0088059007a02540168127007e006400f840b009900fe08085550a9e134c2b78207017e040c05381ac803f00242d9828f00ee049c0e180950122006c3e18019010a1f1412a8453009a007c24c85050a0208a40af402d820202443b384130a2a13b42b684d1040e0da401f87c280230a1c02f86150dfa00240008099004205a42fa801d0e0a05ec008802d0ab90046143805f0c2a1bf42fa800900ee1b0c00e87050356065c0e180910916088c00881cb09d614342a5859b06e20104400826500ee049c04880190012122c04a807d010e0bdc00f838904e20b1c205823104b613ea016c1450042006c0d9800900ca04c40a585ab005a0122012c6fd00be185414385f50d86018c0b48025012201dc004840d059e05341f583ef04c60edc1b982f7052e152c2aa80430b0a16cc071840f051e094a012c00900c605a4000809900be185437e8009081a01dc1db82870bea1b0c00d81b30122070c02a81230256049c02e855d00ca040402787c305ee200412a80810b1e161426985230b360092027c3b706e6152c2aa854f0b0a134c2b7840f009d0196002860a80bb00242068077076e0dcc24581370b6e16ec39684590b160172031c0090002026425c801b0569017e00480010eb1016e0f886d8805b05ec02d81cf01a2067410e401b8012012c04c81f10046002402580990dfa006c36c802d00ee04a406f85830a2e07bc02040318062002202cc1ab002200f6080808b09d6152c2b580bf05ee21c43db401b842a042c01180590012006c01e8031809600c201ec6fd016e084c2fa86c3005a002403b812907e20a1c020850d0a2a144c39885b309e613442bf859110020e3c163818104a2113412b401b80b20024025801b006307c404c401b80ee00b41db83b5001202dc094828d00960fc436185f50dfa084c1438041003a143428a8513099e1c1439885b309e613442b9857f0b2206ac00c82cd00220e4c12f82690036018c032843d05960d8c01e401b80be00c421782d3092e127424382290456006a018c801087a0db4208840b020e00c2032c407092a03c40e7406386a206840d3843105a2026c135815907b9017e0d3843708620db407c811880b300240258778802316cc398822301e6050406a8010805b085401640338e3e00cc37e402d8012012c03481690972027a004c0090059013e05c80fb047900260048067031a07c406d403f85b60042016c06b0012019c027805900ee00b4022803f03e21bf2022c1e9020900fe0f88673036605e4049818d0c2a02c401f81230106027410781bf01ba01cc0b0403f838602542fa801d02021b0c3b384130a2a13b42b684d1017e02e405687a705ee0064400803f008a029436c825f049605ec0d5807f07b60a6c1588160805b079c0c6806300ca10a4143802d00be0aac03780ba80cb0194031406f86520572032c4290366024c0c680650246020c12681f10c2a02c40b68205041e035c073817500de033a041c19b058501960c687670a2615fc39f883680c7020c0b4404f80ce0634004804e80ab0edc1b987670a2a144c15e84d10afe00644008375011e0714123404f855607c43054009842a019c0f8814700ce07c40358615031a0024010817100ee05a41f8812905e202440208513057a15fc38287ab0db205ec05781c8809b022c04282848013085403b806700d600240c68129009e05a40f8804c809f10a412180a1012e0104109884b0df90026004816903e20854026c77d0b06145c094818300830a1c10987668013090c1438009038610a40278055009a090c0c6812906e6084c37e87670a1a145415e873109a21c1400c880102da02a4031818b041e101c10b819b0082077c0f0855d00ca) (q (ReplayFast.packedGroup 4 0x4600482130dfa182c00c80330042097c09182f70e720102003c009007a004c22d810d000d003e02c81688017004400480150016079c000800f00120bc4144833f007a0cd4003400b80d20024008831b066a0cfc0db800a802b005419f8025066a007a011c1770046014a00dc0cb003600b401582208037000406380cb055a002400d8039044200dc023815702920474117401b818e0ab4004801b00ea074403081bb047204741004023807608e2009c06b00120a84009401f88b6001e231801901a50006000800703e200060828000803b009c098801c802f01c4031400d80b6182a000c01f007e01440008035005e003402b4001808a008c00b8001016218541088756802f00fc0278055002e015a022c2c500c900fe01f8065042a0144305802f006900fe03282c505aa00040518023016100060278055032e0514000805d0b5500d6011804f009a0acc01f401f842a0192006c051006a005c086800c802f0634028803502f2016c00f810d033601240db80170096089c0a580448027004c00e405d83a60172037c18d00c5008e0118064800f000c003405780061aa2000c057000101b6084800080d704cc0004069837a0002033c27f000101960c7800080c70964000405f8432000202ec2090001016e43a800080b31a3c000405583ba) (ReplayFast.packedGroup 3 0x602640f8800100f6005c000c0090c3a000400386d9000a003c30a82f10426002c10a83bb081a1b0c2fa860b07b601e40b9400b8002001c36c82cf077610342fa82f1048a003408081390f6e1f4c160856b00861cc42d982870156002a006c0070c1606cc035806d0052017a005c16304b900160f381ef0002001c0a386150db21bf43398101001e163419782890002001c36c858d0e0a06cc03581a50e760014036856b0aba0bec0a1400783e207bc003810b042a005a003c007001301bc10a818d0019001e0f3800b000e0854000800900ce004c0d9806b003a008c02f4007800e0044018801b0589)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2484983 : (runProg 6 (evenMask 217) (s2484983,get4 s2484983 0) p2484983).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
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
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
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
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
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
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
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
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h26 h30 h44 h58 h59 h64 h84 h92 h110 h122 h125 h126 h188
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u90 := (R u26 Z1288 26)
  have u28 := (R u92 Z1394 92)
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2484983 := ⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z1498 u94 94) u125 125),(R u126 Z2797 126),Z3944⟩,⟨Z440,Z1787,(R u92 Z3096 92),Z4055⟩,⟨Z771,(R Z2167 u122 122),Z3521,Z4141⟩,⟨(R u7 Z1135 7),(R u121 Z2532 121),Z3782,(R u7 Z1135 7)⟩⟩,⟨⟨(R u1 Z45 1),Z1563,Z2847,Z3966⟩,⟨Z484,Z1870,(R Z3259 u125 125),Z4072⟩,⟨Z859,Z2257,Z3578,Z4164⟩,⟨Z1186,Z2594,Z3829,Z1186⟩⟩,⟨⟨Z156,Z1595,(R Z2885 u64 64),Z4003⟩,⟨(R Z621 u5 5),(R u37 (R u7 Z1974 7) 37),Z3318,Z4096⟩,⟨(R Z940 u20 20),(R u126 (R u110 Z2374 110) 126),Z3658,(R Z940 u20 20)⟩,⟨Z1235,(R u84 Z2677 84),Z3895,Z1235⟩⟩,⟨⟨(R u71 Z332 71),Z1723,(R u121 Z2942 121),Z4037⟩,⟨(R u7 Z725 7),(R u57 Z2074 57),Z3386,Z4119⟩,⟨(R Z1046 u5 5),Z2435,Z3724,(R Z1046 u5 5)⟩,⟨(R (R Z1364 u28 28) u59 59),(R u101 Z2736 101),Z3919,(R (R Z1364 u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u30 (R u26 Z1505 26) 30),Z2807,Z3949⟩,⟨(R u26 Z452 26),Z1814,(R u57 Z3117 57),Z4059⟩,⟨Z777,(R (R Z2194 u44 44) u59 59),Z3547,Z4147⟩,⟨(R u7 Z1146 7),Z2557,Z3787,(R u7 Z1146 7)⟩⟩,⟨⟨(R u65 Z68 65),Z1571,Z2859,Z3970⟩,⟨Z497,(R u101 Z1898 101),(R u126 Z3292 126),(R Z4076 u60 60)⟩,⟨(R u26 Z882 26),(R u110 (R u101 Z2304 101) 110),Z3614,(R u26 Z882 26)⟩,⟨Z1202,Z2641,Z3854,Z1202⟩⟩,⟨⟨(R u84 Z186 84),(R u30 Z1609 30),Z2910,Z4007⟩,⟨Z641,(R u101 (R u71 Z2000 71) 101),Z3327,Z4102⟩,⟨Z969,Z2383,Z3670,Z969⟩,⟨(R u57 Z1248 57),(R u84 Z2682 84),Z3901,(R u57 Z1248 57)⟩⟩,⟨⟨(R u7 Z340 7),Z1732,(R u121 Z3026 121),Z4042⟩,⟨(R u71 Z742 71),(R u121 Z2100 121),Z3425,Z4125⟩,⟨Z1060,(R (R (R Z2458 u44 44) u46 46) u64 64),Z3756,Z1060⟩,⟨(R u92 Z1427 92),Z2753,Z3924,(R u92 Z1427 92)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u30 (R u26 Z1512 26) 30),Z2815,Z3955⟩,⟨(R u26 Z456 26),(R Z1839 u44 44),(R u126 (R (R (R Z3206 u94 94) u122 122) u125 125) 126),Z4064⟩,⟨Z796,Z2218,Z3566,Z4152⟩,⟨(R u71 Z1163 71),(R Z2565 u58 58),Z3801,(R u71 Z1163 71)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1582,Z2866,Z3974⟩,⟨Z519,(R u110 (R u101 Z1933 101) 110),(R u126 Z3301 126),Z4085⟩,⟨(R u84 Z902 84),(R u101 Z2317 101),Z3618,(R u84 Z902 84)⟩,⟨(R u84 Z1213 84),Z2645,Z3875,(R u84 Z1213 84)⟩⟩,⟨⟨Z293,(R u37 (R u1 Z1666 1) 37),(R u57 Z2925 57),Z4011⟩,⟨(R u110 Z682 110),Z2029,Z3337,Z4107⟩,⟨(R u92 (R u84 Z1011 84) 92),Z2392,Z3712,(R u92 (R u84 Z1011 84) 92)⟩,⟨(R u121 Z1279 121),(R u84 Z2689 84),Z3907,(R u121 Z1279 121)⟩⟩,⟨⟨(R u71 Z363 71),Z1753,(R u121 Z3036 121),Z4046⟩,⟨(R u71 Z751 71),Z2117,Z3436,Z4131⟩,⟨Z1076,Z2488,Z3761,Z1076⟩,⟨(R u92 (R u84 Z1438 84) 92),Z2766,Z3931,(R u92 (R u84 Z1438 84) 92)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1557,Z2833,Z3961⟩,⟨Z470,Z1865,(R (R Z3233 u59 59) u64 64),Z4068⟩,⟨(R u1 Z817 1),Z2222,Z3572,Z4157⟩,⟨(R u71 Z1172 71),(R Z2589 u122 122),Z3823,(R u71 Z1172 71)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1590,(R Z2880 u64 64),Z3979⟩,⟨(R (R Z569 u28 28) u44 44),(R u110 (R u101 Z1940 101) 110),(R u126 Z3305 126),Z4090⟩,⟨(R Z915 u90 90),(R u126 (R u110 Z2367 110) 126),Z3645,(R Z915 u90 90)⟩,⟨Z1223,Z2650,Z3883,Z1223⟩⟩,⟨⟨(R u71 Z320 71),(R u101 (R u65 Z1698 65) 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4016⟩,⟨(R u7 Z716 7),Z2061,Z3352,(R Z4111 u60 60)⟩,⟨Z1030,Z2418,Z3718,Z1030⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R u84 Z2693 84),Z3912,(R (R (R u26 Z1312 26) u28 28) u58 58)⟩⟩,⟨⟨(R u65 Z418 65),Z1760,(R u121 Z3041 121),Z4051⟩,⟨Z765,(R u110 Z2150 110),Z3460,Z4135⟩,⟨(R Z1126 u94 94),(R u121 Z2519 121),Z3775,(R Z1126 u94 94)⟩,⟨Z1490,(R u126 Z2790 126),Z3937,Z1490⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u30 (R u26 Z1501 26) 30),(R u126 Z2799 126),Z3945⟩,⟨Z444,Z1791,(R u92 Z3097 92),Z4056⟩,⟨Z773,Z2170,Z3524,Z4143⟩,⟨(R u7 Z1137 7),Z2537,Z3783,(R u7 Z1137 7)⟩⟩,⟨⟨(R u65 Z63 65),Z1566,Z2855,Z3967⟩,⟨(R Z487 u90 90),(R u37 (R Z1888 u5 5) 37),(R Z3260 u125 125),Z4073⟩,⟨Z864,Z2261,Z3579,(R Z4166 u60 60)⟩,⟨Z1191,(R Z2615 u59 59),Z3830,Z1191⟩⟩,⟨⟨Z159,Z1604,Z2906,Z4004⟩,⟨Z628,(R u101 (R u71 Z1988 71) 101),Z3319,(R Z4097 u60 60)⟩,⟨(R u84 Z944 84),(R u126 (R u110 Z2375 110) 126),Z3661,(R u84 Z944 84)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z2678,Z3896,(R u57 (R u26 Z1239 26) 57)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1726,(R u121 Z2943 121),Z4038⟩,⟨Z728,(R u57 Z2076 57),Z3388,Z4121⟩,⟨Z1051,Z2444,Z3752,Z1051⟩,⟨(R (R Z1365 u28 28) u59 59),(R u101 Z2742 101),Z3920,(R (R Z1365 u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u30 (R u26 Z1506 26) 30),Z2808,Z3950⟩,⟨Z453,Z1817,(R u57 Z3118 57),Z4060⟩,⟨Z778,(R (R Z2195 u44 44) u59 59),Z3550,Z4148⟩,⟨(R u7 Z1148 7),Z2560,Z3789,(R u7 Z1148 7)⟩⟩,⟨⟨(R u65 Z69 65),Z1572,Z2862,Z3971⟩,⟨Z499,(R u101 Z1899 101),(R u126 Z3293 126),Z4078⟩,⟨(R u26 Z884 26),(R u110 (R u101 Z2307 101) 110),Z3615,(R u26 Z884 26)⟩,⟨(R Z1203 u20 20),Z2642,Z3861,(R Z1203 u20 20)⟩⟩,⟨⟨(R u84 Z187 84),(R (R Z1631 u28 28) u64 64),Z2911,Z4008⟩,⟨Z644,Z2011,Z3328,Z4104⟩,⟨(R u92 (R u84 Z998 84) 92),Z2385,Z3707,(R u92 (R u84 Z998 84) 92)⟩,⟨(R u57 Z1251 57),(R u84 Z2683 84),Z3902,(R u57 Z1251 57)⟩⟩,⟨⟨(R u7 Z341 7),Z1749,(R u121 Z3027 121),Z4043⟩,⟨(R u71 Z745 71),(R u121 Z2102 121),Z3432,(R Z4126 u60 60)⟩,⟨Z1064,(R (R Z2459 u46 46) u64 64),Z3758,Z1064⟩,⟨(R u92 (R u84 Z1428 84) 92),Z2754,Z3926,(R u92 (R u84 Z1428 84) 92)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u30 Z1514 30),Z2817,Z3956⟩,⟨(R u26 Z459 26),(R Z1842 u44 44),Z3211,Z4065⟩,⟨Z800,Z2219,Z3568,Z4153⟩,⟨(R u71 Z1167 71),(R Z2566 u58 58),Z3803,(R u71 Z1167 71)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1583,Z2869,Z3975⟩,⟨Z535,(R u110 (R u101 Z1936 101) 110),(R u126 Z3302 126),Z4086⟩,⟨(R u84 Z903 84),(R u126 (R u110 Z2358 110) 126),Z3619,(R u84 Z903 84)⟩,⟨(R u84 Z1219 84),Z2646,Z3880,(R u84 Z1219 84)⟩⟩,⟨⟨(R Z295 u69 69),(R u37 (R u1 Z1672 1) 37),(R u57 Z2926 57),Z4012⟩,⟨(R u110 Z687 110),Z2031,Z3339,Z4108⟩,⟨(R u92 (R u84 Z1014 84) 92),Z2406,Z3713,(R u92 (R u84 Z1014 84) 92)⟩,⟨(R u121 Z1280 121),Z2690,Z3908,(R u121 Z1280 121)⟩⟩,⟨⟨(R u71 Z367 71),Z1754,(R u121 Z3037 121),(R Z4047 u60 60)⟩,⟨Z759,(R (R (R Z2140 u44 44) u46 46) u58 58),Z3437,Z4132⟩,⟨(R u30 Z1091 30),(R u57 Z2490 57),Z3762,(R u30 Z1091 30)⟩,⟨(R u92 (R u84 Z1440 84) 92),(R u126 Z2781 126),Z3932,(R u92 (R u84 Z1440 84) 92)⟩⟩⟩,⟨⟨⟨Z35,Z1559,Z2841,Z3963⟩,⟨Z473,Z1867,(R (R Z3234 u59 59) u64 64),Z4069⟩,⟨(R u1 Z823 1),Z2251,Z3574,(R Z4159 u60 60)⟩,⟨(R u71 Z1174 71),(R Z2591 u122 122),Z3826,(R u71 Z1174 71)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1591,(R Z2881 u64 64),Z4000⟩,⟨(R (R Z570 u28 28) u44 44),(R u37 (R u7 Z1962 7) 37),(R u126 Z3306 126),Z4092⟩,⟨Z917,(R u126 (R u110 Z2369 110) 126),Z3651,Z917⟩,⟨(R u84 Z1225 84),Z2653,Z3884,(R u84 Z1225 84)⟩⟩,⟨⟨(R u71 Z321 71),(R u101 (R u65 Z1703 65) 101),(R u121 Z2936 121),Z4034⟩,⟨(R u7 Z720 7),Z2064,Z3382,Z4113⟩,⟨Z1032,Z2420,Z3719,Z1032⟩,⟨Z1341,Z2700,Z3913,Z1341⟩⟩,⟨⟨(R u65 Z421 65),Z1761,Z3050,Z4052⟩,⟨Z768,(R u110 Z2154 110),Z3467,Z4136⟩,⟨(R Z1127 u94 94),(R u121 Z2523 121),Z3776,(R Z1127 u94 94)⟩,⟨(R (R Z1495 u94 94) u125 125),(R u126 Z2793 126),Z3938,(R (R Z1495 u94 94) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u30 Z1502 30),Z2802,Z3946⟩,⟨Z447,Z1799,(R Z3099 u122 122),Z4057⟩,⟨Z775,(R (R Z2191 u44 44) u59 59),Z3540,(R Z4144 u60 60)⟩,⟨(R u7 Z1139 7),Z2541,Z3784,(R u7 Z1139 7)⟩⟩,⟨⟨(R u65 Z66 65),Z1568,Z2856,Z3968⟩,⟨Z493,(R u101 Z1892 101),(R Z3261 u125 125),Z4074⟩,⟨(R u26 Z869 26),Z2263,Z3589,(R u26 Z869 26)⟩,⟨Z1197,(R Z2616 u59 59),Z3831,Z1197⟩⟩,⟨⟨(R Z164 u20 20),Z1606,Z2907,Z4005⟩,⟨Z631,(R u101 (R u71 Z1997 71) 101),Z3321,(R Z4098 u60 60)⟩,⟨(R u84 Z947 84),(R u110 Z2377 110),Z3663,(R u84 Z947 84)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R u84 Z2680 84),Z3897,(R u57 (R u26 Z1244 26) 57)⟩⟩,⟨⟨Z334,Z1727,(R u121 Z2944 121),Z4040⟩,⟨(R u71 Z739 71),(R u57 Z2080 57),Z3390,Z4123⟩,⟨Z1054,(R (R (R Z2456 u44 44) u46 46) u64 64),Z3753,Z1054⟩,⟨(R (R Z1366 u28 28) u59 59),(R u101 Z2745 101),Z3921,(R (R Z1366 u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u30 Z1508 30),Z2811,Z3951⟩,⟨(R u26 Z454 26),Z1818,(R u57 Z3123 57),Z4061⟩,⟨Z785,Z2197,Z3563,Z4149⟩,⟨(R u7 Z1149 7),(R Z2562 u58 58),Z3791,(R u7 Z1149 7)⟩⟩,⟨⟨(R u65 Z70 65),Z1574,Z2863,Z3972⟩,⟨Z500,(R u101 Z1901 101),(R u126 Z3294 126),Z4080⟩,⟨(R u84 Z891 84),(R u110 (R u101 Z2311 101) 110),Z3616,(R u84 Z891 84)⟩,⟨(R Z1205 u20 20),Z2643,Z3866,(R Z1205 u20 20)⟩⟩,⟨⟨Z287,(R Z1656 u94 94),(R u57 Z2923 57),Z4009⟩,⟨(R Z647 u69 69),Z2025,Z3331,Z4105⟩,⟨(R u92 (R u84 Z1005 84) 92),Z2388,Z3708,(R u92 (R u84 Z1005 84) 92)⟩,⟨(R u121 Z1274 121),Z2687,Z3905,(R u121 Z1274 121)⟩⟩,⟨⟨(R u7 Z344 7),Z1750,(R u121 Z3028 121),Z4044⟩,⟨(R u71 Z746 71),(R u121 Z2106 121),Z3433,(R Z4127 u60 60)⟩,⟨Z1067,(R (R Z2460 u44 44) u64 64),Z3759,Z1067⟩,⟨(R u92 (R u84 Z1429 84) 92),Z2760,Z3928,(R u92 (R u84 Z1429 84) 92)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u30 (R u26 Z1517 26) 30),Z2821,(R Z3957 u60 60)⟩,⟨(R u26 Z460 26),(R Z1843 u44 44),Z3231,Z4066⟩,⟨Z806,Z2220,Z3569,Z4154⟩,⟨(R u71 Z1169 71),(R Z2567 u58 58),Z3805,(R u71 Z1169 71)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1588,Z2875,Z3976⟩,⟨Z540,(R u101 Z1938 101),(R u126 Z3303 126),Z4087⟩,⟨(R u84 Z906 84),(R u126 (R u110 Z2361 110) 126),Z3620,(R u84 Z906 84)⟩,⟨(R u84 Z1220 84),Z2647,Z3881,(R u84 Z1220 84)⟩⟩,⟨⟨(R u7 Z305 7),(R u37 (R u1 Z1677 1) 37),(R u57 Z2927 57),Z4013⟩,⟨(R Z699 u94 94),Z2056,Z3341,Z4109⟩,⟨(R u92 (R u84 Z1016 84) 92),Z2408,Z3715,(R u92 (R u84 Z1016 84) 92)⟩,⟨(R Z1282 u90 90),(R u84 Z2691 84),Z3909,(R Z1282 u90 90)⟩⟩,⟨⟨Z386,Z1755,(R u121 Z3038 121),Z4049⟩,⟨Z762,(R (R Z2141 u44 44) u58 58),Z3439,Z4133⟩,⟨(R Z1123 u94 94),(R u57 Z2493 57),Z3763,(R Z1123 u94 94)⟩,⟨Z1447,(R u126 Z2784 126),(R Z3933 u60 60),Z1447⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1560,Z2843,Z3964⟩,⟨Z477,Z1868,(R (R Z3236 u59 59) u64 64),Z4070⟩,⟨(R u65 Z849 65),Z2252,Z3575,Z4161⟩,⟨(R u71 Z1175 71),(R Z2592 u122 122),Z3827,(R u71 Z1175 71)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1592,(R Z2883 u64 64),Z4001⟩,⟨(R (R Z571 u28 28) u44 44),(R u37 (R u7 Z1971 7) 37),Z3310,Z4094⟩,⟨Z932,(R u126 (R u110 Z2371 110) 126),Z3654,Z932⟩,⟨(R u84 Z1226 84),Z2659,Z3885,(R u84 Z1226 84)⟩⟩,⟨⟨(R u71 Z330 71),(R u101 (R u65 Z1704 65) 101),(R u121 Z2937 121),Z4035⟩,⟨(R u7 Z722 7),(R u57 Z2067 57),Z3384,Z4115⟩,⟨Z1038,Z2427,Z3721,Z1038⟩,⟨Z1358,Z2722,Z3914,Z1358⟩⟩,⟨⟨(R u65 Z424 65),Z1765,(R u92 Z3085 92),Z4053⟩,⟨Z769,(R u110 Z2156 110),Z3500,(R Z4137 u60 60)⟩,⟨(R Z1128 u94 94),(R u121 Z2525 121),Z3778,(R Z1128 u94 94)⟩,⟨(R (R Z1496 u94 94) u125 125),(R u126 Z2794 126),Z3939,(R (R Z1496 u94 94) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u30 Z1503 30),Z2806,Z3947⟩,⟨(R u26 Z450 26),Z1813,(R u57 Z3116 57),Z4058⟩,⟨Z776,(R (R Z2193 u44 44) u59 59),Z3545,Z4146⟩,⟨(R u7 Z1143 7),Z2544,Z3786,(R u7 Z1143 7)⟩⟩,⟨⟨(R u65 Z67 65),Z1569,Z2857,Z3969⟩,⟨Z496,(R u101 Z1895 101),(R u126 Z3291 126),Z4075⟩,⟨(R u26 Z873 26),Z2269,Z3610,(R u26 Z873 26)⟩,⟨Z1198,(R Z2618 u59 59),Z3835,Z1198⟩⟩,⟨⟨(R u84 Z183 84),(R u30 Z1608 30),Z2908,Z4006⟩,⟨Z635,(R u101 (R u71 Z1999 71) 101),Z3322,Z4101⟩,⟨(R u84 Z952 84),Z2382,Z3665,(R u84 Z952 84)⟩,⟨(R u57 (R u26 Z1245 26) 57),Z2681,Z3898,(R u57 (R u26 Z1245 26) 57)⟩⟩,⟨⟨(R u7 Z339 7),Z1729,(R (R (R u121 Z2945 121) u122 122) u125 125),Z4041⟩,⟨(R u71 Z740 71),(R u121 Z2093 121),Z3424,Z4124⟩,⟨Z1058,(R (R Z2457 u44 44) u46 46),Z3754,Z1058⟩,⟨(R u92 (R u84 Z1425 84) 92),(R Z2748 u125 125),Z3922,(R u92 (R u84 Z1425 84) 92)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u30 (R u26 Z1511 26) 30),Z2813,Z3953⟩,⟨Z455,Z1831,(R u126 (R u110 Z3198 110) 126),(R Z4062 u60 60)⟩,⟨Z795,Z2217,Z3564,(R Z4150 u60 60)⟩,⟨Z1151,(R Z2563 u58 58),Z3792,Z1151⟩⟩,⟨⟨Z88,Z1581,Z2865,Z3973⟩,⟨Z503,(R u101 (R Z1904 u69 69) 101),Z3295,Z4083⟩,⟨(R u84 Z894 84),(R u101 Z2313 101),Z3617,(R u84 Z894 84)⟩,⟨(R u84 Z1209 84),Z2644,Z3868,(R u84 Z1209 84)⟩⟩,⟨⟨Z290,Z1659,(R u57 Z2924 57),Z4010⟩,⟨Z652,Z2028,Z3333,Z4106⟩,⟨(R u92 (R u84 Z1010 84) 92),Z2389,Z3710,(R u92 (R u84 Z1010 84) 92)⟩,⟨(R u121 Z1277 121),(R u84 Z2688 84),Z3906,(R u121 Z1277 121)⟩⟩,⟨⟨(R u71 Z362 71),Z1752,(R u121 Z3029 121),Z4045⟩,⟨(R u71 Z749 71),Z2112,Z3434,Z4130⟩,⟨(R Z1072 u69 69),(R (R (R Z2461 u44 44) u46 46) u64 64),Z3760,(R Z1072 u69 69)⟩,⟨(R u92 (R u84 Z1437 84) 92),Z2765,Z3930,(R u92 (R u84 Z1437 84) 92)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1553,Z2824,Z3959⟩,⟨Z467,(R Z1844 u44 44),(R (R Z3232 u59 59) u64 64),Z4067⟩,⟨(R u1 Z814 1),Z2221,Z3570,(R Z4155 u60 60)⟩,⟨(R u71 Z1171 71),(R Z2588 u122 122),Z3806,(R u71 Z1171 71)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1589,Z2878,(R Z3977 u60 60)⟩,⟨Z546,(R u110 (R u101 Z1939 101) 110),(R u126 Z3304 126),Z4088⟩,⟨Z909,(R u126 (R u110 Z2365 110) 126),Z3644,Z909⟩,⟨(R u84 Z1221 84),Z2648,Z3882,(R u84 Z1221 84)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u101 (R u65 Z1692 65) 101),(R u57 Z2928 57),(R Z4014 u60 60)⟩,⟨(R u7 Z713 7),Z2058,Z3351,Z4110⟩,⟨(R u84 Z1019 84),Z2414,Z3716,(R u84 Z1019 84)⟩,⟨(R u30 (R u26 Z1293 26) 30),(R u84 Z2692 84),Z3910,(R u30 (R u26 Z1293 26) 30)⟩⟩,⟨⟨(R u65 Z415 65),Z1758,(R u121 Z3039 121),Z4050⟩,⟨Z764,(R (R (R Z2143 u44 44) u46 46) u58 58),Z3446,Z4134⟩,⟨(R Z1124 u94 94),(R u121 Z2516 121),Z3764,(R Z1124 u94 94)⟩,⟨Z1473,(R u126 Z2788 126),(R Z3934 u60 60),Z1473⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1562,Z2845,Z3965⟩,⟨Z479,Z1869,(R Z3258 u125 125),Z4071⟩,⟨(R u65 Z856 65),Z2255,Z3577,(R Z4162 u60 60)⟩,⟨Z1182,(R Z2593 u122 122),Z3828,Z1182⟩⟩,⟨⟨Z141,Z1594,(R Z2884 u64 64),Z4002⟩,⟨(R (R Z572 u28 28) u44 44),(R u37 (R u7 Z1973 7) 37),Z3317,Z4095⟩,⟨Z935,(R u126 (R u110 Z2372 110) 126),Z3656,Z935⟩,⟨(R u84 Z1227 84),Z2675,Z3886,(R u84 Z1227 84)⟩⟩,⟨⟨(R u71 Z331 71),Z1712,(R u121 Z2938 121),Z4036⟩,⟨(R u7 Z723 7),(R u57 Z2070 57),Z3385,Z4117⟩,⟨(R Z1044 u5 5),Z2432,Z3722,(R Z1044 u5 5)⟩,⟨(R (R Z1363 u28 28) u59 59),(R u101 Z2729 101),Z3916,(R (R Z1363 u28 28) u59 59)⟩⟩,⟨⟨Z436,Z1773,(R u92 Z3088 92),Z4054⟩,⟨Z770,(R u110 Z2161 110),Z3505,Z4139⟩,⟨Z1129,(R u121 Z2529 121),Z3780,Z1129⟩,⟨(R (R Z1497 u94 94) u125 125),(R u126 Z2796 126),Z3941,(R (R Z1497 u94 94) u125 125)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2484983 ok2484983)
