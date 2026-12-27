import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s2292643 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 1646665) (lf 1007699) (lf 141839281831940)) (node (lf 153933775536136) (lf 1777863) (lf 1157564758855909600) (lf 153933775536136)) (node (lf 15503581351) (lf 1843297) (lf 3547567) (lf 15503581351)) (node (lf 132503030833321) (lf 16040943843) (lf 3424633) (lf 132503030833321))) (node (node (lf 7231862348606289805445) (lf 6241787981) (lf 140754200363224) (lf 7231862348606289805445)) (node (lf 990879889489084556) (lf 104576584825608357357961242) (lf 3211529) (lf 990879889489084556)) (node (lf 10994736874783114616866) (lf 9445746397716005126304) (lf 3178833) (lf 10994736874783114616866)) (node (lf 1531963) (lf 110016824881924623630434348) (lf 3408255) (lf 1531963))) (node (node (lf 95118293082253) (lf 53331750363153) (lf 17181941996) (lf 95118293082253)) (node (lf 794657) (lf 105181121531399715726917660) (lf 3195163) (lf 794657)) (node (lf 1062946280693858444) (lf 195720318058532) (lf 3408225) (lf 1062946280693858444)) (node (lf 4228341791) (lf 13503521126143666995246) (lf 102266124582956) (lf 4228341791))) (node (node (lf 11879587985) (lf 1794259) (lf 140754603065566) (lf 11879587985)) (node (lf 2751766563) (lf 139103053717661) (lf 3309873) (lf 2751766563)) (node (lf 3288719401) (lf 132506789404841) (lf 3211631) (lf 3288719401)) (node (lf 5167980613) (lf 1657386792662171696) (lf 138551887888456) (lf 5167980613)))) (node (node (node (lf 2483101701) (lf 1477224663142154248) (lf 1859763) (lf 2483101701)) (node (lf 10404368998033204142098) (lf 15101272277) (lf 3227907) (lf 10404368998033204142098)) (node (lf 22542605918217) (lf 1585320401457348688) (lf 3162439) (lf 22542605918217)) (node (lf 3959840803) (lf 1941613) (lf 3539321) (lf 3959840803))) (node (node (lf 2751602697) (lf 15906513101) (lf 8523849851) (lf 2751602697)) (node (lf 6375612447) (lf 14698569883) (lf 3211535) (lf 6375612447)) (node (lf 1053937981860438178) (lf 843875) (lf 3391829) (lf 1053937981860438178)) (node (lf 104466155454634) (lf 139104396091597) (lf 92369446043676) (lf 104466155454634))) (node (node (lf 148437157003280) (lf 12396716465226405969936) (lf 2089087) (lf 148437157003280)) (node (lf 1335331) (lf 123709890977949) (lf 3211559) (lf 1335331)) (node (lf 4228243495) (lf 13208400238163494748198) (lf 3514795) (lf 4228243495)) (node (lf 69823216705583) (lf 140203907735727) (lf 1523770) (lf 69823216705583))) (node (node (lf 1220629) (lf 51132995510293) (lf 141304359002361) (lf 1220629)) (node (lf 10773096719422698307588) (lf 9298167940976811278492) (lf 3506491) (lf 10773096719422698307588)) (node (lf 62125695672361) (lf 136905372803273) (lf 3375473) (lf 62125695672361)) (node (lf 117111747322053) (lf 1657386792527724592) (lf 139652204838996) (lf 117111747322053)))) (node (node (node (lf 4630814725) (lf 8560262138234951729288) (lf 8121147495) (lf 4630814725)) (node (lf 2214830101) (lf 16711950553) (lf 3326211) (lf 2214830101)) (node (lf 1333091880732491784) (lf 123710025212113) (lf 3457353) (lf 1333091880732491784)) (node (lf 1466531) (lf 7315742765) (lf 3391869) (lf 1466531))) (node (node (lf 92918464454789) (lf 15906611405) (lf 8523833451) (lf 92918464454789)) (node (lf 270367) (lf 68725987057755) (lf 3326223) (lf 270367)) (node (lf 7315267629) (lf 15504007331) (lf 3359067) (lf 7315267629)) (node (lf 483357) (lf 1080994218401956012) (lf 116558702215196) (lf 483357))) (node (node (lf 2214731785) (lf 132505178579089) (lf 69826438225983) (lf 2214731785)) (node (lf 6644080675) (lf 123709890928845) (lf 3408169) (lf 6644080675)) (node (lf 16040468655) (lf 131407143526567) (lf 3457381) (lf 16040468655)) (node (lf 140200551866543) (lf 1144046262788374702) (lf 1884262) (lf 140200551866543))) (node (node (lf 5704425477) (lf 12544200348022960848916) (lf 141304358969569) (lf 5704425477)) (node (lf 1368103) (lf 69825498701855) (lf 3277119) (lf 1368103)) (node (lf 7583703081) (lf 1080992019110232232) (lf 3482023) (lf 7583703081)) (node (lf 112163609419908) (lf 8892402629997261095088) (lf 136354877866086) (lf 112163609419908)))) (node (node (node (lf 13221601413) (lf 1925325) (lf 25233924214) (lf 13221601413)) (node (lf 121506840682651) (lf 136903762026697) (lf 3482023) (lf 121506840682651)) (node (lf 8560118009301034123400) (lf 141302345441441) (lf 3244363) (lf 8560118009301034123400)) (node (lf 1515687) (lf 68727060930637) (lf 3506557) (lf 1515687))) (node (node (lf 1155085) (lf 62127843418185) (lf 2072701) (lf 1155085)) (node (lf 53328528777233) (lf 68725987057749) (lf 3424537) (lf 53328528777233)) (node (lf 792728653582860428) (lf 195720318304324) (lf 3277151) (lf 792728653582860428)) (node (lf 1024029) (lf 69826572574767) (lf 94569274638376) (lf 1024029))) (node (node (lf 82209907429036952849055752) (lf 6107603027) (lf 14093884496544365527102) (lf 82209907429036952849055752)) (node (lf 15235113123) (lf 123709890863261) (lf 3522857) (lf 15235113123)) (node (lf 16040452263) (lf 1071984270166769830) (lf 3457383) (lf 16040452263)) (node (lf 401441) (lf 62129856946225) (lf 2080894) (lf 401441))) (node (node (lf 153933775536136) (lf 972894631594852500) (lf 141303956250849) (lf 153933775536136)) (node (lf 127004935774371) (lf 140202833862875) (lf 3440961) (lf 127004935774371)) (node (lf 97318524526761) (lf 109412288176133265261609002) (lf 3391859) (lf 97318524526761)) (node (lf 21878079559) (lf 1007735) (lf 138554572243056) (lf 21878079559))))) (node (node (node (node (lf 1335429) (lf 40136939708425) (lf 811091) (lf 1335429)) (node (lf 1269787) (lf 1827027) (lf 1157563659344281824) (lf 1269787)) (node (lf 1035923583082487970) (lf 53332690051153) (lf 3178821) (lf 1035923583082487970)) (node (lf 132503030833297) (lf 16040943787) (lf 3449251) (lf 132503030833297))) (node (node (lf 1122313) (lf 7315529805) (lf 140754200363192) (lf 1122313)) (node (lf 990878240020267148) (lf 14967087323) (lf 3326217) (lf 990878240020267148)) (node (lf 102816082665643) (lf 9445746397715736690848) (lf 3211601) (lf 102816082665643)) (node (lf 8254906427) (lf 139104396091627) (lf 3441023) (lf 8254906427))) (node (node (lf 112711552868493) (lf 62127843385361) (lf 17181941980) (lf 112711552868493)) (node (lf 6509830161) (lf 105181121517887267174711324) (lf 3277083) (lf 6509830161)) (node (lf 1433647) (lf 1892455) (lf 3440993) (lf 1433647)) (node (lf 8523341883) (lf 13503584176538450182190) (lf 116559775957036) (lf 8523341883))) (node (node (lf 14027071633) (lf 1744981) (lf 140754603065534) (lf 14027071633)) (node (lf 3020202019) (lf 139103053652125) (lf 3309875) (lf 3020202019)) (node (lf 62125695688745) (lf 136904835915977) (lf 3285391) (lf 62125695688745)) (node (lf 5704851525) (lf 13577312605488510795824) (lf 123159530176596) (lf 5704851525)))) (node (node (node (lf 4630585349) (lf 1477224663142137864) (lf 1728691) (lf 4630585349)) (node (lf 120409073885339) (lf 14564368585) (lf 3252619) (lf 120409073885339)) (node (lf 26940786647049) (lf 1585320401457348640) (lf 3227975) (lf 26940786647049)) (node (lf 3959840787) (lf 7584194667) (lf 3187075) (lf 3959840787))) (node (node (lf 4899086345) (lf 14832738501) (lf 8389615723) (lf 4899086345)) (node (lf 6375596059) (lf 999920078253867162) (lf 3244303) (lf 6375596059)) (node (lf 1053944579064422562) (lf 876643) (lf 3424597) (lf 1053944579064422562)) (node (lf 104466155454618) (lf 139104396091565) (lf 94568469331996) (lf 104466155454618))) (node (node (lf 1433745) (lf 114912724066449) (lf 69827243663455) (lf 1433745)) (node (lf 2617548835) (lf 139103053766869) (lf 3227943) (lf 2617548835)) (node (lf 7449468967) (lf 131407277777123) (lf 3539297) (lf 7449468967)) (node (lf 11732696719070832476190) (lf 140203773485287) (lf 1638472) (lf 11732696719070832476190))) (node (node (lf 5704425491) (lf 1531274456545771588) (lf 141304359002353) (lf 5704425491)) (node (lf 95119098552483) (lf 1826911) (lf 3195197) (lf 95119098552483)) (node (lf 3288702993) (lf 136905372803241) (lf 3408241) (lf 3288702993)) (node (lf 112713432342661) (lf 141303419363565) (lf 138553498501216) (lf 112713432342661)))) (node (node (node (lf 10000343173) (lf 8560262142083443769480) (lf 8523800679) (lf 10000343173)) (node (lf 6241361941) (lf 16711885001) (lf 3350935) (lf 6241361941)) (node (lf 6789194545579406164104) (lf 123710025113761) (lf 3490121) (lf 6789194545579406164104)) (node (lf 12550824099) (lf 8389533805) (lf 3416479) (lf 12550824099))) (node (node (lf 110510650499205) (lf 8707854109071898083468) (lf 8523833435) (lf 110510650499205)) (node (lf 6509830175) (lf 53332555816989) (lf 3490065) (lf 6509830175)) (node (lf 97318390292645) (lf 15772442787) (lf 3391835) (lf 97318390292645)) (node (lf 1024059) (lf 1957999) (lf 123155772080156) (lf 1024059))) (node (node (lf 3288473609) (lf 132506252353737) (lf 14093884496544902529118) (lf 3288473609)) (node (lf 11476967587) (lf 139103322218709) (lf 3424553) (lf 11476967587)) (node (lf 11745452199) (lf 1071984270166999238) (lf 3506533) (lf 11745452199)) (node (lf 17114325167) (lf 1144046262788341934) (lf 1966192) (lf 17114325167))) (node (node (lf 117108525670533) (lf 1531274456545656852) (lf 141304224751857) (lf 117108525670533)) (node (lf 56628003282983) (lf 1576312652513886238) (lf 3350935) (lf 56628003282983)) (node (lf 62125695639569) (lf 1117024664621220008) (lf 3506545) (lf 62125695639569)) (node (lf 116561655931012) (lf 9445818464107209818288) (lf 138553901154406) (lf 116561655931012)))) (node (node (node (lf 11074183301) (lf 1925339) (lf 25233924214) (lf 11074183301)) (node (lf 121506572230805) (lf 136904298930377) (lf 3514795) (lf 121506572230805)) (node (lf 8560118009301034107016) (lf 9445746397716005191888) (lf 3260747) (lf 8560118009301034107016)) (node (lf 104465954128038) (lf 8389501005) (lf 3539325) (lf 104465954128038))) (node (node (lf 9887797121270329483268) (lf 62128917192781) (lf 8389501021) (lf 9887797121270329483268)) (node (lf 6509830173) (lf 53332555767837) (lf 3473689) (lf 6509830173)) (node (lf 1062946280693907620) (lf 195720318304292) (lf 3318163) (lf 1062946280693907620)) (node (lf 1423205655862673436) (lf 69826438324327) (lf 1376296) (lf 1423205655862673436))) (node (node (lf 10805715081) (lf 5704933395) (lf 14093884494345342271550) (lf 10805715081)) (node (lf 8338730055520019054755) (lf 139103322218653) (lf 3195179) (lf 8338730055520019054755)) (node (lf 16040583343) (lf 1071983720075411622) (lf 3359083) (lf 16040583343)) (node (lf 175926021586976) (lf 62129856716849) (lf 116560715481146) (lf 175926021586976))) (node (node (lf 18790744084) (lf 990909030104334484) (lf 1157564759124410608) (lf 18790744084)) (node (lf 11745435815) (lf 17114603743) (lf 3473729) (lf 11745435815)) (node (lf 132503030849709) (lf 16040960235) (lf 3252619) (lf 132503030849709)) (node (lf 21878325319) (lf 974947) (lf 138555109113976) (lf 21878325319))))) (node (node (node (node (lf 1327236) (lf 44535120437257) (lf 13651140118577370775602) (lf 1327236)) (node (lf 50031738707987) (lf 1827015) (lf 3187075) (lf 50031738707987)) (node (lf 1384489) (lf 53332690051105) (lf 3195205) (lf 1384489)) (node (lf 132503030800529) (lf 15772442795) (lf 3473785) (lf 132503030800529))) (node (node (lf 2751537157) (lf 6241755205) (lf 140754200232120) (lf 2751537157)) (node (lf 990879889489035404) (lf 14832853147) (lf 3195149) (lf 990879889489035404)) (node (lf 102815948431523) (lf 9445746396616225063072) (lf 3244369) (lf 102815948431523)) (node (lf 94905178124557991190806554) (lf 132507057873069) (lf 3473791) (lf 94905178124557991190806554))) (node (node (lf 95118293049477) (lf 62128917192721) (lf 16980476124) (lf 95118293049477)) (node (lf 123705863938193) (lf 123709890978005) (lf 3522845) (lf 123705863938193)) (node (lf 3288719399) (lf 13208400242012121219142) (lf 3473761) (lf 3288719399)) (node (lf 8523341871) (lf 132507192090855) (lf 123156845821996) (lf 8523341871))) (node (node (lf 14027202705) (lf 51132995624981) (lf 140754602934462) (lf 14027202705)) (node (lf 3020234789) (lf 9298167940976811344076) (lf 3359035) (lf 3020234789)) (node (lf 7583703087) (lf 136904835915945) (lf 3309935) (lf 7583703087)) (node (lf 5704884293) (lf 13577312605488510795824) (lf 131955623329876) (lf 5704884293)))) (node (node (node (lf 4630618117) (lf 8560262142083443769540) (lf 15168323762) (lf 4630618117)) (node (lf 14631010459) (lf 16711885013) (lf 3285391) (lf 14631010459)) (node (lf 1333091880732508196) (lf 1585320401457250336) (lf 3342663) (lf 1333091880732508196)) (node (lf 1378133375235407890) (lf 68727060930667) (lf 3219847) (lf 1378133375235407890))) (node (node (lf 4899282953) (lf 15906480325) (lf 8389615707) (lf 4899282953)) (node (lf 6375858207) (lf 1810525) (lf 3260687) (lf 6375858207)) (node (lf 1417261) (lf 811043) (lf 3473749) (lf 1417261)) (node (lf 102816283967642) (lf 132507057627309) (lf 1277980) (lf 102816283967642))) (node (node (lf 1425552) (lf 132506252353741) (lf 69826975227967) (lf 1425552)) (node (lf 2885984291) (lf 121510733455517) (lf 3309863) (lf 2885984291)) (node (lf 7449600047) (lf 128108608643271) (lf 3391845) (lf 7449600047)) (node (lf 12819325103) (lf 140203773452463) (lf 1736788) (lf 12819325103))) (node (node (lf 1946329093) (lf 1531274456545771540) (lf 141304359002337) (lf 1946329093)) (node (lf 95119098552453) (lf 69825498701915) (lf 3277117) (lf 95119098552453)) (node (lf 7583703085) (lf 132506789159081) (lf 3441009) (lf 7583703085)) (node (lf 117111478853765) (lf 141303419363505) (lf 139653010145376) (lf 117111478853765)))) (node (node (node (lf 11074084997) (lf 181426532859980) (lf 2039929) (lf 11074084997)) (node (lf 85837127537679366701088780) (lf 123709622493385) (lf 3416479) (lf 85837127537679366701088780)) (node (lf 8560118009301034123428) (lf 141302345490593) (lf 3162443) (lf 8560118009301034123428)) (node (lf 1515699) (lf 7584194637) (lf 3441021) (lf 1515699))) (node (node (lf 110512261111941) (lf 1712209) (lf 8523833403) (lf 110512261111941)) (node (lf 270365) (lf 68725718605909) (lf 3375385) (lf 270365)) (node (lf 130304007577771) (lf 128658297348258) (lf 3195229) (lf 130304007577771)) (node (lf 368669) (lf 69826572574827) (lf 131951865233436) (lf 368669))) (node (node (lf 5435957257) (lf 123709085524113) (lf 14093884496544902529086) (lf 5435957257)) (node (lf 15235063971) (lf 123709890928797) (lf 3457321) (lf 15235063971)) (node (lf 12819226795) (lf 1071984270166999206) (lf 3539301) (lf 12819226795)) (node (lf 516145) (lf 1144045712696983726) (lf 2031736) (lf 516145))) (node (node (lf 10470203524) (lf 990910679573217476) (lf 141304224751841) (lf 10470203524)) (node (lf 1324114368627269666) (lf 1576329145188302878) (lf 3375425) (lf 1324114368627269666)) (node (lf 7583703057) (lf 1925227) (lf 3539313) (lf 7583703057)) (node (lf 116561924366468) (lf 9445818464106941382832) (lf 139653412798566) (lf 116561924366468)))) (node (node (node (lf 13221666949) (lf 15705260236) (lf 25233924214) (lf 13221666949)) (node (lf 720662262378037388) (lf 1794139) (lf 3547567) (lf 720662262378037388)) (node (lf 1400875) (lf 8302034753247350751392) (lf 3293515) (lf 1400875)) (node (lf 16711622825) (lf 8389500973) (lf 3359103) (lf 16711622825))) (node (node (lf 86321394720901) (lf 53331750395921) (lf 1711436586065690716) (lf 86321394720901)) (node (lf 270353) (lf 68725987057741) (lf 3490073) (lf 270353)) (node (lf 1062946280693907596) (lf 195719646969892) (lf 3342687) (lf 1062946280693907596)) (node (lf 1564735) (lf 69826438324271) (lf 116559507521576) (lf 1564735))) (node (node (lf 11879456905) (lf 1745107) (lf 141304358887615) (lf 11879456905)) (node (lf 1351717) (lf 139103053717709) (lf 3260715) (lf 1351717)) (node (lf 8781505959783715651750) (lf 136905372803303) (lf 3391851) (lf 8781505959783715651750)) (node (lf 1613893) (lf 62129722499121) (lf 116561655005256) (lf 1613893))) (node (node (lf 18790645768) (lf 990910679573102740) (lf 1157564759124410592) (lf 18790645768)) (node (lf 15503532199) (lf 17114587355) (lf 3506497) (lf 15503532199)) (node (lf 132503030849705) (lf 15906726115) (lf 3375481) (lf 132503030849705)) (node (lf 15503794375) (lf 974931) (lf 139654620758136) (lf 15503794375))))) (node (node (node (node (lf 1409359877) (lf 1477220814650114056) (lf 1859795) (lf 1409359877)) (node (lf 10404224882845128286226) (lf 122060287918278) (lf 3195139) (lf 10404224882845128286226)) (node (lf 26940786663461) (lf 53332689952801) (lf 3227973) (lf 26940786663461)) (node (lf 1080961229026295952) (lf 1071986469458690218) (lf 3506553) (lf 1080961229026295952))) (node (node (lf 4899020805) (lf 14027432133) (lf 136904768684216) (lf 4899020805)) (node (lf 4228128799) (lf 14967070875) (lf 3162383) (lf 4228128799)) (node (lf 129205167038635) (lf 1859683) (lf 3342673) (lf 129205167038635)) (node (lf 102816351084699) (lf 139104127639725) (lf 3539327) (lf 102816351084699))) (node (node (lf 112711552966797) (lf 12396644407632368042000) (lf 140754468831452) (lf 112711552966797)) (node (lf 15033704592) (lf 139103322218715) (lf 3309861) (lf 15033704592)) (node (lf 7449485359) (lf 13208400242012121219110) (lf 3490145) (lf 7449485359)) (node (lf 8523341855) (lf 140203907735787) (lf 131952938975276) (lf 8523341855))) (node (node (lf 7674638256168252833928) (lf 46734814781461) (lf 140203706269886) (lf 7674638256168252833928)) (node (lf 2751766533) (lf 8265136760400524181660) (lf 3391803) (lf 2751766533)) (node (lf 3288703017) (lf 128108608430249) (lf 3342703) (lf 3288703017)) (node (lf 11953868503918762827780) (lf 1657386792661942320) (lf 138552693194836) (lf 11953868503918762827780)))) (node (node (node (lf 4630683653) (lf 7969930299079227113608) (lf 8523817079) (lf 4630683653)) (node (lf 1286173) (lf 15101272265) (lf 3293443) (lf 1286173)) (node (lf 1333091880732508168) (lf 1585320401323032608) (lf 3424585) (lf 1333091880732508168)) (node (lf 1532083) (lf 8389501035) (lf 3375485) (lf 1532083))) (node (node (lf 9740205152083120300036) (lf 13758931085) (lf 8389615675) (lf 9740205152083120300036)) (node (lf 1318945) (lf 53332555817045) (lf 3293455) (lf 1318945)) (node (lf 3288703013) (lf 15772475619) (lf 3539285) (lf 3288703013)) (node (lf 483373) (lf 139104127393965) (lf 102265050841116) (lf 483373))) (node (node (lf 1187857) (lf 123709085556881) (lf 69826975096895) (lf 1187857)) (node (lf 3422855203) (lf 139103053766813) (lf 3326247) (lf 3422855203)) (node (lf 12819243183) (lf 131407143526599) (lf 3424613) (lf 12819243183)) (node (lf 17114325179) (lf 1080995317913796782) (lf 1835104) (lf 17114325179))) (node (node (lf 5704491029) (lf 1531270608053633044) (lf 141304358969585) (lf 5704491029)) (node (lf 92370051022980) (lf 53332690034719) (lf 3326269) (lf 92370051022980)) (node (lf 3288670225) (lf 136904835670185) (lf 3457393) (lf 3288670225)) (node (lf 117111747289221) (lf 9445818464107210014896) (lf 131956831289446) (lf 117111747289221)))) (node (node (node (lf 13221568645) (lf 1794253) (lf 25233924214) (lf 13221568645)) (node (lf 88521223397525) (lf 136904298930389) (lf 3449251) (lf 88521223397525)) (node (lf 8560081976655523119240) (lf 141302345474257) (lf 3195211) (lf 8560081976655523119240)) (node (lf 1564857) (lf 7584194605) (lf 3473789) (lf 1564857))) (node (node (lf 92368641532036) (lf 53331750395977) (lf 8255266875) (lf 92368641532036)) (node (lf 6509830173) (lf 53332555767885) (lf 3408153) (lf 6509830173)) (node (lf 130303739125925) (lf 7315431461) (lf 3277149) (lf 130303739125925)) (node (lf 1024045) (lf 69826572574823) (lf 138548935098396) (lf 1024045))) (node (node (lf 5436219409) (lf 1728595) (lf 14093884496544902398014) (lf 5436219409)) (node (lf 11476983971) (lf 139103322218701) (lf 3506473) (lf 11476983971)) (node (lf 16040452267) (lf 1044962122311188646) (lf 3359079) (lf 16040452267)) (node (lf 516129) (lf 1974385) (lf 2064508) (lf 516129))) (node (node (lf 14228299908) (lf 990910679573217428) (lf 141304224686305) (lf 14228299908)) (node (lf 11342766243) (lf 15101321435) (lf 3408193) (lf 11342766243)) (node (lf 91882494582086001678942224) (lf 7449976939) (lf 3359091) (lf 91882494582086001678942224)) (node (lf 1630279) (lf 9445818463007429755056) (lf 136355548954736) (lf 1630279)))) (node (node (node (lf 13221798021) (lf 5436448837) (lf 3080313) (lf 13221798021)) (node (lf 990879889489084564) (lf 6376104027) (lf 3178761) (lf 990879889489084564)) (node (lf 10994520702001000833058) (lf 9445746397716005191840) (lf 3342667) (lf 10994520702001000833058)) (node (lf 16644513960) (lf 7315497005) (lf 3383707) (lf 16644513960))) (node (node (lf 95117487743109) (lf 62128917192777) (lf 140754468831452) (lf 95117487743109)) (node (lf 6509830161) (lf 68725718556749) (lf 3522841) (lf 6509830161)) (node (lf 1062944631225090188) (lf 1603340847549022244) (lf 3375457) (lf 1062944631225090188)) (node (lf 4228341807) (lf 69826438291503) (lf 1409068) (lf 4228341807))) (node (node (lf 14026940553) (lf 14698586323) (lf 141304358756543) (lf 14026940553)) (node (lf 24741763391523) (lf 121510330736797) (lf 3178801) (lf 24741763391523)) (node (lf 1450033) (lf 132506789404873) (lf 3309933) (lf 1450033)) (node (lf 46734412161093) (lf 1657386792662171728) (lf 131954818023496) (lf 46734412161093))) (node (node (lf 18790744072) (lf 1827033) (lf 1157564759124345056) (lf 18790744072)) (node (lf 15503515811) (lf 139653010940122) (lf 3522881) (lf 15503515811)) (node (lf 97318390276241) (lf 15906726059) (lf 3408249) (lf 97318390276241)) (node (lf 15436677319) (lf 1007715) (lf 139654889193596) (lf 15436677319))))))
set_option maxRecDepth 524288 in
private def p2292643 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x16760b884690bb2174420983b7086a070c22a859d0e1115460b884750b9e1c342cf85cb06c61542386c4690e12070c2ec459f89fa151c27c850f0972167a2a8c17108d211d414981fd0b9e176406081c303b613e427d84d30a221ad42a8470b83320d5a384c47503b603042e7455187c20fa41d982350aa11c1e0f1833c8e0b1244381c2af056e147a380c3b307c11bfe11a83208dfb090411b86ee8df70ed428e46f985260d8c21346f788260edc22a46f58a1e15b2379c0d508191bc61d584468ddf0bb417886308ddb00a405f80808dd700b408846e98b8e1a061d4821c8cc7096c13645c1872e1a7a2a6c02d02e215322d7c23b0c61163628785470b19167e060858c8b27101c143458d805a08fc347820b04d20c3a2c5c1fd041d160e01686808af714e417941fb896207ea2bcc16d07d115c62b885ab035e16ba2b8c1b1036a17022b7c4730abb0d74210455b81ca04422acc165071a18c22a4c3cb065e0e1a29dc193000914d60c781cf035114ce01880668a63064c0d644f3827a0e9410e449189e61242277c4f309dd133e27984ce894713cc25142158a760852024c53b0091000629d8000899715ec265450b8af6142a28ec58d0cc5121e2c684868a13163429a45058b1a1412275c58d09d512962c684a4894f162c25345018b16142226cc50109b1143e2c1850e880b164c20244af8b2612ba255c5930955139e2c984e680b3152402c45138a92144a288c5710add138e2b88558896715c428843798b3e0de2150c59f054110162bc840486f3156c1bc44af8aba0de2150c531054112ae29982a0842b147410a418d89c6063202cc4b300b101262578048894f129c024448f89560122000c48f0001124624880008cd3063c3344661831e1982361c1570d851b9e1db86e586520d1a1a9c1fd06a512b62568048890f121c0004649857215da272c59f09c9018603086488b23067c0cd45778b2210f22b0c59f0aed145e09281a8878308541e085170b1a1582371c40706a91b86311857c8dbf0bac14346dd8546119236dc18f024e06a2303c4290a2a181c21e46d982f21b5e0bf804c8dab060c0bd804c81a7010406946d388aa10f41d9838907e51b46133826a8d9f0f2c231456387660f9a256c56309591b3615281aa84cf100c133833c87eb0fd41fb823106f70dec10e45f5881e17d2365c1dd04191b260e9804c8d8f063c0d546c5847e0fa2361c38302511b06075812502711afe09280da8d7b165421e46bb8852115a283c57b0a0d16062c085830ad91ae6198840c8a3f147c10a46b7884e10941b4847e8d6b0e24222460584ba0a2c13b4209848208222c8c5910c0a106a359c38307e11ac611f841f092f125c2c046af8a860c3a2a8c21306b2008c2a846ad880209b2326c29108491546078810e89bf137c02444bf887a19342a844b98b0612e224ec49d097d1aae1468276895312a402446a980d21a12353c32906891a961b184208c9f011c09f44d58c9e1352351c0f103351a6602485210b16129a349c36f0526109a323c4170c8e19d2269c58309a51a2e0378692897b18ac187449b897a043c24d84d68bdb11d42f6448b8222076c24584d28a9b08fc060820b03b614a6245850e8a3308fc18744998a32085224ac529092a15fc2a6852d09321544345833c8a9b09bc1fe84168a5314a42a686988d43190c268469f83c60d0234ec0c100f51a6e15d86948d330cf4201826e8d2f0a4c210469583c609ca349c0b70d1d1a4614884208d1f00b4040468d86761a2e1fd841c8beb10442fa468986da0fda28dc3af088d03de07b819a891b0854246851a8d0f011c0a04685883e1a0e03d85870a9212f2340c23f041119f6165867c89e30a9404641cb8092072c256856309e119fe030804c8cfb097c13d467b8822106a33cc2f704c20a1a33bc25f04e905f60be804c8a2b103c20c4485890a145410a467586520cea339c175048a0fa2338c37b07a2056c0ab81a88cdf101c1ab466d80a601440ed445b854e0bfa22cc45b07f211620acc15902a20462295c5830a5519ae23b86408cd30134330c1230cc1199e1db83de8ccb19141f446638a2e0852330c1cd0351197e23682fb85f6119232ec1250359196e170825d04ed19661b484208caf188c2c7465588d21082329c38907e1046e0c0811a8ca308b4115843e8c9f12642c2464d8ae2165a325c329067919260a7804c898b127426246478c0a1532322c56b0c87164c2a646418756110231fc2130422089c0fa4497861e125c2a1463d8832183e30781da8c7707f41ab4639857609ca260c58d0981189e18786270a51136e2c684da8a9f160c2a744dd8ac6137231bc4f9092e12e403d46358c4614fa319c333081918c602482150952163428b462f851a1092316c1dd04f118ae27e85478a92151a314c5910c4f164c2a046258c2615aa30dc6230ad1167630d859c8c47167c2ce46218b06160230fc25d0819187614684268c37167c27a461984ba0a1a2bbc5770809185e024802f094e162c24f461580820502258c50d0927012424984b081a7050409e80d30255184e2c985908aaf167c2ab461186d6108a307c5810917160c27c44898002122c244460d8ae2154227fc49d09fd182e2c985288c13000410a84890af61462303c5910c0b164c2bf44df894e162c26f4603818a0132300c1e304d5) (q (ReplayFast.packedGroup 6 0xedc2c785570dc91ede2d783db06f11df6060868e8c530be423243ed811a06b21a7c77d01fa0d941a786290f6e0fb408c415986ca109c140877d01fa1ee408c815907da03f43c8862988120cbc0cd845d07a10a0607e82810c511ee61b2842705021ede07e83650c520d5c2048331033600140ad803100991ed61b284268f57097414482d30e9d095e1b387aa8243095c200812105551ece356843c880709bc201833885670acc176830a8abf0cac2af44d58122024c187441d821a135420e46838d06106a0a2c147028a0d1a3d8c2e3075211123d7c3c5065e0d4a3d6c1810d0d1eae0fe83588f470a2c30c405380a601541f4405180aa0144186477182be04623a4c18107dd1aae12e86aa86df0d941b781fe8ab30dac3d1439982ea0e642ac4173817e05cc3b843f581820c8e15c830a80b70a6c23c8253041a084c00b803700b601743a4832305460fd231ac4570c6a0c2a304c38f01c218223d4c4790d21186e30d84548f4f01ac03884868deb0fa437a820a8f4b1bdc1db861a8f4711bc2114611833a18423d0c19d0ef91e7e0e281c70c611e761dc83b50c61199e11f86668c530d941ac44b38966082a136c26d0a810c2621e862906111e6e20983b70d4d15de1fd83ff0aed1e660ee83388f2f08fc186479587b616bc21884548f27076c3ab83e48f230a041ab478988621e223c7c1c502ca076a3c6c5e5023d1e2e12e82748f1310cc318478789fe1db23c2c4a909d606ea089c02302be044a3c1c2cb04ed1e0621984528b5f09142d7433f88060cfa3bfc55706891df61b284228ef7118423182eb037a0c34315c62b03b51a5e1b786968ef308fc1f34777872e0f823bac2cb08851a9614c86a484db182c1364773847e00b43b8c3e90edf15d424e807e8edb03040ed476b805a01fa3b4c3d906751d9e14b84248ecb0bac3aa47638eae0f8225dc0c102e200b411f8081097612e428884f90a860f9c0ed845106191d8600e80048ebf11a4231475d85a611d4221475b82e21baa3acc1b30b911d5e28884fa8eab0a3430c418582a606123a9c0050a2f064c28b418581ae04a20bec18502f91d4623c842106ba0da40ff44b1833a1932161c0e1058503ce1a3834501e612c40fc474f84ea09dc3a6c01d03e101b6012806d01011d161c887448e97079c28284a081a70f1c069439d873a1c423a4c47904a60a6c19244b3896614b23a3c5cb06c617423a2c32b0e211d0e0228004880b062419684048297052c0a3810c8783051c1e0473d86560ce239dc3c708c11cd6351810c8abf126419684888a17126428581f886ab0cc407f8354842b08542af43bd877a115234cc2eb0706119a2f4c2bf073210f22f2c32d0e7900e601c85ba8bb700ac0404551817a123a29cc02501ce0442284c06f0d09032e08880cb021d042e085807e871703d408740398072175a161c39507160cdc28f849104b601ac137418b8d32091a042c3e107660e1a01cc55100720214221412185d6115a042c5db088a02140d785c2810b0b0c2f48389025a0eac2f2840f083215f431181c90b0a14442bf86430b12136427f84e5086a10540e18171090218f439a845707d21c6c18080b1094e148404286eb0682087c1234085895a14e425484db091e10d407380e1091204840c581a5010a0bca161c46d08d6178c2f2817101821cec20f81af036215ec2c385850b8606f40df85470a2211141c483af074e19cc1f483e1095208ec1d9850908ce0bac18582c3053a087201cc03908851d061d7821c8e7f0e9c10e40398072172239ec0e106751bee01480bd010102e605c830e82870fa437d8245095103260a180c88e770704059857a8e73051c22a4737855e0c2a398c221043e09ca307c49d00f515ee0b885378c1e107a160c5430c42107a0b1c16307ce0fa40a583370219089620d8589093a1a720a1c26d044a09ba064c48d0a6e0b0202cc29f0af500e62a881430e6201a4037806b00e217642d6846d08d6173c2e980c102e2107c2c48587035e13fc05285bf03b600e402281bf0382016425480c9090d1cc62ec846d0b9e030434241438aa2103c20d858909fe15f43118435038606c40d784570b5a16fc39a873100d201ac03880a5008201140648487028602c417881db0b9e05c423b85d2828712a40a1804c819303240024731881e106c2c484ff03861cd424e87330e611cd60b780bd03b51cce058807a8e63103c20d857f0c1610d42be86230386115c14f8589093a1a742e784770ba607242bdc4ad0af50a7e12c829f04d91cbe014872d817e01fa395c06b00e2099c24342a184b20abc17682a08153029c054845680b300a40b9824500b1099e0c480e1065a099c2b046fb87d20f8411d86fa839310d40e483b908a915462a885ba8e53070c22b472783861c222a8c5510bad1c961b486968aa315442ea4723876e104c229407780ee0292390c30d07b6116238fc38b06560cea38ec259055e09b238dc3b50e330e2c1f044d78a8e135a38bc06f0d39186e30d83e08aa315442e6471589ea188c22c4713838a071c247468b80de0aec34584b70c161a522a8c55108851c46072833a8b67030405a85b28e1f06bc2df459f82e203042cf81da8aa311cc2e985510b91163611f83e70aea15b42b9849d0b19191632283e08e1b0bfc143459d80de0aec13645518aa21672384c4350ded) (ReplayFast.packedGroup 6 0x5e1fe81dd002e09ac109852b046a1aba07fc33101fd163606085bb0ba61f842cf844d0b190a16142846685cb0bf4233422b84560b922e2c3610e9116e62d486510b710d5e39f85c481ff03fc1ab470b82e21de2300c3fd0c010e561b2829107290f061bb83c08e0f0fec383464f84ba193a36fc3af05c6111235fc46d08c105fe0bf83af0c291aae235844288bb098c203845c8c77022c31d46a1859e110a348c25d05161f720f6c1ed0009191616f86448d1b133407a43c98d92118c1e4804c8ce319442214665859e0872328c2cf0e7d17fe034807a8bdb19442f685fe8ca311a423885ea8c9f0b84222827704ea0ebc0f8464580e607bc13e463d8d9a087231dc6db043918ce0768117002e187e009827c84ef09d400e82768bef09d413b86510e990d3e07e819d05020d943e5834f0f210f461e881fd0e15131e23a82d3098e09d22fac18f0819098613082aa8be70fec1cb87108bcf0d74348459183fa016a29dc3b30ec5131e3d5822d088d12fe00e820e878b1f24355432f865e0f12110c30b04420c3222ec5e70b6e0b3616f82cd0439101e16582dd04390f4e24e84ff033606f403f81db00461dc21e8c331080e07f414586190e1a0a8c3db4395833a109a1aac35503b5024e049830e870f0ab422243738016185a05cc24501710d6e004861681d3000426380e881270ab435a40918126024418543558eae0f9a190c3950a3d0c1e3d384a883e70b6c22341878b260d6a0a8c0ed0281053e33a86430afe19ea08ac19d022904f6015820a826f0f8409b83de810b11d42854061847e199202ec061024a193c042807707a20172075c5d10bb20e4c06dc6450ce901de36a83ad0279017632781250a6a01dc02e40d5815e076a03bc0d501ba174c09c815f00ed03562fb85d2810b000c29d81250c9e087428b8333010a04f41c386d5029e01840a84085800614ec10e83a50ba6193c2f985bb00ba049428b81bd02e2018429a80778ba21e942ec4061824a01dc36a8193066203fc06d80dd0a6a03e402e84390ba616ec2ec839300c21754183859080ef064c092853501f2026c001853b0c9e04f4279808500ee0dcc3388354810b000c29d812503260cc407f864f09e604f429a81fd0ce20d6a03bc125027a064c19880ff01b6037407c85d300ee16ea030c09b01ba03540308077871201dc2e685cb00cb1a7c2aa84d90eb5018604d80030a76049432780eb01aa037402e813d02be1b5429a85d3072617342ec842900c2053c0c3806500ee17341c980030b9607cc34f821d0a9e15b40424061824a14d40af834301d6037436d806106aa0d8c3a386a10de507ce2e6839303e6172c119869f055a12fa02ec64f024a000c29d87c3000614ec190805c87a306f428b41f58aae188c3cd872303ee1b7a0a8c53507a501de1b1863a80bb01742eb406182a20f4202ec5d3024a193c09e81930352018404d800300ee0494327813d027e03ac0c981a9029e061c032805d037a035404d80030a760b6c17181f5043a0e1c220845d09020f4c2c585bb0b9617342cf85ce8b170a4c2c543218e82175a183c1bd0892103c23d868d0c0e05c431e856d0b460ab41f480af0d7608d418382eb0642173a04dc19301360cc430f40f981f21afa2f9c6d90d81026e04d85168bdf037419d409b8c9e18cc001853b024a026c2f9813d027213cc1c480dd0bdd17ce319815f0fbe174c0de85d70ba21e942f8c1cf0bb117be0de81cf0be217d42f786470be517be2fa85f70c8e17ba2fbc5d10fc617622f8c5fd0be217dc2fd87e388521bdc2d086430f751f862e981710b751f7e092864f000614ec3e1c6d509e51bce2e586eb0b75026e12e828d0135193e02086688c67000c29d82e10e821112279c13d075a13ca04dc0030a76064c04d87dd0c660872298c5d30dee174204dc12500061f0c3278275013614c2327c1250326000c0f8822d0de6193a3eec1e905be09d213cc1ed00e609e23edc4690cbb110411884428a77022c29d865c8cc701ac331468d8a9e18843464645876e1912285c2db08850d1628583448fb3078c2014141808a05023ebc621082d1ece30586130f651f5609181388fa7022c0d5437f86fe06a23e8c3a308811f3e020813c8d431a8434f46bf83260cc407586be878b049c1d283c5070d0aae04582aa8f9b0b2c21f4173805205ca140c365050105ce122817282430ff409047b7880e1d82140c19d05011eb61d687ac80b70da402d4159833a0562150c43305411ba63a086e88f5f0d7c3d74741874e1d02081c0d7020518b6239864087bb01a4316413787ba1eda099c19d0d25026627c81da811b0e9c2234015807e007c00a8133026e06ac03382330132023213fc28504fe083a278c4f10889142e176850a8d47063c35147cb831e03ec0e6819a8f9301cc002476184ea1d8413b44b3896609aa34dc7550e1a085c15186ab0e9a09d2313c0b70576189c037869a85030a0421347c78482030c18747c58852114a17dc1cf05f51f0e13c8277045607c208cc115002a04621c0c381081903de0c880f68f83104c1db83930f4a0f840de85690336155c07886e48c4b0e4c15c83e10c4a10f23dfc4730c210efe20981c5077e1152136c0bb057609b23d2c42907261e923dec0eb00091eee1c9867484db09b4185458f872610a42c747b988261b9a2c7c43d0826))) (q (ReplayFast.packedGroup 6 0x182c0ed827302ea167438e87e483330aec20e413d8b9e036c2dd811d0f7e174c06084d7056e0abc09e853f0a96150431184ff0c86076c3c781750c961e5417883ff0ed2116209ec0db0b7604741f585cf01b616ec08e87bf09ae0abc15b82ad0ba6030411f879705d60bc40f180610b7e06642e4843509e213d427c86230a1e04f43ca44f183b61e3c0b981750c621684321871e833311140cc86df0e7d135e04785d3018210e420e853f0a96150431184ff0c86076c0ba84950402050c0d0816b05e2116431a83d90f85125634a85ca883b0304204c51907d706741a2416b8182076c3c7816d0f0904762e780c10baa14542c385470e6e1614288858909fe15f4311857f01b605ac2e9878f0f2605cc0de81c3038e17240c781a9023a0d4c1568445071219cc3c14353838e030428a858909fe1e3c2c38547093a0c3c358824500fe01ec003861682e7076c0ba872082d7173c2ea85150b0e151c2bf860b0b12127406d80c107ae05ac2d6806f057618e4040800b0fbd05ae2e785d50a2a161c2a3858909fe15f431180db0b7603040b985cb02d606f40e185c9031e06a40d5845b02fa0ab413083a3088905f60be836d061e08d413083a30d6505ae2dd85cb02d60ab41a9870d0d5d0d4e1b685d50cea110c22287b10e1a17441d183eb043a095c1a9808b030a10240d6416b8b9e175439b843901660c2c175816b0ba21ebc13085c9086a06bc061426183321ec410e4199859e09820b9c5cf0baa14542bf86430d2a078c19e8495065a0cac038806b0e09050e2e585d30b9210d40e187090526115429884570e8e0ecc0fe835305d6164a06dc41d020a173c06081430b5a0aec0b987e10ba6135c18181bd038617240c781ab08b60a4c06d836303fa1be414381990cdd036e0c781ab0ba2036c1c484f0860703cc2e7417388e61a2c39285ca8287107408285cf08961f842e986cb055a0adc1578303037a070c0e381c50b9211140c78389035204740b981430f0615aa181c5d3020a1f84060876d0b3e13d427c85cb0c46134c31d85d10e8e07f408680f106b20ecc1aa830308b11b2e2e780c1020a107422584d70402174c3f080f3037a070c2e4818f0356137c0d4845b0b7e0e5c06d85d10e8e1be4361c29303fa03fc14381990d861b8a26bc5d30fc2172c37984d70a3103ce2e981050fc203043b6859f09ea13dc27e85cb0c46182c2a38737061e0c2c11a823b048a03cc3ca85d10e8e100414981fd0d9609aa20ec5cf0baa107438bc41b0b12127438b46a380de01ea20ec5cf0182175420d85870a8e1cdc2c285110b1213fc082819f083a0ab435187e10ba612040ed878f088e071c1c481428d4704140cf86a303b606f40e185c9031e06a4386844503360e8c0c246a382ce1c342df441d8836162427f810501821cac3f081db037a070c20e86a30b911cae06085ad0b121274082872b037a070c2e4818f03561ec43b8808b043a01fc3d7802d0b951cae2c385470166162427f84390eda015c0b38161095a12a427681bb086a15fc3218589093a15f4395869c87530ea42234675883615fc32186b50ce91f9620081e50f291f8e19b82728d8f022c36347df84e60c3c04080550e620814124802f0946149a3eec795005e10c43eac485093d1e5622a879508ad1f0e1ff833a8f6f05dc027804c80a3014403f46cd8cd2060c30a463f8046045a012c025010118ee079863e85cf1974173413b874e049c09d42e78d9a0b9a190c49302861c6c19044df8dbe063c31d81aa82ef137c0bb4793856e08ec18746478f3a192c323816506061e4a390c78f03b6192c17887208f2b0bc43ce47838f1218c43ce832b095d0ebe1d78444813f022c04f80a30082031a061c0c308a9044e040811303b51d6e21982ed0eb6115a39ac1bd03aa1cd2349c25f0f05109e213825d0d261d5417f821705961d3a3a4c595067f153c295833f04d5109e1b784268af30e5c11f8578868b1a4c2e540b385e202ca061c1db061e051c1a240578186076c02b830e8c8b03b408b4061872e05b403085c082f305e43ea409b8136102c12f800503521914093821c8e2b08b41d841f18b5a02ec0f881da8ccb064c206421584460852325c79d0f121152323c45908ae10cc3ce40f3876e05c417881db06aa13d411f82450476155c31180f307fe1de231fc171076e1c540ed44e18ba215bc2e9444b88e60e863d884430cca11021a2c05700921e54270817682d70ca4176841b0afe190c2c484ff0afa188c2ab864b03c607941a284550dee1de41dd83a1018605ac0ed43458862112c1a2401f8c7e007c108462b80aa0c3a1d0c6470c96079410ac21507410a960b8862b0f2d07c63a4862d0fc1006600c81f08457087c135409f8116027a04ec045014a027401082a504550e1e1c3830a82370dac08d4331884a0cc421347ab809e19a21cec3290739101e20385b08e6f0bb439b442386d6108a3cdc1b10b591e462a385868ef311541df83bb0ddd1ca621a87288ccb0e8c3324771831e06a40cd810382a6040a3b1c6bb0eb7075c185474d836217223a4c5bf0e4706d42d6409f859e027a110c30b04420abc28e471188621262387c48f0e2605840ed470d888611141d584808da3175c0db85be8d5f1c3c2e4469583c6190c30586d10d2902ce059830a8ca31d642eb442388e6108a198c35d08fd) (q (ReplayFast.packedGroup 6 0x20c08281c7038a16fc26f862d0b5a174c3f0806f007614fc2a585450542127428886ed064100ee03782bb038e071406087370f260c3c12285af0952129401d85750e3502ce20d858909fe03cc059411b818213ba079c0c1025e076a06dc5870a8e15fc305862504560c3a059c0c10b0e151c39b858909fe076c24e857d0c46020433680b305760adc1de817308ae0bc420e40b38afe182c3568624810f030425e813d0f1e129c24f81db0c6a0bb4043853f0a961504311849d0c16115404081df04e5021e06084bd027a1e3c28c879302e6169c24e835b010101b606083530fbd015e21482b9018202cc0db80570baa036c20d405780da015c0ce85ba80af02cc15c805501e60f5c15c8429018218d417880e701c2021c24884890a4e015c014802d0e1e13dc27e86130a8e10f4187839b049102ce03682b90872015406e81bd0386172405985d5033e06e436881050b5a0d4c19f85d2816701b402a819d0b760384073808709121c4c059854b093a1cba043c06b010d02ce1fa845105720304187873701c2039c0e281c703aa124400084890a1a1334389872f0f8e08f408d84b503f2157c3bf80f480db030415c84290872015406e806d0baa106c30381b90da215f42c38759036e16b4311854701661d6c187814101b7036c312414180ba0e240e284950ba61b540a0800480db112403685bb057210a406082230c6a0bb417884390da21d640dc85ad036e0d141ea84490182174c23f83990a3101b615c84290182088c31a82f100aa10e4224806d0b9600b402bc0e101ce030415c807f010e12e403584f90a86122402b870e8447070c2e4818f037a066c02a82230b7603f42e880f1057210e406e80870b1e01bc2e985ad0da20cfe0c786db0f5a1f4c10e4223838617240c781bd033603c40e381c503aa046e07080870f4e12a439780290935021e15c808681b70ae421480c10c6a181c28a857d0b12161c31184ff0a8e11543b68057061e0ddc0b082230ddd021e34e84b70c161f8c3d940558892036c02a83c080db0a4c35b402580e2009202ac5d7057201540de81c30b92063c08d806d033a066c07880fd0ba2163c30885d280db16ec19f81c3038a071c2eb82b9085203042a58541093a182c3098663087a06e41f7872f0bd20e34256806d0986021a19fc5d7067e174c3f0855a823701540e185c9038a071c0de85d7018211fc1f8819d0f9603dc1fb854b093a01fc01186d10236164e076800487ef0f5c060804d009e164a19fc1c3067e17221f8c5bb07ae070c2e481c5038e175c19f854b093a06e41f7c0c10e5e166219fc1c5038e03041eb85d70da21eac2c9416f824613ca02ac5d7057210a40608635036e0bb417885bf00aa05bc0828399061e08d419f862b0ba60dac0c083f70c6e0e2431380c28733175c214853f0a96150431184ff0c2611543b6843d0766057c1c483990ba60dac1f7416f8b760fc42eb82b901e60f5c21481b3018218d417881b90a7e152c31184ff08aa1db40a3816f0b310fc62eb82b901e610a40608635036e16fc178830f046a18ec36a863680ab175c15c81b90b5a19440db85bf08fe01541eac36b020a0f5c21480c10c6a0bc40ce87cb07aa14fc2a5862309fe11543b681470f6d0f563e5818f0302041421480c10c6a0bb418782350c92030c2d385a107a6184c07e843d07120fc41ea81270f9e19a202ac5bb07ae175c21482b9018218d40d982f10372194c2dd83d70bae10a415c80c10c6a0bc432b84f509f2188c25c84d308aa052c02a46578c7616ea329c54b09fe1db40b781610b31192621484f509ee188c3098455087a0ecc329463b8bae030415c83d70eda015c0b085928783036c23e83c080ab0ae402a4637885213d427b86230c261b4a315c4290c6a0bb425e83930f2a189e32b843c8c4b18d4176857d0b12161c31184ff0a8e030a02ac30f00aa164a2ccc2b9085212a426085930a7e150430586130cc610f4043839b071e0a8431845938926149c15c84290e6e0c3c19f863104920e3c0f1874908790cfe1cd833f0d79156e15c8429072610f4312859908a2151c1fa4495871a16ba1e0c5d70baa030421482b9083606cc32486d10afa16242bf85870b9206dc1c4862309fe151c3ad830f046a0f0408280c306a6174c0c083f706da1252061c0b301850f0606085d50bae106c2c385470afa188c3ad87630b12136427f84290b76067c1e0818f0e690f0618782230af6015c22a876d0ef20f02291c589016a127435140c981921ab228fc23f0c4d13be277813d89fa151c06084ab0279026606086ed02de12e404c44f18c6e076a277c4f909fa12e42a3862b010112f60ba8245097a076a0efc00b02e21e740ef802e89af10d431a82ed0f261e52255c2f1016618d42a084598c161ab209ec30f0e6e13d427b84f90c46182c25c808104e61ab4398813c80db1bbc318878906160964255854080771274262806d0076025209ec2050f2a04f2115c40104560ef202ac05500fd10761de873902ed0ef621a8431086606ec277851e867f087c111833e827b092429185210a3a129c21883bc823b059c2ad40db823a036c2dd85cf0f7e174c09e81bd038617240ce8345047e01841ffc6270b5901860ce834509be01842df413d8b9e036c2dd811d0f7e174c060813d0b5a01bc15d81990a7e152c2a0862309fe) (ReplayFast.packedGroup 6 0x15b40ed820707c202c41dc81fa802b085c00a40c98852032208dc3630d85044e1468426821708c42dc4019845e006202cc73300b1019603285d681d7096417940658ba610a403280eb036e038420d857d0b1215fc31184ff093a182c32186130d7611542f483b3076a0ee4079810900d601c429880fd020a095c2e581e307261a7c19c832d01d10426399829f0c6103ce05e817503b503ae0e185c900ca03840db81b9037a00042d685bf00ba075c2c986db031e1f4c10e804705b21a14034809502f2180a064c4310866032202cc45508ae0ee402c40c988020322070c0770ba9037e3eb85a281a311d4258407781a201da06dc0df0ba101de03b80da81bf11e43d04077800201dc23c861081b7174c32885d700ee067406d400981620022013c1e30d3e082c19c8403004e0cb403580e881b701dc00080db072a174206dc393085201dc1a1832901b61e9429881d90b4e16842d284ff093a190c30984e30f760ce421e86e701ba09a4078811281b707540c787c080ef01dc068c0cb0001028622180a10881033e16b851a819711d4061c50b0e4602ce2df844108861974050c3a7058e087203bc0770bad027e36a868680ef019403b835d0f52000203bc00100ca01dc02dc29b0ea2016a03bc1ff0002019423c81b90b5a06dc2df87590522193433c819700ed021e0dc85ac80ef1b6c10e824d05b2011c1928603024601da041c0b10aa101e6065838a80cb175c2e985bb010601e41c981b30b9210a40b8834300020c04368861b076a0ee404385e9087a0ad4050806501ce027a050c4850a4205c43d58631048e02c41f4875703b5021e0b8859b0b2a13fc2a781db0bca02c405e80490d1a021a04fc42902e2186c1dc83b5005a078c03286f501c208e4121809f087a0ad424c8631091202c4094409f8b36165427f850f03b6081c05881fa80f3020c1c981c30b92075c0db81c7038a10a40b8834300020c0436880290bd210f415a87ab011100a62cd8595010e12742a785e501ea132426687a7009200a403c40878b3616542cb84d90a56153c2888539021e17941f48029010e12a415f81e50f4e121c12d82708133180c050409580ba1d0c0524089838a071c25484db038605c43cf879d0e360cac2b4856b06f2190c3c640838bae16ec2e985d102e21e942148171076e11240eb8082810f00a4016818a810703ac1c9832907c215a42ba856b0aae127432186130dca0ce421e810904d2020202bc16d0eed015637b86e10cf500361168020801302f425440018b9e015402b80090baa021c000841b0b1213fc2be80c101e602cc037806b00e2036c07482b704ca033c06883bd0ac1000600485d50836162424e80c100f6112402a80dd00ae175c04385bb037a070c2e480090baa106c2c4849d098a15fc30585870a8e063c0d58083001a16b403685bf08b6030439b857d00d601c404482b704ca038c2af8489000206343888560811316ec0de81c30b92063c0d481c501820d4c185830f0ba605f42e586fd06ea0982036c18f03561b6c044400d818201bc15d80950c7200340364089811619a40bf821c810f00242ea841b0b12127427f80c100aa021c08581da810f015c00485d5083616240608717093a009402a81c3038a071c112806b0e5e1c4c254848909d6037c0dd40098182015c2eb8055007602642dd87bf0ba6021c07984f509f213f431184b90a8e1cdc3c98409055a1ad404480810012027c01583ea813f1e54323843105e212143cb849f005d0226038806b0182015c02a85d7007602642dd87bf0ba6021c07984fd0a8e102427d851102da027c12283e5076a022204fc07100d6030402b80550bae00ec04c85bb0f7e174c04380f309ea13f42a384090f261cdc31187950862022638180e30921021e02b85d7013216ec02a803b0f7e174c0608089013e172421a8087055e0adc06184f509f2188c25c81430bb61e52061c4350182076c0ba87950c1e169a043c0c10956021a04fc0890b7e015402b85d7007602642dd87bf0ba604f42d680c103421b7c04f82ad055e0adc2228389074e087404580c309ea13dc27c84fb0c46182c25c851102420204137800903c619cc3ee40c38182076c3c781bb077a05d4276879509ba12342d083b5065612bc066811e813f0304255811b097a05aa044c5bf00aa015c2eb803b013216ec3df85d3027a0304034806b00e2027c2e4843501120abc15b826501d2101427b85410b4205ca044c0c1097a022427a84fd0c46151c26b4089886a030431a82ed05e212f4035878f095213043d38089031203340d284e909ce151c2d080c2813f015402b85d7007602642dd87bf0ba604f42d686df02760ab422283a7013e087209dc0570bae015401d80990b761efc2e9813d0b5a1b7c06080dd027613f42a38408827716b406085d703b6057c09d821d059e027a09ec5bb018201bc15d81990956150422c80868133015c2eb8055007602642d681050182112c2e987e10eda13e427d83030972144401280e10e361c0c248812980d613c204cc105011e01bc15d81f1013204f201dc03b0b76067421185d3038617240c781bd033603f42e883b701ee1f2c0e381c5018206a4026804f068a124c11f8141025a05b409483e706ea15cc38185470a3105062dd819d0846174c11f85bf09be0ffa01dc0e5037a070c2e4818f0356)))) (q (q (ReplayFast.packedGroup 6 0x27a02ac05d0852000c207841b0afe184c2be862300021aec17586cd07120e941d6843d043a0ab404582ab0053102c00287d3035a01140aa8098804b06e42eb401788ee16b402a85be80071754012813300c2009402d8449002e000c2dd401780521be2001c05b004a005c02f806104ba0a6403685cf0006172421a85d302e21db427a86230a61000e12e818f081a000c1708691088a1d841be805d0761000e0c7806f066a000c06c80750d260fb2037c18f04360e141f6406d837a070c2e4818f081a02740d44061802e0094149806f0b99017e239872480b7005c3ae8060806f07a410e40178bae00941498037002e09743ac81b90da216b402e82790009005e01282930b9a002403b85d308260da42e785d101820ae43ac81b90da207f42d6805d000a005c10880330cd100de012829300c2016c01b81b90da2174c3f085d10b5a01b43d2403785260d8c35281fd006e03fc0f640378422083402f8037062e187a03ec3b700ad018601285cd001201dc2e984130ba2036c2c840258baa0094224806100fa0344044407d80c2020c012406f801201f403b40618b760094224806f016602c4146856f03fe0182058c0b300de00942e584730c5a110c22083a30162173c225868b0b5902c61d085c3036a101a03ec41309c101be03e80250166174c05885cb051a01bc32d80690976173a037c5b302e2076c27e85470b9e01bc3cb81f70ec902c605885d3005a00240b885e30eda030411f854d09f6122c152835503c20cdc28882f105da19cc3ce40b381960092058c5dd0012177a03ec02503861724224807d01060a3412e84c70113067408940838b9a067400484230ba501f62e581bd0892020c146825d098e02c4239808904ba0a3422485bb0b9e174c2d68061047e12ec0fb84d500fa150a044c25d05c2193c3b0844501121e2a058c28d04ba131c210818f00c210341a681fe811319941998714810717340c780090ba611cc225844301860b9a012c0250ba901b60de81c30b92026c0364025804a175a03ec02d0972143c3be83dd040d01e600c827c80db0174036406f82e2160c294876c804b06cc2e481b9004a1124146825d0da216b402e806d00c207fc198819700ba0f1436d82cc80db0b543b04061851a097434d402580c200942e685d70b96173c004807703c60ae406085d307fa104c135836b0ba21d6429780fd033a063c1e94059840601fa012c06100b20fec1fe85cd0bae172c2dd85cf005a078c15c80c10c0212cc297852d0a5608dc24e860d0a861df4012870706721cdc035860880c3018423c80590826179c2e840618b9a00242e9405980ee173202ac3ab03e500f60c785c8807309742fb402986c60f4200fc4cf0acd002601e80290b9210d4030840f083600042be85890afe0c0431184ff0392115c07981b100b2007c058800909261e9c29e80eb0809007e13183d7003e10e4014803d00c2103c20d858909fe00042e481b10b5a0b6c01c8105086a15f431184550766115c2c385130afe190c30580550ba2076c0b683d907b6009c2e582eb01fa020a01cc7e101aa00e2030c03d0baa01dc20985d100c20e540ce80fd07d60d9414085cf047e0ecc060835502be05b408a81190f7a16fa030c5d500ee104c2e883fb007a0f5c3f085bb00c2173c060858d0eda1d1c2e584f709f213ec27e829303fa182c32184b909a614442a3807880c31754065801e807b00a401dc1c30b9100a600f806f0076103c20d80010b1215fc2c284ff0c861444014805900d201ac03885ad05b600f42df80950cc2180a01ec0f302da1ad40ed80b100ae0ee4247848901c60cb419d4029837a01bc00f85ad005200f42df805d0b2601b201ec029020a00ec00f840f000201bc2d682db038a071c20d85850a2215fc321860b0b1212740b686b500ae0fa41d983b70ba203f403e82570b96170412180e3060d00a601d801f081e000403785ad05b606f40c781a9038a106c2c484d9093a15f42ab841507ae067c3f085bb033603c4081815301ae043c3dc8603009a00140148023007a172c052828f03fa095425f403b81c2104c2ea85d1007606741a787b48077038400f806f0b5a175404285cf0182104c2e8803b07ae1f842dd858d03b6172c27b86f90c86065c2f984df0b7d00ee037801f07ae11240de80e1082617542d685d109be063c0d481ab010a116c2e7803b00c216342e5811b0df101be05a806f016602242ea8077082605642e8408980de02d404480b3881e1a0a044c01f0baa01dc2dd8089036a173c23a80b280b3103c20d858909fe03cc2be86230afe182c24e80010602032402c407d8d0a01f420187d9017a0dca04ec38501b20cd203cc0250f261cdc38d851d099201e419c82c3067901e60ee8211041a008c11a816300f102261fe817100de1674136852f089e1e1a041c1fd051e061a014c02d00fe01e42658082803f0f5c22480650826103c2ea85d1003e16ec3d0839508fd007e32883d700ca175c0dc85ad005206dc2df805d0826174420785d504c60e4c04487470b960a4c0fe80050cd200cc109801f04220954031801d013902260b8841307f600b408f4029838a071c1eb8065089a05c42eb841307f60fe41c9855b036e0f840eb85750ad600a424e86430bd210f419c82b504d21bec044411f83c60ce437a85550aa6153c12184ff0a26) (q (ReplayFast.packedGroup 6 0x11b416d80cf002e02342238389043a107c2c0803c8013010c3578013002a00d402f85c90b9e002420f858909fe076c0b285870a8e1e4c07985850a22144c2bf86430c1612742bd86df004e019422282ad059e0c2c10e837500aa01c403f802f0c2e1284177851c80cb107c2c385470f261614288857f0c86162424e857d09ca04b41c483a7043a0a74342806b00e2157c19c833b04d203a4185830f031203341ed8065015601fc0d2802f086e1f52032c137086e18c202fc6af08da0b6c067808d088e0e2410e841f05f218a42c286bf03a614441d986030dfe0f7a01ac0130086005c35780150ba611ac37882ad05c60b3c1608034802f1abc096808f002d01561ba83a702120e1a021c0430182073c009865f0b9d010e00a80430a1216b2021c1cf031e005400480430af60154006c00d0b7501560048015008601542df40438026073c02185d280ab05b429b40358b9e087418582eb0e75004e0098015010e01942db401380261942019c12f02620cea009c01500121b4402e80130b9e030401985bb0af601542e9403380da1b42009c5d7039e004a00ac05f00ea00542ea846908820e2422187db006600242e48571035e06c431683a7006a16a42da821d0b6605c415181db0a76118203ac0150baa11a422182cf010a023c2208389055a1f6c019800900be17240d7810b06ae0304037817103b613ec27e85110a8e0c2c175870108c101be3a086e90746171a02fc01500be1752033c1cf0db9017e234804e806700542ea803308d21a5c06185cf0b9616b40da85bf0c5a147c2e94033802a17542348697002a17542348443059e11043ed873f002a17542348443059e021422585cf00be172c2df85d3018208fc0b6877a802b019c32886d1004a00cc2fd85b700de16ec03a818f039e198433487d30db61d4c00a821c80eb00042fc80090bc2167c2f585ed05f501be3688651004a16dc036c18f039e003633487d30db61d4c0d5800d043900ce32880250da2019c00485d50ba616b402e818f039e198433480130db61f4c0d585cf043a001400685bb0b3e172c00ac24b03d600cc00a40678ca2009436885ad00ba01560c781cf0a6a19a436d87d300a9008601880ed0041018602686c9079a118a027c1cf00c100f616d82f90c521afc0e983b30c061bfc1f140278182146411f8579055a1ad4013403588da16ac3ed80a08013002400085d8802b0a4c2c5820f079e0a12006c015012e0032004c03500121e6c01e4009837a002432f85cf03ae075403685d500de06840d181bf03821abc033804e80df00f401a406d88d21a840364035837a002403785d5006a16b4032c523083d00d60de800900de17540eb81d5006a068c0df81c100c9019e23583c90756060c231804b01a501960d086af0cbe173c021804f8ba6107c2c385850a8e14443c98067009e0a74172863107661c62027c0010cbe173c20f85850a22161c2a38067092614f425487930afe190c3058589093a15f436f821d06ea0e9c1108703088a042402780750f4e152413384110ba100d60de800900de075c0ea85c90fa606a42ea865f0b9e010c2e9841f0b0e16142a3851100ea11141c4837f07c20fa410e83b3046a08fc36f822d08ce172c0c280650336001413f8035033d01d615682e306161a6410e406f88d20182036c05f0ebd019e12280930ce501960d480d905061032004c0090bad017e23487db00bd018623184430dba197402fc37b0881016e1c18157079d013e358830b05ea1c7403f80710c2d010e23587b10d56118c36e83c704390076072810c8013000400485d8802b010c36c8151045214ca004c1b3003a002402d85d30b9e0ae40608439037a17240c781b90da214d40d586db0cc2145c2d6808b043a0134002801506460c3c28c82eb046a172c23381eb0066162c1e74015837216b42e481bd031e06ac21c86d10cc20134027808b0db608740208517000a0304000854b0a8a1274288805f0396053434e8069001a16ec38585cb049607ac0198014801b0104018800c80bf1b442e481bd031e06ac330804d0082145c002808b0db60874014807f00d2008c00685bb005a172c12581eb002b0054010400d8db203b4006868680b706f4237846508c60f2417e83c7043a06cc12881bd087217240c781b90da214d42d6805d075a1b3400a8004801300742e78439037a175400481b3087206f42e4818f03721b4429a81ab0b5a1b6c334805d0116015610e8183000a09441d680150c2900a6053807a803b06f4009c43903721d6436885350b5a063c33086690db6017402087d30c06087400282d9049e025400e8013046604d4033401b8daa0fca004c48308ca0bac16083f48003000c20780010012006c0da80250ba619ac2df401b8006103c000800900aa006c001840f000200242e984770185006e00d8003081e000403285bb0da2000c207841b0afe184c2be86230bae16b4214805b07120e941d6843d043a0ab401482ab05d61aec0de86c68053022c02e802880b701740c081510009006e001840f0002002400d80558ca21abc0968017802e174a00dc003081e0004004801b0ba616b423b850a8037175c3688003081e019408280010b5a017402a80ef0036011402d82c905b2087409384f3030619a202dc0950146180c04586d502dd015602a81bd031e1b6c3e9821d075a) (ReplayFast.packedGroup 6 0x159c007811481871f4c2d640a5814a16b2058c2cf0b59021e06c8086812b035404a8103088502660cd80990099025606a8095043a030c1d4409581aa1f42006c00d0ba900d609f80b10129007e06c85ac803b05a41cb80e5006a053c2b683e1083e0e5c07285890afe1364321801d02961d142f2801f01e905462c285110afe190c0a84031800a04fc018804c82ab08b411882748037006c2df4143875e16fa06dc0db0b7d032606485be827f1b642df4031806216fa053c0a70b7d02ae05585be816702cc2df4021804216fa096c12d0d5d04f609686d0827318cc2df412589e616fa091c5170b7d048636085be823b1b6c2df41018cc216fa020c0410b7d00fe01f85be81f305ec2df40ed874e16fa022c0450b7d03a609285be81a304fc2df4047808e16fa067c3a50b7d032e1d685be817b0eac2df40b181da16fa050c1810b7d025e09185be812b04e42df40898892025a03bc6410b7d018e1d1868080c3035c222405d88221a9a02ac00d083e175201cc0ff02a900562df85ad00ba1f240f6827c801b10540ab80e9019e015420a80a1001a005400680550402105405080010842022401c8077016217340318463043a025403080e101f2042c0888086801b105405080e901a201542dd802d08de02f406585bf0002173421c81b30b92050c0e7800c81d30a3400b406381d2040403140cb81960472068c0d10b960a4c02a40d1802e056410085d702420344146813c81a308741e38463032e18ba00ac5bb0182174c3f080d10029048620a80030fb6176201cc1590bae080400080390b99033e20a80cf00aa05640ad85d3072610e420a80c1024202842dd87e10ee5033e067815682b71054237815682b3175c20a846902af000c2ec415584ba07d20a8c11507c1015620a80030bb201543a386550bae01dc0a841538f9216b20a8c5d70366172400085cd02a2175a0a1c0250b59015620a80030bb2015423485d70286073c00085cd02a306e42d6800d0da1050e20a80030bb20154234865080ab172c20a80030bb205442e981430fc201542eb8077072600042e685bb08c60ecc1f0856b0c8606e41ce85ad0b7e00343ac4077882a000c2ec81cf0eb10156212819700ee105400180010b9a10942ec825d032a015203bc415000600042e685cb0bb205440a9807702b6119417e8037043a0b743c54153882a000c21285d9032e1d7a0a8c46f0cb1050e20a80a082830e441cf851c81030bb43c0400f83ce003c0058080822b0ce439e83290785025e145809680b7016c0d44097812e045430c4107820e0f8209ec2cb04be17da09dc2cb0ced002600180090bf9018e03186c908c904de15687c701ad0346016876e8073034406b803882230314026405387c205340e5403d8a2a00d42c4857f0ada1364321839701ca05a4088834107d2014c00582050079036e0c08688817f02fc35d409f813e107a061c10301b6087203dc25d012e01ec061413585d6043612e810c8267079c098c507093104be3a5802e825714140f340e381c6042a094c2a90819027e3c8830a80f701ec07980cd0212025c04f80370419043e12e874e821b025c0614063821e018c08640df881e037c229412781ae110a090c30108fd047e180847c818f0c04063411b86020ba208cc3010901045618082fe82270c742e7410f863e173a086c31b0b9d042e19285ce82130bdc2e74103858e173a080c2c50b9d03fe14485ce81fb0c642e740f9849e173a07bc3130b9d03ce12985ce81df0c442e740eb862a173a074c2f90b9d038e12685ce81c30b442e740db85ae173a06cc2d50b9d031606285ce81af0b4c2e740d588ee173a069c46d0b9d034614b85ce819f11c42e740cd852a173a01ec21f03ce00f412340cb89a2190c1ce40a1820a002204dc3b3011a028203ac08500e9003604d800c805700ac10440c9824a01741f640a985e202a418540c385160a1a05fc40f0005016e1a1805a80c301842e840bd8aba174205ac3430ee102ce2e285d081631b3c2e840ab865e1742053c0f90ba1028612b85d0813f1ebc2e8409d8d72174204cc1010ba1025e0fe85d0812b0f342e8409387961742046c0fd0ba102261a18370810b0d842e8408386ce174203dc35f0ba101de1a183ce80eb0d642e8407186961742036c3510ba101ae1a181fe80a302fc0284011829e004419c40318062191200fc01f0785019e251856680cb10b4158843c80bf15dc19d40558702118a027c16d083e16041f4404b80561cb2021c42b071e10f201ec5070a4900560608014806b153c31085f3083100760b4801c804f012c0954013814e01fa004c027002600242ea80010b7a11a43ed844108860e9c165821c804f002400985d508d2009c0ce862e804f11a400080270b621d3423484410fb6110c1d380670439009e36f86710881002600485ba801b063c02e86db0ec20b7c31e40098baa005c009819d0ab20024146825d0c5e18741b7875505d6117c07b85d7068a173c2e98005047e0e4c13b81b9055a16b4184800d085e1722006c05d004e00d40068005012a03b402281790146069c33f8138806b01741668005024e03b4022813902f21b5a013c05d0f91005e00085cc802b08fc2b1877a802717543688469009e1aba004c4710ecd000600085d9008600243a685ac8013010c0098015001203042e781d90d5e))) (q (q (ReplayFast.packedGroup 6 0x33c00c80d0800b16ec0068013000e00cc00183930c0e06e40d982ad0b92006c0538153000a04040814005814a0114002401b800e103c20b857d085200e2006c5bb0ba600340038003001601ec194836d019a03cc003840f0026028404a802700aa15f42ab8623010e1944012801d037a047400d81f7069203c409c815f00090076003840f0852004c06c845707660bac089810301f6007200dc0cd0f4608340848036801b001c001800b0026174c0508095001a00840098085014203fc0468013003500860108007081e105c2be862300d603fc30c82eb02121aec01481bd0026009408e821d008e01e40908152805300ec003402180d603f40758618801b174c0058007001a000a00ec1cd0041003607f800d011a004c04280a100370274043813900090036003842900d60074003801301fe0974030828705d6042406f821d0766006c077800c803b001c0358013014210a400e4021812e057200ec013000e03fc12e828705d603dc08480df07660fcc00d8072802706dc005400d8f16089c087400b8066001a004c631095204ac39e4007800e06d40044007801a01040108009003a041400b8263005a174c1cb816d0182015402785890b0a08fc122823b09fe127428881db00ae053401880130052002c003815100ce00ba018c589093a0122016c017025e01f2010c13d001300840168021003a002400b802707ae03d43a685f1015a048c08081ab043a0a9c094815500b601c4036803080130104010801d006a0414004801702b603d4222802701820e24076841f043a15fc12f8643011e0ce40ee86a90cf900d608a865d0882110c07680b1043900b603b85d28043175c00085cd003a06e4328802702c601340378153015a087404481ef004100762dd802d0082003401a80e5003a00040608167036a173420f815b0b12127426c84430dd604bc0b985de806b00b40208035000217342e980bd025e1f3421f806300c900d6020800d005a107c2c485870b0a12742a38511000203042bd81710b9a03d404d8091036200d422283890ce6014a01ac1bd083e161c2a3857d0aae0ab416580350172087417581cb029605340a480930652044204dc02d000217340068041018203d42bd81bd004e056c222838901da035410e80c30b91018e16e8063043901be2f880c280cb110422180b100dd00b62dd85d70372010400680c1083e162424e81b7082a00042e6819f0ca2009c02680b50be202b40d5807f0116008c016821d0b96092c0f4827f0219017e20f857f0c2601943218589093a017c1a0833b057a0cac098800e811f0c9c206406181c2038a020c017011e175c0dc81b700810136030804c80e7032c10e404180021734013801f03661724030804d0082031405280730111023e06981268113058c002407982b2011c05240618286018203bc12f00ed018e10d8219011e0e8c21c8033025e110201ac0b7013d009e03c80270886063c2e48079000217340d8815a804f063c2e481b10322003404485d30136063c2e48079087200042e6815b088a00cc1c480ed01a603542dd8005008a018c06380270069022604d818f0b9201e400085cd017a06c4044409b831e04b203cc18f0ca1018e039845d0149018604b81a8807b01e405240338bae005c01e8061013602f403180330259026e2e58003012a103c20c85870a8e022405d82b3036a1d340018095081e10642c385470b1213fc2be8557082a059407a82ad059604dc1858141043a08dc1ba80ab0dde1e7c194814503b502260ad844480c3005c030815b0006105403e8445023203fc08d40618006005c20a81b502d2046406b806101ea05ac10e407d82b6110a01ec0890192000c04a85d3002e035c066840f083215fc321803d088a018407a8389043a097c09d81dd06720c9c2fa403d8006103c20c85850a22098c01e807d00ae026c2dd40c9802e000c20784190afa188c04a85d30b92032439381348113005c00185150b0e151c2bf864301820804131841502ea03d40b28169055a0b2c0ad8119061e022410e82b307ae0ca41ba82150672004410f813282eb000c28a8589093a03040b981b502b505ce2ff860482cb11140b2816882df111405e811908850186076806082d7097c07f874e82d303d4220877501da08720b2c0bd0231050624b841a80670b2c12f829d042e172c3a785f5064e000c20784190afe190c2c4849d01fe030401981c7038a1a140258069095209ec0a0879880670304001840f083215fc321858909fe00cc0ed409d832200042e6825d0139058e0c9815e80b717c402d815482bf03a401f808b035905562f8814a82370974067c155021d02d62f880b48037033c00d408f811e046a051c0a30b59031606285ac808301042d64045808a16b2039c0730b59056e17085ac808f011c2d6415985be16b2045c08b0b5904662248118823f112408f4157889211ea0a5c4670bb1024e04985d8828707442ec412f88d6176208ac4690bb100461948010822310441a3400b801604ba06cc42908a9032606c8002807f064c0644021807e0082081c1110b5902b605685d881eb0b740a140d381a6176206cc40f0e51012625380490a0615940078150815b073c08e4091815a024401440d5883e161428886730afe190c2c4849d09fe03040b8876d07d20f8436281c1037e08ec25384930a06) (ReplayFast.packedGroup 4 0x181c15e82b1081e1db405f80d9028e0bc41d980190ba619cc3254019800a004c1eb807502ee07dc0154017800e001428a8589093a0304000801300be172c06e808300fe04fc31f400b800e002c05f40158bae00542eb83930ba6005c1c78389000e10a420a8005023e103c00980c1083615f42c386230a8e0efc21d830b028208d437e85bb01b6172a00bc5d7002e0056003840f0832161c2a3858909fe0014060843b06160bb400a81c502c21db200bc005000e103c20d8589093a15f431185d70726174c1cd838f0712105408f80130b7602cc00b83b301b20204025879e802f001c20780010b9a004c05983b30f8a002e175800a802b001c2078005082e15fc3098429087a0e6c2be86230b0e151c05480430b1212743978630801b001c2078005082e162424e82eb060a1dac005c10d0b95001600b8007000603fc00d80210026174c002800b000e103c20c858909b2127400f8759002a172c006827d007a006408180a301f2025c0458124801b004c03481530d1e007407481d9001a03743754015803e005200dc0ff0042007c20a8007001610e41eb81570726001408285150afa16242c2855709fe14440b8801b07d208d408580af018a076c0cf81bd004e0262010c1b90015007612f803e8037001c1db814f020e1ee2006c01304ea)) (q (ReplayFast.packedGroup 3 0x13fc006800f01be0c341dd82410f3d003e00385150b1212742be855708a2016402e400d800e175c00280130eda02fc178804b02ed002e00385150b1212742be8557000204cc00783bb0a06017428081f8801300542eb80010b9a005c00380050a2a162424e80c10ed6001c00285150afe190c0608589093a161c2a3857d0c46181c15e82b10002017c00580e7038e071400680510011005e00a85d7000e001428a857f0182162424e85850a22190c30382bd0562004c2dd808d002e00640e381c503aa1b14025807f027e174c3188023010a0cac2f781168033001400385150b12161428885870a2613fc2be86230bae) (ReplayFast.packedGroup 2 0x38001037200ca000c007000600042e680050026001c20a800902b605ba004c009065200542eb8005000e030428a86070b1215fc15882bd093a190c008833900161dac00485d7000e001406080150c0e0ac415e85150afe190c00883290672002c2c285110cce10a42be8623077e161c2a38589093a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2292643 : (runProg 5 (evenMask 217) (s2292643,get4 s2292643 0) p2292643).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h28 h30 h44 h50 h52 h58 h64 h75 h90 h91 h96 h107 h122 h125
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u76 := (R u107 (R u91 (R u75 Z529 75) 91) 107)
  have u73 := (R u107 (R u91 (R u75 Z535 75) 91) 107)
  have u79 := (R u107 (R u91 (R u75 Z538 75) 91) 107)
  have u27 := (R u91 Z1341 91)
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u107 (R u91 Z3041 91) 107) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3903 u26 26) u90 90)
  have u67 := (R (R Z3904 u26 26) u90 90)
  have u12 := (R (R (R Z3942 u26 26) u76 76) u90 90)
  have u32 := (R (R (R Z4019 u26 26) u90 90) u96 96)
  have u33 := (R (R Z4020 u26 26) u90 90)
  have u97 := (R (R Z4021 u26 26) u90 90)
  have u39 := (R (R Z4023 u26 26) u90 90)
  have u103 := (R (R Z4024 u26 26) u90 90)
  have good : Claims4 f s2292643 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z1818,(R u57 Z2924 57),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,⟨(R (R (R u12 Z572 12) u28 28) u44 44),(R u107 (R u75 Z2205 75) 107),(R Z3315 u96 96),(R (R (R u12 Z572 12) u28 28) u44 44)⟩,⟨(R u91 Z961 91),Z2435,Z3620,(R u91 Z961 91)⟩,⟨Z1221,(R u101 Z2738 101),Z3860,Z1221⟩⟩,⟨⟨Z87,(R u37 Z1907 37),(R (R Z3099 u122 122) u123 123),Z87⟩,⟨(R Z702 u94 94),Z2299,Z3352,(R Z702 u94 94)⟩,⟨(R Z1046 u5 5),Z2485,Z3689,(R Z1046 u5 5)⟩,⟨Z1447,Z2777,Z3882,Z1447⟩⟩,⟨⟨Z287,Z2029,(R (R (R Z3206 u94 94) u122 122) u125 125),Z287⟩,⟨(R u32 (R u12 Z777 12) 32),Z2353,Z3443,(R u32 (R u12 Z777 12) 32)⟩,⟨(R Z1128 u94 94),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3759,(R Z1128 u94 94)⟩,⟨(R u32 Z1556 32),(R Z2829 u39 39),Z4001,(R u32 Z1556 32)⟩⟩,⟨⟨(R u71 Z368 71),(R u121 (R u107 Z2102 107) 121),(R (R Z3258 u123 123) u125 125),(R u71 Z368 71)⟩,⟨(R u50 Z868 50),Z2374,Z3550,(R u50 Z868 50)⟩,⟨(R u32 Z1187 32),Z2680,Z3820,(R u32 Z1187 32)⟩,⟨(R u50 Z1724 50),(R (R Z2881 u52 52) u64 64),Z4112,(R u50 Z1724 50)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z1843 u44 44) u52 52),(R u121 Z2943 121),(R u1 Z38 1)⟩,⟨(R Z621 u5 5),(R u107 Z2250 107),Z3321,(R Z621 u5 5)⟩,⟨Z973,(R (R Z2456 u44 44) u64 64),Z3642,Z973⟩,⟨(R u57 Z1253 57),Z2753,Z3864,(R u57 Z1253 57)⟩⟩,⟨⟨(R u12 Z158 12),(R u101 Z1934 101),(R u57 Z3106 57),(R u12 Z158 12)⟩,⟨(R u7 Z714 7),(R u101 Z2320 101),Z3384,(R u7 Z714 7)⟩,⟨(R Z1072 u69 69),(R u57 (R u50 Z2490 50) 57),Z3708,(R Z1072 u69 69)⟩,⟨(R (R Z1495 u94 94) u125 125),Z2793,Z3960,(R (R Z1495 u94 94) u125 125)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R Z2034 u39 39),Z3211,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨Z811,Z2359,Z3500,Z811⟩,⟨(R u7 Z1146 7),(R Z2618 u52 52),Z3763,(R u7 Z1146 7)⟩,⟨Z1568,Z2841,(R (R Z4018 u26 26) u90 90),Z1568⟩⟩,⟨⟨Z440,Z2135,Z3291,Z440⟩,⟨(R Z885 u26 26),Z2379,Z3595,(R Z885 u26 26)⟩,⟨Z1195,Z2690,Z3826,Z1195⟩,⟨Z1749,(R (R Z2885 u52 52) u64 64),Z4139,Z1749⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1868,(R u57 Z3001 57),(R u1 Z45 1)⟩,⟨(R u30 Z664 30),(R u107 Z2255 107),Z3327,(R u30 Z664 30)⟩,⟨(R (R Z996 u28 28) u52 52),Z2463,Z3656,(R (R Z996 u28 28) u52 52)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R u50 Z2760 50),Z3874,(R u121 (R u91 Z1276 91) 121)⟩⟩,⟨⟨Z179,(R u101 Z1939 101),(R u57 Z3116 57),Z179⟩,⟨(R u32 (R u12 Z764 12) 32),Z2332,Z3390,(R u32 (R u12 Z764 12) 32)⟩,⟨(R u30 Z1091 30),(R u121 Z2529 121),Z3733,(R u30 Z1091 30)⟩,⟨(R u32 (R u30 Z1503 30) 32),(R Z2802 u114 114),Z3971,(R u32 (R u30 Z1503 30) 32)⟩⟩,⟨⟨(R u7 Z339 7),Z2053,Z3231,(R u7 Z339 7)⟩,⟨(R u1 Z821 1),Z2366,Z3509,(R u1 Z821 1)⟩,⟨(R u71 Z1165 71),Z2633,Z3780,(R u71 Z1165 71)⟩,⟨Z1594,(R Z2856 u103 103),(R (R Z4029 u26 26) u90 90),Z1594⟩⟩,⟨⟨(R u12 Z455 12),(R Z2142 u58 58),Z3296,(R u12 Z455 12)⟩,⟨Z917,Z2392,Z3610,Z917⟩,⟨(R u32 Z1200 32),(R Z2696 u114 114),Z3830,(R u32 Z1200 32)⟩,⟨(R (R Z1761 u97 97) u114 114),Z2908,Z4159,(R (R Z1761 u97 97) u114 114)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u101 Z1892 101),(R (R (R (R Z3074 u28 28) u52 52) u58 58) u64 64),(R u65 Z68 65)⟩,⟨Z682,Z2263,Z3335,Z682⟩,⟨Z1021,Z2480,Z3665,Z1021⟩,⟨(R u91 (R u75 Z1375 75) 91),Z2767,Z3878,(R u91 (R u75 Z1375 75) 91)⟩⟩,⟨⟨Z247,Z2023,Z3158,Z247⟩,⟨Z773,Z2341,Z3434,Z773⟩,⟨(R Z1123 u94 94),(R (R (R u50 Z2562 50) u52 52) u58 58),Z3754,(R Z1123 u94 94)⟩,⟨(R u32 (R u30 Z1516 30) 32),Z2815,Z3980,(R u32 (R u30 Z1516 30) 32)⟩⟩,⟨⟨Z360,(R u57 Z2070 57),(R Z3235 u64 64),Z360⟩,⟨(R u65 Z856 65),Z2370,Z3515,(R u65 Z856 65)⟩,⟨(R u71 Z1174 71),(R Z2645 u123 123),Z3789,(R u71 Z1174 71)⟩,⟨(R u32 (R u30 Z1620 30) 32),Z2863,(R (R Z4033 u26 26) u90 90),(R u32 (R u30 Z1620 30) 32)⟩⟩,⟨⟨(R (R u12 (R Z567 u11 11) 12) u28 28),(R Z2167 u122 122),Z3307,(R (R u12 (R Z567 u11 11) 12) u28 28)⟩,⟨Z947,Z2411,Z3616,Z947⟩,⟨Z1209,Z2722,Z3835,Z1209⟩,⟨(R (R (R (R Z1787 u3 3) u33 33) u39 39) u43 43),(R u57 Z2919 57),Z4163,(R (R (R (R Z1787 u3 3) u33 33) u39 39) u43 43)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1822,(R u57 Z2926 57),(R u65 Z22 65)⟩,⟨Z599,(R u107 (R u75 Z2209 75) 107),(R Z3316 u96 96),Z599⟩,⟨(R Z966 u67 67),Z2437,Z3632,(R Z966 u67 67)⟩,⟨Z1224,(R u101 Z2742 101),Z3861,Z1224⟩⟩,⟨⟨Z141,(R u37 Z1908 37),(R (R Z3100 u122 122) u123 123),Z141⟩,⟨(R Z703 u94 94),(R u101 Z2304 101),Z3359,(R Z703 u94 94)⟩,⟨Z1051,Z2486,Z3690,Z1051⟩,⟨(R u30 Z1451 30),Z2781,Z3883,(R u30 Z1451 30)⟩⟩,⟨⟨Z289,Z2030,(R (R (R Z3207 u94 94) u122 122) u125 125),Z289⟩,⟨(R u32 Z778 32),Z2354,Z3446,(R u32 Z778 32)⟩,⟨Z1129,Z2594,Z3760,Z1129⟩,⟨(R u32 Z1557 32),(R Z2832 u39 39),Z4008,(R u32 Z1557 32)⟩⟩,⟨⟨(R u71 Z369 71),Z2117,(R (R Z3259 u123 123) u125 125),(R u71 Z369 71)⟩,⟨(R u50 Z871 50),Z2375,Z3560,(R u50 Z871 50)⟩,⟨Z1189,Z2681,Z3823,Z1189⟩,⟨(R u50 Z1726 50),(R Z2882 u52 52),Z4133,(R u50 Z1726 50)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z1844 u44 44) u52 52),(R u121 Z2944 121),(R u1 Z39 1)⟩,⟨Z635,(R u107 Z2251 107),Z3322,Z635⟩,⟨Z982,(R (R Z2458 u44 44) u64 64),Z3645,Z982⟩,⟨(R u57 Z1254 57),(R u50 Z2754 50),Z3866,(R u57 Z1254 57)⟩⟩,⟨⟨(R u12 Z159 12),(R u101 Z1936 101),(R u57 Z3110 57),(R u12 Z159 12)⟩,⟨(R u7 Z720 7),(R Z2325 u125 125),Z3385,(R u7 Z720 7)⟩,⟨(R Z1075 u69 69),(R u57 (R u50 Z2493 50) 57),Z3710,(R Z1075 u69 69)⟩,⟨(R (R Z1496 u94 94) u125 125),Z2794,Z3961,(R (R Z1496 u94 94) u125 125)⟩⟩,⟨⟨(R u71 Z321 71),Z2050,Z3225,(R u71 Z321 71)⟩,⟨(R u1 Z814 1),Z2361,Z3501,(R u1 Z814 1)⟩,⟨(R u7 Z1148 7),Z2621,Z3764,(R u7 Z1148 7)⟩,⟨(R Z1579 u27 27),Z2843,(R (R Z4022 u26 26) u90 90),(R Z1579 u27 27)⟩⟩,⟨⟨(R u12 Z444 12),(R (R Z2138 u44 44) u58 58),Z3292,(R u12 Z444 12)⟩,⟨Z891,Z2382,Z3599,Z891⟩,⟨(R u32 Z1196 32),Z2691,Z3827,(R u32 Z1196 32)⟩,⟨Z1751,Z2887,Z4151,Z1751⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1869,(R u57 Z3010 57),(R u65 Z63 65)⟩,⟨(R u30 Z671 30),(R u107 Z2257 107),Z3328,(R u30 Z671 30)⟩,⟨Z1017,Z2470,Z3658,Z1017⟩,⟨(R u121 Z1279 121),(R u50 Z2764 50),Z3875,(R u121 Z1279 121)⟩⟩,⟨⟨Z180,Z1957,(R u57 Z3117 57),Z180⟩,⟨(R u32 Z768 32),Z2333,Z3397,(R u32 Z768 32)⟩,⟨Z1103,(R u121 Z2532 121),Z3735,Z1103⟩,⟨(R u32 (R u30 Z1504 30) 32),Z2806,Z3973,(R u32 (R u30 Z1504 30) 32)⟩⟩,⟨⟨(R u7 Z340 7),Z2054,(R Z3232 u64 64),(R u7 Z340 7)⟩,⟨(R u65 Z843 65),Z2367,Z3510,(R u65 Z843 65)⟩,⟨(R u71 Z1167 71),(R Z2641 u123 123),Z3782,(R u71 Z1167 71)⟩,⟨(R u91 Z1597 91),(R Z2857 u103 103),(R (R Z4030 u26 26) u90 90),(R u91 Z1597 91)⟩⟩,⟨⟨Z484,(R (R Z2143 u44 44) u58 58),Z3301,Z484⟩,⟨Z924,(R (R Z2404 u39 39) u43 43),Z3613,Z924⟩,⟨Z1201,(R Z2699 u114 114),Z3831,Z1201⟩,⟨(R (R Z1762 u97 97) u114 114),Z2909,Z4160,(R (R Z1762 u97 97) u114 114)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u101 Z1901 101),(R (R (R (R Z3075 u28 28) u44 44) u58 58) u64 64),(R u65 Z69 65)⟩,⟨Z685,Z2266,Z3337,Z685⟩,⟨Z1022,Z2482,Z3666,Z1022⟩,⟨(R (R u91 Z1389 91) u123 123),(R u50 Z2770 50),Z3879,(R (R u91 Z1389 91) u123 123)⟩⟩,⟨⟨(R Z270 u5 5),Z2025,(R u30 Z3178 30),(R Z270 u5 5)⟩,⟨(R u32 Z774 32),Z2342,Z3436,(R u32 Z774 32)⟩,⟨(R Z1124 u94 94),(R (R (R u50 Z2563 50) u52 52) u58 58),Z3756,(R Z1124 u94 94)⟩,⟨(R u30 (R Z1525 u26 26) 30),Z2817,(R (R Z3981 u26 26) u90 90),(R u30 (R Z1525 u26 26) 30)⟩⟩,⟨⟨(R u71 Z365 71),(R u57 Z2074 57),(R Z3236 u64 64),(R u71 Z365 71)⟩,⟨Z859,Z2371,Z3519,Z859⟩,⟨(R u71 Z1175 71),(R Z2646 u123 123),Z3801,(R u71 Z1175 71)⟩,⟨(R (R u32 (R Z1631 u28 28) 32) u64 64),Z2869,Z4056,(R (R u32 (R Z1631 u28 28) 32) u64 64)⟩⟩,⟨⟨(R (R (R u12 (R Z569 u11 11) 12) u28 28) u44 44),(R Z2168 u122 122),(R Z3312 u96 96),(R (R (R u12 (R Z569 u11 11) 12) u28 28) u44 44)⟩,⟨(R u91 Z948 91),(R u107 Z2414 107),Z3617,(R u91 Z948 91)⟩,⟨Z1212,(R u101 Z2729 101),Z3854,Z1212⟩,⟨(R (R (R (R Z1791 u3 3) u33 33) u39 39) u43 43),(R u57 Z2920 57),Z4165,(R (R (R (R Z1791 u3 3) u33 33) u39 39) u43 43)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u97 97),Z1831,(R (R u57 Z2929 57) u58 58),(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u97 97)⟩,⟨Z618,(R u107 (R u75 Z2214 75) 107),Z3318,Z618⟩,⟨Z970,Z2439,Z3633,Z970⟩,⟨Z1227,(R u101 Z2745 101),Z3862,Z1227⟩⟩,⟨⟨(R u12 Z155 12),(R u37 Z1910 37),(R (R Z3101 u122 122) u123 123),(R u12 Z155 12)⟩,⟨(R Z704 u94 94),(R u101 Z2311 101),Z3373,(R Z704 u94 94)⟩,⟨Z1054,Z2487,Z3691,Z1054⟩,⟨Z1473,Z2783,Z3884,Z1473⟩⟩,⟨⟨Z290,Z2031,(R (R (R Z3209 u94 94) u122 122) u125 125),Z290⟩,⟨Z799,Z2356,Z3458,Z799⟩,⟨(R u7 Z1135 7),(R Z2615 u52 52),Z3761,(R u7 Z1135 7)⟩,⟨(R u32 Z1562 32),Z2833,Z4010,(R u32 Z1562 32)⟩⟩,⟨⟨(R u71 Z370 71),Z2124,(R (R Z3260 u123 123) u125 125),(R u71 Z370 71)⟩,⟨(R u50 Z877 50),Z2376,Z3589,(R u50 Z877 50)⟩,⟨(R u32 Z1191 32),Z2682,Z3824,(R u32 Z1191 32)⟩,⟨(R u50 Z1729 50),(R Z2883 u64 64),Z4136,(R u50 Z1729 50)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1865,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R u1 Z42 1)⟩,⟨(R (R (R Z647 u69 69) u73 73) u79 79),(R u107 Z2252 107),Z3324,(R (R (R Z647 u69 69) u73 73) u79 79)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z2460 u44 44) u64 64),Z3651,(R (R Z992 u28 28) u52 52)⟩,⟨(R (R Z1256 u26 26) u27 27),Z2755,Z3868,(R (R Z1256 u26 26) u27 27)⟩⟩,⟨⟨(R u12 Z161 12),(R u101 Z1937 101),(R u57 Z3111 57),(R u12 Z161 12)⟩,⟨(R u7 Z725 7),Z2329,Z3386,(R u7 Z725 7)⟩,⟨Z1076,(R u57 (R u50 Z2497 50) 57),Z3712,Z1076⟩,⟨(R (R Z1498 u94 94) u125 125),Z2795,(R (R Z3962 u26 26) u90 90),(R (R Z1498 u94 94) u125 125)⟩⟩,⟨⟨(R (R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79) u103 103),Z2051,Z3229,(R (R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79) u103 103)⟩,⟨(R u1 Z817 1),Z2362,Z3505,(R u1 Z817 1)⟩,⟨(R u7 Z1149 7),Z2623,Z3776,(R u7 Z1149 7)⟩,⟨(R u91 Z1590 91),Z2850,(R (R Z4025 u26 26) u90 90),(R u91 Z1590 91)⟩⟩,⟨⟨(R u12 Z451 12),(R (R Z2140 u44 44) u58 58),Z3293,(R u12 Z451 12)⟩,⟨Z902,Z2385,Z3602,Z902⟩,⟨(R u32 Z1197 32),Z2692,Z3828,(R u32 Z1197 32)⟩,⟨Z1753,Z2894,Z4152,Z1753⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3052,(R u65 Z64 65)⟩,⟨Z674,Z2260,Z3331,Z674⟩,⟨Z1018,Z2471,Z3661,Z1018⟩,⟨(R u91 (R u75 Z1370 75) 91),(R u50 Z2765 50),Z3876,(R u91 (R u75 Z1370 75) 91)⟩⟩,⟨⟨Z183,Z2011,(R u57 Z3118 57),Z183⟩,⟨(R u32 (R u12 Z770 12) 32),Z2335,Z3432,(R u32 (R u12 Z770 12) 32)⟩,⟨Z1106,(R (R Z2537 u97 97) u114 114),Z3743,Z1106⟩,⟨(R u32 (R u30 Z1514 30) 32),Z2808,Z3976,(R u32 (R u30 Z1514 30) 32)⟩⟩,⟨⟨(R u7 Z341 7),Z2055,(R Z3233 u64 64),(R u7 Z341 7)⟩,⟨(R u65 Z847 65),Z2368,Z3512,(R u65 Z847 65)⟩,⟨(R u71 Z1169 71),(R Z2642 u123 123),Z3783,(R u71 Z1169 71)⟩,⟨(R u32 (R u30 Z1608 30) 32),(R Z2858 u103 103),(R (R Z4031 u26 26) u90 90),(R u32 (R u30 Z1608 30) 32)⟩⟩,⟨⟨(R (R (R Z487 u73 73) u76 76) u90 90),(R Z2164 u122 122),Z3302,(R (R (R Z487 u73 73) u76 76) u90 90)⟩,⟨(R (R Z943 u3 3) u27 27),(R (R Z2408 u39 39) u43 43),Z3614,(R (R Z943 u3 3) u27 27)⟩,⟨(R u32 Z1202 32),Z2700,Z3832,(R u32 Z1202 32)⟩,⟨(R (R Z1763 u97 97) u114 114),Z2910,Z4161,(R (R Z1763 u97 97) u114 114)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58),(R u65 Z70 65)⟩,⟨(R Z699 u94 94),Z2276,Z3339,(R Z699 u94 94)⟩,⟨Z1023,Z2483,Z3668,Z1023⟩,⟨(R u91 Z1429 91),(R u50 Z2771 50),Z3880,(R u91 Z1429 91)⟩⟩,⟨⟨Z284,Z2026,(R (R Z3179 u58 58) u64 64),Z284⟩,⟨(R u32 (R u12 Z775 12) 32),Z2343,Z3437,(R u32 (R u12 Z775 12) 32)⟩,⟨(R Z1126 u94 94),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3757,(R Z1126 u94 94)⟩,⟨Z1553,Z2821,Z3990,Z1553⟩⟩,⟨⟨(R u71 Z366 71),(R u121 (R u107 Z2093 107) 121),Z3246,(R u71 Z366 71)⟩,⟨Z864,Z2372,Z3522,Z864⟩,⟨Z1177,Z2678,Z3803,Z1177⟩,⟨Z1712,Z2875,Z4105,Z1712⟩⟩,⟨⟨(R (R (R u12 (R Z570 u11 11) 12) u28 28) u44 44),(R Z2169 u122 122),(R Z3313 u96 96),(R (R (R u12 (R Z570 u11 11) 12) u28 28) u44 44)⟩,⟨(R u91 Z952 91),(R u107 Z2420 107),Z3618,(R u91 Z952 91)⟩,⟨Z1215,(R u101 Z2732 101),Z3858,Z1215⟩,⟨(R u107 Z1799 107),(R u57 Z2921 57),Z4166,(R u107 Z1799 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z1842 u44 44) u52 52),(R u121 Z2942 121),(R u1 Z37 1)⟩,⟨(R Z620 u5 5),(R (R u107 Z2217 107) u123 123),Z3319,(R Z620 u5 5)⟩,⟨Z971,Z2444,Z3635,Z971⟩,⟨(R Z1233 u96 96),(R Z2748 u125 125),Z3863,(R Z1233 u96 96)⟩⟩,⟨⟨(R u12 Z156 12),(R u101 Z1932 101),(R (R Z3102 u122 122) u123 123),(R u12 Z156 12)⟩,⟨(R u7 Z713 7),(R u101 Z2317 101),Z3382,(R u7 Z713 7)⟩,⟨Z1058,Z2488,Z3696,Z1058⟩,⟨Z1490,Z2788,Z3886,Z1490⟩⟩,⟨⟨Z293,(R Z2033 u39 39),(R (R Z3210 u94 94) u122 122),Z293⟩,⟨(R (R (R Z809 u76 76) u79 79) u96 96),Z2358,Z3495,(R (R (R Z809 u76 76) u79 79) u96 96)⟩,⟨(R u7 Z1139 7),(R Z2616 u52 52),Z3762,(R u7 Z1139 7)⟩,⟨(R u32 Z1563 32),Z2834,Z4013,(R u32 Z1563 32)⟩⟩,⟨⟨Z386,Z2126,(R (R Z3263 u123 123) u125 125),Z386⟩,⟨(R u50 Z880 50),Z2377,Z3591,(R u50 Z880 50)⟩,⟨(R u32 Z1193 32),Z2683,Z3825,(R u32 Z1193 32)⟩,⟨(R Z1734 u33 33),(R (R Z2884 u52 52) u64 64),Z4138,(R Z1734 u33 33)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1866,(R u57 Z3000 57),(R u1 Z44 1)⟩,⟨Z652,(R u107 Z2254 107),Z3325,Z652⟩,⟨(R (R Z995 u28 28) u52 52),(R (R Z2461 u44 44) u64 64),Z3654,(R (R Z995 u28 28) u52 52)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R u50 Z2758 50),Z3873,(R u121 (R u91 Z1274 91) 121)⟩⟩,⟨⟨(R Z164 u3 3),(R u101 Z1938 101),(R u57 Z3112 57),(R Z164 u3 3)⟩,⟨Z758,Z2330,Z3388,Z758⟩,⟨(R u30 Z1087 30),(R u121 Z2525 121),Z3715,(R u30 Z1087 30)⟩,⟨(R u32 (R u30 Z1502 30) 32),Z2799,Z3964,(R u32 (R u30 Z1502 30) 32)⟩⟩,⟨⟨Z334,Z2052,Z3230,Z334⟩,⟨(R u1 Z819 1),Z2365,Z3506,(R u1 Z819 1)⟩,⟨(R u71 Z1163 71),Z2632,Z3778,(R u71 Z1163 71)⟩,⟨(R u91 Z1592 91),(R Z2855 u103 103),(R (R Z4027 u26 26) u90 90),(R u91 Z1592 91)⟩⟩,⟨⟨(R u12 Z453 12),(R (R Z2141 u44 44) u58 58),Z3295,(R u12 Z453 12)⟩,⟨(R (R Z914 u90 90) u114 114),Z2386,Z3604,(R (R Z914 u90 90) u114 114)⟩,⟨(R u32 Z1199 32),Z2693,Z3829,(R u32 Z1199 32)⟩,⟨Z1756,Z2907,Z4158,Z1756⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u101 Z1891 101),(R (R (R (R Z3073 u44 44) u52 52) u58 58) u64 64),(R u65 Z65 65)⟩,⟨Z679,Z2261,Z3333,Z679⟩,⟨Z1019,Z2475,Z3663,Z1019⟩,⟨(R u91 (R u75 Z1373 75) 91),(R u50 Z2766 50),Z3877,(R u91 (R u75 Z1373 75) 91)⟩⟩,⟨⟨(R (R Z188 u67 67) u76 76),Z2022,(R u57 Z3123 57),(R (R Z188 u67 67) u76 76)⟩,⟨(R u12 Z771 12),Z2340,Z3433,(R u12 Z771 12)⟩,⟨Z1109,(R u50 Z2560 50),Z3746,Z1109⟩,⟨(R u32 (R u30 Z1515 30) 32),Z2811,Z3978,(R u32 (R u30 Z1515 30) 32)⟩⟩,⟨⟨(R u7 Z344 7),Z2064,(R Z3234 u64 64),(R u7 Z344 7)⟩,⟨(R u65 Z849 65),Z2369,Z3514,(R u65 Z849 65)⟩,⟨(R u71 Z1171 71),(R Z2644 u123 123),Z3784,(R u71 Z1171 71)⟩,⟨(R u32 (R u30 Z1609 30) 32),Z2859,(R (R Z4032 u26 26) u90 90),(R u32 (R u30 Z1609 30) 32)⟩⟩,⟨⟨(R (R (R Z490 u73 73) u76 76) u90 90),(R Z2166 u122 122),Z3304,(R (R (R Z490 u73 73) u76 76) u90 90)⟩,⟨(R u91 Z945 91),(R u107 Z2409 107),Z3615,(R u91 Z945 91)⟩,⟨Z1205,(R u37 Z2703 37),Z3833,Z1205⟩,⟨Z1765,Z2911,Z4162,Z1765⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u37 Z1906 37),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),(R u65 Z71 65)⟩,⟨(R Z701 u94 94),(R u37 Z2278 37),Z3351,(R Z701 u94 94)⟩,⟨(R Z1044 u5 5),Z2484,Z3670,(R Z1044 u5 5)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),(R u50 Z2772 50),Z3881,(R (R (R Z1446 u76 76) u90 90) u96 96)⟩⟩,⟨⟨Z285,Z2028,(R (R Z3205 u122 122) u125 125),Z285⟩,⟨(R u12 Z776 12),Z2346,Z3439,(R u12 Z776 12)⟩,⟨(R Z1127 u94 94),(R (R u50 Z2566 50) u58 58),Z3758,(R Z1127 u94 94)⟩,⟨(R u32 Z1555 32),Z2824,(R (R Z3999 u26 26) u90 90),(R u32 Z1555 32)⟩⟩,⟨⟨(R u71 Z367 71),(R u121 Z2096 121),Z3247,(R u71 Z367 71)⟩,⟨Z865,Z2373,Z3545,Z865⟩,⟨Z1182,Z2679,Z3816,Z1182⟩,⟨Z1723,(R (R Z2880 u52 52) u64 64),Z4110,Z1723⟩⟩,⟨⟨(R (R (R u12 (R Z571 u11 11) 12) u28 28) u44 44),(R u107 (R u75 Z2203 75) 107),(R Z3314 u96 96),(R (R (R u12 (R Z571 u11 11) 12) u28 28) u44 44)⟩,⟨(R u91 Z958 91),(R (R Z2432 u79 79) u103 103),Z3619,(R u91 Z958 91)⟩,⟨Z1220,(R u101 Z2736 101),Z3859,Z1220⟩,⟨(R (R (R Z1814 u67 67) u97 97) u103 103),(R u57 Z2923 57),Z4167,(R (R (R Z1814 u67 67) u97 97) u103 103)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2292643 ok2292643)
