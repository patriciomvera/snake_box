import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2478313 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 139652204838996) (lf 286739) (lf 286739)) (lf 7449468971) (lf 990909030104334484) (lf 9445818464107209818288)) (node (lf 7674638256168252833928) (lf 4362543145) (lf 14832804045) (lf 1153061709118423230)) (node (lf 50579682574356) (lf 55531042086981) (lf 59930162520133) (lf 3211601)) (node (lf 15369314469) (lf 3984911095072614285324) (lf 62129722662957) (lf 11543273516))) (node (node (lf 22541666230281) (lf 35737416622125) (lf 999917878962176198) (lf 1859795)) (node (lf 14295441557) (lf 1548475) (lf 140202833862875) (lf 3252619)) (node (lf 10671579287) (lf 98530627489893313900199942) (lf 531485236082262054) (lf 3342703)) (node (lf 26940786663433) (lf 1827023) (lf 15906480301) (lf 116560715481146))) (node (node (lf 3020038157) (lf 106114751783085) (lf 977398781112287384) (lf 2056411)) (node (lf 18143619768329) (lf 12953575611) (lf 53332622934048) (lf 3326223)) (node (lf 4362346513) (lf 119311039013063) (lf 132506789404901) (lf 17046683655)) (node (lf 1044931881915941000) (lf 123709085556881) (lf 140203907735787) (lf 131954281152576))) (node (node (lf 1187857) (lf 3959840803) (lf 14698569883) (lf 140754267373756)) (node (lf 2080595987) (lf 35738289045536) (lf 9445746397716005126304) (lf 3195205)) (node (lf 2617548835) (lf 1695949) (lf 7449960547) (lf 94569274638376)) (node (lf 59926672416781) (lf 1744981) (lf 508967238280806448) (lf 14362001487)))) (node (node (node (node (lf 1613961) (lf 125359358771296) (lf 1613961) (lf 1613961)) (lf 4058562945784431853606) (lf 531476438915366982) (lf 974947)) (node (lf 5570207763) (lf 279255615845777434) (lf 69825498701915) (lf 17249067233)) (node (lf 2214846487) (lf 117111747322053) (lf 59380406698020) (lf 3244383)) (node (lf 1368103) (lf 14832738501) (lf 132507057873125) (lf 116559775957036))) (node (node (lf 9740061028098951421958) (lf 35737416605737) (lf 999917328870719638) (lf 974935)) (node (lf 17044108140563) (lf 12953559213) (lf 140202833862815) (lf 3350935)) (node (lf 14966579351) (lf 117661570236615) (lf 128108608643271) (lf 10200743943)) (node (lf 216195324652584968) (lf 62127843418185) (lf 69826572574827) (lf 126456320278586))) (node (node (lf 385041) (lf 132504104607919) (lf 6376104027) (lf 17114816699)) (node (lf 252219172996694024) (lf 140200686117039) (lf 123710025212113) (lf 3277079)) (node (lf 53328528744465) (lf 8560262142083443769540) (lf 132506789404841) (lf 105563317338136)) (node (lf 58827831877675) (lf 132505178546321) (lf 140203907735727) (lf 14362001475))) (node (node (lf 5435957257) (lf 12617810068) (lf 53332555817045) (lf 69827243663455)) (node (lf 50031738707987) (lf 1153027620231151792) (lf 6913040483) (lf 3162439)) (node (lf 3422871587) (lf 1925327) (lf 4501501009324950700074) (lf 109962437656616)) (node (lf 486415151055323148) (lf 50583239802948) (lf 141303419363565) (lf 15301640271)))) (node (node (node (node (lf 1613973) (lf 131956697071716) (lf 1613973) (lf 1613973)) (lf 11745452199) (lf 4353854987594686316566) (lf 1007699)) (node (lf 3025491222364862709779) (lf 549471593488007194) (lf 69825498701855) (lf 17248952545)) (node (lf 6375596059) (lf 14295834821) (lf 1062977070778040516) (lf 3195235)) (node (lf 10846892702916925472774) (lf 8707854109071898083468) (lf 15906726061) (lf 126455380754476))) (node (node (lf 13490069641) (lf 62126769446957) (lf 123709622509769) (lf 2056315)) (node (lf 10256777031044682629126) (lf 35738356244511) (lf 9371954918371161129118) (lf 3293449)) (node (lf 4362346527) (lf 44535120453701) (lf 131407143526567) (lf 12885426183)) (node (lf 97318121824421) (lf 62127843385361) (lf 69826572574767) (lf 109964048269376))) (node (node (lf 647215) (lf 132503030833297) (lf 4501428942933745877018) (lf 16846266589)) (node (lf 119307280507017) (lf 17114325167) (lf 123710025179297) (lf 3309863)) (node (lf 123705863954585) (lf 8560262142083443769480) (lf 128108474212521) (lf 13892780056)) (node (lf 102266259734699) (lf 5839167571) (lf 8855513644349823500462) (lf 13422420040))) (node (node (lf 2951695242168969035784) (lf 12617810068) (lf 6510321749) (lf 572024230805094462)) (node (lf 2214813717) (lf 565315) (lf 6913024035) (lf 3342663)) (node (lf 55528088969251) (lf 5436448837) (lf 16040943843) (lf 117659019165736)) (node (lf 6936768500368374268044) (lf 50583239688212) (lf 132507057856689) (lf 16107823216)))) (node (node (node (node (lf 188423) (lf 139654083887216) (lf 188423) (lf 188423)) (lf 16040452263) (lf 122610110881991) (lf 679987)) (node (lf 5704425491) (lf 1126004373065261210) (lf 105784551419033653416149022) (lf 3162371)) (node (lf 10805829787) (lf 15369609413) (lf 1062977070777794724) (lf 3211631)) (node (lf 15503581351) (lf 778319) (lf 16175177933) (lf 12482797626))) (node (node (lf 92919001391241) (lf 62125695639569) (lf 123709622493337) (lf 8255266875)) (node (lf 14429708439) (lf 69823216705583) (lf 53332689952801) (lf 3211535)) (node (lf 53330676293663) (lf 40136872591368) (lf 1071984270166999206) (lf 14362001415)) (node (lf 792726454291169416) (lf 123709085556937) (lf 110620845065368920025317422) (lf 117660629778496))) (node (node (lf 1433759) (lf 132504104607889) (lf 14832853147) (lf 17248788669)) (node (lf 972861642219094152) (lf 35738356228145) (lf 141302345441489) (lf 3227955)) (node (lf 123708011454617) (lf 745551) (lf 1080992018976014504) (lf 125354526933016)) (node (lf 26941055131685) (lf 14430150867) (lf 62129856946257) (lf 131954818023496))) (node (node (lf 14026940553) (lf 1556630) (lf 15101305051) (lf 140204578824415)) (node (lf 6241394709) (lf 1613893) (lf 15772459235) (lf 3260747)) (node (lf 11611218085) (lf 6241755205) (lf 62129722712165) (lf 131952670539816)) (node (lf 1433647) (lf 121510599237781) (lf 141303419314353) (lf 123159530176596))))) (node (node (node (node (node (lf 1161964990027153414) (lf 125358687682646) (lf 1161964990027153414) (lf 1161964990027153414)) (lf 4228243495) (lf 990910679573102740) (lf 9445818464106941382832)) (node (lf 1543675923) (lf 4362543129) (lf 1008927827197329612) (lf 1153061708313116862)) (node (lf 50579682574348) (lf 11953868503918762827842) (lf 55531981545509) (lf 3244369)) (node (lf 1417381) (lf 14027432133) (lf 62129722466349) (lf 109962706092076))) (node (node (lf 40133852274697) (lf 35737416622121) (lf 999917878962176150) (lf 16779067602)) (node (lf 14295441557) (lf 12685107373) (lf 123710025195679) (lf 3285391)) (node (lf 12819095707) (lf 98531217785703672605851654) (lf 531481387455791142) (lf 3252619)) (node (lf 31339370061861) (lf 1958095) (lf 8855504637150434525356) (lf 117660227125306))) (node (node (lf 5167751181) (lf 132503030849709) (lf 1008925627905540248) (lf 2056379)) (node (lf 144128933447761928) (lf 12953575599) (lf 53332622835744) (lf 3227925)) (node (lf 6509830161) (lf 128107668906183) (lf 128108608659657) (lf 92369177608216)) (node (lf 1400875) (lf 132505178579089) (lf 132507192090799) (lf 139650862661696))) (node (node (lf 5435957261) (lf 3959840787) (lf 16846119067) (lf 137454792966332)) (node (lf 3959676955) (lf 292768064398032928) (lf 9445746397715736690848) (lf 3227973)) (node (lf 3422855203) (lf 1794253) (lf 8255299691) (lf 102265856147496)) (node (lf 59926403915789) (lf 51132995625029) (lf 62129789599792) (lf 14362992726)))) (node (node (node (node (lf 1220749) (lf 126458870415456) (lf 1220749) (lf 1220749)) (lf 11879702695) (lf 531476438915366934) (lf 974931)) (node (lf 1812127763) (lf 549473243359494186) (lf 53332690034719) (lf 17249067201)) (node (lf 4228128799) (lf 125907840344261) (lf 55531914428452) (lf 3277151)) (node (lf 25841275035683) (lf 15906480325) (lf 16175177963) (lf 117659287601196))) (node (node (lf 9740205143287027277830) (lf 26941055115281) (lf 123709622509781) (lf 8523800679)) (node (lf 47830433718291) (lf 1548461) (lf 140202699612375) (lf 3178761)) (node (lf 14966841503) (lf 126457663258823) (lf 128108608643239) (lf 11274616839)) (node (lf 252224121671548936) (lf 62128917192781) (lf 62129856929839) (lf 131953878499386))) (node (node (lf 647185) (lf 132503030833321) (lf 6241869907) (lf 16846250171)) (node (lf 252219172996677640) (lf 140200686117023) (lf 141302345490653) (lf 3162407)) (node (lf 53330676293657) (lf 7969930299079227113608) (lf 128108608430249) (lf 10201096216)) (node (lf 10994736874783114616866) (lf 132506252353681) (lf 140203773485287) (lf 15301640259))) (node (node (lf 3288604689) (lf 1540260) (lf 6510321755) (lf 69827243663423)) (node (lf 120409073901723) (lf 1153027620231151776) (lf 7181475939) (lf 3211591)) (node (lf 3615787041520735256611) (lf 1925339) (lf 16040960235) (lf 11274936360)) (node (lf 486413501586505740) (lf 50583239802900) (lf 132507192107217) (lf 15302516836)))) (node (node (node (node (lf 1613989) (lf 139653278580836) (lf 1613989) (lf 1613989)) (lf 12819226795) (lf 122610110882003) (lf 1007667)) (node (lf 1220629) (lf 4501284809600976371738) (lf 69825364451415) (lf 17248952513)) (node (lf 4228112407) (lf 15369576645) (lf 1062977070778040484) (lf 3228003)) (node (lf 10847144907794593103878) (lf 1695823) (lf 16175177957) (lf 131952938975276))) (node (node (lf 11342651529) (lf 62125695672337) (lf 123709622509721) (lf 8523833451)) (node (lf 10671562903) (lf 69823350956091) (lf 9371954918370892693662) (lf 3326217)) (node (lf 6509830175) (lf 40136939708425) (lf 127008828350631) (lf 13422362631)) (node (lf 128104447402149) (lf 62128917192721) (lf 69826438324327) (lf 12885549120))) (node (node (lf 9961593105864873607174) (lf 106114751733905) (lf 14967087323) (lf 16846266557)) (node (lf 119307817394325) (lf 17114325151) (lf 123709890961617) (lf 3326247)) (node (lf 123708011454623) (lf 8560262142083443753096) (lf 132506789159081) (lf 116558433779736)) (node (lf 128654538801323) (lf 6107603027) (lf 9372026984762365821102) (lf 13893173320))) (node (node (lf 10805715085) (lf 12819161239) (lf 6510321741) (lf 572024230804963390)) (node (lf 6241394715) (lf 581699) (lf 7181459491) (lf 3162443)) (node (lf 55528357404707) (lf 6241787981) (lf 16040943787) (lf 123156577386536)) (node (lf 8707709976289488486564) (lf 121510599237843) (lf 141303419347153) (lf 17046683727)))) (node (node (node (lf 319495) (lf 16040583343) (lf 122610110881943) (lf 549504032302579762)) (node (lf 5704458261) (lf 1126003273486385306) (lf 105785658228184424664121374) (lf 3187075)) (node (lf 10805829783) (lf 15369674949) (lf 1892455) (lf 3244399)) (node (lf 126455515512999) (lf 909391) (lf 16175177901) (lf 109963645616186))) (node (node (lf 110511187435657) (lf 62126769446929) (lf 119311307448473) (lf 8255135803)) (node (lf 117658348617879) (lf 69823216705567) (lf 53332555735073) (lf 3244303)) (node (lf 2214797329) (lf 43985364631560) (lf 1044962122311188646) (lf 15033171975)) (node (lf 1044931881915957412) (lf 132505178579145) (lf 110621361578709332567638062) (lf 123158187999296))) (node (node (lf 1695903) (lf 7084346957107568115856) (lf 14967070931) (lf 15906611389)) (node (lf 972865490711134344) (lf 292768064398032928) (lf 141302345441441) (lf 3277119)) (node (lf 123708011454609) (lf 876623) (lf 1925227) (lf 126454038577176)) (node (lf 59926403964965) (lf 14698586323) (lf 62129856716849) (lf 139651399532616))) (node (node (lf 11879587985) (lf 1360022) (lf 14832853205) (lf 140203773386943)) (node (lf 6241394701) (lf 46734412161093) (lf 15772475619) (lf 3293515)) (node (lf 125905692598437) (lf 7315497029) (lf 62129722712109) (lf 139649252048936)) (node (lf 4228259887) (lf 990910679573217476) (lf 9445818464107210014928) (lf 125358553464916))))) (node (node (node (node (node (lf 1220745) (lf 131955757547606) (lf 1220745) (lf 1220745)) (lf 7449468967) (lf 1761367) (lf 9445818463007429755056)) (node (lf 1812111379) (lf 3825541145) (lf 1826911) (lf 1148555359906676926)) (node (lf 50579279872012) (lf 11953940561512800755778) (lf 59930162274341) (lf 3342673)) (node (lf 15369347237) (lf 14832771277) (lf 59930162339885) (lf 11543371820))) (node (node (lf 40134926016521) (lf 62125695688745) (lf 972895731106496662) (lf 1040503)) (node (lf 1745045) (lf 12953559213) (lf 140202833862871) (lf 3293443)) (node (lf 14966579355) (lf 98531217821735768159698950) (lf 531485236082032678) (lf 3187075)) (node (lf 26940786647049) (lf 1712209) (lf 1957999) (lf 123157785346106))) (node (node (lf 1207006484530069517) (lf 106114751783081) (lf 1008925627771322520) (lf 17114816747)) (node (lf 252219172996694036) (lf 12953575583) (lf 53332488618016) (lf 3211543)) (node (lf 6510092321) (lf 119311039013001) (lf 128108608659625) (lf 94568200896536)) (node (lf 32438747504683) (lf 132506252353737) (lf 140203907735783) (lf 1695811))) (node (node (lf 2214731785) (lf 1378133375235407890) (lf 9224371956933029675162) (lf 140753327849660)) (node (lf 3959644179) (lf 35737886392352) (lf 9445746396616225063072) (lf 3260741)) (node (lf 6644080675) (lf 1925325) (lf 7449960491) (lf 105564391079976)) (node (lf 216197523944275980) (lf 46734814781461) (lf 62129655382064) (lf 15033172047)))) (node (node (node (node (lf 1613965) (lf 131956428636256) (lf 1613965) (lf 1613965)) (lf 12819243183) (lf 531472590289027094) (lf 974899)) (node (lf 3422740499) (lf 549473243359494170) (lf 69825498701911) (lf 141304358904033)) (node (lf 6375612447) (lf 13758963909) (lf 59380406452260) (lf 3318163)) (node (lf 56627600613411) (lf 15906611405) (lf 132507057873069) (lf 123156845821996))) (node (node (lf 9740205152083120300038) (lf 62125695672361) (lf 119311441764553) (lf 8523800663)) (node (lf 47830836387863) (lf 1564735) (lf 140202699579551) (lf 3211529)) (node (lf 1318945) (lf 126458200178887) (lf 131407277777063) (lf 11543085063)) (node (lf 252227970163589128) (lf 62128917192777) (lf 69826572574823) (lf 139650460008506))) (node (node (lf 253959) (lf 106114751766673) (lf 8255152219) (lf 17249034461)) (node (lf 119307280507029) (lf 12819325103) (lf 123710025212065) (lf 3211559)) (node (lf 53330676293649) (lf 8560226109437932765320) (lf 132506789388489) (lf 109961363914776)) (node (lf 102816082665643) (lf 8855378520966094717072) (lf 140203773485231) (lf 16107044931))) (node (node (lf 5436088337) (lf 1540244) (lf 6241869909) (lf 69826438225983)) (node (lf 12483543195) (lf 9445602264933595480224) (lf 6778806307) (lf 3227975)) (node (lf 1351717) (lf 128657491869900) (lf 15906726115) (lf 13892911144)) (node (lf 486415151055273996) (lf 46734747664404) (lf 132507192107185) (lf 15436734566)))) (node (node (node (node (lf 882795696851353736) (lf 131956831289446) (lf 882795696851353736) (lf 882795696851353736)) (lf 16040452267) (lf 119311441748167) (lf 811091)) (node (lf 1677893651) (lf 105016045559979) (lf 52232909938719) (lf 17248821441)) (node (lf 6375596055) (lf 125908377247941) (lf 1044961022799544484) (lf 3309933)) (node (lf 11745435815) (lf 663631) (lf 132507057823949) (lf 139649520484396))) (node (node (lf 13490135177) (lf 35737416572945) (lf 119311441666201) (lf 8523833435)) (node (lf 118208171548823) (lf 69823350956079) (lf 9371950412022486253726) (lf 3195149)) (node (lf 35736342749209) (lf 44535120437257) (lf 131407143297191) (lf 1695751)) (node (lf 97318121824393) (lf 101553310987325458780586000) (lf 69826438324271) (lf 13893107776))) (node (node (lf 1302673) (lf 132504104607913) (lf 14832853203) (lf 16846135485)) (node (lf 720660063086346376) (lf 9371810785588751483038) (lf 141302345474265) (lf 3195179)) (node (lf 106113677861009) (lf 647245) (lf 1080992019110461608) (lf 117657945423896)) (node (lf 128655344124075) (lf 5704933395) (lf 9372022478413690945710) (lf 116561655005256))) (node (node (lf 10805715081) (lf 12752044182) (lf 6241820749) (lf 572024230268092478)) (node (lf 6241345549) (lf 680003) (lf 106993846205060452603936802) (lf 3195211)) (node (lf 55528357437477) (lf 7315529805) (lf 9224444023324234498218) (lf 125355600674856)) (node (lf 8707709976289488486540) (lf 121510330785989) (lf 132507057660081) (lf 17047347326)))) (node (node (node (lf 581639) (lf 1450033) (lf 122609976631447) (lf 2056419)) (node (lf 1243039678253408274) (lf 12953559227) (lf 105785658223678075989245982) (lf 3195139)) (node (lf 12819112095) (lf 1630279) (lf 61029808365639) (lf 3285391)) (node (lf 1384489) (lf 1712335) (lf 15906676941) (lf 12482895930))) (node (node (lf 110512261177481) (lf 91880723694654925561987088) (lf 123709622395033) (lf 2089211)) (node (lf 1253401) (lf 11732417495893935505438) (lf 53332622934096) (lf 3260687)) (node (lf 4362346521) (lf 43985364615176) (lf 1071984270166769830) (lf 15301640199)) (node (lf 1044928033423917192) (lf 114912724066449) (lf 110621361574202983892762670) (lf 125357211287616))) (node (node (lf 1695919) (lf 8855234388183685070992) (lf 16846151899) (lf 140754267504860)) (node (lf 972865490711117960) (lf 35738289111088) (lf 9445746397716005191888) (lf 3350935)) (node (lf 864779649745617040) (lf 876635) (lf 7449976939) (lf 131951596797976)) (node (lf 26941055082509) (lf 14698602707) (lf 62129789829200) (lf 14227767375))) (node (node (lf 14027071633) (lf 12752044182) (lf 15101305045) (lf 1153061709118554334)) (node (lf 17593931038732) (lf 55530505183301) (lf 128658297356515) (lf 3342667)) (node (lf 1384613) (lf 5167947789) (lf 59930565189677) (lf 102266124582956)) (node (lf 7449485359) (lf 990910679573217428) (lf 9445818464107210014896) (lf 126458065109076))))) (node (node (node (node (node (lf 1351817) (lf 139652339056726) (lf 1351817) (lf 1351817)) (lf 7449600047) (lf 52232641372183) (lf 1007735)) (node (lf 3422724115) (lf 1531963) (lf 53332690034775) (lf 17249067249)) (node (lf 50579682525196) (lf 11953940565911115702338) (lf 59380406698052) (lf 3211615)) (node (lf 1876133) (lf 15906513101) (lf 13429734148749316948012) (lf 13892943916))) (node (node (lf 40134926082057) (lf 62126769446959) (lf 999917878962077846) (lf 974951)) (node (lf 1237015) (lf 1581245) (lf 123710025162911) (lf 3326211)) (node (lf 12819095703) (lf 127008023060679) (lf 131407277777123) (lf 3219847)) (node (lf 252227970163589156) (lf 53331750395977) (lf 62129856929895) (lf 125356808634426))) (node (node (lf 253969) (lf 132503030849705) (lf 1794139) (lf 17114816731)) (node (lf 252215324504653832) (lf 17114341567) (lf 123710025212121) (lf 3227927)) (node (lf 35736342700049) (lf 128107668906121) (lf 132506789404873) (lf 102264782405656)) (node (lf 32438613270563) (lf 123709085524113) (lf 132507192058031) (lf 14227767363))) (node (node (lf 3288473609) (lf 12684927125) (lf 1810525) (lf 2089087)) (node (lf 6107389979) (lf 869299194305052832) (lf 1859683) (lf 3342661)) (node (lf 2886000675) (lf 1794255) (lf 7181459499) (lf 11274838056)) (node (lf 486415151055323172) (lf 51132995510293) (lf 132507192107241) (lf 15034081376)))) (node (node (node (node (lf 1351829) (lf 139653010145376) (lf 1351829) (lf 1351829)) (lf 16040468655) (lf 531476438915268630) (lf 1007715)) (node (lf 5570256915) (lf 549473243359428634) (lf 53332690001951) (lf 141304358904001)) (node (lf 4228112411) (lf 125908377215173) (lf 130307497681093) (lf 3342687)) (node (lf 56628003282983) (lf 14832738445) (lf 15906726117) (lf 125355869110316))) (node (node (lf 11342585993) (lf 35737416605713) (lf 119311441764505) (lf 7986798679)) (node (lf 10256524826167014998022) (lf 35738356244527) (lf 8265145767599913156766) (lf 3227913)) (node (lf 2214846489) (lf 1646665) (lf 128108608413863) (lf 12482723847)) (node (lf 252227970163572744) (lf 53331750363153) (lf 62129856897071) (lf 12885450816))) (node (node (lf 647199) (lf 132504104607917) (lf 6376087579) (lf 17249034429)) (node (lf 119307817394327) (lf 17114325179) (lf 141302345490649) (lf 3227943)) (node (lf 106113677910169) (lf 8560262138234951729288) (lf 132506789388457) (lf 10201194520)) (node (lf 129205167038635) (lf 1728595) (lf 140203773452463) (lf 17046683715))) (node (node (lf 5436219409) (lf 1343636) (lf 53332555767885) (lf 572024230805094494)) (node (lf 14631026843) (lf 1153027620096835744) (lf 7181492323) (lf 3260743)) (node (lf 24741763391523) (lf 1679437) (lf 15906726059) (lf 116559507521576)) (node (lf 103915728511141) (lf 414377900465750036) (lf 141303419347177) (lf 16107044943)))) (node (node (node (node (lf 73735) (lf 139653412798566) (lf 73735) (lf 73735)) (lf 12819226791) (lf 119311441748119) (lf 811059)) (node (lf 46730922074131) (lf 1126004373065261226) (lf 69825364418591) (lf 1157564758318907584)) (node (lf 6375858207) (lf 14295867589) (lf 1062975421309026468) (lf 3342701)) (node (lf 15503532199) (lf 647239) (lf 132507057823917) (lf 105565599039546))) (node (node (lf 13490266249) (lf 62126769446953) (lf 123709622493385) (lf 8523833403)) (node (lf 14429659287) (lf 69823350956063) (lf 1843297) (lf 3162383)) (node (lf 53328528793625) (lf 43985364631620) (lf 1071984270166999238) (lf 14227767303)) (node (lf 128104984289445) (lf 101553901283135817486237712) (lf 69826438291503) (lf 116561118134336))) (node (node (lf 1433745) (lf 132503030800529) (lf 16846135515) (lf 17248919741)) (node (lf 972865490711134356) (lf 1581121) (lf 141302345474209) (lf 3178801)) (node (lf 123705863905425) (lf 745549) (lf 1049465172316979368) (lf 123155503644696)) (node (lf 1417261) (lf 5839151123) (lf 1974385) (lf 117661166649416))) (node (node (lf 11879456905) (lf 1556646) (lf 123709890978005) (lf 572022031244836926)) (node (lf 2214764557) (lf 811075) (lf 15504023779) (lf 3244363)) (node (lf 11611218085) (lf 5436448781) (lf 1941613) (lf 126455112319016)) (node (lf 8707709976289488437388) (lf 121510330785941) (lf 141303419314385) (lf 117661971955796)))) (node (node (node (lf 1122313) (lf 26941189365801) (lf 122609976533143) (lf 2056403)) (node (lf 1253525) (lf 12685107373) (lf 123710025195735) (lf 3227907)) (node (lf 14966595743) (lf 56630687899719) (lf 531485236082262086) (lf 3309935)) (node (lf 26940786663461) (lf 1695943) (lf 15906676909) (lf 13893058618))) (node (node (lf 110512261243017) (lf 97318524526761) (lf 1008925627905638600) (lf 2056427)) (node (lf 18143619768341) (lf 11732696719070832476190) (lf 436900847076114464) (lf 3293455)) (node (lf 6509830169) (lf 114912455614661) (lf 1071983720075411622) (lf 16107044871)) (node (lf 1044931881915957384) (lf 132506252353741) (lf 132507192090855) (lf 126456722931776))) (node (node (lf 113261375897744) (lf 8855301943827497320592) (lf 14967070875) (lf 140754267504828)) (node (lf 1269787) (lf 35738289111072) (lf 9445746397716005191840) (lf 3178821)) (node (lf 1008911880453079184) (lf 12175328519692063703106) (lf 7315742819) (lf 139648178307096)) (node (lf 59926672416805) (lf 119861130461395) (lf 62129789829168) (lf 14228774996))) (node (node (lf 14027202705) (lf 35737953443865) (lf 15101305037) (lf 1153061709118554302)) (node (lf 414348759649124364) (lf 55531042054213) (lf 1876069) (lf 3178833)) (node (lf 15369314469) (lf 7315628109) (lf 62129722662989) (lf 105564659515436)) (node (lf 4228243499) (lf 972894631594852500) (lf 8892402629997261095088) (lf 131955623329876))))))
set_option maxRecDepth 524288 in
private def p2478313 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xfea1c8c86f0c7a24343bd89570f860f8c3ed87f5119e0a044be86530caa0aac3ca822912de203c1dc839104dd25f6437826a92f7060c3ca48d1825a0b92437c63d12ae1f0c43782ab11a2203c0a2897c91a31954327863d12ae1f0c1f187db0fea233c468863d055625ea4bec63d12f724343bd89570f8625e64b5879492ef069c4bac2ad12e7062413b495b876e24ee02986ff0e4a1ada486c63d0fea233c1f187db12762434409493b8b3a05fc49d490d8c7a25d43af895b121a05b44ab87c304d622ec3ca813d12e6250c40c497592b624340b6884e921b18f44868819103e25ce31e83e30fb6154c4ab87c30fea233c1dd85990c7e193c32a85fb0c0a083c10e85d512de203c46882db055a25c60cb827691a304b409e88d10ebd25be0a282e4924f1a44493490d8c7a24342c0896e921b18f44ab87c307c61f6c48088170a9624344b7c795104f0aac413490d8c3a08c42ef85a5121925a61c383850cc921d61e883ea87c70f8c327887492cf061413843e38c7a21d415387c30fea233c1f188130b3a19544b48187028a203c30e851704de0be41c1809312ce226c40349698c7a21d41558795054e1f0c3fa88cf07c6204c2ce865512d21dec4b5c22912d525b62a0851292d70a0417249698c3a05fc289851704de153c17c83830126206411888991136203c403896705ca0b8414182ad04f202dc3af4967825a04f427284330ebd21d631e83e310ea204a4b2c09b127d258e01381ae92c30eb4262495f92ae1f0a4aec16d04d5256e31e895b114e1f0a4adc63d05061d7c34fc17d109d0f8e17f83e30c7a1fd4467836f0f9e1d043f9869f0d4305b4137469f9296142c04c861509d613b400183e90d3e11b435086f78dee0d7a1f1c95b02fa024c31e87f5119e0dbc3e787410fe618c44a583ed07e2182c30a861907a60f541f1826b05561e540b9857d1055256e049863d0ef6003c4a5817511761e524acc4e90a0d255e153887092ab0bfc28649538312069a4a8c14b0189253e2388944929b1604284494b8a1618541f64949846e0b924a3c2ff1135251617f83f0928708c41724941855a09da49fc13f127b009c065493b8c3a24e62a88512926f02dc13c49358aa61812468c43d11a1242631e87f5119e18fc30f890887230c3400583908df308c416e46a386be1a8c37c43098c3e0c2421683fa926704f40624931804e031a497c13d05ca08a41558794905f187427c882f0cb924b618985148303183c2844009830206f40048514909b0544426492b875a0cea494c0b704f5249e332865f0c7e20ba492c4f7064e150c29d48cd919a197c1c488ce923b11ec48e492388b203ba15fc053057e1b6e35e871d0db5248608f807b00bd247e0528400923b0f6c20048e3854e238a48dc5990bf524662e0891686930d240048350922f162c2fd491587b60fea489c31306a52446123805e921f02841ff490d832e14e2484c8331211242e2c98828916f18f445b490986120fea483c2a70cc1092612c824900bd24162cc836c8de701ec107805e8d371a6c379835e87c7186c1f18506920702dc45a490189d2142247fc7270d3923f61d985e491f7048c07648cd8cca19842c58599119923e62ae85610a0d23de1e8840a91eb0ce403483368cef18641f646758cee181c33a48f38c6e0a2a306c60d0c2619ca478c7ff0d221fe2477c5c9048e180a458c159116123b634888a091d70f3c21148e9861e1442473c5ad0bb9239630e866291c71a2c44448e1864e10a246fc6f506bd23760bf827091b705fc13748d98f7a164c3e048d7894a1a0246ac48d0ce5234e15682e091a30ee427248cf8c7e2336320836c91970f1421e84e485971a2c17582c985920b2c02f48c9832a017a463c4f70a2123162cf85129187164c28948c18aee22fe233865c917b0b4c13c48bb855609aa45cc63d0cb922de2e2867e8ddf1c7437748b5864e1092459c471020d22c634a82ee915f13a428548ad858e19fa455c20d1153047402f48a7854e207a452c24500bd228e153826a9143166c32f489f87b60ff244ec65f0cca18fc419489b87a20fb244cc47107e1225e2cf865e8dab1c9c36a4895878a0d42449c6890f75215e2c78856912302ec13c488f814609b2446c05306be1ae439386f4911709dc13d81270175222631e865e910f0f642124885814a09ba441c18504d5220618d840090ff028c43ec2a704d921ee2388879828a130243bc18704dd21d60c3826a90e709fc171487184d621be007826c90db0ab4435c0a704f121a6321862290cf0c6c28b486589ee151429c48638b5a177a430c48d0981217e114885d827a0b9242dc0a504e121660cb82770a7614f427d821b0ba5215e2ce836c90ab0f6c311485387b21082428c17f109f027c137484d82ae017a425c053005a1adc39286aa8d831bc4354c0530d521b02424c2f907d9165e2cb81850a25211e0ea81f4908b05fc41c48438506210609e82de907f060c137483d828a0b7a41dc4fd0c4520e62a78257038201e430248378006014c34e87270d7120d600186a10d3d20ce23d848106d920c6169805e905f11e423f836c905b024c138482b80060d7c34f87230ded20a6153865e8daf1adc39286d6904f05dc13548258a92065c0df48238f361e9c3d0882185fe0fa240fc17d04d520761d584730989206e23584870981) (q (ReplayFast.packedGroup 6 0x163c3314a398566210251bc5a50cfd093617782eb058a0932431c6650cc215dc4318314930b06244c24a358f6a0db2519c019002e031a518c2b5056e1a92517c3b70d361bfa516c27f046e2172515c6370566280a514c1750a11289e2b585d0943f09e450f827a944b026c511c47107d5288631b8a02943f085c0cd4a1d8c6e280250dc1851175286627382f90a15268611685811341285e2348a1588de1bf2509c2b305b928464ab8748941f05142624a0d8a36066a505c1830e8928260a282e0940f16a43704a05830e144a501c62d11a9280631585ad0ce127fe0c188ba93fb1a94374832293f713a429149f985fe252a4fbc2a913eb166c33249f38912124444649f18042052406549ef838e13c40b549ed88e213024f5c22b008207b24f4c787120a1e4a4f3c3d507d527963da83e693c71e7c1f349e18b0225524efc6370ce20a4c100856513bb014c38f85b887cf1984332863f0c8216841b6433d804e0eb449e833d07ce13124edc22905b924ae013892a93b30ab4242868093af071441b49d5845a17924e9c3970d820c924c6c2310bc901c602083af00e1237e0ba81ae8e4f1dac3b388368e4b187c1fe47238d521c3a38ec5cb09f615d2389c4f90c451c461c6838b0801020601780808e1b13ac30d46fb89da186a376c7df039e0db236ec64113190cb61cf832c86530e7c194432b873e0caa192c39706490c8e1cb832286430e5c190432585e60c92191c2f306450c8617983208d4f1b7435346d38dba1b4a359c6dd0d650d7e386835e80a71c3402940038e1a000a358c70d0d611b9638e86e484cb1c8c13244f58e4613d2367c7230d9d1b1e39186c68d871c8c36146e98e461bb235dc7270d751b8639388de8d3b1c9c34e46d98e4e1b8235ac7270d691ade39286b68d971c9436546bf8e4a1ba227ac71309e91aee38884f486bf1bec1af42658db20992029c6bf00a51ade35b80528d4b1aec02940038d4a000a353c6a7000526c64d389b08deb0e6c37a492f85ee24ba498c2851261212e00b884a9337154c4cd498d87b6263248cc6871231064e00d81928323006c0c840af803202ba27ac2f709e916ee1cd85ba876f0e541db430585e20c122dcc39b0b7116f61cd85bc893b0e6424e44998732126224dc39909350c1e178830686070bc4181402d802e00b2015c017005500a600b8028864b00741924323803a0c8a190c01d06410ed61ca83b48163006405846f387461bca490c3a112410f361ce83cc8ba30e8c2e844b1874212c22e9c3a30ba512d61d084b4895f0e8425744b3874212ca2eac3a30ba927462d689cf89d2148229bc3270a6d1af635e805291ff000c47f86c48db719c42ef82250cde177c08b8239057b1b6c15e469d8d3a000a455c5a50a41094603d88aa84870944121805e8deb0d7c2dc86f50e4e1c624e6c0b904f1115e22b84530d0107d61c6838f03e9272e05b842693930e141c686008adf192c2b78296938f03bc14c49c5892e124c44649c387ca0fa24e0c5cb0cfd26fe19384268db71b6c02946bd8e3a1af24dec45708b20a624ddc7a50f5a12343d149b98a8e171430149b7803e0d424dac3d107d10f9630a83e50a1526ce1d1839f0a79232613c8277016623224d8c6030c0a0e342b5836c935f11542298420935b0b14161805e914b094c452483185a220c24d5c0b701b526a601c8080934f0e8c1ce8602934b0f4420649a3800e03524d0c3ad0bc9267e2a68510932b13dc4ca499d814e1214211499b84ae00f40df46998e4a1a6400146e38e461b8a4ccc5430a6d1abe39186ae932f0b3c33f49958b8a14da37ec6fd06bd264e08d8278932315dc331498f87b210b41fe498d88f611924c5c3af067522a613d8279042e22a24c4c17512012616053827492b30bfc1f6492f89de13c441549278c220faa48fc18904f5242617f8958919f009c44ec3ad06791b5e242842887730c7c291424d849a090402f423d847a1b5c0294317827e131218ac63d0fea18fc1c888011066233c30f861d062e0c5440943178c7a1fd431f8391100220cc467861f07720c5c1fd43b98c7a0e44400891f101e1fd446783b91032166449389090ebe0a9c3e18283077e18fc419861f086e10ac19480a508020be444e892f0ef52276137861d02da22bc40b85490a7606c430243b98c7a247c40789090ebe0ee43fa863f0722200441988cf0c3e261444e838b07f6100421b80930fb6207c3bd8987850a24f24c2c63d12121d7c1dc82a705561f0c3ca898384620a0c17246b98d72014a4bfc63d07220294400491f8c7a1fd431f8391100220cc30f897f123d2606141823112dd25fe31e89090ebe0ee41c888010fea233c31f838b0706227415382ab0f861e54141896f12d60874118877b10321814300854905be175410c8940862b167418a889d0802099c28b497d863e2436274851e921318f41dc87f50c7e0e444008833119e187c05184010716227415382ab0f861e544b5877b0c7a0e44400887f81460f8e0be826e877318f43fa863f0722200441988cf025a0ee43af83e3101e0514437c87f0f85195631e8391100210ec48443b98c7a0ee409e87c2877318f43fa8391100204fc40783b9054e22721dcc63d0fea233c1c888010c7e20cc09683b908561904329838705d6138409584b48773187c1dc43e38c3e10e41dcc4e50706) (ReplayFast.packedGroup 6 0xa9c4ad833d044a296433186bb0d72124409b85da94b31e743cc872f0f3e298a35dc22d0efa1e743cc85770b3e1e9c52c8a64867b0a143128a4513e21e743cc872f156e16a42d88a73092204dc33984c30d760cf4062860f0c22176437e86f701520fb435386e3060a2aee0b88508956f19c42ef8631132129ce3ce87990e5e1e7c50385770cc6298e318863f0c8219c4339836d0b520dbc4f9495b8f2e0a9c34a87a5050a27c4156895b14c608741734a638f2e0a9c531820312ba069a531c79d0e5e0af24adc13704cb044c062408d8e8e0a1404682ab02c7217c3be408d8e8e2adc04d82850c4a28b43d586910f4a052c49e89510f562a843ce872f0f3e023411482230efa166c331863f0c820db41b784710982131453e895a811b029c522879d0e5e0b8c15682b5056e28c435c8a630cc618c413e8a73031202341328163034d298e3ce87990aee166c2c9877d0f4e05d44a5830114c6142255cc13d0d352a860108aa0956f1eb434486870f4a1eac27a8746955b052c172408b81162ab45084ab382861312503c5e5140e0ecc35c4aad955a0a041598ab30eba1a4455ac83d0ead2ace55682b315630a04557c23705b92ab63af868b0d121a1c3a487570eba2aae1408aa9846e25ba2d5c69d106a1ae42d586f68117026c0454aa78566276a552c02703552a8e23484c0953f006400b80c882cb122c260408b850a022c0b28021153e2a744498aa1828e032a54fc28513e105960b28a9b153a28b44494a9d8d161a54407489391261f0a54dca9b10321a444074a9b8d121a1c4064a99872a0e6c2f14a9786e60dc41f8416582ca2a563058a2493db167c408469b846e0b8a0b2c28502ca04dc062811513d9140637e869b0d4e1b7c13086fb06090596142816502961404533c223142b0abc1714501850a052c281893d12a228cc27a85008a070e541cc84c28a03052c5228a610d6e1ae435e86a50dbe1bfc38586c90a0616d428086390dc1140e1e883d5016114065228a6107da16d437083b7060a130c275849d0c3602ac130883489eb0a140c5c14b129105965228a6107222a4c5428a67044a13d40b286e1075611bc2f2837b07e105960b28611144905963838225050a28cc522816507a20f5424e86bb031513d62d585df0aee15ec33182a705561dfa0c5ca4514c21bf434d86df14c20a14353818b035a069c0138171142905961128a33148a29841f685b50a02059430d8261106a1a6437b86df0b56178c2ef83ad0af20c120b2c22509ea062c0b281a68a03089400082630c3613d627a85610abe177a27ac2250d361bdc36f84f50bc6177c1d68501060913d611285af040a13d428181a695271fcc34587b294cf0a145198a4514c21ae453386110c7229e62da86e094cf0a1451986bd0e161ae435b86df050a28cc5308a79148a28941e8849d0d760a144b28a15860a226235dc3ab08de12f2045c2851472022a2dac3eb06f20fb2045c285011627c42da8567850a189401080cb00da01ac0248a61146617940d685e3035e15742d681610ace098c35d456782c2298431b85670d771a7436681928acf05841ea83ed0c36064c28286bb0d99022e2b3808b0b6b16d43dd86910f8116d634a86931019022e142862514c22904519863714e2291409f893d018a299c15c8671144208042da808b05261864130826307d61a9c50a408b948a298404580b10d8a1b842378899151b0dc42624a6794c218dc53886b914ce29ce53886a50dd21af43648a4514e602c41e8848d0812186c337851d064529ce35c8a6100020f5453983ed0c360c04531c4eb0dc126662be86e08acf2a341428625148218dc5388a3314d21af4364870b0d7229844ab8a670c4a18dc1428a3314c229c45488a630f7a29042b389990d392a461e980e708da29ec22849998c4a29c454883d10f7202c424c89310cde1ec42d285ad0f7e13dc1938998952329841f5861b08ea13cc370456794c20f5407283eb0c360a4423684750ace1b82547ca7b09312a36312828514d22984520863714e2297e09f8a5e94c30bd417883ec94bf0a1449e8a330d6e1b7c35c86370c4a29e4530887514be226a545c13505620b7a544c7e50d221fba543c223055e0b72542ca830f861a1c3e04a838d161a4c40c4a818b3e198a520c637021a29040624a7f846a051c1714a7d826a04540624a7b87a611241f54a79948a298a53bc3d308d212242284a7587a20f5447fc8ff0161290631b8115148129ce35b86b90dbe1a741ea83eb07da0de4182410d821604343394a7187360e643374a6d84c229b2530c0c5148a27c435c86bd0db2298c3648a61016129be31b8491148129b60b884ed07ca186a535c57b0b061b82503c5e50bbe0eac5034a698c6e0ae42d8867094c7298c533c26104c61a72531ca671492298c4a54a6782e21a741ea861b0a060fb2532ca490a1a298e18086e094c30f541f583ed14bf11bc18248e591ca145a52ec76d06d9296e0c1826894b305b445d4a5792ae1d9252ac57f0ded294e1598a1c94a30b141244a4f846e069a526c2a5030609aa525c5ad0c5619ba2edc4c30bb619d2524c57909d61422523c0a7018929161e9846907d512e62f184b90ce9290e2d485790bbd290615d8672933f0c2c4cf4a3f813611c4512810109820f3c06f848508c928f628481a709ce062429c4a3b8c7e))) (q (ReplayFast.packedGroup 6 0x281c2f185770b5a198c3bb861f11c11c9e3128a6f0ed604fc3128a691096032a279c74301361de451c877b0d121dcc0a58a95142a2a2c467814b0196254452287670e561dac35c86bd0d521c2c46b884b075a2584261846f093a1b841e880ab0e4e0984279861a94a3169c28f4a1584760b92467c227119d277e163868293770bbc52882ea933f0ab4175493b8642148a46bc6110c7218ec2da86fc82c306bc0b081ac919f052c50a4863832606b227ac18f0a410f9e5248a650afe1b821bcc09701520312185c2c704ed0b9e2bf85790a0a1bf435383d5012e0fb207ac5df0bca0814047c93b0769022e04587a10ea6023c3a9828501ea0a9c15587b70527217c3c44163827a260a07ac66501ea1ffc2cc858b0182190433040f58ea60b9c14987b70c6e18943328577050a1f743ef87370cc20f9c31f86410f120304116836f12d216743fd817502c61fe4270848514d206bc4b1850d0ce6008418182bb01e90a4e14287df07ce0a4a173c3150cc1024632080c0811f1e84047809110020a1415382ab0f6e0a4e5538788826b052c16f408f8f4202444008285011e04d43ff869314721eda09ac6630c7e1904060836f10021e8409a878905261edc34a87f902c61fec173818711c90b9e17c830b119e1f52149c801050a2a9a09ac6630c7e1904060836f0f4204d43db86950ff2058c44187fa82c718941428a690c6e1f743e3873712ba058c524821d047227cc33982ad05cd058e53486370fba1f1c39b8a43034e06bc0c4802113e625043394135850a1e841598ab8811f02444008625050a1f743e387370aee023c3fd8a3b0b3e164c2ce87890ffe03041168447154e1edc34a87f914d229bc503408f8aee02444008625050a1f7439b808f0f122a9c0ba87b714b2143434a86930ff21ffc537822d0bca258c1d583b3060603d637186a4811f024440086250aee1f743e3873703ae166c2d085910ffe29a404787b70d2a1fe453780c1088e281c11c86a912ba292428686fd06f20eac18b40c18fbe0db2047c625050a29a431b82d7056608dc529869705c629fc33985e5148612dc09a86b70dfe023c4b1850d06e20ed2047c6bd0e161ae436a86a50d9e1ba431b8171106a064c0e58263035a0a4c01380c101d2023c191840d0931024634586890d0e1edc3fc84f50ffd022e04580910e8e03d44388163054e0aac3a48aa70e8903ee320863f0ea20db207ac75f072203d407d816385020a9c3a440fb81f61d6409b865d0eba15dc2cf8745045a177c2d282a70e920cf44ed40fb854e0aac32e87490e8a15dc0ba822912de1d5c4ed82e503da0ab407b80fb11ae21d43aa40f587221982048c08b01221e7c0b1861d0c7a18fc320831506da189407a886293330be428b4863850a19944f189690aee16642ce877d0f561e9c116817510c6177c4b181a70a121ea42d2879b0312185451e853f063a0c9c1a187a309ca26ec204416381ea198209bc5930cb903d614282a70556058c3cb4091826e03d4048491f8c7e190451a490593ca241207ac09b01e9236611581ae83d728d42cc87c081eb0a143128a611466290431b8a7114be0a9c1558a9114721f043bf88d90cba187431f864114c626643de89df14b21ae451a836f133e1b8407a87b10aba259433787bb090a0efc27040f5850a1894519863714e229045318a590d4a1b8c35c8a9114c21b840e481eb123e0fb41f8861901ea0a4248fc285060a009c49881ab014e247a4efc2850c4a29845198a4102da05bc28b851305f215341f687b114ea24c24ccc2850c4a298c31b8a9114c228cc5208a7102ea27e44a58a5906021ae44cc89de94c7008409d80ca94b318dc15c821f0ce208140d349df82ea189431b8a71120214244f589de91b30a143128a390c6e2a445308a33148229c42bb8a5911b1297e142862514c228cc520863714e2199433085770c7e19044f28905152227b44f48a5982ea27e44a589010a1227ac18089df8c2e185427586e10a021ae407282b913bd27b62cd85a112b527962c9859d12b71fc41b6490590221fac4824091813604dc04846bb8b3627b22b3c62911ed0bb63c985930f1d02461c8865d0aee198415582a7050a28cc53082ed0ace1f043d9877f0f76164c3de8175129614244fc83010c2e1824307861509d61ec45488501078a039404880ab09ca10c43dc456785560e4409e884105ca0ab411487950f261e342c58681094227a2176c2a70ace1f043da858b0b3204fc1764567850a0aac0a5885d04521e4c3c3858b0b320bb651f836c826f04dc04d8625050a18dc5388a41146629a42b386a90e1e1ae453086bb14b20ab415982ed054e0aac046877f152229ac4ad42ed8cca15dc4ad821d05da279252cca6114e219cc3388a7b093216a41e88a7893cb2794046495b94661ae453086370bca177c54b85a915221b8235dc2850c4a29a4520863714e2159c5308a5e8bb727943bf4137813604da2d5c86b08150cf6156867e826f0a145308a330722198432e82a7055615dc04685e50bbe0e541d285a5026e2a5c51687b50f861eec3bf84e1090a12943dc862911ee21d405580ad08da19fc41880610b5605bc0e381e6826f0a9c1c8885d0f8604fc23884c1090a19f2046c22d046e1dfa045c08b0e8e026c3a3808d0f2e1a543d282850d161eb43128a4513e21a4c3d5879d0e5e) (q (ReplayFast.packedGroup 6 0x7360e681f0976f1af436480b0976b073c2c685bf0ae92ece18a8bb188f6197207ac01b01e92b561798ad494eb0bd453a450185e2140236dca710db503d654c80f496a7140c5a94b9d8c5a2e72594c39b16512cd61cc8b34906f006441b4495873212524e2c39913892a4631d8a9093e70e644f944238c5e108a56ac39915a92d3e3108ad08d330bc434c4b2f8c6a2cba53ac01914e91a6e140869a80e3050c0384903886a240a550c27f15412af631d8abc93df09844f7496d89ee25b253bc63514ed274e00e89d293d327944f449ed8a8e2d3a463c593118d27962c889ec9127163c4f246bb953a224a176c6bb05d91c76322871c93ef1a4c4fb4baf8f0e0db25d6c79f06d92eae3fa836c95a710f45694a5187a60f5435386f10dfa0c845284ba788a612d25c3c5910cbd2bf6150866089371c3c24d48e5863e108e57e840c84a723941298245174d0d0e214834308452b56246848915a923960cb854b170d20ce18d851711ca13e44194ba98b1e197a5d3c9ad139a017a5d2c09b129d2e8e1d7814d09892e861d784c2973f13a41dc4b9d891a280c3088408973709ec0938276932f19244cb4b998b4e2e5e0e48568972b0aac32f4b9387be188a5c8c12904e92e3e34282730851097e0dd81bd04bd2e360ca82d104ed2e2e2b88622971318842004a7394e610325c3c277037e00f44d64b858c560ad42db8670970700441374b818c860a8414c426982fa09a25bfc7b704621e225bec7bf04621e425bdc7bd04621e3a5bcc2c105d1274631589d096ef0e8c1d0867c96eb15ac2ea4b7384621d125b8c03f03812dbe01e81c096db052c13f893c8243048405d4b6b89f616fc29f4b6981ae001406d41bd837601dc0de4b67863e18b4246851f0c1e19ba5b2c3d9085611f45684b638a960c9c29e47278c8e1c9a5b0c3ed16bf18542834b5d8c2e14225adc46b0912130252fc4eb14bd2d662d6852096af02dc217888696ab11ac24484bc8d331a6436f830296a707ec26284c100de045c3524b518d9e1a9245bc687116d231e2a088c69577150455d4b4f8b7e13ec29b4b4d8b7e13ec29c4b4b878a180a5a4c06700d217925a3c2c705d60ba44c986f2932b15044ca4b458b8a19f4095867e80cb01a403284c296871a7436681909683170445648bd816622f259fc09b10e92cf630b85229677025441a4b39831205b40dd4b03846a2c0a59bc2ff066d2cd6247848711192cce04986a0966302941364b2f892618b42d6866e965b0ad415b888c96570c442014b298b6216a44464b27800a003c0de4b25814a0f8a591c1890a492c862338b1f8126267258ec2b514012c6e04180ae963318ac2d6890c962f129c13c827b042e0b524bec62d0b5a25f258ac16d11092c4e33085ef0cc52c461d684c2961f2804307851e961b05f40dd4b0b93fe1df2584c19704f52bfe3198afe960f0f442044b05856a089c1714a558af22952581c14d05c90fee1ec83fa960316b450086750c6627ca57fc63511192b5e285801f15ad2bf630a851e95f713ec3114af988f60ff257bc6350cdd243e188890e92e725cc2904af58c0a17ec10785d495e70c7c28f4af1875a178a577c5810bbd2bb6320847b0cc1278e4f1877c95d70aac3be4873829621ca574c09f04d1208e1e883e110452b9e1ec862295cb18f43114ae380221462466c5930cbe233430e851087130e2428c48578f3e2b8c320863f10ae0db423f866495c7198432f847910af1e7c42b4ae1862a04da461c54f11852b7e09c82de95bb085c10c867e95b71bac190491184ae244256cc177053e09aa56bc2f906951ad609480ba808b011435a86b895ab0c8437486f68d83148428f818f0d812676062899d09811b06360832095a70f141a94ad187f62b3e00883fc956f15f455b4acd816e221a24ac6f7092a1a9241bc0ad015620da565c3030db21ab2564c5cd0cfd2b1e316848d0cdd2b1612782a505dd2b0e17f8ac18a0e18541f445618ac2186a55fc0e3025e040255ec0e714ed2aee27b85969573026c1f54ab789d628a2084c109022a130237dc2610df52a5613183d50c3529fe10281fd034d031e08480c694f707f437a4a7989d6141a539c6150a4529ae2e086450cf929960c3827094bf1bdc276883494b308a45564a5784460ad416e46d58daa1ae251fc35f0e2928ce2d48670942b0e541cc84bc933f0bd417883e892d324f418283f092a30e541cd85dc91af13b455d48499466298444647cb8126212239ec7e90f961cf444644f3811613cc3b148cf84621d82393c3dd0c4513ce3a184f30e4e0a0c3b2890712a20c5446b87788e4f13cc3b787430e4e1de4467876512a30a9c48389510cc9233e51c88ce92a316642c5864114b9233e3bd83910cba16642c58a5d027a210451f82ad0ee6128434047278e8613cc3938765119e235e3128a690c6e1d9c395876b054e241c332863f0c8215dc52e836f12d216843b0899f0ce619c424285a909c21dcc24489f314de08cc50348cf8ede0e4448347278e4e1994330863f0c820c5452e82b30b421be43b047278556058c3b044f38ede1d0c279828314ad13ce3a184f30d261a1c3b28a390ef513ce3a1877909e61d9434586950ef61dcc04d87650e4e04fc23889608e4f0a9c522862514de29a43b3872b0ed61da439383b30292130c06580c5090a123403380a70ee2) (ReplayFast.packedGroup 6 0xbfc4e1894497ef04e42604bf5918e164c009896c97e7065c13d80cd07c52fc6321865e97df27fc3c449a3823a268a5f6c06100bd2fae159883c859b0664166827c92f705b40d7822912f52fa631f8afa8673001c009834c80530ce447a802897cf173c16886849367006c4d949958d0e26524dcc3c91371270632289c097cb05540a7805e918b00ec06e417b8c8e12ac33e40b582f6231201cc0d701ba02d401c805e97c70a8c32f48258fda20925f0c31107fd2f7e2fd807f0bf926564ca8593118e0ca419f8ad897bb017c3da89cc8f3f1ed43cf4bdb8f6a09dc13c81990166017a5ecc03b00bd2f5e11b8af09043182c4104b4b8aa62d2a5eac5490b8a14f25e9c5cb09f614fa4d6c68b0c7a26b25e8c58f0a2d2f3e3228712979b007c19c4bc98d0e19825e3c48106d92ed62c78b778b3a0db25b2c48116a311ec5d54b47876e12f256cc5c50a8e17ea0f5c7c10b1607aa559c687026d284e2cc83bb0bf526f63da86810cfe12b42e4805e93772b740cd49ad968e22b2488c8a10f05234e08980c8919b029c464c18911530ab413a48a58c5e1fda42cc5c50a7121362408a3487eb18841fa851690671c3c24e464d898a112424e4253872225fc32687251001016e02d82529063016c45241f180b607c2417c05b1065093602d824c8feb016c46647ed80b624423f3c05b13750db602d836c8fbf016c4d6425180b609423dac05b10610b2602d82c88f3f016c464424380b6090a3c3c05b1151092602d82488e6b016c417465380b62132165c05b05950e8e02d885880bf016c02f43a180b626f41b640098a8a00221b4c21d0381002627b800880f301e403f81be86cf13ec3258bb486c318242c08a2883ab13041b984c283671b1c05841b185f60fa202ec2a30cc5016e4ab805d0362175c0d9836906c2209c02d879f0c860a84331826b02fe168a02dc1b10f6a06cc413878704620a1c02d83a10fea18f45bb8689028a1f9a02ec95706ce0d840ea87df0ca61cd402d87f516ee1a24241405b8f3e1ed40d8805d00b6199c1d147358f3e06c43da805d00b618f41c883a385aa294c1d187ec8ca7194c3c38ad90365194e0eb82a10c86017402d836903a6194a0eac1b10f6a11f43f3814511a6075432182a10e6907560d981b100ba0da43cf83a1043a08c43c382ab02ee07540f948d38f6a11f43f38145036206cc469879f074208c4413878687430e8417048d38ca2196c3da847d0fce05140d8873594261e1c39a823111a5284e0d9817710b527e617c834c93bf16a42b443a1855a0acc1d087f48edb0ecc55946f18d4e1bc21d1c971036706cc3b6429988ce26420d9c1b307460ab41b4836706c20e843fa82b3175a277c321829900b603ba4efc36906ce0d8415982a1175926ce5a8819287470a0455781b087430e841d1894f8c7a1a12491c4ed02d51fc618f84088fd7029c20747d382da024c4fc4751850225ba1cec09f04d906c61d1839d03621fc43e985fb0bfe1a4c34386910f6a26cc3a882810fd51d463e981b10fe20e741d185ff0bf61a4c34387f50f6a08743a88a130f3d1d463e981b10fe20e741d185ff0bf61a4c343869113661f9c3da821d129e1d440a582e3055a190c14c81b100b6248c331494f83621fc41ce83a30bfe17ec34986870d2226cc321894f0cc526ce3f3821d0fea1ed4150879f056628223e9c1b10fe20e741d181b30fa61a4430089b305020a0c3b68751036e213a4d9c39d03620e8c3f886910c0208741b3836906c22f243fa8a13175a269e32182a10cbd1f4e4ff87d2929f0d9c1b0826d0146120a3f5c81f0ed91cd602e83690e691f4e3f881b30f0e1f9c3e987eb0a9e1db4458c2810fc708a44b747d38fe206cc3f387e305020a0c3b687510aa61f4c1f180930146253a3f1c7e7036605140d887f106ce01741b4839d06c20e8c17282df043a0ab430086870fea0acc5d6864305421cd23e2c2a104d91cd60e982968bdf0ab441e439f829a1aa21c9c013080106ce4ab87b483630d9c44981b10fd60e4c3da81b30f0e05d414087eb0aee0e7c1d1822912021fb40d38a290312139c29f43938fd61fc44d385ef0be206c42bb87c507260d9c1b4839d074227a40ba89b30fea26243f685470fa622c44aa87df0e6a2d9423e87e309ba138421c812d0ea2009c46f80c911ae087c11588368e6b05d43e9862512aa1f7c3e28735073e0e8c3f38ab714521434273861505fa14fc0c481a70356087c1158027066627cc3a8840916ae1f8a458c2850ea20a9c13688b10126028c3f3894f929e1f7a4d9c3a10746277a4d3c9570362269c1b389e50f6a0a043f585770f0e05d411489010fda254c4d949a786ce224a329c923053506ce1b389e483631db40d88657103d06c65e387f1073a0e8c0d887b504aa180c0d988a283631fc45e381b103662f143cf826b04de194c5bb87f5013e1d44499c283147106c64d381b117920b5c02e805b04d609bc150809305aa09e4053809f0ea20a0c499485d850621725e5c28305b92f1e5e28bc7103d2f2631e868716ed2f1e453805d00b6195c3298b7705aa09da5e2c2a1103d06a610281fd035112e625c82e297871c041da498b8cbe0e343304025804a262a4f3c09713cd2f061e783ea977f2b5428f4bbd85fe2d825ddc5c10d052ee633982070cdd0966029871e83e30bbc17582590591)))) (q (q (ReplayFast.packedGroup 6 0x18e01284b905661f143a34045804a1d5c1cf8139055a0acc15b82b50e8e2e0406f847101261ca43a783f1028a03fc4b584c506fa018c0224139873e00943ab822708e2024c522875d0e521d2c3a7814d07e20fac30886150ce2050c3ac89c302720c042848a7f0aba1bd20a1c09307d6184433983f105f21ca43a588c70eb6050c54b8a0e873f00943ab82270eba12e42388757055a0acc3a38643054209c40c387591702037c53b856f056a0adc394863509661d541cf8547064e27b419c83bb0be60e84331439f8c860a84394874b0e9e1d6c48081830e8a08a455b839f035d18d63a689c3030e1d6225cc025156904e63348138844f175c01287570e521d2c34b856f16e6089c233846f08d21984332863101f612e42d08bbf0e8915be15682b30e8e190c22cc2a11702197c330898b08b215bc1b642278e521d2c0a68b73044e29141f583f10c220f443388a0109721d542d2875b06020bec3ac8aaf0e9a13dc3a1854b0a6d089e0a68bf70e521d2c04988dd0eb20f9452483e9060218d424489f31652089a46ecaaf11ba1d0a5b9c2ab16e60b725a3c6a913e61c145a34c438406148261cc5a1146912e63388c390ce5089e11384b89883078407e4c3f8c46119c5e04c3d86020fc261dc46f0756131261cc491165115a657f888d165213ac2b44c378b42198a587c5ad161d30be2cc8c2e97a313e45e84af987b62be261ac5450a2930ce2c083ad131930c61e7842097ef12445fb414d829a0b8c03784c4847f0e6c1cc8674839b08fc0e64c2f8b160db214dc8af0f7d03be14b80ef053516de1ba85b691ef16b447b4c2d96522bfc33846358cea19cc31a8b2881df048c0774a5b813e296a60ec58b018128fe2c589e88cd313a424488af05fe0c0433486711402050c2d98a3f177f053411782e28cd318cc3348bbe97e7004c1a7439f8aee161433186fd111a119c1cf8069098928fe48088af060216de51f8586827319cc33a86110c6618d42db85ad17e604e460e4c2b88f62f1a1cfc139073d1bc637883229587119c5614c1d829a1aa457f8a17097a0dc41f44c19860226d41bf850c93bb05b4285497980d63072057c39b13b90096012887f015d033600983fe815f009405787c30ef6028c1368979101d00960578801013e0f8c057880f0f8600943bd8c29019923de290860f149502be34f80ae91ab23dc46a47eb863e1faa46ac40f063e1f52464c4f90ae91fae3f588c88dab0f3c20440af8daa02bc01288d50f7e30a43dc8c2b0f6e028c61683cf183130b65f483fd109b11ec4264c2b87a23066246840b014e3062089c113081530a604f8c20980f11841ef4c018026100a5ffc01304dd02be05786d58daa1eea50fc29f04d91b1652b8c0505be301c17240af91aa02bc50f87b90126028c3db85ab88e221d2057c8d50f5e1ecc01287c50f2e30843dc848d015e1edc137816d030e1ef451088af055a0be41ff851d879e16aa057c48d0c6e02f45378bff0ace2b1c28e80a70b662a5406b80af025a30043624a1f8a36287a46ac09f11a92fee150826a91ab1f140128c2104da0aac5fd87630ee218dc15988d4984302dc06cc0d901ae01d43c34c1d80de130a475c8eb07d530461d284c4970b1c642dd40258d3e00925b3cc0b0f41232620486110c2a19cc4648522828719c45c285b313e50096012877b0f86203c0a18801014609b44bcc28105561f8c3ca4143804a1dec3e1880f1842033640383d1028a11c41f5809312f100960668c1d0f7e1eec3b281430f6e10bc21d80a30f721ec4136802505421e5a012cb670b6e123418f87310f6602f45378409081e00941eb8c108287033460e87bb0e621ebc3d980bd08e230a43dc848d07a2159c26084bd07d60fa40848b1b028603c41b886c50d9229dc37086bd0c662ee2614c0b7086a302c13d82790656085c16a89a30256024c5e08428984f027c43b4c2389d20bfc2854c1d983a1b563b982810da9307660e8c230ede10bc051877104da28ac612c2a10ec5308e60e814508e2308443087709843033450f4c1f85021f8c3c44c1d819a3074202839d05560a845fdc8b117f530761408c0b143e2fac3d14a1f816e287a5f1c64317c5066e0cd827680cb01940d74c1b85e60bd43e4848d0811304635e86c9015d303600c801d081d2fce17181d5098608d451744b3942a0adc24688750ace130458d814d0d8e28c21c9c5930a9a144a108c27d052e066e108819a819b2fcc60887bb0f8630343dc848d1832029c05980cd0ace102c259826d04de1edc1e782a117d203b436e8a3509020e4a60cc279055a302c5108796982330443b98281101e1b5604f826d05560a8436a878c982330443bd814505023064066897984da0aac4bc4c1984f2305e15682de982330346084c13891a159a608cc13019a09b415582a117f605144b58c10982b08a41724c1384f20ab4605814505be0a04608c77114561d8a606c0b704f606646064c0f850220f2606c27918160b5404f89a3934609ba605c2a10739302605385668dab2a9c3d241cb8c360a3414884eb055e1b540e54ba182862e82603c2351461301609881410d49300e1518a80980313040ea84690dc12b7e15b8ade97ff123458349fd872e27f25fec019003a269439c43f388f612041f98be906d92fe65fc866097f71e2c515877c97f3198c2cd86969387) (q (ReplayFast.packedGroup 6 0x1adc37f85ad105a177c2f18375076903de15980f70ec6125c0a0896b1615125e57182b3055a1d1c49b87a3046e1cbc3cc879d056e0ad4518849702c20b9224bc72f0f321e7424b8b0a82c31b1c357816081ef302c07b4161813203e458d8835136a26940b083330055125e1e888750b6a11b4594888d0af6177a090c0b900bd03de5718743055a190c1508297170215bc11b874f0e520adc15a8045096e1b1417286af0d9e050424b88630e86037c3a5872901ee10141e8812104fa06240d3816d005609c40498875113616d423683351652178a07bc1c30e9e1d2c3948105012603dc138816d03ca282a082c6bd0e16311c547866f0fca2ca423a810507e11f961e9846d08a11e963f28bfa892f1d3c39482b7056a1adc37f82370e96190c1568045096e146c2d685df0bc615dc1ba866315fe0ed423f847909aa132c197849706da0cac3aa842701721e92624c14105c904161be8104988f18442da8afe988b04f404d80c4828f051c11d82e29823029c4d24985930a0322607c59b17c515b62b684fc93bb27741374bf98d3e1d725dbc2ab176d2efe32182a317c62dbc2c8866108f229725dbcb6f112e2e6e31f864106d92dce2cc836c922324443c1863f0c820db45b7c47f0b4219925afc2ab0f052cce32182a10cbe19844c5858b08f20db2597c2ab0b3623b4332847f01f52c9e156831f07a20e8c206866d014e2c8c13e486382c2218a58ec2f105ee141a58bc09f01b92c3601381ac811f0084013808e95c70a0c01b4ab58c0618142c585d48377154c3f68895032a06ea44ac5530fda2dbc02f41b582fe06d21f7cb5f07dd1c8e1968894836b1a440da429984622bba01bc0370d3e1c8c01b8299156a011414087690eee027c137826d05561d8421e80350026037409681390ef2151c56940d7887a194c06b80dd01662f6255acc270d3e0a04022872b0ece1dac3ba82ff118623743b848c387a2226c1f48093013211d4236826f14be27722cbc00701b90a6601b8723008a0b5c461828105321a7c28d86670ed227e419689c70ec6165c31b8a010ef1165e21e86910b260f142a6873515ea165c1a886050bf600ec2e1825a85331a7c14c4a0f85422fec331816d13c715dc480499988ea0c041f448838282266214cc04505021da4441843d13f21dc44f186310c6e1d8c1508bfb0f8a05b404989010532249a4fcc43d1851278e3b5872b0ed20f443388673140216cc24284930ef21a441e284dd08ce21d41f4809301320c043e285010ec5271e0c38bfa918700dc34f88c2933308bc17048c38a360cbc19580370e46011433382d7050226643b88433118526664e38775008a0c7c58787790d22164c39a88770126226c0c38998938f1dac3b3872b09d20bfc457890902da22ec5fd826f0ec21d8c04981730b0a15f431b8a91152a20aa46ec4331851230e05b8c0b162e272a459c32d100a22562a9889491070a043ba486b8866272a24bc2370746125c58e882c908f0bcc17b851e87470f443f840378cce0b5c1408743104e1d1401b875b032e09dc33b875d07461d640bf854510ca086c12f4677832e2e6c2a488468747065c13d80a70bae0e8c2c082ff16c22ccc4f0403785021d0c02288830eba1a4401b875902fe06d62c98735118500de02288830eba0a043a188270e8a1c8c27486770e9a154c1e281b5086221ac0c4803706a20c7429141b5808a220c3ae872305021d0c41387450cee1d341e285530d22146c19681b5133609dc5cd87ed00be086c30141b58aa613a40c485210b4a17ec3018577036a27e4283467785fe22bc484816d03b618d413788f3012619da441c2810e86209c3a2872311061d640bf8a1d0c69220e2c08a01120218dc0b6863487471d342a583a3063a0c9c4d2875490d72e6c423c7ed161906c61e881b1138920b618f85ad165e178c2ef851f06ea0ec4277888c8f4b0dac32589c68e470acc39187a502fa0a043b147e58e8e1e9600787c48e470acc42787228e7705d42c089008e472fec3a345f384de0e860be81830ec1011602288710cce0b5c012875707420a0c3ab4045808a17cc37ac2831079011616b8667004a17cc37a80450e860f8c4138745028a0b8423881450126077408346f58be6303a334c8270e8917ce022866705ae0094159816d0be618d45fd87470ec6052c413826f0efa024c17281dd116518d65fd82830e8d17ce159816d0be61d1c0a588bb12d61df22f9c16d17f50206040805e808b199c16b8044853f0a7c44144b980322eda259c82d01950e7e1ba84c483eb304430041b383ea0e3c4e48215108d01161cf8045050606cc1d0c2a114721e920d9c39f008a04f40d9878d12d6207c3b941b3850628e43d2864301361cec3f28bf908ce279c1f5892710ea0f4c0d988270ee506ce09e80c514c60e8415b81b314610e861718673044629f43918498873f0114141809b029620f4156886b0189089e330864313c5050e049826880c708a446f4045808a00943ab82810e860f8c2388143104e1d1440f8267028a018c0a6c75d027308c41704063812604e43ac80630eb615240cb8b268273164c2a78ae280c70b8408381e11201011601282270eba1d5c022874300c604e40a1c2b3178a1d1a09cc74308e2024c394874b0e9e05341f581430c220f443ac86730ce21d544e186690b4a1d343ad819716c5) (ReplayFast.packedGroup 6 0x18dc479828f0c3203cc07883ea82c30acc60587aa82832c6c04881b50d222edc0a081ef0b261cd403580f90c4a00dc52b88cf05ba276c10e88ab140a150419581610c6e19c433985a5090a18041df872d0f021e442d9886b059a2ebc3c5863f0362119c475416195d6215a0a0c625006e01ac0da809116361a440f782ad05660adc15a879b0f3a1cbc3cc885716160aac3be822912d60504602816111360be44638b270f5107be58d8369012106d603580f9015a024458d8313041e1eac1598625006e02b44ed8a1b0f2501ae04880f90c4a00dc0568b1b00d61f3439f877902fe209c4e387930f560acc31b82dd0ce619c4441821d044200cc2a288150b662374402826f07a2271404985b4806700cc0e0406b83de03e4312803701222c6c2c98691059a0da40da872b0ece1d8c3b482b30c6e19cc33882dd05be12142d281fd043a01ac30085fd077e150452e832b0ab618fc475846710d606c43b843698d22164c4d341ef81f2189401b80ad01222c6c0f78779041e1eac159803f0aa205fc1b482dc841f271c04841ef887a0b5c2c98691078a153439a85fb0c0a1fd4289820f03de06d4133825b0ca6231207cc0ad0eba189401b8b1b165e03e43a182dd045227f43a242cd8c8211e447540f9812202b43ae81b51635024607c87530122035e34f876e812303e406b8b1b0502276c3c482ab155e12dc3ff88f111da2dbc04841d38c7e0db20cfc8b30cc903e631280370cee03e406b819f0d3e1dd20cfc9db13fe1e3a07cc67701ae2c6c4ee8625006e067c348823f0c4a00dc05682dd05be08740968141026203e41668911119610f41e2822108ce11e427189b1090a154c2a386730e561d9c4fc81d3092e2bfa166c69f0ed103e611f80f9059a1abc54788dd11851abe098814105fe1c8c1108c0513a61abc01440f985fe251c07c89b4833f276c0568911033e276c45582ff0fa61cb445d8a0b080a02dc11f82df025a1b143748325179a036a505c72d118522ee396843311851f4e15588bb0fa609b2461c2ff047e1e04461878a833f276c056819f12230f1421e869105ba0b7c10e812d1196138c23c84850cea169451f8600833f146c0ce86910c4a155c455819f05b922ae5af8910833f08742748909184615dc0cf88ab0bf9277606b86770c4a00dc05688d113b61a7c3bc48d193fe1e4a33bc0d716361d64056875d0d22189401b8a0b13fa1d1c3a286370ce20b7455385a5043a1d0c33b875b0e462d2c3a648238aa6180a391c90903be308a06bc2b301ae2d9c3a940d785660ab458d8b2f0c4a00dc6058b0b01ae208c3d340d7981602b43d58691126e199c1e2843d0e46119c23f847910ea2eb4049858b01ae01642e184b50c02138c10e88d08e4702b460587ab0d2227d4465877d025a25ac391876290471cbc3ce879b10460bfc4a3847508da024c04c82f713b92cbe05682b316361d1c505875c9637189433382d7004a01143a94b0b8e8e24dc3d14ad3898607541db4a81814a2f8253ec3db15a1298632182a10cc5287e0528a1e945b08c43bc460d8c6e038c248860d0519283e013806287f30a843e283f90cc127d615589f4812318fc04849a389de147a420c66d10810176321805c92ef190c60140a181422caa475c691026d233e11a8c488e4710f401f893712e21c8a189c54d006a0c4c56948b38b3203ea434c747014a1f123ebc42f185115a60be81ba859b237439c421192ee276a0e9c7710fae00fc4594147803a006c29141058da61c8207bc13d145a233c17240ad815a03dc1418b0b027a28e43b1882712861df2056c2110542189407b8283008a2c2c09e809b188a2c1454f8a61014e04140a382e3046202b458486430ec22efc3b888eb0cc616442b440ad813602b44d18874820b2f141568b8101be190c1508297056e03dc1418c45014e04f454f8b0504222c2c3b582cd03a6101408282e48ad3198c54085770b421dd452e8b6105fe127c1ee88e10ed1074e3b581c301362984150864307c21dc460383d110ea2fa443485b508ce11b40e984f70cc616843ba857714ba15a40758bec842303dc141809b027a0b5c1088a7d05c608c44138a0f16fa119c4938a0094fb03dc11dc28310da3112082c2b70c4a03dc141809b14c204f454f8b05008a12dc11d8104842303dc1418c45014e026c530813d153e2c14150864316161dac3bb85ad04220ab40a38a010cea29f46234a0f8542190c413879104d6283c0bf8b7a91d7119c26584d511d52c3e0088270961728b407bc62501ed268e236847513450fbe180857f07dd125e18089b4816b151405a40f7892e1a7c07b8ae305ba08dc1188761151f0e8445d449781ee2b8c557849694a30f445284017872a005a4a4c28112911f962bd87e484a718f41294a5f942a2d1a528c60b14a1268e11f8c2c811f049c4d14017802e023a488c6911221282e3488b3293fb1a4459745b7872a16da47bc62b11ed243e3158b0e91ab18bc46a42f785ee297a472c62f11c920b614289628fcb18e45cc41f18d1e07c23d2c4f718690e8e31783a28d8f00744fe46bd8876243a334c62f173d15be31e8bc884a7094c18a40b589ee02d224bc74315c60b74118866881ef0adc15a82b3055a2b8c02284b701ee15bc3a3879d0f321cbc41388dd12e21df43d187a904620b940a084968adf0acc34f87a4892f))) (q (ReplayFast.packedGroup 6 0x8ec59287f891f723ec3404b3198562b42098c2b102620b7a597c5c50a922c8e33f8bdf0f690b0e3f382e905862f92454c5ad063e2c8c45447a981461ea2593c2eb0416046c03d805e91ff006447f4b1b892204342604b09885a10824f4c0df055a2e02325c2a10c95239611685de8a83154c1e4854091530c7c2d688e5014e22a448749bb8a92065c29d451b8a3626ea3dfc51b0f7d038e28d80e2842b146c10a48ab8a3627a2022c8ab00890a5614a80448537146c14d47d38fa6011242cc8590089289e28d8a268687146c1a142cd8a360b3233bc67700891cd639a8044956b146c55a456d8a3615b257dcb09008902d605a80448f4b1e9402243f387e6011257acbf500892bae5ed804490cb2194022497192e201124dcc9b900892096412804495b32f9c0224ac995b2011255dcbd3008926564ca8044937f26fc02240098012011202dc05b00890d9e1b3804491c32384022490392060112559cb6300892abe5b5804495572aec0224a578a362bd229bc537008927b64f68044947f2d34022496d92da011245bc8b70089231e4638044947b2d140224a3b947a0112492c925008922d645a80448333066402245358a6a0112297c52f00890c9e19380448b8f171c022452d8a5a01122e7c5cf0089172e2e580448b7f16fc0224197832e01122a4c549008915162a280448a97152c02245578a36155a2a1c5430089151e2a380448ba3146c2e8453f8a7e011229ec53d008914e629c80448a7714ec02245c58b8a0112294c529008914ce29980448a4f149c02245318a620112295c52b008913f628d84fc89f713ec02244f789ee0112196c51b0659175628d85d48aab146c2aa432b8a360caa516c68b120d041608285bc9377086c2ea49ab8c7a0b1c345868091d301dc06a483b876608e42f2481785522e1a099c4710265205659488bb0bbd202e21a89aa8ffb1a2c45647bf8792015c2a9860316ea1aba3d4c3d9085e0ff23c8c68711711dde2a688e8802f005c0654317808204ec0834133826613020cdc471062d038e3218297178a066a022c957008901ae03580e28eb70a9c598438b854e0e72132c0b716d101163df838b0ffa08ec3ad869f0f7e011440582650d1218f43bb828113fe1e4411482dd055a26ec13b438b93360994022880b0f7e11f4344863d0cc21974155879107161ea42c5856b102a19fc0b182ad0eb621ac05183e30eed1ea63d4836c871711f41c58599102a058c3ad80a30872100a3d4c63d1075099640b87bf04ca1ff401bc23b006d099605287bf102e09943ad826f10fe060c3bb879105022a9c3e287a884cb1efc132881687ef15dc134c2f90a19099609e828314721ea4150827104d2060c1fb8776808b1efc1328667096e1894012875b050601143fe80a50f8a2fac3d442658f7e205c5168265028a1a7c3bb89ff07ef25ac3c84265862a205c3ad8265104e1e441fb898110290fde40b83150eb6099411d87fd02960a0c1fb85990b16164c1b6883b87b620ea1fbc315102e19745d9848107ee0db460b8a0a84cb08ec3fe814b05061ddc13282ab0fc61e42132c65f0cc2262c132847b055a0db434d858b102928b65168a3b164a1ff251dca2d0f7e08ec34f875a945b12dc3438a2c8c1b0aec3064a2d90161ddc3df8aab10290c6e51d831b13bf24741b646f18816102405586f08293052401084c500de06ba4ebc42f184123ce31b81c913bd038e31b828d11e6038c07289d687ef0fdc1f14a0b8c8a2e2c33f49fd8c8a2b224fcc9b10efd27a63b287bf13121ef24eecaf906d90df62c281ed06fa14324e3c5af031e14924e0c2ff0f61124e24984509363164461c441988320ca225fc701076e12fa4d1c5bb0a41266e0528876926b1b8c38149118792180a362c11f0d89103e246840e920b03e416b88ed964a212a475c84b11bb05f431a40f981f21d4a469c2bb051a044433948cb853a2fc22d3c5a7134523160c3831b17a224741b6859d09022e2428b48c384ee266c3da471d97a21c9c5bb8516852b1c744e08213852a084c0e8420185720a2c100867091830d8c1b585a28c97190c33040ef8c9603ba0e3c22d038d22ee337867503f62bfa459c7bd0efe05d43b248ab8a7614fc2e28558912708a4516486b8502276a42bc11b0175212e3fa8765050a1d223fac28305021d0a14dc29b0f791f4e3228afa8f93191c232478182ae2f9401243b98c520ee2085c10b11a509661cd82590b751cfe17982f508191ce60538485081d1cd60cb8bd48daf1b5c588472f8c7a2aca396c77d104e1d8a033c22100cd1c8e4f289e90b161e4a362c45b096908ee09e823b05060b7a357c3c912690d0e2148343065519de2c5871c8ca711bc61e4209838a08222d5c893120a162c408457385fe2ef446083f082d724bc290856502d5150601e834c892f05c434e4369859e09da033c0670452212a189c09b0b550bb61e78a24859b26ec13e429f88b6188a132c67f0cc2115c4c5865f0ad60db210ac573042a1742121c4851775083e155889683e70f4c1f541ef8e4e0db20e3c175034d05be0b7818d13dd070e03086c6836b042c13241418fc205020d8c2430c0105863148b0682831f2439c888c81e70bdc285406b84c2071c479403781f2189401b80ad012213fc035814102c20b7416f89db043a0bb43c982ab030a07cc0e1829f0f56) (q (ReplayFast.packedGroup 6 0xfee24e839b80961c2438386e90dc20c842d34245854e1a2c47182e905d609541228921144e1a0a1ccc92109b90e5e27b854502fe14541cac01111b50e4e2198c2886b713dc0bf85450a250d662168a80853f117414f435582ea28ea0bbc3db08ee2b420b0c6250cdd02d61938b08815b137c03e84dc80972a4c3d98161016a05dc3f78a89009611f41c98b630fe6013e2528a6a8097058454987b3016a012c25287f316c6058405a817715121fbc1cc83d907f60be4028804f0fa1014659886970b161972027c397072a0cda025c16102ee2a243f78399152602d405684df09ba01f41e2832b084e046c02583d907fa028c0ae404b82c205dc3f78a89073213741e287d115261ecc1ad835906aa0144027804b0fba2d4439e8b6315c10e6654987b302c202d4219842b16650e4e0b0833b88fe2dc211fc47f0cc905860b0823e853b05f4574423f8f6608fc3f78693015a189c5b38b43120d08fe3d9823f015a0e641cd8395149617743f9857711c508fe3078607137202b205ac7e1015a18bc1cc8397169902b605a87f302ee1fbc343863d0b8a19f443882a70f6602b42528161828a140a056c0ad0fa202d43f981770fde1a1c31e85c50cfa28f40b0874f132a1fa45a887dd014608fc1e78615053a0be428385770cba2ecc257847c853b24741ff84af087108fe3f0862907320e5c204417790e20a9c3d982ab0f0a08c454c416190e20a9c3d982ab0f0a04f40b089830fdd05860b0876b015a21c415387b304761f7405e80b50fe618f434385c5165e19f432d85990b160db41ed84ab0942110c5684161815a1f441cb83950675050611b882c816b0e641cd80b5054e0a843d9879d056619d205ac26b016a05043f7816d0c4a2d9c538860f0c6e14243ce85770542298432f8467142a1a420a0c39b072a05043b581770f0a16042ee414187360e540a089e30f650506312829d086e0a9c31289510aee2d9c32f40b586b60d641aa8051009e012c39e818706b6012c028835506b2013c39e896d0fde228c3d98a99046e08c43b580b50f0902b60a081610fc20e4c54987b3015a1f745b786d50e9e1af43128399072e0f3c208886d047d1b563128399072e2b2423e86d507f90e4e0a080ad014a1f720b0ca930f66050405687dd16de199c19383d9084a214c09480a515f20ff4258847c815b2a4c3d983e1015a08ec04887ef09ee0e4c00988c682832a4c3d98399072a2da43ee823b0e9e05840a0843d08e212f20b0ca930f662da43ee823b013e1d3a0a0cb690fba2a4c3d9823b0e9e0d6c1ac835500a2013c0258161184205020b0c399072e05825b4cb6915261ecc1cc83950142051426140a188fa02825b4c7f30e9e2ddc3448b6905561e1454987b3027a0a0c4a188430fde0ab445b4b7795262b243d94b6f88760e34564874e95270a9c5498b6f16ee2d0c3304b6f95260a9c5b78b7516ef0c543128b6696eb19844c58b7188f20db25b7ca93054e18fc32f85770b1625443f74b6b894a19f25b4c69716bf11f43304a93886e2a4c5a1c46714292a4e16b8a930c4a1a4c3f782a712a215dc5b38662902b254440a416b800205aa3f5c62b0fd522a631588a8840318dc10048d38c6e234a507c27f141d006e00d8b4296630e345984ae38c5e1fc2207c62d081d2a3e08e89928f03075c5474697871a2d7a34ac0570f01028621d80a0896f1894571443f896e10fa222c4b70889057e25b815e890712dc2414443896e110a271c4b70d2d12c625b84b0895f12dc257402589c60092270c4e10049137e26f802489bb137401244e589ca00920abc1570049056e0ad802482a30544012415382a6009224fc49f004911e623c802489af135c012447788ee00920acc159004913462688024885710ac01244db89b60092219c433004910c62188024887b10f401244d389a600921e0c3c100490f2e1e5802489b3136401243c7878e00921e2c3c50049133626680248993132401244a7894e0092254c4a90049128e25180248943128401244a5894a0092265c4cb00490efe1df802488ff11fc012468d8d1a0092263c4c70049133e267802489ab135401244398872009223ec47d00491a4634880248d131a2401244378d2a00921c6c43700490e261c68388922f16fc48b4b6787320e6c318863d0cde1fca5b1c0370fb92d7e30f863f166114ee193853a96672ccc3a7429d87320e544a8857714e212f4318863708ce1e7414e86628677009c19d4b51872e0e5459b4b4d881218544dc4b3384761f72564c14b0a05278e11b85e293730e5c1cd851e926b2dfc3ff48c5898a13040378b34904b262c330859116a12036156869a90130eec56447f989fa1c9a3ddc2a514b50b2634782c88d5f1abc4f189b88f1b154c5b8477386e20c0c49a83b48eaf154449642c983e20ba40aa82c88e271cd4412803f0651179e10385ba87eb13dc31142c38f22179c33e421182ea27820a7c2c3029e0922012c02512ae1eea012c02513fe1e32012cb330ee600943fc8211101223143ab81630c7a20342c9872f1856061c1fa8712918b084440487f901462312532c09f14c925b62c9896c8ff3084440487f90476309c3ab480f834e0624604827a84232ccc3b9817504520a04108402585ae203c31280250eae2d2e09e896a968f171433e4b338d3e2cca5a2c42d11692cce4ab87bb0eae) (ReplayFast.packedGroup 6 0x11fc4854255878a10c425284dd049329ac122c47908fe03020aac76f02aa09243db82c7048909260aa8667029e1d4c1608283062a09540a582df055a09241d284c50986119c242865d0bd61a0a124c2c10ede1fec313824901a61f542a984e90c0a180c2bb85a512022ce4290425582aa1dbc12482c101a61f542a987fb09d2189c1e286030b4a14840c488c284931dbc0a787530582087412a885d0f6d05563b780d30faa0b040aa81f184ae1efa0e0c14f0ea60b042eb828313661fac19d863f118d0556400814f0ea605543db82830fd6207a0aac2c104aa1f7c15382e8829f034c3ea82c103820f240a7876f03e21e7c400414f829e200445e815483e302f404888a70f6d07060e08801029f02f404887b7029e0b020e0c8bd01a61f543fd82c102aa1dbc2a9803f0fda21e40e0805f02da1aba0aac9ff0f12092402f81f1025a05544b587b683e30e1416082c90f6e0a9c0f842c993fe307a124c9ff0f120e1402b8249059222c43db42c9854e0b2a124c38505821fe43db8249054e0b223fcc2d702bd0e1605e80d30faa0b044ff8789078a0e143db809110021fe4096815102ae017c43c896b0edd21e62a988ee908305b40dd47f9817a0e143db809110020b0406987d5078a10f401284a909ca114c23f899101821704300842517b22c5a212c20d13f90e3e56b81ae870b0b0406987d5078a10f42eb815909ca009422982a708fe25b4463428b918e18fc3208991047e0302069c9570f6e0a2c3fb832f06560b044ff8789084a200418a89bd0ff20a84420865d08ce235443c8a6b0d0203041568385071e21ac421876f0ea6095c0be826f1396034c4d44879890a21e425248d588f2114c1ee89af085202dc22248419322196c25583dd11f611923fcc2c10cbe26442c587f8884b255c3db828b0fee0cbc19587fb058202444d980bd05061fac135816d120215dc32f863f084a111419d47eb854224ba212c9af0cce187c31f842508420cec05c84b085171fac3fd82c10bae27fc145878886d311fc32e428b90020c7c19784e90c4e1cdc334818906d209ec13b87a1014e0ab43da851f11aa103403082050c321844146828b0222072412c47eb863e1fec2748627147e255c3db851f050621043f54a51891a1faa51fc2c10ea628de0488a318f6e053e153814e926b2b74506483189060562160ca310f4227fc51b893505822de41758a8f00f620c412e820b04ed24d651887a10ffe1fec4ff87890b021edc49a8a3f0ede0a042ef85a5132e20040488981066928fe5188a3b978a1e8251bca3105421e82518c7ff0ff627fc3c4858110e228c411682a70f6e0a04404880113b6177c1568315146d28c63b788710ffe0a9c3db8a310d3e1d4a518c9ff145f058c3c44a2d81220a0c37c477381ca039c3e843358b0205d411681af0a1a17945a483350ee5202615986f88c8f17142a388091646191c32280c0942f171c2e282d4942b0b4c254868091130aac444486590ca1422209c41307bd281e19389ae93c713145ad87dc82b7054c0ad805e841f0c5410749b39372024414189b314722bf43d049b38c8226ca4dcc319026d26ce4c8866505421e8432e82b30632210c04849918b323072463c7ff11e2197c330898b0b16231a4b6c63f018125461e2835092370efc1e5805f0182170c2c585fc921729ac06047e9894a1a022cac4a90cf61fb430145898b1216540604367984e1d4a151c7b7054602f457a809085471edc14080f912161fec48d82b3056a0adc3d082a30f1205d41148963034e06bc32187d5031200842a38a3f0fd20cec46b82a113210a8e3db891b05661e841b386910b360a8c19d866492371edc140890b0ff61a4448d87d5004e018c3c4859b17c624be51c87a092371a443db8625078a151c48b833b125e18c4320867106da169448d492f8cba166c3c482291795242e5558b4b0f11231e23c80c084cb18a4132880702ae22ee05b878684cb18a4403843304c9228605b815901b600ec3ef89369137309c409488d8f862064542886d8632242a432c4e70c45212640c823b07221f0c54288490f2a0aa4450484984761f0c1c88285054e241c32f898b08ce15dc2c9858b10262eac4c4845508a611e409f896501361f6c43a8807148e238205ac3d9016920de181882d8dc61a92415c63d145900b6565802c8fe72d3c57347ef80ae1754300406b82fe00dc3b7404b809601aa3f4c04b13651f9e0258a548fc3012c45d47dd809628ba0b5c04b02d5019e02580668fa3012c41540f3809603ca3d9c04b165912e602584b88f3b012c57f42f780960bda0e5c04b03950af602582bc8f0b012c528423d809608f23b5c04b142d1d3e0258b008e7b012c41b46c180961b02173c04b05cd1c260258a068dfb012c51846f780962232280c04b0a010f9e02583e68dc3012c424435f80960d7a351c04b0d451b5602586e08d7b012c37e46a980961aa235cc04b0d71014e02580528d6f012c35b46a580961bda303c04b0d49169e025892e857f012c15f43c180aa0f0427084e5086612d22a2c4a709c114561df84e48a27065c432423f886e08fa281c15b0fbd0c660c3831888ef08b44164319973618742ce83190a2d0a4e3db82930ea5118e04d8285127d053e0a787e688c321d444d847105f210f422ec3c70695110e23084630c4510463a2823b0efd))))) (q (q (q (ReplayFast.packedGroup 6 0xb5c0b685af0fb607e421e8435100e18a460c822b09d224042bb801f01a2029c2b3897b091e121c581802b0d5a1aac36a86b70aba13d2068c09f0776035200fc01f17b20d141a380d1035e06ac10e82370312206413a821b0bfd08ae3ed8435100e10f404f822b17b203440cc827a845718a41ca816d183218a43e780a70ace269424383230dd61b540c18ab70f2907e6047877b0b5e1f6c0b6828103f209941e480a7016e201c4d2897b063a007c5f9822b0a8e206458b812d0d2a017c0cc880d04ed08ae27f88af0aaa0be411541f983f20f2604f80d887771a540af41f98ef60a0404785af0fb605b427f87cf0e82029c05b897b100e007c3148567183226942478487063a2fcc30988af1202155417c834b0bee0eec1e4805f03f218bc58186f68c5f15dc2ad8ab717561e543208b948c271f6c3e783230a8e1bac1f388188b5f05b43e7874105fe252c04985af1842036440380a707a225542b383e90a1611241bf84ed09d618ba2d7c2ff02da0a044a5809318461f3c3a085af0866255440383d107d2142c1bf84ed09d6184c0538567089218be04c87d08c2709ec0c481990356017c00f815701a916be19783e105ae10fc49b8929042e302c16a408f816609e404f808e8a8300fc21e895081cf0c7c3148b3d01cd14962a0801311290a3630b860f05190a261448613051d126e510843881cf0c7c3178a7315c60ee429281150c1e16bc14686a901ce126a405c31f0c4e29ca3fcc453095d1fae0ab815100bd1f8611d83e107220c6404847c788661fa405687b48f7f1ed4340479f88fe11e44ad4787894a1d5c3da87e88eaf055c1e3802487ef0fdc32e4739845e0884303471389c2137c1e284408d5f12d427046a7871a0f14272436386c60efc270812b09690c6e052831a80db01b426045b98aba16e2032c48d0bb2019233cc2a1054e1e5a323c5930cc501b603684bc8bb312344bc45bf814610e41fe45958306216a2c4c31f166d15be2de85e08a730c043e8451389fa188a288c315104a197a211c1850b3e0aac41743e582fa1a7c3af895f0476221440043a3863e13a417f83a3134a19a428f890911ea0cdc08a820511f2176412c4389901602dc1c4439581aa0e2634a8786859b16142be82cc870b0bfc2838bbd14f21854276809907d21a9c23684750d790e0e1f483f107a60f541f282cd82e61f42165c6d517090b0623e865c854716b4211890f119a1492145c67f07961ed2122c5c114d612a40d8422b878a0d2a060c22b0ea603044ff89570f6e28bc3ff41c18b4a144a060c14f0b260e0c0e082cb114a1fdc16087b7051620040a789ff0f1203042a7854d0ede1f54151831f13b60ab434087390599084e27c85c10aea084c33f40c187060a2c40082c10f6e053c4ff878916461704151872f01821dbc114896f048903060a7828b10021cbc1c18b230b8205fc42283890f6a115c0604383851618f440042cb851620040a78395070a2f3c16584ab0b12030429c861d0cf214441c185fa8a730b043db89ff0f12053c1ca828b10020b2c2558589054612944de8b23108a19ec3b7893704522ab43a942cb829e0a2c40082c10f6e0c6439782cb054617bc3404395872a27fc3c482c10f6e053c2a788b10edd0e560a7828b10020b2c39743858c420f742c48a04859711e425282ca858321b40a7428b829e21b40a787b705160a8c4ff878905821dbc55389a70f410b060a7828b02fe153c1ca851885470a0c1b3428b8b26053a12ac17f0ead08ae613814e83832bd40a74155968e28f4257414f829e0b040aa81c10f6e08ac3a988a7050a1dba115c2c1029e055451881c185020a0c3b787530122200445e8afb016e1c4a0aac1550ea60b040e08a37100107060e0814f058222dc11582ad054e20f43db41c182aa053c3fd82c10bae27fc3c481c1118e0a9c3db809110022d1c14584a509421dbc4c88175045222e4323847f065203044a98aae83830b0418a863f0c8202444c880c10f6e0a9c11f4155829e0b042eb81550ede095414588010546070446387b70c7e0cec4d942a38582053c3b7828b1002152415387b713660cec27d85bf032e14e2145c5490c7a22dc5a38a3d094216543f6891a84ab05543b7814f0582229c3db825505421e845f58801116e0ab4421425582aa1dbc45387b702960b040a7822b10020b7c1598a3a845718f42b78b470cbe114c4c841558ff60b044ff87890e6e1f1c0aa87b7054e070412a821d043e08ac145899111c6232c32f866510021e8431f862501820dbc4e485a50c1a2adc4f987e0851727fc3c482550456087c16081550f6e0a9c0e087fb02ea053c39b87c7088e1904483865f08ce114c2bb8b47100204fc312818116362adc28684c506e21bda12ac2c102aa1edc15381c113fe1e243fd81750bae1f1c12a84470c82241c32f84670aee04fc4b18ab70a1a052426283710fb9095616081550f6e0a9c0e089ff0f121fec0ba85d70f8e2644471865f0cca200431f846701820dbc4b18ab7029204fc4f142498fba13120e0c5d7051505563fd814f058227fc3c482d704522ab41518801062a2d1c25089910c8e283c3ea414f93fe1e240a7875302aa0a144ab87b704522ab44ff878902aa255c3db8229029e1d4c14287fb02ea034c3ea84e905820f140e0880104aa0cb44c48577071e22e426382488597) (q (ReplayFast.packedGroup 6 0xc7c19884c309220444165857d0ac61594480828f02da021e31a869f01121dba00dcc330c4e00a417882fd008e0884038883d050605144b5832f065613fc4fd81170afa24040b9808701c2006a08bc6d50e3216ec3068b9d012221a4044c69f16ae1dc2038c04704420514313896b00520bf41788c3309d20b640b3807115be045c08784c3066227ec28f8087120215f436a87190bcd021e0b981dd0322006c07e86cd010e02242b086d482cf189c274844902d21132038c4e90c4e051c01482f1008e088411786070d9e05144b5807105fa112c37b407189d2189c0a38047045e0884354870f05b205144b5802913f619a4290833104b2130c336849c808f0514313896b005213a40a38c3305c203a402389fb0cd21484198833302d2130c03881170cda1032023c62709d2051417080e912de25ac01482fd05e2051c0b3816d0a0a05cc0c886cf0da6011c303804100e20ebc0f483330d7a159428f4047855a0a0c02382b105e6113a0b3c62709d2051417080e912d600a417e82f1028e30cc480857d03c61b5436687190522059c0f280410dee1ecc08b85e709861136198851e889715f448081730321112622484c487af122457b4259805230cc16f81698c4e0ebc1ae84e9028e12ec36783d704b219b433584c10986112c198861b13f605a413243d78c4e13a424583d70982130c226844b0662186c0b489fa89771c6c37e85ba875f2e8c1d784498892130a1ebc11707ae130a206c6a910650f5e198826485e7189c18f851f040a051c132801b0da20f5c029840d022a1fc2014c1450051081e23483e883b70fa41ea83d30fa103a61038c42805313a431385070afa142c0ef817302ea05b461982e505c20a0c1568029063e03a4366871903b612ea148c2030321076e15982af0322268a074c62709d2142c0ba850703be0b9417082ad02e60a0c014831f05e616142be81db02da051c36a869d097618ec13180e90521078e23581e289770a0c227cbfb161500a613280290d621b42179c577186613a417982f10f9a142c19b817503be1d9c0f1846709761e4453082e107ca0acc3cc41e38c4e2e8c2be84e9028e30cc0a284c50982078c17982f1108e27ec285820503be0b8408b866d04b1078e2c2857d09d2189c0a3851d0662142c0f18103020e113c04282cc8a3b13a40a389fb0a3e08144f985bb04b21c6424586d4870716142be82ff133e0e0a200c5c516450c461e9846d07d1019603287bd0cae19640528881053718840c3886680cb193c32c8679014a0194007829b164a1d9419a826f0456212a14dc00f05361ec44d083e30ec90a6e350800f0b021ebc398832f131e1ee431489010a121434524861509da2c9417c8765080602344f5843b03ce0df43a481c5166a1bc2032c7c1150a1a4435086370ec21ee4246862514de280c5638bb9055a0a6c188848d0c6e18943d78403080210ec1e78b250e92102c37d87651096019439e429b8f721cc43d88ba10d521c8414d82f90a3a100214dc4ff053616e4286476187b2100450c86228ea308cc47e47458c3e0c4420046ab8b061772347c63f175118be24284e08c27190c18c87a68bff29143e8445f854e10dc23e863f0cc1049622f8125095d0ff61ec842b07f9013e346804e8ac3158c2b041ad805606b22d7c0a30805035611d8090801f03542d7800f10f90b1618c83f481a30f4421e8057007603443e580dc80ff056421e88a105d60bbc16382c50fbe01fc3ab8ba709c917de59382e88be7046c02f45af914603522cbc285154915061ec842d0a81148e34786451681143e0c489cf032d099628f8523040a0642121c62308fa1a2416080a50ada143c20040d58efe03543c482650485159e23e838d1655090e3c488850f12159c3b08745027a0a0c00980a504da1f1448e877d12921e4c39182430f2228e43ca4243827a0a0c233847d0902196441e8baf1472130415682430f29159e0ce80a50be510461c68ad084cb21fc3b0888f054209943be40d588220e742b387610efe165c1f080370f2a104413380d48b2f213c20845678d3e10422a0c327116a1504429455585f222ba2a0c129096113d615389ac893711ec53e441388f6245214ac65b0529099614080a313ae09bc3c582650f2a0acc24d82df025a165a132c19d04c90f260cb888a877713ec2ba43958aa615021a3c23704522342191c4a108f2138206ac16d04ca0a043c487e1184e1e3c06a892904ee09ec3c582ad0f6a029c41e8ab102ae1a2446883cb0ace12145a38025184610f43c140d58f121f840b68189000e0c8c4688687126a1a1c57588b70b8a2d1c13980d901aa0d14128807d0a56180a1a2c623053e104a191c281149d09961a2808f0646028c13789d704ca18f4343822b00262b7448e8a0d095e2d1a132c0a304de0a040c18793046e09921a2c08f0646028c13789d704ee0ab43da82d1184e0d140c18ab10f250d16051826f068e0d143108013019a0fcc200434785020ab405182df025a051421c868d079603740128bd900ee19ec2ab8602868b21642e28547065214fa191c229014609bc3a8822a803f1dec140801f1002028c447826f05561e54114826592de08ae21c847d1801007e00f889a83f310cc610401f803e213a06dc34b078a1552068c05f17b2055c22e80db063a304200fc77b05021f3c3a0808f017a) (ReplayFast.packedGroup 6 0x129403c830b0e9209ec20f827702ca0ab433d853d0ab205f401781b9043a282203cc6290eaa18943af84a50c4e065c3a180310e9a13dc3ac89a113fe003a018c6290eaa18943af8627064e03e40cc80790c3a188427d85310a5606b425684ab00be0db4018830d039906b647082730d0901e631386290eaa06b405a86250ebe03e414682cb0ea6062403c87430c160a6c3ac89ab0e92212c11b81c7034e003c0b682ab04e2024c51142cb83320c9c21889bf04e604843428031078e14b41a841ad851a189c07c81990c4a1d7c3148755090a129425684ab00be2b9c3a9834503590a6e0c38543125906b631386250ebe18a43aa80790e8606b4008887d0e92212c55441ad8062018407c81890c4e18943af86290eaa01e43a18327065e1d2c1a5834f074a0ef4296836d0ffa156c3a4884b046e06b425e86b30ed50a36312863d0ebd07361de834c81f318943af830b0e9218a43aa8627064e03e429f861d0c42073413e8685090a129420d8a8103df21ec3a941cd8c4e18a43aa86250ebe0c2c3a48079039a1d0a07cc0f90c4e18943af86290eaa01e43a1830b0e920c9c55d85270b9e0a3415687b503de00c431386290eaa0c9c1de830d069610c40a2869a851b09f409080310e4e0db41de830d0696105c57240f98c4e18943af86290eaa01e43a1830b0e9208dc4928759064e14f42d285cf01f2073413e81210062189c19383610bc6003c1d282ab161e0d320e6c2ad156103e60c18339001e0e942c0898c80f30c9c0cb854b02ca01e419c81bc810324140408747056620f4006408181f2037c006814512d6020206fca1f001d003607c800d0c3e03ec06f8179814a1c4206fc00d0c861d1c07c82b301be003c43580eb964a1d0a06fc0f908fa0aac33280df0d221d7206fc00d0c861d1c1598ab1060d003607c847d001a1d64038875d01be0a4453082ab0e8e003c31b82b310d6280416540df81f211f4006875900e21d742bb859f001e08c42ef85ad01f200343ac84f70c460a6c1ed8bb480e31a4409b400d81f211f431282f3001a1d7434882c10b16166c2cc800f06da192c3a38637056621ac3a1854900e2126c21583290ce216940cb853c80e303e423e800d0eba1a44160858b0b320db41ed8410801b0034038874701f20f84170833501032f143a1407181f20b5c4768808801b003c155800f0c4a03e423e83e10e521d2c1488c370aee16441b68447001a1d1c31b82b314d219c42d48081071a01c43a6835d0bca08dc18340818c4a03e4148859108fa30dc1b68637056619cc24286dd01be0a3417a400d81f2003c148859108fa30dc1b683db0aee2d7c00684110e99003607c83db08fa00345678412801b111c00780f907c21ca43a584cf09b601c426c86dd01d60d6c30784eb001a177c2f285b106b9003607c821d046e0cf43a1891d001a05e40e6808086bb18941d483b1138a1ecc339435b81f2141c17c891d067b029407c42f381f20f8427482f30eba16b452982990e8e003c15082f5071a01c44be874c85e713a407c83e10e961a4416085770b16166c2cc89010a0e003c1b6817305f205d4209838d00e20fe43a6874707720acc44182f2866727d40074331904e212a183c8270e850bd623e8291186e15dc2c8836d0a0e0be420942e185ae23aa0fac4670cb207d216cc2ab001d0b2e1ad8742852311f433141fd8bca07f42ee428f81320b32145c62712190a2625287c684b304b43f582df0b920cf2122c4810f2108162d683ad07660eac1eb820511ee19d4337818f0c1e1844319879d0a3e1b540898ada840b16b41d683b30756123424886c109de27cc56a89c683d308ec3ac41e58eaa08ec3fb41e38632225a0edc81d0ded076627787e48227123c08940b1816223fc36484f1031a1bbc49d419189e206345ac41698b820a2c2c6824482cf15dc2c08be3001d05963da827680db01b45dc8a5e822f0a9c0ac843705d5038627482ff06021e12069c2f1105a0c1a029c4e90a160c7c47a866909d205cc0ba831f0c4e147c102814704ca0bcc36882f50e7e014c08a8ae2810f0b7c01489750cd1011e5cd82c0805300042748627008e0f8417f823b006e051c4b58c23121205cc2bb857d0b0a160401481db0fc22a6c45f404780020cbc4b5808705ca0b7c118804701a620143fb80e1100e0acc3d186910c860442070c2ad0002189c31e80e082230a845af40e18d1a13a433f85a512e5034e118800109fe0cbc07087ff0d22034a070c32b085611f444380e107f9038e15080e281c3024c523409d8ee21d0c5ab876e810f0a0c023c04700e21a7c219877080e31d4c2158754808f0cac023817d00e1011e02380718ee21d0c566876e808f1a7c442875280531d9c34f874a803715f42c286d48003189c619802905e20bf40a2896b008e08841178001003601c41ae844906621472038c4e90c4e051c30386cf0d521c3c37b857d120205cc0c886690a4216cc24e401b89d2189c0a386070d9e0bf417884c1098611ac19886f704ca15f40b9890080030514000846b02c900063138071107a0a0c0238221028a25ac01482fd05fe0bc4274832f0656006c28f8521063e0cc42618111000215f4480816d03b20a2404340018daa1a9436686c3032200040b9809d1882240200dc071107a011c110814512d600a417e82ff05e230cc197832b0036))) (q (ReplayFast.packedGroup 6 0x1f02074ca7f043e063c074820885c3197c332863f0f3d0b2e10d85d085871b9438542a992ae1f0459287ff04762fe20f1c1e3001d0a2e19085bb05150a3634f876481e3122453b8a4501e21302133c6331465095634488f10b5a2002127c0a3055608ac13842138c7a07ac16041f5855622243308479136107be3f58514837b164c16041bb8c9a130a0b4c5770b3e05a42ef41ad8136298c1f585b508da1b820cfc47d07b201420bdc6a90e0905a6116800e829b229c3a141438b420aa4349824f036627da07cc0810e91039e1f386b88177209c0074061845a2bba004c009142100f62c089d4801300f43a1800900520184554875c80c302043af868700c205ec00740618fc600a201ec3e300520024040875f104e003c40f814504ce00f44a1875c807b1a1c030803c80130b5c42588dd05ae212c0be8009055a0b5c4258827001e02043af8029028a0534030c2d3104e1a1c0dd80f90e99002616b884b104e003c040875f171a00a4394874b12e200f4343875d00122f740be806104de024c0528753028a04e415882af03b21aa4548881d0d79002616b884b12e202043af803d0d0e09e4053827703122e3431e80090eaa202c3a686b50d0a16942e88a270a1e15c43ac817f127100f613c863d0d0204a405d863d0cfe00a45c6897104f21a04094803d0b82017c255841d06da05f43118599107213f201ec63d0d0219fc2e88a2706ca0dac505865d09060f642574029826e00343af831500521fa434084a9112100a61568137001a0c543af80290f6a0b44030803d01ce2f3c1fa833b0ba2197433e859d09420db2073c143054e067c42588db02fe003415087470ebe00a43ae87290c420f3c00882550f4a1c743a6875511160624073403d82860a9c156819f10962c943a98759037a0f3c0be826f012600f44ac874c807b04dc0a182a70e920ab40cf884b00521d740b4800f001a1d7c3da8b25037a05f4137800500220a041e3803d086204e40d683de807b00f43da41bd801a04dc0a182a7055a067c42583150c460f8c3ac813702860a9c156819f109600343af87b5062a024c1338011000a07bc32e856d032e222c0de84a50a4e19f20f7c13702860a9c156819f10961d245928753001a1d7c3da8281062a119c19d8571128a19f43a684c7007b00f422e419f80521d740b4800f02860a9c37c8748828705a40078137001a0c543af80290eba197c3308b5f08ce0cec3a9856b115a1d24118819f055a050c42582dc833f04dc006875f062a197c330833b0ad619fa0a1c67d094a1d540a1887482d304dc00683150ebe2224155859116e900360068a10826f1a2421b875f001a1d2207dc49f09bd00a634880290ebe00343a480fb120e0a9c0cf40fb80521d7c00687490d2211fc19d80fb0b1620a2014c69102d200a419d858b0b8224642fe8bdf0992109402f82d30d0500a60f785990b160db425081f50d221374191863d168e04dc3ac816900521a043a687b5086201d4196834d06722e0a0fac5990b160db4250863d0d2217ac33e41ef8d2222e20b4c69102d207bc2c588b883df1a4431e816905861a440b484a106da166445c416983de1d3419d85c10c7a1a440b480f90cfd07be19d804f0b8218f42a3854d0aa60cb43ac84e903de1ff43a441ef867617042c58691078a180410e87430c7a1fd40b48a6b001e131c0ba838e839b0b9410e81f4835b04b4191403d8f6a1d0c01e831d078e06b419684a5039a1d642a88912839b1d0c3da81ad0c7a1a2433e85a5051506b60cb854b037905ee2cd888881f30b1c3a487b500521d640078593035a21143a1884b0fc500a60e6802901f205ec3a48001001e166c31e86810cfe12142d285c105160c7c3aa84ab06da09140f741cd805203e40bd87490002003c1568331107900a607c863d00520b043a982ff039900a60bd87490c7a03e42cd858b0b32003c1b684a108f219f42d285eb09c204b4014831f051507364448791001e11e423f805306da013c3aa41ad8c7a199c3978593041e11e423f865f04260db20bdc2c70a4605ec1b68457105505ee2cc88e281f31714197863d0ffa2d1c3a4817b132a0ca43ac87350e8603e42bb859b0b161664007836d02ea061622d886482f717140bd8c2f01f322dc156863d165e1d0c4358889001d002631286270c521d7c3aa80090eba1714343817b030a1d3407c875307b21f4c1b68599048906162e2868702f618f42a389ed16e6100207cc6250ebe18f431386290eaa03e42388af510421d6207cc68d094a2d1a03cc3d906b100c62a38536805f061400740098c4a1d7c314875500121294242802f0c7a2b9c3a9887b09ea1d22004c02f006218a43aa86250ebe189c3058079055a0b1c3a4863d15ce1d4c07c874d032e05f4004826f0eb2024c4ac40798c4a1d7c03c894e8243293400740798c4e25c43a180310e9a18943af85a500f22f5c4d5874880f318943af86890c7a1a02017c6290eaa18943af86270c3a00bc0908079035a1a243f441ad8c4e18a43aa86250ebe1ed4156802f02420c2c3a480790c3a06b429380f902fa06f20d6c6890cf90486310861d0a6614c45c740798c521d5431386250ebe18740178ad904f604841858749006209dc156807901f32ac43a140798c4205f41f181bd014a14a42228420805f189c27b80310bae18a43aa86250ebe) (q (ReplayFast.packedGroup 6 0x268421b43d787ca1dec4098175068a0e4419e87db05fe05043e182a70cbe15dc286434587ca20041a283d70ebd0d1619e87db10260f943bd806310320d140ba8476868b0f943bd833d0fb605043e182a7068a10dc14281c9839224fa0a0c33d0fb60f943bd881307f21d7c0318819028205b40ba82d904e20ff6049813d130d059e0b38ac30c950d3e2c589dc867b257c1f28813069e200411d801f0ebd02a619e80a8869f0f943bd828107f21d7c0318819078e0fe43af806305ae0b641a284e3071a11f434b8663069e0a9453e8baa87f30f9400f43d7803e21ba1e3c22d0b0205d448085df020b16040ba81c714fe2adc46b810503250d7e18c898a86af154c48843158a12141c0b9869885df02941fe42e18c4a29a216dc3d916890abe49b8328849716143e841ed8c721c320d0c60f0c7614e4285414f890e2a8a068ca1501a2053c3da8add0d0209d40b5c4851811053e068805e82871bec53688d704c206340b883d312960dec4f7816b0223161c1af871482170a1431385ad13a208141eb818f0bc6239c11c81a10af215fc3a7810b0ded02a614a82d90cbe078c088814f0fc202a40a181b386621d220a1c0a902220a5416c865f0c7e19041998143001220c417040a981520a5416c865f03c604440a787e10c7e190418a861f066606cc0a1836c836702f40ce846710960cec3d787970c4a259404d813f0f622904062887513ce130405380b10f72121447040a9852a0b6432f81e30222053c3f0863f0c820ccc054876506da092c0d940a9828602a2088c29505b2197c31f8641178e0cca054c0bb14b9018e2eb8063055e2002031c063027e04f435d83150f8611f448340638f9e175c1f2877b0222018c16d80a906ae0b64424880108e607b440984c50b6e0dc4286816d10b50b6e03183c71002156c16c829516ca198c4bf8358855f0f94424877a8153175c1f2877b109202a20f6c063014a0bba054c0a9100106f608a849c837710b45f040a98f9e175c0888063037a0d7c38a86a30e160f943bd82850e82161c19c881311ae1f4404a82b113e224f406287dd015206ea0dec06302220f943bd82850bae0b64424880108d6206c40381bd0393024c1ac41bd87b224f44ce842d0fb5018e031881302220f943bd82850bae1f8c446406380c60f943bd81bd0222175c42488010afa161405287db07ca1dec1428849100205d43e78741039207b440382b105e60abc457850b01e6185427684870de10ac6055809501890abe18188370db211ac24384be83db0f642168af907fe15542a041c98c12189c314850b100e0be448e8540837b175c1f2877b109220044c48175156e28a428688d70c12185403181bd07b6190443241bd8fb6175c1f2877b1092200408887cf0e82150440386f1090e20dc2398a8c80c70f943bd8285004e261c031809310fa1f0a088c40d07f20f943bd82850f9e1d043488315022211f40de82c10f5a241c40985770b32162c3e181751756111c11482db13d607b40f382b1055e1ae402181c90da910361fc869108030c5416c8b5e87f320041e3c3e50ef6175c42443bd8c82241a122c667176609141b643b988aa144a1d9c74d04761f520bbc2c102ee30ba1d8c0550a490ebe15487788757167423f88b8875311e451a438f8c4e279c43a8463027e03141b0c10901610d761ea809907d500be01782890a2d07a60f487fa86b70b641a34359830609c20f4c1e90f790c8e31f832286630b64198424f87c20562007c24f001d07d60fa800e8287050c00741d783ae2302032c1d700c906ce0d9800e86a3286c00741b18362003a1a7cc37001d083e107800e868f165400743458a22003a19ecc0f001d0ce6211800e8527075c149433194b6003a191c817001d0c360eb88b281ef075c07b430b92ee003a183c781001d0bd641f800e80bb017400742ef92ce003a12fc1d704bd0936126800e85c32b14007408d83ae0232155c6ed001d0906120800e839f073c00742a58b22003a14dc1d70b45096e0eb825a83a3075c0e841f783ee003a14ac59b001d0a262cf800e8307060c007424b8496003a12ec2a5001d08263dd800e834f13dc14d415985521de403f81a7054e0aac3e08159001d069e104875d14b6069c3e082090619069e007807f05521de40acc281022f224c4b7407f80fe08243ae87ff07161f0408b80371031045e34481590556045c45c82950f3d045e1c587c105520564155800f11261a243bc82810fc2196c1448805022e2bac0ab8c271022168c0ba83870c5e203a08bc2a911261de414087e106d615ac2d5867d02ea045a0acc68905521de41c587c105021f8417086610f3e11e42b585ab0e462dac33e889302ea201408bc485101d01fe104875d0ffe0aa417a83070616069c3e082a7022e056417082ef041a26b403f863f0c8219444ad89e50782097203fc2a7120e119c43e807f012625143ec41a786160c1c17a84e909fe0aa43bc82090eba1ffc3f080d50502206419182ab001e224c0ba8c230fb210f4198832d034e0e3c0c483c702c90cc621e878686470aa43bc82e10cc215dc23c89890e450c2e104830d06161f02186c38b0eb90c1e104875d060e0e2c3e0430785ea13fc183830b85521de4140834712dd0c1e3ff8437153603543e042f584121d746138810841308243ff42f380422362104c23b12ae) (ReplayFast.packedGroup 6 0x22aa047c7b50d22013c047823b0052055c19d84e0811f013c348808f048a0302047c63d0d222d1c027859906da023631e80c107b6090a044c47908fe28d2038c04f0c7a1a4403883ab0751013e31e86910b82013c33e407787661ec2027c63d0b16170402786910952022448c8601084a1fb402f8077011a131c04786770aea0cb427c8557069600445ff408f89521a442e0858b0112180421281b1132e0742046c58b0f2102262c584c90f2101be4a287bc80a707943dc4045845202343e0403b90e200560378c25000e00543b7804508fa034401d80db0d2226e406e805301121d0c066884281131a4423e80bd0146023c392809d04b20822029c0150ede011406880db08fa1a444dc877505b203743b4832b022e028c044840305f2014a08bc0150ede011406880db08fa1a444dc877505b2001c06e87690e8604f404340dd8d221a5c0bb40db802a1dbc02282d9075e058c3a180d9814608ac13740d185b2011400a876f08721d0c0688163075d034602280150ede10e43a1813d071a1da423e82d9000e1a444dc8775010e10e43a1813d000e0b7c066ca39055a22dc00f409d88fa1c943488515069e0b02022c045003e001c16c809d0eea03343b4800112de224c2f788b6819b18f40a280070e560cbc4b7822f0442224c1188687026220f435482ad0e0a1a042428ad2813b0b64022801f028a001c00a876f12de224c343872f0b2607342e08244808b001c5f5403b8c4a18a412987f30ee10056037803b0ee208ec3a18015185100ee037823b0e8601141f08c27007501ce17f83850ae60a3c285404587c201bc01b801f0d121f8411d8743008a18a406887eb02ae2b740b2404580de08ec022874280df0a9c3b2403b8ede0a9c16c8765000e035400f8117028a001c23887e10d0e20f44ec84c0806b0e0c1c24015802a1dbc01b8007006a1dc421985ef126d00d600a876f000e1cac3b3807307a218a4202843f028a11c419782e5136a0b7c1ae84c503f6044c5a9837100de1b8c41a88c5057e0c1413081ec802b001c051843b087210bc3b48771002a007c0a282df055a09dc13c8189014e202c161401597d61f143b14007800e0b5c4258283002a00d42028433086a02743b4803b0eea027c23886a1138500ee16b8c27109500d616b884b00761dbc051803500761dbc16b884b014609bc0b68007087210ec3b487710f8a03343b18a2b003d033621c863d060e000461983f3075e1e44343857702aa01f61ed886480771dc400382d7109600ec039c43d008b1da402283d10e561d9c17f8947070a0fa4188809908ea03cc166830680770f843b88007087e0b5c42584b7007611c40a283d10e561d9c43a835d07d2053c26084c501260dc424288770b4e1dd403985d7065e007c32a83070d0e09bc340816d055a2404441857d0fb901ce43b877500e60eba01dc471028a12dc00f83d1002a0b5c425872b15d600ec43d8487098a0e94230835d07d2024c17c8371069a151c2a183af0eea0bdc039c26f02da25341d0403590ee1dd200ac00705ae212c18e80150ee20cb41948629087a10ec0a2876f096e0f4432a8035090a102201ac3070ede12dc00f831d006a09ec13c8535055a19f43438138808b309c3ba40358ede18a46084015800e0b5c425842f125210d420a876f065612dc2998ae5003d001e16b884b013e0b5c4258015000e308406e88770ee21dd401a801f008a1da4039876f04de0e8406680530002187c17c87eb08060b4426684d70d0101ce16b884b18421dc40228769006a005443b87750c4e1cac1d1404584de0b5c425801510ee1dd4610832d000e0374047816d008a2fcc00980da808b0b5c0af807d0aaa0d2a01ac01505ae212c43b8775000e0374313808f0506199c048869504de05b40af847d0aaa100a00ac04505ae212c0478283013e00d4610887701ba1dc43148015003e1a54048826f02be08aa00ac2d71096027c022803501ba04b4575807300fa036413b82ad002a004c427401586a600542a383a1027304e41d740d985ae212c04f8045006a0374575807d04de004c1a9852f0695011616b884b011e0a0c3b48007162e027c06c8c2110ee1dc4194862904122bac0ab820f008a09cc161c8770eea09bc1d08c33116e0eba107c7750ed2139c310826f02da033428582ff0edd08266108329003e1a54048805f04de066406682770c42086c29f400785ae212c003884e8283262c52e40fb8bb611fc23c891f13f2197a069c3a70ded018e23c80fa803f018c1f280d3003e1f0a069c38b00c7050427f83e50ef61d7c142806310320824107843701a611c409f809b0982207452280c510ea25a416181bc81a708241f2877b0ebe018c40c820f086e050427f8801067208b409f881d061e1f6c0138961075a2bc444e846b0bca1574069430f82820c3c18d8b65030e2f4218dc141041e0a9c18c86630b3a0c6a107c75f00c620640a087c3047620040b1833884131d7c03188190282083c10481630f8508261f2877b00c62064142814106321f3c153890706be1a3c2338b651756200423c845508a604fc04d8961018a21d43ed80a7100e0e3c470414187ca1dec409833d0fb605043e182a7068a0bfc1c883d704121d7c1428849004e0fe4191866113162eac4b2847887f3227421b43d790260cf43ed81410f860f943bd83d71506)))) (q (q (ReplayFast.packedGroup 6 0x7b415880d0801b001423c8033017a00fc24280370d221c4c42b89b9009e007c06080d50f72026c08b800d128e1ec41e28046807f00cc05e80370d22001423c89b9009e007c06080d50c82198433c87b9007e1c4c1e886370e62026c08b865d0aee02a40068625088e15cc20587b1014e02ac1e28047061a252c18082f716ba186a023c55315f62ad40f88046807f013c00286410d2211e44dc801f015219742bb8033006e045c06080d50f72116c01f84a30136251c43288410f6100fe1868864806f00cc348800508f2190432e85770c96013c4dc801f006e1ef449987a6806f0f6c3208b1510c900ce0028479005200cc1ed85be806700a400286410d2211e432580a9001a013c00f89b9088e045c04880c10f5e1cc401b8051007e05b43c687b100aa1524019405589d201ca028c49f07ba10cc23284df023203b201fc0370d22001423c86410cba15dc00689550f620e541968549078a0e5401f86030a6a06fa01bc691000a11e432080a913720c3432e8577006e25543d8843d030a137201bc3c500a10036027801f0d22001423c89b90c820034054865d0cc215dc2fa84e509c2128c3f68015006e00a421c843d022e0244060817500a325543d840378d22001423c86410cc2003432e85f509c2128c3f6801509ca17c42f685770c9602a410e89b9050a00dc353841910be22ac18689530a7900de05e84f2801b01ec128800d13260572006c0050c821a4423c865d0be217d42f68251009e007c4dc80bd0fd6082c00684dd090a127c01b80a3113d00de312809101821ee401b8349063a2c1a01bc7b907a20ca43d887f10a7900360678274800b003401b807b04a2001413b8279033217ca023c05902b900de006804f00e230bc34880370582187423e8047077e015c00284e509c210ac20c84b500b201544dd825b066500360028691009e007c0388c2f006e011c1df86050a9211f430085c700a2212c006852d0cca0b04321805701520054037812d019a09f4053885f0f62009c06440cd823a285a037c691009e30bc01b847d000a011c1df86050c0214b427284e108560d8c5c884b480a310e40f74037809e007c0388037022e0014348805106da0cec1df80c101aa01bc01480cd0c0a180429685c70fd613841e0805f025209ea066c04f003e01c401b811700a20db419d86910182035403780290cba187405483bf000a1a7c06685c7041a082c2fd853f0a8e0aba066c7eb0782096a037c69100e202a41df8037000a026c03787b105fe046c2a4860501ba1fb42a280cc82370c344a540dd80e202f434880a9000a01ec0ae805902362bec12d406f8d2201c405483bf000a013c2a385fb0c0a171c0378431019a096c02a807b0d5d033602780050d2203341b18970819b09444b8406f877e0e6428a40518d2218fc32e804f003e01c434880370182035408b80710d22119c00280cd0f621cc43d780350151001600280378d220c64038804f003e26e419d84f908fa119c060803700a21ee41c9800d0c460f3c55c4051984e00e62338b3f00190016027869100720f14002847d0d4e0e3402884dd033e1b12002c691015200e41e2804f003e01c431285d7022e030406a87af0e6207ac002836d0676295c332865d0aa619e43188015061a01bc014843d0a2a13740a88157117612d2037c9010afa023406e4005809e007c34880c101aa045c027801f0d2218fc32f86790c6e1974233855b0e621ebc27480a90c4a175c0378029000a0cb43dc839507a200540a18a9507d22664068877309250016027801f0c4a07e4002838880df189404d8abf15220fc455c83010c321af410083170d51015e34b82c0807301c4027803906da1664348806f01820b0430f83bf14ae155c19d81390c02175402b8059029e1ea4215811e829f01c4027869115a210e40ae86ae827306dc442406f8d2201c4027801f00720db42cc83bf14ae155c1f080d500de101434f8441023d01be2cc8691009e0cec1df87b90d3e047c03784e1094e106c3f686010baa146c10c827c80df1a44027833b0cba187c52b84d10686046c037411f877e1664027833b0d22145426e811f00df1fb43f7815c8073013c00f869106ca162c31f80470182035401c87b10aae067432e846700de026c14680288073013c00f86910b160d940238117065603543d880390eca036c0544039809e007c274863f0b16189434881390c0a17ec12385a50cba119c4a28093013600a401c8af30f7100e63f58433007104e617f863f0b161a440a785fd0fda19741d284d3099204e43dc831f066d053e1e583a505fe18fc2c586910b860cdc02f831f0f72129c32e84d3027302e421341178f7a03543fd40718d2201c42c5863f10510376274898902862a5412540db82ea308a066c6910199034617f83010a0103361e28547122d0276275857d0a11023604d8a9080e32dcc153823f06d9013e348863d00e2241c0468599009e2dc2046c8e300e30234038847f0f21023e3b2823b0edd02362cc807180e2013c31e869106da128423c80ad0f7d01c6027807109422dcc03884c70f2101c631e869100e20f2c3df40718c7a1a44340863d0d222d1c02785d70f6a023c04484e102ae01c43db808d042501c616783e10c7a1a445a38071009e022402a85d703ea22e42bb81eb013a0f7407687c8813b015c19684410762) (q (ReplayFast.packedGroup 6 0x6c066806701be021e41e82dd000a08c41d740678036276c06f80cc803700cc04380cd014a03dc6058081027a0a84138816d0306006c60a8768803704f454f896b00ce1d9c3ba82e5000a08bc5ad801a81ef0acc06683e10f361d8c071826d05b225ac0a28005042d038e05183fd0101021e019808680370adc15a86b90036027428682fd0f65021e15982ad017625c4071879b0f4e00040438005027a0aa44548b0a8067082c01980cd0432001410a8081068e019e09e80f712d60eba019c219042a020419780cd05ae052c54f8067091a218426181d508ce052433086630362175c14a896f107a176411082b700650526052874480cf085404080cd00ce190c31f864106da12041848a390f45019e10a808114720854040814b019a019c03c87710f4625ac06f4079885a1fcc503812880cf01e410c8215065e0334033808102962a7c1f0862518361dc43d1810b014a09c40b68901115e15dc1bd830314c21b642338701098a05241db40678102052c197842d07b2083c04980cb044625bc41e82b700cd088e1ec808102960b5c4ce8467044e198c14a81b080f3033403c8775042a0204111814b046e204410c8a2b10c2184c233866314b20a5211bc2d70bae1a6c0d882ad0566184c22c87a684470334052856680f301e44014219842a020416c885f0029085610a8219044608d63f180148447223c06642198142033210bc7a7066a1eaa10ac0cd0427028c17a420f84e20ffc0b68554841b0c0c286850b0abe161a105cb25019908262c28302840f0204102c23b001508060aa817683ef011c0c441f58b320f0c30041f1867e0d04209412985b604a405a41d389022bb40e940438b0a11cc02182fd070102be312816117722e8405741c788f60fdc48e410d9282287202ac7af0e62015407ac0050f8101560ba82850c4a0bcc2c089e1045a071c01e818111ae01541da80f50e0604341bc883481cf29a404d808d14c6290407340398d7602f423384d5099600e404d87b907d60c9c61841bf80e606fa0f7c01702ed007e00b801f042a0a5a0f2c0ef0a0d073e57387b8803f047400b801e833f2c9406041298252067a063c027018e24f20e6c0ed020107060aa8a0c837f0624165817a836f1fb441141b18cce138a0d1c66705a9067e33384b08323199c2e9401f8d0a007a0c4c67d003d05ee340801e82ef19fc00f41658d06007a0afc5cb003d055e2e6801e82ab0b4400f415185a6007a0a7c4ab003d050e163801e8273170400f41378b8a007a09ac687003d048e345801e823f191400f411d8c92007a08dc63d003d046660686f0820318543c240598346016207fc62d054503c6315820480cb0f84032405188e20142006c639001903be178883681db18ac0c840dd87a6081a06bc57b11e5035612b835681a3229c06040cf887a1d5a048c63f0121015e23c8056800f0a0400340cd81aa002a060c00b0f6d02e60ce87d7109502462c788c8810710e42d7407f800a01fa03dc8350e7101ce250801e80e31a2400f406f8ee60402035c2770bee09e202bc4370779014604d813f020d002e5f7800b0ede0a04028805704522ab41b3400b80a201ac3a9814b0182015c005801f06a21a1c4c1815880d7214402b40518016014400f40639552056202bc06302b2002c02b801e80c72fbc118800b003e018c3a98283155a0142031c0d717de1fec2c0800b05020a640ba89010209015e34380c080a31a240604017859e007a005c00b0ede014451d400b80a21e84321828100161fec06082a100ae018c4638335002e17942f185770b4a0954331833b039e0eea00bc0510f420a0400587fb0c860a8403188c7066a060c02887a10502002c3fd809100ae190c1508063118e01ac1388093027a0b8c58282b7002d01ae150857f0bca0dcc1bb805502da09c4049813d05c627a407f406380ae01443d082a10182199c140800b01221fec321873705ae052c27188730bae0ab415a82b717020a5c035806306de0dc41ba80550a0e05d42738443055501ae15080c10c8613142338a61162615dc14a85e913120d52031c28100c605b4138809316da2a84019406392c606bc010803280af01443d082a101820a0400580910ff6190c39b82370452088c11a815911e20a540a5866308ce21845fb84c50d6e1bfc02c805500ae0eda02cc16d034a12ca02bc027127a032404184b880ab0dc41ba850c80170b5c02887a10182199c00584e300aa0a841408a6505250156150830b067611e40e780ee801701443d082a1018200142c9818704e2002c00881450a3217e44b581f680a30acc02886f50102024402a806b109d0156164805180a202440608c27026d014614380c111e20acc028876f00aa28b405d4055818223c415986370c4a19c452981c080a31e8415980c105062f2c09a823711e1013e21683d90a8e02d419388b5090a029c26180c9074a26da023c4a5003d00fe23480f0806f171c10b853c806705ec1db400d8afa2e5a002c00d000a19043488479120d0036348800508f21904325800d093e0f742328443006600dc08c80b90246018c13e8431065614ca01bc64b01d900ce21480b901d9003601980bd000a190434884790cba15dc33080a9009e007c31289b9088e00dc08b80c101aa19e43dc8637007e1214389812d001a0f44398809b017a212c18683ed16ba) (ReplayFast.packedGroup 6 0x1a6408181e10065012601580c102ea046c2bb807d03d500c632f8aed03d500ae54287c10f5e1cc40ba811b01362594189847112961ec43dc8301006219e404e803d026e27b40158189029e0db201ec13f02de01ba018ca850f82046c32f86610aee07ac4c4845301c5007e0ba809b12960c042388965027e298c522809d0491004e00180bd109600940058013003e08ec060820b05b21f3404c814b153e299c545883d12de233c35482ad00b21b9c38b8074803f082c3e040138006009405e884b0316000c012800b017a212c08d8013027e0b6400f87b90062119c331857713f2053c01e84e91202141c0b682f904e2104c049842d127a1ec201ec7b9016a1ec401383ad12562c4406485e503fa045411c89d280630f6409f80bd109608244b084850f6202d42168b1f041d007e09f80bd109620741f0873110360ac417b801f0cc615dc46b85090a0e05b434c82710126261a00fc73105ee0f843d78467109a25842ad87d101de05c428540138f5e000c01280bd1096030409f881d013625941898471144a291406287b10f7208241e7860b014e042424283fb11c1001e00f8b80800700940018013000e1f8a015c1370a8e284a009c0130182084c0044013800600941f0820b000e018a001c11b004a002c3a481b3061a00ac00180c10146223c05c826f0cf201943dc80310f82004c04f87c10b1607ac27e88548027046c09b817703120544009891d095d00c63d787310b0208b40c0837d13d6079c55b8a2911ae143401e81c50c2a1dcc1d68b3501de11ac2284003801600943a481b3061a046c1f08003150a00c448085770cba02dc1f0804906d60ee2018ca850f82046c09b8031031219742bb818503d502de49b81c1125101261ef84830c460d9427e400388e21ebc3988581045a1cec4d08ab711ae0d7403080030d3a1c7c02481a90b7900ae00580250e9206cc186811b00560304051826d13ae01940e383c70f8207ac04fc65d109a04e40bb818902a21fe2023c11b008e13ec0c4812b15ce1fe2015c00b004a1d240d9830d0f5e1cc408d83e108e200ac2bb85850b0215f43e08a850cbe197433c803109d2036c313816f0ee603a41ae81a10fa2000c34e83d308a21c7c3758487051500c608d8137040205dc0c481510ff2114c02f80b7090607d404f892111d100ae1f087af0e62046c4c4802b0f822a1409b81891452143443284e705fe116c1ef80310f6100ae238835d13861db448088d700061a7436886ad005606bc0d58225032501d613f814b047601d406f820d08e60e7a06fc027130a165a03aca8702621ae40c08b5d11ae142434e86090c2a03940e54025804a0a9c012814302362a74175807502ca1334330407585d60ba40a986f2808f047c0af8176804b04640238025018208ec34f8028808f01c408c80d9004a046c0028155008e07dc0bd821b02a2017c06f865d0ad6289c14d8197070e13840be807504a206e206fc0df01821d2408d815503ee026c23380890ae22f043114155804a036406f80c1000a046c3a4809b02aa19740eb83c90ada2e4a0aac7b908ce21d208ccb25004904160a889cc81bf1a7c01240d980e203ea067c19502a9020e34f874880e7067414640258076009404180730502217c014407380e21004039409981be1eaa041c0d900e700941408071004a01fc0058073053216944ed82ad023605da039c11b05b2197c33082a506750096038808310960364005808310960304198807f02ea009421e82110f61009603f83310b02046c06083930f7201cc0c4817b043605443f5805f09be00940678089074a1ec42c4815e80e70e4c03983df10c9020e005811b00e200143e080fb008a0264060847d16be19e4041802905de002c2c081750f5e1cc43dc88ab0c5200cc4f581e714522adc286837d11ae071430a830302321b8c24a408380e20264060847d000a1f0407d858102ea09a40414099800a1f0403880fb0b0201140ba811b0f5e0264014895513121ec408287b9008e07dc193843102f6057c2138089024e055a082c1750136252c18085811312255443a846d020a298c1f38bc30bc1026600287c100e203ec02287af0e6202f42c0817512aa26240d78ab711ae01241f3869d08da02640f940498d5a1c64015804900d215ba07dc2d901f5055e26f80ad02b904960ab8200823b04740f7401f824a007a091c6411761045e1268503022d02a634980a8816302c4470406b854e048c035400b8016255c3de406b828601aa08bc2e905d609040ad400b85ae085c0f4800b0d3e001a005c2d7042e07a410a800b10061a7c3ba809f0fc607e2005c2d7042e045c08d800b042a088c3ba822910d625bc156807104f205ac0bd422385ae085c34f81e8842f2c9410b8759027a08544b58774843302944c742178432085c10a80a3164a1dd4114826f180225bc21c4219964a001a10bc47d042e2c943ba4217916208520aac15504ed085616b82f506b6027c0f4420b826a02a2036cb1b00d9082609f84c083ab1834170876d0e121ae42c1857b0da9074e09f886081ef240410488ae81c704dc0c44043874e010a040c13906d9019e09b81768067009c14288de8037197c0e98664801f003c1058006801f006c01980cd00ce003c4ed82d90102038c1ac4081907a001455887d8801f021c41e80cd001e020451c872c80cf))) (q (q (ReplayFast.packedGroup 6 0x1343958bfd18262c6402d80230e65000e01b80010c4a002c01583e1019a00fc238813f0136289444c876d124e207430c8b1b00622ca433882bd040607ec0ff8a430bbe000c282892280630004312800b005629bc534803f00420f84066800d047a290c37b4021806e0004005802b0bae0f840668285004a1ebc39881b1021600843cb816700621ec2010c0010c4a002c0158037021600fc1428a6914de00841f3803502e20b9c1ea809704c620ec0f686530dc1008636686b9004208e44314037805a002201ac49707cd00ae015800d04ba10dc08b402b805600b60068330805700ac00080cd001a00b4019c0bb0ec900b600080f90056030400580cd01ea003407d809b005a119c1f583f107de270439887af065e073401c402d800203e401580c10016033407a809b050a298c39887af0c4a0034016828700ba15dc4fc88d716c2111c18080330136189409781b506f2099c3e840338e621ebc59486db0bbe08943ce402d800203e4060800b01360a1406687310f5e18940458797025a039c5348a41019603140b881a514ea290c0d6402b801a0d6a012c00d0241007e1d78001019a003400f80a90ec9007e05d800d92ae007c005800d000200ac0ba89e108ee03e406080a304de09b4012822a8057255c000800f0eca067c000800b001a007c00785810e621ebc1c24025801a000400f83ad0016160431285dd0b5207f43a8800f0e621ebc33c804316aa18344f98814803f255c012819d003e0004007800d001600ac014884b00aa0cd2015c001001e007c3d8802b01420302015c001001e007c005800d004a1cec39887af07261ee40ba86250b02142455b850d00c2185c18085b1073a19e44f588d30d8e2714583402592ae000400787b1004a00040078765001a175c0158971032e222c2a5853b156613ec10d8190805700040078765001a189400585810b5a2404287895d021a19e2012c001001e0a3200fc9570056007c005800d00021cec00787af0e621ec43dc8025018204a432080788057255c000800f001a189400585810f5e1cc43b2807301f21d444388679027e18340158a6916b6076a00fc00b001a000439d81750c4a1604246818102c216c4501801f0a110096006800b0002160401f8025156e23943a885b1165227cc099402b801a000400584eb01ad007e3a886150812044c363400d801a000400780f5003e056423e845f054e10dc02b890712b6199430f8178803f0014006c00d02b20004007875b0f8100364ab802b003e04fc05e8001001e003400587af0e620c343b2884b05e62adc5ad802d006a1ec4019804301be087c53d82ad13e619d201ac001027e002c5ad873101820cbc02787b903a60ac423980ef01e500b655b8989115e161435280ef0b2e24fc0c68b3a8057255c006819e803f255c00f800d0002003c00580c10e6203e41868765014600ac13689d70cf21ee431b848d14420ab415d82b904f209dc05380b303322adc207805f015e070a015c00b01461cc43d780010c4a09b44eb867900ca1ee431b848d14a2058448087b10b6615dc2c2806d08ce1d1432e401f803e0674153829d0299007e000800d01a221fc07c400d92ae00041f080cd0f5e002c01580bd001a1d94425801e801b207c00083e1019a002c3d78731005a1ec42a9802b08e2026c43a87b9054219e4006832715f625c409380370345003609f800b00020f8406687af0e6200b423884e9157a00940288a2503361304020861900961f74336800c8057000407c839d00020f84066800b0c4a1ebc398802d0f6211c433c8637006a00541868abd004a0d7455b80f300da1404015848d079e05bc48187b8806b067400083e1019a0a32016c471006900ae0008471157a0d743e8402588de16140154013814e02fc36b400388e2026c1ae85fe800301ac000800b005a1ec4009802500061d245d2819e805b000401d8003004a002c023802d0a96175c0cb80cf02fa097a018c09b08e204fc1898209018a1ee424280a705da2382016c32f0f5e1cc40ce80830c4e13a42c0813f120205cc283881d0ea2012418a8303005a025436f80c30d7e1b2c018404981c22892023c003033e000c154800100261d2401284710136011c43a87b8808f000c0828568800300ec00180250002260434f80088003000c1548013008e0094005803b028a046c09a805900c60004024873307660b9416f857707c2077c32e80f708ce1b8c5a9406380060aa40098059026a046c01d819d00ce0ab4043404980020ecc1f08048808f009401d80471302004c0044047804a002c01d80030552154c1978145023604d434f804701820164031804905ca15dc10e81230cba17f4240808080c704d408d8553026e019c0c480d5014a04ac02f803d036e00dc0f884ae80930514274862712020b9416f81dd044208bc024846708e6051c283865d06060be42cc858b0dbe277c35b8093021e03f202cc2830011012631384e9028a0b7c480817303ba040c0838147163a043c042807a808f08ec004403d87b206ea01dc0bb0005008e17f83ad01ba227419b8023064a274c37487e703f900c613280ab064100ae1808ac080271a7c001c03b004a002c00180bd1096004c1e387e302ea046c39887af0f822a1401580c1027e00c433c80490cba119c426855b0272011c4c488af0b0a00f40b780950ee6) (ReplayFast.packedGroup 5 0x1bdc36a823302761c1c01f85e3093201a407f84070185006e4ab800501f2060c1ad80c1013600e402582d90cc6012423381b107e2015c19d400592ae001410385d701ea255c0008005040e1ebc06080f90c56006c02a884b027e118c04d84710626007a00dc00f0bae003400c8b8300390016002895701f201441418b2506b600e400d8235006d006e4ab835b00a203e4592800f0506052c233848108f60db400d855b00661f8c4b7872b0ece1da4110822f15be2d6c06984c480a3255c07c803906b6014401b8065005501464ab803908ce21340e9801b039d011e352816f1069010e000836b037d010600283ae807700e4576803b028100f654b86aa806300042d68627027e211c54f80f10bc500be1ec8219007a10b4590401f818a0d741b0400b80360db2000c035008e010c02d800b00fe00e400083cf12ae030401880091096015403b820501361ebc398801f00e200bc233808910ea057c0fb8052805f016c018800b12ae030401c8001079e010c03f8047000a0024425805500ee08143d78731003e01c4010865d00a2010414f844109ba02b41e6401f81360fb417c82fb005e031c53183eb08ee11b40b68b29009a007a02dc00b12ae00e400083cf006a03045128008807f11c401f81d480af0be40164055811e1d0a010c03900420da2020c3dd00810146010802506d9006600c82a880030fd4000404f81220002017c02f000101360b4800080970a24000404983c60002023c3970001010e0d3800080830b14000403b8d1e000201cc319000100de3238000806b309c00040338eee0002018c4f7000100b65e88000805726e400040258b1e0002011c54d000100862ce8000803f145c000401d8a32000200dc4f9000100662a78000801f164c000400d82fe0002005c99b0001000e0c38001801a000400181210f5d00060078000800700b4001800d17de00ac0068001004a0b6400585d70362006c57689f8801700ac00080f9027e003405d884b0eca2d6c16c87c1003a072400584e9001a1f0414a802b027e1ec400f8021003211cc54685068043000c006800b0222079200fc02b0002156c31985b3109a2b1c33187b90612247a00ec00d000200ac05d884b0eca0b6407c81c9001a0a54000802b05b204fc3d8804f0f72074c23381490cc50066015813f00022d6c00681110b6e0dfc26240038056003400083e1019a1894001801f033a00643d7847106ba0cc407c884b08c604fc04d8a2503a61ec426080c5079e1ee42428491014e02c200cc003001a02a4127400380020f84066800d004200640018032803302ec3b34003804200dc0008625001600ac0018019003a)) (q (ReplayFast.packedGroup 4 0x840218a35002200b2000c9570002189c3d78679027e11c40468c3b12c2130443a8abf07f5001e4ab80030bae1d240028007001e030404d80390d7600840218a350016009461f865c801f004c003800e8027255c003800501b1003e00286bb004200e400185d700660094021836c800f255c00080030c4e1d243d78005000e030409f809b062620742388961148a03141cd81bd0411001e00089570e92000c002813f164a1d941ad800707b200bc19587b1127e009c00980c8800f255c0008039027e20742eb87310f5e1ee440d82b1001e1e5c33c8017000d003e00081d9008d000e4ab80f512ae006c06087c10e92026c00780190eca118c44c87b105f2008c001801c8033255c3e0874900360304007809b0032003400e82f91131006e00d800512ae1f0401c8a850056213409c8125023a0744027401b92ae1f04105800592ae03e4002801b003e04f44c1895705060ebc02282e4803f255c000801b000a03e43d787310f8216b400f884b0eca011401880370182026c0768a630bc6177c01e857b007e24c40638b0d14ea063c0d6403f80020ed4080870107d611b436a4037800216b4026803392ae00e416080650521007e4ab8001000a1f042d687310f5e03e400d800d164a030404d803d17f61e5c31b808d05c2287415d81d91496) (ReplayFast.packedGroup 2 0xd400180590001000e0018001040a0022001c005000600a2002c00106b604f40018163182a0102001c00300020d6c0a2896b01d5000e000835b0fc626041d78b25000a005409a803a8003255c00287490006175c003884b07c60034592809304d6030400080390d76))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478313 : (runProg 6 (evenMask 217) (s2478313,get4 s2478313 0) p2478313).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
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
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h14 h30 h44 h52 h58 h60 h64 h66 h90 h91 h92 h122 h123 h126 h188
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u26 := (R u90 Z1288 90)
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u62 := (R u126 Z3158 126)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u89 := (R u121 (R u91 (R u90 Z1265 90) 91) 121)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2478313 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4139,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u7 Z1145 7),(R Z2168 u122 122),Z2909⟩,⟨Z386,(R u60 Z1412 60),(R u126 Z2372 126),(R Z3260 u123 123)⟩,⟨(R (R (R u14 Z675 14) u30 30) u142 142),Z1729,Z2547,Z3690⟩,⟨(R u66 Z906 66),(R Z1931 u166 166),Z2766,Z4003⟩⟩,⟨⟨Z158,Z1184,(R Z2217 u123 123),(R u121 Z2942 121)⟩,⟨(R u66 Z481 66),(R u126 (R u90 Z1533 90) 126),Z2411,Z3322⟩,⟨(R u71 Z742 71),Z1787,(R (R Z2616 u52 52) u179 179),Z3825⟩,⟨Z976,(R u101 (R u71 Z1999 71) 101),(R u126 Z2799 126),Z4056⟩⟩,⟨⟨(R u14 Z261 14),Z1210,(R Z2273 u124 124),(R u126 (R u121 Z3137 121) 126)⟩,⟨Z551,(R u91 Z1580 91),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3390⟩,⟨(R u14 Z772 14),Z1849,Z2674,Z3937⟩,⟨(R Z1022 u92 92),Z2052,Z2834,Z4075⟩⟩,⟨⟨Z334,(R u57 Z1253 57),(R u101 Z2320 101),(R u126 (R Z3207 u122 122) 126)⟩,⟨(R u14 Z600 14),(R (R (R Z1630 u30 30) u64 64) u160 160),Z2485,Z3633⟩,⟨(R u1 Z814 1),(R u101 Z1889 101),(R u37 Z2712 37),Z3980⟩,⟨Z1092,Z2117,(R (R Z2882 u52 52) u184 184),Z4116⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z65 65) 66),Z4147,(R u66 (R u65 Z65 65) 66),(R u66 (R u65 Z65 65) 66)⟩,(R Z1151 u151 151),(R (R Z2191 u44 44) u171 171),(R u57 Z2920 57)⟩,⟨(R u1 Z396 1),(R (R Z1468 u30 30) u157 157),Z2385,(R u126 Z3293 126)⟩,⟨(R u7 Z710 7),Z1749,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3753⟩,⟨Z917,(R u101 Z1936 101),Z2780,Z4008⟩⟩,⟨⟨(R Z162 u2 2),Z1193,(R Z2222 u123 123),(R u60 (R u57 Z3002 57) 60)⟩,⟨Z494,(R u126 Z1541 126),Z2418,Z3328⟩,⟨(R u71 Z749 71),(R (R Z1813 u67 67) u97 97),Z2623,Z3895⟩,⟨(R (R Z993 u52 52) u148 148),Z2023,Z2808,Z4060⟩⟩,⟨⟨(R u7 Z305 7),Z1217,(R u37 Z2278 37),(R u121 Z3144 121)⟩,⟨(R (R Z571 u44 44) u140 140),Z1588,Z2463,Z3427⟩,⟨Z776,Z1865,Z2680,Z3945⟩,⟨Z1032,Z2056,Z2841,Z4087⟩⟩,⟨⟨(R u7 Z341 7),(R (R u90 (R Z1335 u89 89) 90) u92 92),Z2330,Z3225⟩,⟨Z618,(R Z1654 u92 92),(R u57 Z2490 57),Z3642⟩,⟨(R u1 Z825 1),(R u101 Z1896 101),(R Z2722 u181 181),Z3987⟩,⟨(R (R Z1100 u30 30) u150 150),(R (R (R Z2138 u44 44) u58 58) u170 170),Z2887,Z4120⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z70 65) 66),Z4154,(R u66 (R u65 Z70 65) 66),(R u66 (R u65 Z70 65) 66)⟩,(R u71 Z1167 71),(R Z2196 u171 171),(R u57 Z2924 57)⟩,⟨(R Z410 u137 137),(R (R Z1472 u30 30) u157 157),Z2392,(R u126 Z3304 126)⟩,⟨(R u7 Z720 7),(R u66 Z1753 66),(R Z2588 u122 122),Z3767⟩,⟨(R Z938 u27 27),Z1957,(R u126 Z2788 126),Z4012⟩⟩,⟨⟨(R u66 Z180 66),Z1197,Z2254,Z3105⟩,⟨(R Z519 u27 27),Z1556,Z2432,Z3357⟩,⟨(R u14 Z761 14),Z1819,Z2633,Z3909⟩,⟨Z997,Z2030,Z2815,Z4067⟩⟩,⟨⟨(R u7 Z316 7),Z1224,(R Z2299 u173 173),(R u126 Z3192 126)⟩,⟨Z581,(R u91 Z1597 91),Z2468,Z3505⟩,⟨Z791,Z1869,Z2689,Z3950⟩,⟨(R (R Z1070 u69 69) u81 81),(R u57 Z2067 57),Z2855,Z4103⟩⟩,⟨⟨(R Z360 u136 136),(R (R u90 (R Z1339 u89 89) 90) u122 122),(R u14 Z2342 14),(R (R Z3233 u64 64) u191 191)⟩,⟨(R u14 Z653 14),(R u37 (R u1 Z1666 1) 37),(R u57 Z2503 57),Z3651⟩,⟨Z868,(R u37 Z1906 37),(R u101 Z2738 101),Z3991⟩,⟨Z1123,(R (R (R Z2143 u44 44) u58 58) u170 170),Z2898,Z4125⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4164,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1174 71),Z2201,(R u57 Z2928 57)⟩,⟨(R u14 Z447 14),(R Z1496 u89 89),Z2404,Z3317⟩,⟨(R u71 Z733 71),(R u66 Z1757 66),(R Z2593 u122 122),Z3820⟩,⟨(R u91 Z961 91),(R u37 (R u7 Z1973 7) 37),(R u126 Z2793 126),Z4051⟩⟩,⟨⟨Z184,Z1201,Z2262,(R u57 Z3123 57)⟩,⟨(R u91 Z538 91),Z1568,Z2444,Z3384⟩,⟨Z768,(R (R (R Z1842 u44 44) u52 52) u164 164),(R Z2642 u123 123),Z3923⟩,⟨(R Z1017 u92 92),Z2048,Z2829,Z4071⟩⟩,⟨⟨(R u71 Z330 71),Z1228,(R u101 Z2311 101),(R u126 Z3200 126)⟩,⟨(R Z596 u92 92),Z1611,Z2478,Z3557⟩,⟨Z803,(R u37 Z1879 37),(R Z2699 u124 124),Z3954⟩,⟨Z1077,(R u121 Z2093 121),Z2862,Z4110⟩⟩,⟨⟨(R u71 Z367 71),(R (R (R u91 (R Z1390 u89 89) 91) u92 92) u123 123),(R u126 Z2358 126),Z3251⟩,⟨(R u14 Z665 14),Z1712,(R u121 Z2519 121),Z3666⟩,⟨(R u66 Z902 66),(R u37 Z1910 37),Z2754,Z3995⟩,⟨Z1129,Z2156,Z2903,Z4133⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z4141,(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,(R u7 Z1146 7),(R Z2169 u122 122),Z2910⟩,⟨(R u1 Z389 1),(R u60 Z1413 60),(R Z2377 u78 78),(R Z3262 u123 123)⟩,⟨(R (R (R u14 Z676 14) u30 30) u142 142),(R Z1734 u2 2),Z2551,Z3691⟩,⟨(R u90 (R u66 Z907 66) 90),(R u101 Z1932 101),Z2769,Z4005⟩⟩,⟨⟨Z159,Z1187,(R Z2219 u123 123),(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123)⟩,⟨(R u90 Z482 90),(R u126 Z1535 126),Z2412,Z3324⟩,⟨(R u71 Z745 71),Z1788,(R (R Z2618 u52 52) u179 179),Z3854⟩,⟨Z981,(R u101 (R u71 Z2000 71) 101),Z2802,Z4057⟩⟩,⟨⟨(R u14 Z267 14),Z1212,(R Z2274 u124 124),(R u126 (R u121 Z3138 121) 126)⟩,⟨(R (R Z568 u44 44) u140 140),(R u91 Z1584 91),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3415⟩,⟨(R u14 Z773 14),Z1852,Z2676,Z3940⟩,⟨Z1023,Z2053,Z2836,Z4078⟩⟩,⟨⟨(R u7 Z338 7),(R u57 Z1254 57),(R u101 Z2322 101),(R u126 (R Z3209 u122 122) 126)⟩,⟨(R u14 Z602 14),(R (R Z1631 u64 64) u160 160),Z2486,Z3635⟩,⟨(R u1 Z819 1),(R u101 Z1891 101),(R u37 Z2714 37),Z3983⟩,⟨Z1095,Z2122,(R (R (R Z2884 u52 52) u64 64) u184 184),Z4117⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z66 65) 66),Z4148,(R u66 (R u65 Z66 65) 66),(R u66 (R u65 Z66 65) 66)⟩,(R u71 Z1161 71),(R (R Z2193 u44 44) u171 171),(R u57 Z2921 57)⟩,⟨(R u1 Z398 1),(R (R Z1469 u30 30) u157 157),Z2386,(R u126 Z3294 126)⟩,⟨(R u7 Z713 7),Z1750,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3754⟩,⟨Z918,(R u101 Z1937 101),(R u126 Z2781 126),Z4009⟩⟩,⟨⟨(R Z163 u2 2),Z1194,Z2250,(R u57 Z3010 57)⟩,⟨Z497,(R u126 (R u90 Z1544 90) 126),Z2420,Z3351⟩,⟨(R u71 Z751 71),(R (R Z1814 u67 67) u97 97),Z2624,Z3899⟩,⟨(R (R Z994 u52 52) u148 148),Z2025,Z2810,Z4061⟩⟩,⟨⟨(R u7 Z306 7),Z1221,(R u37 Z2281 37),(R u121 Z3149 121)⟩,⟨(R (R Z572 u44 44) u140 140),Z1589,Z2464,Z3498⟩,⟨Z777,Z1866,Z2683,Z3946⟩,⟨(R Z1046 u5 5),Z2057,Z2843,Z4091⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R u90 (R Z1336 u89 89) 90) u92 92) u122 122),(R u14 Z2333 14),Z3226⟩,⟨Z641,(R Z1655 u92 92),(R u57 Z2493 57),Z3644⟩,⟨(R Z833 u145 145),(R u101 Z1901 101),(R u101 Z2729 101),Z3988⟩,⟨(R (R Z1101 u30 30) u150 150),(R (R (R Z2140 u44 44) u58 58) u170 170),Z2888,Z4121⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z71 65) 66),Z4157,(R u66 (R u65 Z71 65) 66),(R u66 (R u65 Z71 65) 66)⟩,(R u71 Z1169 71),Z2197,(R u57 Z2925 57)⟩,⟨Z440,(R Z1473 u157 157),Z2394,(R u126 Z3305 126)⟩,⟨(R u7 Z722 7),(R u66 Z1754 66),(R Z2589 u122 122),Z3769⟩,⟨(R Z943 u27 27),Z1958,(R u126 Z2790 126),Z4013⟩⟩,⟨⟨(R u66 Z181 66),Z1198,Z2256,(R u57 Z3116 57)⟩,⟨(R u91 Z525 91),Z1557,Z2433,Z3359⟩,⟨(R u14 Z762 14),Z1822,Z2636,Z3915⟩,⟨Z1000,Z2031,Z2817,Z4068⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1225,(R u101 Z2304 101),(R u126 Z3193 126)⟩,⟨Z585,(R u91 Z1598 91),Z2472,Z3506⟩,⟨Z794,Z1870,Z2692,Z3951⟩,⟨(R (R Z1072 u69 69) u81 81),(R u57 Z2070 57),Z2856,Z4104⟩⟩,⟨⟨(R u71 Z362 71),(R u91 Z1384 91),(R u14 Z2344 14),(R (R Z3234 u64 64) u191 191)⟩,⟨(R u14 Z656 14),(R u37 (R u1 Z1672 1) 37),(R u57 Z2506 57),Z3661⟩,⟨Z871,(R u37 Z1907 37),(R u101 Z2742 101),Z3992⟩,⟨Z1124,Z2144,Z2899,Z4130⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u71 Z1175 71),Z2203,(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨(R u14 Z453 14),(R Z1498 u89 89),Z2406,Z3318⟩,⟨(R u71 Z736 71),(R u66 Z1758 66),Z2594,Z3821⟩,⟨(R (R Z966 u67 67) u81 81),(R u37 (R u7 Z1974 7) 37),(R u126 Z2794 126),Z4053⟩⟩,⟨⟨Z185,Z1202,Z2264,(R u57 Z3124 57)⟩,⟨(R (R Z541 u67 67) u73 73),Z1569,Z2450,Z3385⟩,⟨(R u14 Z769 14),(R (R (R Z1843 u44 44) u52 52) u164 164),(R Z2644 u123 123),Z3925⟩,⟨(R Z1018 u92 92),Z2049,Z2830,Z4072⟩⟩,⟨⟨(R u71 Z331 71),Z1229,(R u101 Z2313 101),(R u126 Z3204 126)⟩,⟨(R Z597 u92 92),(R (R Z1627 u30 30) u160 160),Z2480,Z3610⟩,⟨Z804,(R u37 Z1880 37),Z2700,Z3955⟩,⟨Z1083,(R u121 Z2096 121),Z2869,Z4113⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R u91 (R Z1391 u89 89) 91) u92 92) u123 123),(R u126 Z2361 126),Z3257⟩,⟨(R u14 Z667 14),Z1723,(R u121 Z2525 121),Z3668⟩,⟨Z903,(R u37 Z1911 37),Z2757,Z3998⟩,⟨(R u7 Z1137 7),(R Z2164 u122 122),Z2906,Z4134⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),Z4143,(R u66 (R u65 Z63 65) 66),(R u66 (R u65 Z63 65) 66)⟩,(R u7 Z1148 7),Z2170,Z2911⟩,⟨(R u1 Z392 1),(R u60 Z1414 60),Z2382,(R Z3263 u123 123)⟩,⟨(R (R (R u14 Z677 14) u30 30) u142 142),(R Z1735 u2 2),Z2560,Z3696⟩,⟨(R u90 Z908 90),(R u101 Z1933 101),Z2772,Z4006⟩⟩,⟨⟨Z160,Z1189,(R Z2220 u123 123),(R u60 (R u57 Z3000 57) 60)⟩,⟨(R u90 (R u66 Z486 66) 90),(R u90 Z1537 90),Z2414,Z3325⟩,⟨(R u71 Z746 71),Z1791,(R (R Z2619 u52 52) u179 179),Z3866⟩,⟨Z982,Z2011,Z2806,Z4058⟩⟩,⟨⟨(R (R Z270 u2 2) u5 5),Z1213,(R Z2275 u124 124),(R u121 Z3142 121)⟩,⟨(R (R Z569 u44 44) u140 140),(R u91 Z1585 91),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3424⟩,⟨(R u14 Z774 14),Z1862,Z2677,Z3941⟩,⟨Z1025,Z2054,Z2837,Z4082⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z1256 u26 26) u27 27),Z2325,(R u126 (R Z3210 u122 122) 126)⟩,⟨(R u14 Z605 14),(R (R (R Z1632 u30 30) u64 64) u160 160),Z2487,Z3637⟩,⟨(R u1 Z821 1),(R u101 Z1892 101),(R u37 Z2716 37),Z3984⟩,⟨(R (R Z1097 u30 30) u150 150),Z2126,(R (R (R Z2885 u52 52) u64 64) u184 184),Z4118⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z68 65) 66),Z4149,(R u66 (R u65 Z68 65) 66),(R u66 (R u65 Z68 65) 66)⟩,(R u71 Z1163 71),(R (R Z2194 u44 44) u171 171),(R u57 Z2922 57)⟩,⟨(R u1 Z401 1),(R (R Z1470 u30 30) u157 157),Z2388,Z3298⟩,⟨(R u7 Z714 7),(R u66 Z1751 66),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3756⟩,⟨Z921,(R u101 Z1939 101),Z2783,Z4010⟩⟩,⟨⟨(R Z164 u2 2),Z1195,Z2251,(R u57 Z3011 57)⟩,⟨Z500,Z1553,Z2427,Z3352⟩,⟨Z758,(R (R Z1817 u67 67) u97 97),Z2627,Z3901⟩,⟨(R (R Z995 u52 52) u148 148),Z2028,Z2811,Z4064⟩⟩,⟨⟨(R u7 Z311 7),Z1222,(R u37 Z2284 37),(R u126 Z3187 126)⟩,⟨Z576,(R u91 Z1590 91),Z2465,Z3500⟩,⟨Z778,Z1867,Z2685,Z3948⟩,⟨Z1051,Z2060,Z2847,Z4095⟩⟩,⟨⟨(R u7 Z343 7),(R (R (R u90 (R Z1337 u89 89) 90) u92 92) u122 122),(R u14 Z2336 14),Z3231⟩,⟨(R (R (R Z646 u69 69) u73 73) u78 78),Z1656,(R u57 Z2497 57),Z3645⟩,⟨Z864,(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u101 Z2732 101),Z3989⟩,⟨(R (R Z1102 u30 30) u150 150),(R (R (R Z2141 u44 44) u58 58) u170 170),Z2889,Z4123⟩⟩⟩,⟨⟨⟨⟨(R u66 Z87 66),Z4158,(R u66 Z87 66),(R u66 Z87 66)⟩,(R u71 Z1171 71),Z2198,(R u57 Z2926 57)⟩,⟨(R u14 Z441 14),Z1475,Z2395,(R u126 Z3306 126)⟩,⟨(R u7 Z723 7),Z1755,(R Z2591 u122 122),Z3816⟩,⟨(R u91 Z948 91),(R u37 (R u7 Z1962 7) 37),Z2791,Z4016⟩⟩,⟨⟨(R u66 Z182 66),Z1199,Z2258,(R u57 Z3117 57)⟩,⟨Z526,Z1562,Z2434,Z3373⟩,⟨Z764,Z1831,Z2639,Z3918⟩,⟨Z1002,Z2033,Z2821,Z4069⟩⟩,⟨⟨(R u71 Z320 71),Z1226,(R u101 Z2307 101),(R u126 Z3194 126)⟩,⟨(R Z593 u92 92),Z1603,Z2473,Z3519⟩,⟨Z801,(R u37 Z1873 37),(R Z2695 u124 124),Z3952⟩,⟨(R (R Z1075 u69 69) u81 81),(R u57 Z2074 57),Z2858,Z4105⟩⟩,⟨⟨(R u71 Z365 71),(R (R u91 (R Z1388 u89 89) 91) u92 92),(R u14 Z2347 14),(R (R Z3235 u64 64) u191 191)⟩,⟨(R u14 Z661 14),(R u37 (R u1 Z1677 1) 37),Z2511,Z3663⟩,⟨Z877,(R u37 Z1908 37),Z2748,Z3993⟩,⟨Z1126,Z2148,Z2901,Z4131⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z1182,Z2209,(R u121 Z2939 121)⟩,⟨(R (R Z464 u2 2) u26 26),(R u126 Z1530 126),Z2408,Z3319⟩,⟨(R u71 Z739 71),Z1765,Z2606,Z3823⟩,⟨Z970,(R u101 (R u71 Z1988 71) 101),(R u126 Z2796 126),Z4054⟩⟩,⟨⟨Z186,Z1203,Z2267,(R u126 (R u121 Z3132 121) 126)⟩,⟨Z546,(R Z1574 u27 27),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3386⟩,⟨(R u14 Z770 14),(R (R (R Z1844 u44 44) u52 52) u164 164),(R Z2645 u123 123),Z3927⟩,⟨(R Z1020 u92 92),Z2050,Z2832,Z4073⟩⟩,⟨⟨(R u71 Z332 71),Z1231,(R u101 Z2316 101),(R u126 (R Z3205 u122 122) 126)⟩,⟨(R Z598 u92 92),(R (R (R Z1628 u30 30) u64 64) u160 160),Z2482,Z3613⟩,⟨(R Z805 u78 78),(R u37 Z1885 37),(R u37 Z2703 37),Z3956⟩,⟨Z1088,(R u121 Z2102 121),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4114⟩⟩,⟨⟨(R u71 Z369 71),(R (R u91 (R Z1393 u89 89) 91) u123 123),(R u126 Z2367 126),(R Z3258 u123 123)⟩,⟨(R (R (R u14 Z673 14) u30 30) u142 142),Z1724,(R (R Z2537 u81 81) u97 97),Z3670⟩,⟨(R u90 (R u66 Z904 66) 90),(R u37 Z1912 37),Z2760,Z4001⟩,⟨(R u7 Z1139 7),(R Z2166 u122 122),Z2907,Z4135⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),Z4146,(R u66 (R u65 Z64 65) 66),(R u66 (R u65 Z64 65) 66)⟩,(R u7 Z1149 7),Z2188,(R u57 Z2919 57)⟩,⟨(R u1 Z395 1),Z1447,Z2383,(R u126 Z3292 126)⟩,⟨(R (R (R u14 Z678 14) u30 30) u142 142),(R Z1737 u2 2),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3752⟩,⟨(R u90 (R u66 Z910 66) 90),(R u101 Z1934 101),(R Z2777 u62 62),Z4007⟩⟩,⟨⟨Z161,Z1191,(R Z2221 u123 123),(R u60 (R u57 Z3001 57) 60)⟩,⟨Z493,(R u126 (R u90 Z1539 90) 126),Z2415,Z3327⟩,⟨(R u71 Z748 71),Z1799,Z2621,Z3868⟩,⟨(R (R Z992 u52 52) u148 148),Z2022,Z2807,Z4059⟩⟩,⟨⟨(R u7 Z304 7),Z1215,Z2276,(R u121 Z3143 121)⟩,⟨(R (R Z570 u44 44) u140 140),(R u91 Z1586 91),Z2462,Z3425⟩,⟨Z775,Z1864,Z2679,Z3944⟩,⟨Z1028,Z2055,Z2839,Z4085⟩⟩,⟨⟨(R u7 Z340 7),(R u90 Z1331 90),Z2329,Z3211⟩,⟨(R u14 Z609 14),(R Z1653 u92 92),Z2488,Z3641⟩,⟨(R u1 Z823 1),(R u101 Z1895 101),(R u37 Z2719 37),Z3985⟩,⟨(R (R Z1098 u30 30) u150 150),Z2135,Z2886,Z4119⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z69 65) 66),Z4152,(R u66 (R u65 Z69 65) 66),(R u66 (R u65 Z69 65) 66)⟩,(R u71 Z1165 71),(R (R Z2195 u44 44) u171 171),(R u57 Z2923 57)⟩,⟨(R u1 Z405 1),(R (R Z1471 u30 30) u157 157),Z2389,Z3299⟩,⟨(R u7 Z719 7),Z1752,Z2573,Z3757⟩,⟨Z924,(R u101 Z1940 101),(R u126 Z2784 126),Z4011⟩⟩,⟨⟨(R u66 Z179 66),Z1196,Z2253,(R u57 Z3013 57)⟩,⟨(R Z514 u27 27),Z1555,Z2430,Z3353⟩,⟨(R u14 Z759 14),Z1818,Z2630,Z3907⟩,⟨(R (R Z996 u52 52) u148 148),Z2029,Z2813,Z4065⟩⟩,⟨⟨(R u7 Z315 7),Z1223,(R u37 Z2291 37),(R u126 Z3188 126)⟩,⟨Z579,(R u91 Z1592 91),Z2467,Z3501⟩,⟨Z790,Z1868,Z2686,Z3949⟩,⟨Z1058,Z2064,Z2850,Z4101⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R u90 (R Z1338 u89 89) 90) u92 92) u122 122),Z2340,(R (R Z3232 u64 64) u191 191)⟩,⟨(R (R (R Z647 u69 69) u73 73) u78 78),(R Z1658 u92 92),(R u57 Z2499 57),Z3647⟩,⟨Z865,Z1905,(R u101 Z2736 101),Z3990⟩,⟨Z1113,(R (R Z2142 u58 58) u170 170),Z2896,Z4124⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4161,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1172 71),Z2200,(R u57 Z2927 57)⟩,⟨Z444,(R Z1495 u89 89),Z2401,(R Z3315 u124 124)⟩,⟨(R u7 Z725 7),(R u66 Z1756 66),(R Z2592 u122 122),Z3817⟩,⟨(R u91 Z952 91),(R u37 (R u7 Z1971 7) 37),Z2792,Z4050⟩⟩,⟨⟨(R u66 Z183 66),Z1200,Z2260,(R u57 Z3118 57)⟩,⟨(R u91 Z529 91),Z1563,Z2435,Z3382⟩,⟨Z765,(R (R (R Z1839 u44 44) u52 52) u164 164),(R Z2641 u123 123),Z3921⟩,⟨Z1009,Z2034,Z2824,Z4070⟩⟩,⟨⟨(R u71 Z321 71),Z1227,(R u101 Z2310 101),(R u126 Z3199 126)⟩,⟨(R Z595 u92 92),Z1606,Z2477,Z3545⟩,⟨Z802,(R u37 Z1875 37),(R Z2697 u124 124),Z3953⟩,⟨Z1076,(R u57 Z2080 57),Z2859,Z4106⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R u91 (R Z1389 u89 89) 91) u92 92) u123 123),Z2356,(R (R Z3236 u64 64) u191 191)⟩,⟨(R u14 Z663 14),(R u37 (R u1 Z1678 1) 37),(R u121 Z2516 121),Z3665⟩,⟨(R u90 Z901 90),(R u37 Z1909 37),Z2753,Z3994⟩,⟨Z1128,Z2150,Z2902,Z4132⟩⟩⟩,⟨⟨⟨Z141,Z1183,Z2214,(R u121 Z2940 121)⟩,⟨(R u90 (R u66 Z480 66) 90),(R u90 Z1531 90),Z2409,Z3321⟩,⟨(R u71 Z740 71),Z1773,(R (R Z2615 u52 52) u179 179),Z3824⟩,⟨Z971,(R u101 (R u71 Z1997 71) 101),(R u126 Z2797 126),Z4055⟩⟩,⟨⟨Z187,Z1209,(R Z2270 u124 124),(R u126 (R u121 Z3136 121) 126)⟩,⟨Z547,(R Z1579 u27 27),(R (R Z2457 u44 44) u176 176),Z3388⟩,⟨(R u14 Z771 14),Z1845,(R Z2646 u123 123),Z3931⟩,⟨(R Z1021 u92 92),Z2051,Z2833,Z4074⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z1232,(R u101 Z2317 101),(R u126 (R Z3206 u122 122) 126)⟩,⟨Z599,(R (R (R Z1629 u30 30) u64 64) u160 160),Z2484,Z3632⟩,⟨(R Z808 u78 78),(R u37 (R Z1888 u5 5) 37),(R u37 Z2706 37),Z3959⟩,⟨Z1089,(R (R Z2112 u73 73) u97 97),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4115⟩⟩,⟨⟨(R u71 Z370 71),Z1411,(R u126 Z2369 126),(R Z3259 u123 123)⟩,⟨(R (R u14 Z674 14) u142 142),Z1726,Z2541,Z3689⟩,⟨(R u90 Z905 90),(R u37 Z1913 37),Z2765,Z4002⟩,⟨(R u7 Z1143 7),(R Z2167 u122 122),Z2908,Z4136⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478313 ok2478313)
