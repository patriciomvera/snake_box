import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s2444970 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 11879702697) (lf 128108608659625) (lf 15301927012)) (node (lf 9731940489) (lf 2105535) (lf 17181769944) (lf 139650057355316)) (node (lf 32437539397651) (lf 5704933395) (lf 3277079) (lf 32437539397651)) (node (lf 125905424130181) (lf 1135028616763637916) (lf 3408225) (lf 125905424130181))) (node (node (lf 11074084997) (lf 1387139475112869924) (lf 8389501005) (lf 116558433779736)) (node (lf 46730922074117) (lf 5704884293) (lf 16846119099) (lf 15302418532)) (node (lf 14966595743) (lf 990910679573217428) (lf 3375401) (lf 14966595743)) (node (lf 26940786663433) (lf 6913040483) (lf 3506535) (lf 26940786663433))) (node (node (lf 2751537157) (lf 171527639466008) (lf 1144045712696787118) (lf 138548935098396)) (node (lf 6641530511650192507012) (lf 1477229060987322376) (lf 14093884496544902398014) (lf 17047347326)) (node (lf 10805813393) (lf 1777877) (lf 3359035) (lf 10805813393)) (node (lf 1044928033423917192) (lf 13134568226422339960868) (lf 3391869) (lf 1044928033423917192))) (node (node (lf 647199) (lf 2072733) (lf 811059) (lf 11543371820)) (node (lf 48932092846101) (lf 1925339) (lf 3326211) (lf 48932092846101)) (node (lf 29140078338083) (lf 6241820749) (lf 3195211) (lf 29140078338083)) (node (lf 7449468971) (lf 128108608413863) (lf 10470088732) (lf 7449468971)))) (node (node (node (lf 1597573) (lf 3959857203) (lf 1925227) (lf 16912539772)) (node (lf 82814444134824463330082835) (lf 2105505) (lf 8389615675) (lf 13893058618)) (node (lf 981886983952621714) (lf 14295916691) (lf 3424537) (lf 981886983952621714)) (node (lf 8412490009117514285188) (lf 8523603999) (lf 3514795) (lf 8412490009117514285188))) (node (node (lf 1105927) (lf 1387139475112755220) (lf 68726792429613) (lf 139648178307096)) (node (lf 46732801122309) (lf 6778560517) (lf 208915598884972) (lf 16913031292)) (node (lf 14966579351) (lf 14967054487) (lf 3506473) (lf 14966579351)) (node (lf 31339370061833) (lf 15504023779) (lf 3408241) (lf 31339370061833))) (node (node (lf 2751668233) (lf 16845856939) (lf 1657385143260479536) (lf 102265856147496)) (node (lf 1237015) (lf 647245) (lf 141304358756543) (lf 139652204838996)) (node (lf 2617548835) (lf 6376104027) (lf 3309887) (lf 2617548835)) (node (lf 32438613270563) (lf 1062977070778040516) (lf 3506557) (lf 32438613270563))) (node (node (lf 1302673) (lf 69823216705583) (lf 2056403) (lf 126455380754476)) (node (lf 84628054252200188107210760) (lf 7315496973) (lf 3482023) (lf 84628054252200188107210760)) (node (lf 55528357437477) (lf 6241755165) (lf 3277139) (lf 55528357437477)) (node (lf 11745452199) (lf 1071984270166769830) (lf 12080701492) (lf 11745452199)))) (node (node (node (lf 1597587) (lf 12148170915) (lf 16040943787) (lf 92369177608216)) (node (lf 1220629) (lf 581699) (lf 8255266875) (lf 138550948364346)) (node (lf 10478164980977407000588) (lf 46734814781461) (lf 3293467) (lf 10478164980977407000588)) (node (lf 11342766243) (lf 6376103969) (lf 3424613) (lf 11342766243))) (node (node (lf 581639) (lf 12819161239) (lf 139104127393965) (lf 102265050841116)) (node (lf 117110136283283) (lf 125908377182341) (lf 141304224768237) (lf 14228774996)) (node (lf 2214846489) (lf 118761350283414) (lf 3178801) (lf 2214846489)) (node (lf 89464347826477860678582280) (lf 1876069) (lf 3506545) (lf 89464347826477860678582280))) (node (node (lf 92919001391241) (lf 1532061) (lf 1007735) (lf 13892911144)) (node (lf 1253527) (lf 1695949) (lf 17249067261) (lf 138553901154406)) (node (lf 15235063971) (lf 14967070931) (lf 3211591) (lf 15235063971)) (node (lf 26941055131685) (lf 1062977070777794724) (lf 3408255) (lf 26941055131685))) (node (node (lf 1433735) (lf 1564859) (lf 1728691) (lf 12080144436)) (node (lf 119307280490633) (lf 647239) (lf 3244301) (lf 119307280490633)) (node (lf 55528894275589) (lf 68725718491165) (lf 3473749) (lf 55528894275589)) (node (lf 1450033) (lf 860263) (lf 1105987) (lf 1450033)))) (node (node (node (lf 4630585349) (lf 1466515) (lf 7315742765) (lf 10201096216)) (node (lf 46732801122323) (lf 1630403) (lf 16980598971) (lf 1695939)) (node (lf 6375612447) (lf 12544200349672429617172) (lf 3277089) (lf 6375612447)) (node (lf 15503581351) (lf 193520355475488) (lf 3359079) (lf 15503581351))) (node (node (lf 1630343) (lf 12752044182) (lf 7449927727) (lf 13892812828)) (node (lf 117110136316053) (lf 12027736546106338197510) (lf 2089087) (lf 15436734566)) (node (lf 10625473221738958618640) (lf 729173) (lf 3473717) (lf 10625473221738958618640)) (node (lf 97318121824393) (lf 13134568226422340206660) (lf 3449251) (lf 97318121824393))) (node (node (lf 24740957888517) (lf 1482909) (lf 1007715) (lf 138549740404776)) (node (lf 1253401) (lf 1794255) (lf 3227907) (lf 1253401)) (node (lf 8338730055520019054755) (lf 6241869909) (lf 3424585) (lf 8338730055520019054755)) (node (lf 3288719399) (lf 108203214782563847118798886) (lf 3539327) (lf 3288719399))) (node (node (lf 1187857) (lf 17114325167) (lf 17181769944) (lf 116560312827956)) (node (lf 972865490711134344) (lf 1827023) (lf 3260687) (lf 972865490711134344)) (node (lf 125906229436579) (lf 121510330736797) (lf 3244383) (lf 125906229436579)) (node (lf 3288703017) (lf 7047258153) (lf 1695879) (lf 3288703017))))) (node (node (node (node (lf 1106053) (lf 11879686313) (lf 15638257833) (lf 15435874311)) (node (lf 10805715085) (lf 17248542897) (lf 2056315) (lf 12482797626)) (node (lf 50031738724379) (lf 12470404363979179180050) (lf 3326231) (lf 50031738724379)) (node (lf 125905692565637) (lf 1135028616360984732) (lf 3440993) (lf 125905692565637))) (node (node (lf 13221568645) (lf 1387139475112869908) (lf 8389500973) (lf 125354526933016)) (node (lf 46732801155093) (lf 6778626117) (lf 9372081034554964132026) (lf 15435874371)) (node (lf 10671579287) (lf 972894631594852500) (lf 3408169) (lf 10671579287)) (node (lf 57727649128487) (lf 7181475939) (lf 3285391) (lf 57727649128487))) (node (node (lf 22541666230281) (lf 11585104751532957909034) (lf 7449944113) (lf 139648446742556)) (node (lf 7822122132367603810436) (lf 12101532535097922191368) (lf 14093884496544365527102) (lf 125358553464916)) (node (lf 10805780625) (lf 14564368537) (lf 3440955) (lf 10805780625)) (node (lf 1044931881915957384) (lf 128108474425541) (lf 3416479) (lf 1044931881915957384))) (node (node (lf 647215) (lf 16979959965) (lf 679987) (lf 13892943916)) (node (lf 84628054144109948558278664) (lf 1053962173398220994) (lf 3350935) (lf 84628054144109948558278664)) (node (lf 55528894275619) (lf 8389369941) (lf 3244363) (lf 55528894275619)) (node (lf 4228243495) (lf 1071984270166999238) (lf 11274616839) (lf 4228243495)))) (node (node (node (lf 1204359) (lf 3557187603) (lf 7449976939) (lf 17046683655)) (node (lf 10134659219) (lf 140750240481440) (lf 8523833451) (lf 116560715481146)) (node (lf 1286173) (lf 1794259) (lf 3473689) (lf 1286173)) (node (lf 1368103) (lf 12913288357382577569822) (lf 3539297) (lf 1368103))) (node (node (lf 73735) (lf 99517749035156) (lf 59930162339885) (lf 92369446043676)) (node (lf 99516071190675) (lf 55531042086981) (lf 208915598884956) (lf 17046683715)) (node (lf 14966841503) (lf 14564253847) (lf 3522857) (lf 14966841503)) (node (lf 89464347826477860678582308) (lf 15369789603) (lf 3441009) (lf 89464347826477860678582308))) (node (node (lf 84122371432581) (lf 9224227823600260169882) (lf 202317522370608) (lf 11274838056)) (node (lf 1252017190627065862) (lf 745551) (lf 1153061709118554302) (lf 126459138850916)) (node (lf 87650737709102135901454371) (lf 104576584825608357357961242) (lf 3350935) (lf 87650737709102135901454371)) (node (lf 58827831877675) (lf 1062977070778040484) (lf 3539325) (lf 58827831877675))) (node (node (lf 1433745) (lf 69823216705567) (lf 2056371) (lf 138550008840236)) (node (lf 84628054252200188107194376) (lf 14832738501) (lf 3490053) (lf 84628054252200188107194376)) (node (lf 29139809902597) (lf 8389369885) (lf 3375445) (lf 29139809902597)) (node (lf 12819226791) (lf 1908841) (lf 12482723847) (lf 12819226791)))) (node (node (node (lf 1597603) (lf 12148170899) (lf 1941613) (lf 94568200896536)) (node (lf 29138736029715) (lf 680003) (lf 17114833147) (lf 139650460008506)) (node (lf 10478164982626875768844) (lf 12544200349672429731908) (lf 3490077) (lf 10478164982626875768844)) (node (lf 11745435815) (lf 193520355475544) (lf 3457381) (lf 11745435815))) (node (node (lf 1122439) (lf 12752142502) (lf 1957999) (lf 10469531676)) (node (lf 117108525703317) (lf 954875284410613892) (lf 17249050875) (lf 15301640271)) (node (lf 2214830105) (lf 122060287819926) (lf 3375413) (lf 2214830105)) (node (lf 89464347826477860678565896) (lf 55531981545509) (lf 3539313) (lf 89464347826477860678565896))) (node (node (lf 684626317392527492) (lf 2072763) (lf 974947) (lf 116559507521576)) (node (lf 10671546515) (lf 1679555) (lf 2105599) (lf 139653412798566)) (node (lf 11476983971) (lf 16846151899) (lf 3342663) (lf 11476983971)) (node (lf 11068532859376786292772) (lf 1892455) (lf 3441023) (lf 11068532859376786292772))) (node (node (lf 1433759) (lf 1564847) (lf 137454121795762) (lf 13087703092)) (node (lf 720660063086346376) (lf 778319) (lf 3162383) (lf 720660063086346376)) (node (lf 99517145063587) (lf 139103053766869) (lf 3490133) (lf 99517145063587)) (node (lf 3288719405) (lf 7047274537) (lf 1597575) (lf 3288719405)))) (node (node (node (lf 4630683653) (lf 12550824099) (lf 8389501029) (lf 13087473688)) (node (lf 29139004497941) (lf 1728707) (lf 17114816747) (lf 14227767363)) (node (lf 4228112407) (lf 121510330785989) (lf 3359011) (lf 4228112407)) (node (lf 8486285992611741450374) (lf 193520355442720) (lf 3408231) (lf 8486285992611741450374))) (node (node (lf 1122313) (lf 104465551376534) (lf 8523735087) (lf 116558702215196)) (node (lf 117108525670533) (lf 1035941177349128326) (lf 69826975227999) (lf 16912449615)) (node (lf 10805829789) (lf 5973385241) (lf 3506485) (lf 10805829789)) (node (lf 128104984289447) (lf 13134568226422340206628) (lf 3187075) (lf 128104984289447))) (node (node (lf 42334217805837) (lf 2072757) (lf 1007699) (lf 139649252048936)) (node (lf 18143619751945) (lf 1925327) (lf 3252619) (lf 18143619751945)) (node (lf 1351717) (lf 8389369947) (lf 3457353) (lf 1351717)) (node (lf 4228259887) (lf 108203214782563847118569510) (lf 10200743943) (lf 4228259887))) (node (node (lf 2214731789) (lf 17114325151) (lf 2097384) (lf 125356405981236)) (node (lf 972865490711117960) (lf 1958095) (lf 3293455) (lf 972865490711117960)) (node (lf 125905692598437) (lf 139103053717661) (lf 3318163) (lf 125905692598437)) (node (lf 3288702993) (lf 7047258153) (lf 14227767303) (lf 3288702993))))) (node (node (node (node (lf 1204357) (lf 11879653521) (lf 15638241449) (lf 15436144742)) (node (lf 11879456905) (lf 17248542881) (lf 8523849851) (lf 13087752250)) (node (lf 10404369013426501148690) (lf 1745107) (lf 3375385) (lf 10404369013426501148690)) (node (lf 125906229436549) (lf 1826911) (lf 3473761) (lf 125906229436549))) (node (node (lf 13221666949) (lf 11363446580124630417428) (lf 7315497005) (lf 126454038577176)) (node (lf 29139004465157) (lf 6778691653) (lf 2072701) (lf 15436636262)) (node (lf 14966579355) (lf 990910679573102740) (lf 3424553) (lf 14966579355)) (node (lf 31339370061861) (lf 6778806307) (lf 3309935) (lf 31339370061861))) (node (node (lf 1677860873) (lf 11585104751532957909018) (lf 202317522370664) (lf 94569274638376)) (node (lf 7822230220957885309074) (lf 1477237858288320520) (lf 14093884494345342271550) (lf 126458065109076)) (node (lf 725166411895472272) (lf 1777817) (lf 3211583) (lf 725166411895472272)) (node (lf 1044931881915941000) (lf 130307766132901) (lf 3441021) (lf 1044931881915941000))) (node (node (lf 9961593105864873607174) (lf 1135009372759752860) (lf 13651140118577370775602) (lf 116559775957036)) (node (lf 84628054252200188107210772) (lf 7315497029) (lf 3416479) (lf 84628054252200188107210772)) (node (lf 29140078370853) (lf 6241820701) (lf 3260747) (lf 29140078370853)) (node (lf 11879702695) (lf 1071984270166999206) (lf 11275395112) (lf 11879702695)))) (node (node (node (lf 1335431) (lf 3959840803) (lf 16040960235) (lf 17046757502)) (node (lf 10403111059) (lf 1597507) (lf 8523833435) (lf 125356808634426)) (node (lf 51129505521685) (lf 1728659) (lf 3490073) (lf 51129505521685)) (node (lf 56627600613411) (lf 17114587355) (lf 3375461) (lf 56627600613411))) (node (node (lf 188423) (lf 12819259559) (lf 139104127639781) (lf 94568469331996)) (node (lf 117108257235091) (lf 97926681115943859833552900) (lf 1711436586065690716) (lf 17047249022)) (node (lf 1318945) (lf 122060287918278) (lf 3440941) (lf 1318945)) (node (lf 89464347790445215167578120) (lf 15772475619) (lf 3457393) (lf 89464347790445215167578120))) (node (node (lf 92918464454789) (lf 1532085) (lf 202317522337840) (lf 13087604776)) (node (lf 10268893331) (lf 876623) (lf 1153061709118423230) (lf 138553766936676)) (node (lf 11208532131) (lf 14967087323) (lf 3547567) (lf 11208532131)) (node (lf 1053937981860438178) (lf 1044961022799544484) (lf 3359103) (lf 1053937981860438178))) (node (node (lf 1695889) (lf 1432179320012783646) (lf 1859795) (lf 139649520484396)) (node (lf 119307280507029) (lf 15906480325) (lf 3514795) (lf 119307280507029)) (node (lf 55528894308389) (lf 68725718556749) (lf 3391829) (lf 55528894308389)) (node (lf 16040452263) (lf 7047274597) (lf 12483354682) (lf 16040452263)))) (node (node (node (lf 873787397950718084) (lf 1532083) (lf 7315742821) (lf 98966247473176)) (node (lf 46730922074131) (lf 811075) (lf 16980599019) (lf 1695811)) (node (lf 8117288054694580748428) (lf 12544200349672429731860) (lf 3522845) (lf 8117288054694580748428)) (node (lf 15503532199) (lf 1585318752055656480) (lf 3506533) (lf 15503532199))) (node (node (lf 1237127) (lf 12752142486) (lf 8523735147) (lf 13087506460)) (node (lf 99516071190661) (lf 1026932878448541828) (lf 16980599021) (lf 15302516836)) (node (lf 2214830097) (lf 122059885166742) (lf 3391797) (lf 2214830097)) (node (lf 92919941079177) (lf 57731139018789) (lf 3359091) (lf 92919941079177))) (node (node (lf 756683911430455428) (lf 16980074653) (lf 974931) (lf 125355600674856)) (node (lf 1237139) (lf 1794253) (lf 2105597) (lf 139654889193596)) (node (lf 15235080355) (lf 14967070875) (lf 3375433) (lf 15235080355)) (node (lf 11068532859376786243596) (lf 61029808136231) (lf 3473791) (lf 11068532859376786243596))) (node (node (lf 1695919) (lf 1564831) (lf 8523800679) (lf 12080242740)) (node (lf 972865490711134356) (lf 909391) (lf 3211535) (lf 972865490711134356)) (node (lf 125905424130211) (lf 121510733455517) (lf 3539285) (lf 125905424130211)) (node (lf 3288719401) (lf 7047274537) (lf 1695751) (lf 3288719401)))) (node (node (node (lf 78582687194285503361908741) (lf 1482805) (lf 7315693645) (lf 10201194520)) (node (lf 46731190542357) (lf 1859779) (lf 17114816699) (lf 14228676692)) (node (lf 6375858207) (lf 119311307415701) (lf 3211559) (lf 6375858207)) (node (lf 1384489) (lf 193520221224992) (lf 3424615) (lf 1384489))) (node (node (lf 22541666164741) (lf 31339638497305) (lf 110621361574202983892762670) (lf 125354795368476)) (node (lf 117110136348821) (lf 4765294601) (lf 14093884496544902529118) (lf 16913129596)) (node (lf 10805829785) (lf 5973385241) (lf 3522869) (lf 10805829785)) (node (lf 792726454291169416) (lf 13134550210374361710628) (lf 3219847) (lf 792726454291169416))) (node (node (lf 9887797112474236461060) (lf 1417373) (lf 1007667) (lf 98967589650476)) (node (lf 31338296188949) (lf 1794243) (lf 3285391) (lf 31338296188949)) (node (lf 29139809902627) (lf 6241869853) (lf 3490121) (lf 29139809902627)) (node (lf 7449485359) (lf 128108608643271) (lf 10201653272) (lf 7449485359))) (node (node (lf 2214731785) (lf 17114325179) (lf 2097368) (lf 126455917625396)) (node (lf 1269787) (lf 1728595) (lf 3326223) (lf 1269787)) (node (lf 99517145063557) (lf 995415378645057692) (lf 3342687) (lf 99517145063557)) (node (lf 3288670225) (lf 860201) (lf 14228185172) (lf 3288670225))))) (node (node (node (node (lf 1335429) (lf 1466419) (lf 128108541542568) (lf 16912449543)) (node (lf 1812127763) (lf 2105521) (lf 8389615707) (lf 12482895930)) (node (lf 981871590655615122) (lf 14698586323) (lf 3408153) (lf 981871590655615122)) (node (lf 6641602578041397330052) (lf 8523604059) (lf 3490145) (lf 6641602578041397330052))) (node (node (lf 13221798021) (lf 1387137825643986964) (lf 68726792429645) (lf 138548666662936)) (node (lf 46732801187861) (lf 5704818693) (lf 1711436586065690716) (lf 16912449603)) (node (lf 12819095703) (lf 14564352151) (lf 3457321) (lf 12819095703)) (node (lf 26940786647049) (lf 6913024035) (lf 3375473) (lf 26940786647049))) (node (node (lf 2751602697) (lf 11585104749883086422042) (lf 1657385143260479536) (lf 98967321215016)) (node (lf 7822230220957885309060) (lf 1477237858288304136) (lf 141304358887615) (lf 138552693194836)) (node (lf 1335331) (lf 14564368537) (lf 3277119) (lf 1335331)) (node (lf 32438747504683) (lf 128108474179749) (lf 3473789) (lf 32438747504683))) (node (node (lf 1187975) (lf 1564735) (lf 2056419) (lf 125355869110316)) (node (lf 84628054252196339615170568) (lf 5167947789) (lf 3449251) (lf 84628054252196339615170568)) (node (lf 24741763391493) (lf 8389369933) (lf 3342667) (lf 24741763391493)) (node (lf 16040468655) (lf 1044962122311188646) (lf 12080021511) (lf 16040468655)))) (node (node (node (lf 1335443) (lf 1482931) (lf 16846282987) (lf 85772107743256)) (node (lf 14161207443) (lf 565315) (lf 8523833403) (lf 126456320278586)) (node (lf 10478164982626875818004) (lf 1744981) (lf 3522841) (lf 10478164982626875818004)) (node (lf 10847144907794593103878) (lf 1144036915530023070) (lf 3391845) (lf 10847144907794593103878))) (node (node (lf 319495) (lf 12013854871) (lf 139104127590605) (lf 98966515908636)) (node (lf 117108525670547) (lf 125908377247941) (lf 208915598770268) (lf 14227767375)) (node (lf 2214846493) (lf 122060287918230) (lf 3457325) (lf 2214846493)) (node (lf 89464347826474012186542088) (lf 15504007331) (lf 3482023) (lf 89464347826474012186542088))) (node (node (lf 92919001325701) (lf 1532077) (lf 202317388120112) (lf 11274936360)) (node (lf 10671562903) (lf 12175328519692063703106) (lf 1153061708313116862) (lf 139653278580836)) (node (lf 12013838499) (lf 14832853203) (lf 3227973) (lf 12013838499)) (node (lf 1417261) (lf 1062975421309026468) (lf 3383707) (lf 1417261))) (node (node (lf 1302663) (lf 1432213954964602910) (lf 1859763) (lf 102266661453876)) (node (lf 88520954929289) (lf 1695823) (lf 3547567) (lf 88520954929289)) (node (lf 55528894341157) (lf 68725718556701) (lf 3424597) (lf 55528894341157)) (node (lf 16040583343) (lf 7047274597) (lf 1597447) (lf 16040583343)))) (node (node (node (lf 2483101701) (lf 1466531) (lf 8389501035) (lf 102264782405656)) (node (lf 29139004465171) (lf 1614019) (lf 16980599003) (lf 1597519)) (node (lf 4228128799) (lf 12544182333624451366932) (lf 3211553) (lf 4228128799)) (node (lf 15503515811) (lf 1585318752055656480) (lf 3539301) (lf 15503515811))) (node (node (lf 1368199) (lf 11946737814) (lf 8523735143) (lf 10469629980)) (node (lf 117108257235077) (lf 1630279) (lf 1153060609606910172) (lf 15435874383)) (node (lf 2214797329) (lf 1777753) (lf 3424565) (lf 2214797329)) (node (lf 128104447402149) (lf 59930162274341) (lf 3252619) (lf 128104447402149))) (node (node (lf 24740957921293) (lf 1482925) (lf 974899) (lf 126455112319016)) (node (lf 1302679) (lf 1925325) (lf 3195139) (lf 1302679)) (node (lf 15235113123) (lf 1810525) (lf 3408201) (lf 15235113123)) (node (lf 8707655931444491223180) (lf 108203214782563847118798918) (lf 3506559) (lf 8707655931444491223180))) (node (node (lf 927837191354318982) (lf 2089151) (lf 17248887001) (lf 13893009460)) (node (lf 972861642219094152) (lf 1695943) (lf 3244303) (lf 972861642219094152)) (node (lf 125905692565667) (lf 139103053717709) (lf 3490139) (lf 125905692565667)) (node (lf 26941055115281) (lf 860261) (lf 1105999) (lf 26941055115281)))) (node (node (node (lf 10000343173) (lf 31339638464533) (lf 7315693613) (lf 13892780056)) (node (lf 29138736029701) (lf 1613893) (lf 16846250171) (lf 15301640259)) (node (lf 10805829783) (lf 990910679573217476) (lf 3227943) (lf 10805829783)) (node (lf 26940786663461) (lf 1859683) (lf 3457383) (lf 26940786663461))) (node (node (lf 1677795333) (lf 171527639564328) (lf 1076488969238724782) (lf 126454307012636)) (node (lf 117110136283269) (lf 1477237858288320580) (lf 14093884496544902529086) (lf 17046683727)) (node (lf 10805813401) (lf 729113) (lf 3211577) (lf 10805813401)) (node (lf 1044931881915957412) (lf 13134568224772871192612) (lf 3375485) (lf 1044931881915957412))) (node (node (lf 647185) (lf 2072749) (lf 811091) (lf 102266124582956)) (node (lf 31337759285257) (lf 1925315) (lf 3293443) (lf 31337759285257)) (node (lf 55528088969251) (lf 68725718605909) (lf 3539273) (lf 55528088969251)) (node (lf 4228243499) (lf 131407277777063) (lf 10469212167) (lf 4228243499))) (node (node (lf 3288473609) (lf 17114325167) (lf 1900760) (lf 138550545711156)) (node (lf 32437673631771) (lf 6107603027) (lf 3358995) (lf 32437673631771)) (node (lf 125906229469349) (lf 1135028616763703452) (lf 3375457) (lf 125906229469349)) (node (lf 11215841098488869093392) (lf 15638257893) (lf 15301640199) (lf 11215841098488869093392))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc4a16fc2df0029 0x1b5e346868b054a 0x1b6627985bb0a61 0x12a236dc5c30a69) (w 0x139c29b46dd8912 0x13642db85628dbf 0x15b2370c001059e 0xddc17146e38b86)) (q (w 0x16bc2c946e586e6 0xeec374c5390dcf 0x426d84d88dd7 0x135c2de84f489b3) (w 0x3fc26dc00100ca 0x44c08780590202 0x1bbe1a2847c8ddb 0x1662378c0d5046d))) (q (q (w 0xd1c23e46f38b9e 0x1bde1a0847c8deb 0x88a37cc5c30b81 0x13b42b946fb8412) (w 0x1bfe36f85c48dfb 0x882240c3450901 0x594110470182de 0x19427184fc8e07)) (q (w 0x129a382c55309fb 0x56c1e5470786ae 0x1c2e2da84648e13 0x14ea386c36f0955) (w 0x173c2df470f8dfa 0x119623284ab0b6a 0x14d42dac5c30a0d 0x1c4e182832c8e23)))) (q (q (q (w 0x11ca29ec4ef0a79 0xabc1e44715860e 0x1c661a0847e8e2f 0xb8a38dc1ed0465) (w 0x125424b84b10e2e 0x10dc22344b188ce 0xea420083e48e2f 0x1c7e2cc83d88e3b)) (q (w 0x1732390c20f0469 0x34419845cd8b9e 0x16762dc859c8e47 0x169a392c0d10469) (w 0x1ca625e87278b9a 0x1be42d4472b888e 0x1cbe18e847e8e5b 0x1602398c3050661))) (q (q (w 0x17062e087338b86 0xd1c23f4735872e 0x11dc1e383228e6f 0x161e2c48586878f) (w 0xc8239cc3ff08f5 0xa7c191473b8682 0x16f42b0473d860a 0x13d603282cf09ea)) (q (w 0x15fa39fc5cf0b4d 0x19fa3a0c4bd0b9a 0x17b400a474389aa 0x16e42c846858d0a) (w 0x1a7634e80148b23 0x15b23a2c17b0cb9 0xc82399c39d0e66 0x170c2c74747860e))))) (q (q (q (q (w 0xf042e1c5a90b1f 0x80403b4749889e 0x14be2d7852e8e97 0x70a28ac4ef0a29) (w 0x17223a6c2010326 0x9cc11c474f8b12 0x16bc2b847518326 0x9dc26547538b26)) (q (w 0x64410b82368eab 0x1d662d785c68eaf 0x92a3adc4890955 0x124c25b475d8942) (w 0x1d861ab84b68ebf 0xc5a3b1c3a90791 0x9c411a47658e1e 0x166639f85988ecf))) (q (q (w 0x16fa39fc3630739 0x125c17147698b9a 0x9f411a476b892a 0x1dbe21b844c8edb) (w 0x140c16784e30acd 0x144e276851289c7 0x11122b0c561059d 0x11742554771886e)) (q (w 0x15be2dc856e8ee7 0x79c0e147758b8a 0x1174260477783da 0x123c121477988ae) (w 0x131422884c28ef7 0x88c23183168987 0xe3a262c0a3067a 0x1712092c12506aa)))) (q (q (q (w 0x1bfc25443558b72 0x12a23bec209044e 0xe841dd477f890a 0x1e0e10482208f03) (w 0x11ca3c2c19507c9 0x33c03b4787881e 0x60415883cc8f13 0x125c15782e28f17)) (q (w 0x1e36234831f092a 0x1e3e20281810381 0x1e460a182050515 0x92c1838123020d) (w 0x1164254410788e6 0x100c32247938776 0xe840b7816d0cd2 0x1e561f583b90782))) (q (q (w 0xb123cbc0d1046d 0x8c159479987fa 0x7041e583cd05da 0x1c0a3c5c78b0302) (w 0x11641dd479b8412 0x17142c9879d895a 0x14dc29c84e709d2 0x14362c4850c89cf)) (q (w 0x1592084c1230211 0x6ca091c2cf09ba 0x644119416782ce 0x3be07781bc89bb) (w 0xc5a2b2c25f0cd9 0x1c04336479f8146 0x1dac21784310d9e 0x1a4c10486ad0d82)))))) (q (q (q (q (q (w 0x3aa3d0c4990926 0x1e9619e87a38092 0x101432d81650ac9 0x1a04233815b0796) (w 0xa7c18c47a78926 0x11e41e483370f53 0x4cc3d147ab88ce 0x1eb637786288f47)) (q (w 0x101432d83390f46 0x139428383650f56 0x14ec27685730a6a 0x1e9c11080a709aa) (w 0x1a0424c86930412 0x101423d44e58926 0x139413086428a6b 0xa9418c44e58926))) (q (q (w 0x11f419b83650f4f 0x1e9e19c87a68f57 0x15cc27287ab0d9d 0x824111853b09da) (w 0x124c24c86930d02 0xef422f83168f57 0xfac3d8c2a50f5f 0x13a42c9847b066e)) (q (w 0x14ec27685730a72 0x11f40b782090446 0x1eac32182630cda 0x1a4c34084e50d9e) (w 0x1e52276c4930932 0x11ec3cac66d083e 0x14e42748593054a 0x98c336816f0442)))) (q (q (q (w 0x82427680a70c86 0x1a4c34084e50d9e 0x1e9a272c4930932 0x1eae05384ed86ca) (w 0x4223d9c34508fd 0x12cc272408d811a 0xa941fb83c08213 0x5bc274859309cb)) (q (w 0x1e84367866d0a72 0x424209842f0862 0x1a0435686c10ed6 0x135423e41098926) (w 0x1e523b5c3450863 0x1e5620286cf04be 0x14e4113816f0ac9 0xa943ca859309d2))) (q (q (w 0x135423d84050d9e 0x18a411e80a30cb6 0x1a0410481090ed6 0x42624984990d26) (w 0x18a23cac3a10771 0x163c29147a1868a 0x15b62da856c8f6b 0x16d629385af0a15)) (q (w 0x1ccc3d347b781d6 0x158e2b182ce8e67 0x1e8a084c25b0211 0x16e429247b9813a) (w 0x1eee26a847a8a4b 0x149a3dec1950465 0x1ba411344e989d2 0x1efe1a383208a4f))))) (q (q (q (q (w 0x155a3e0c3a107ad 0xd0418f47c38db6 0x1b2424a86e508d2 0x124c35686c10212) (w 0x1cec18e847c8f8b 0x1b2437284690f8a 0x1b0424a86ad0212 0x13bc287431d8926)) (q (w 0x12c423b878c89df 0x1ab408486c90dca 0xc7424986c1092a 0x143e259831c8963) (w 0x12a2284c5b90a11 0xcfc3d146e58836 0x1e8e19f839c8f1b 0x129c2c9c7590b25))) (q (q (w 0x1f16099839c8eb3 0x1b660ff86d900c9 0x113a3e3c41b0d9d 0x1f2e25487c98e5a) (w 0xc523e3c4050f8d 0x118c18a47cd8eea 0xb1a3e8c2250f9f 0xa943ca47d38092)) (q (w 0x1f5622d83148f2b 0xee23ebc3630629 0x164c1dd47d98ea6 0x117423084ad0fb7) (w 0xec0ad81bc8fbb 0x1f862c1839c8fbf 0x1f8e11584710645 0x1c4607587110445)))) (q (q (q (w 0x1f960b683f90365 0x1f9e19d80a30e21 0xb3a3f4c3050645 0xdac25542cf8ace) (w 0x1fae38783148acf 0x1bcc29047ed8446 0xccc185838e8a43 0x16dc2a747ef8662)) (q (w 0x1fc624284c08a9f 0xcba3f9c209044d 0x12aa3fac0c9070a 0x1da1aac53706aa) (w 0xd5411145378bda 0x115c22a87ec8fef 0xe0c16a837e8ff3 0xe0e1d483e286ff))) (q (q (w 0x15ce2b9874f095d 0x103c1198195087d 0x133c26682fb08d6 0x1d2e102874a881f) (w 0x1d3e0b781650ca9 0x9ce13a827300ed 0xcb23fdc0c90471 0x12fa1a7c34f069a)) (q (w 0xdfa3fec2670866 0x12141aa47ff827e 0x20060c9823286ab 0xfa2401c0d101e9) (w 0xef2402c2fb05ee 0x1c7a403c45f0622 0x5b4333471f8b9e 0x13e62d184f89013))))))) (q (q (q (q (q (q (w 0x1fda2d1c4850955 0x201c18947f7814e 0x18440b68622900f 0x14de34485369017) (w 0x12aa406c0d10665 0x1bfc11447cd8f9a 0x1f3e3e78222901f 0x8d2408c46b0999)) (q (w 0xe14196481381ae 0x1c2e2e7870a902b 0x150240bc4610775 0x7f427a45418b9e) (w 0x2066222844f086a 0x1fda26bc4d70001 0x13e403247f786de 0x206e3ea84aa89f3))) (q (q (w 0x10dc40ec3a107b1 0x49617c8124903f 0x110215dc2990575 0xa5c15a444185f6) (w 0xe3e17c838e856b 0x66a21fc2fb087d 0xcc029419b806e 0x156019805480a7)) (q (w 0x32a159c2970565 0xc415c40cb805a 0xab614782ac8573 0x10f21c5c2f30715) (w 0xa4c181443d85ea 0x63e017818e8607 0x1e2a3dcc3390f71 0x1384000478b8012)))) (q (q (q (w 0x626f800089c3 0x19200ec4eb0039 0x13cc03244df89ee 0x19627d806489d7) (w 0x52a044c4ff0111 0x15a4181414b8a36 0xd2e2bb834a8607 0x52a044c5cf0111)) (q (w 0x16bc2ad414b8b9e 0x13de2d7859e89e7 0x157227dc5af0b59 0x162400e44ff8b12) (w 0xd2e2c4834a803b 0x14aa28dc5b90ab1 0x16ec275452b8a9a 0x135e2de84d689d7))) (q (q (w 0x147a2a6c5bd0ac1 0x15ec288451f8b6e 0x62bd80008a23 0x140a032c57b00c9) (w 0x152c27045038a96 0xa7614e801489c3 0x5214bc2970029 0xa6c00a42d385a6)) (q (w 0xa3614680148537 0x5214cc2990029 0x17bc00a42dd85ba 0x156634b80148a97) (w 0x522adc6990029 0x1ab400a455d8c9a 0x15a635080148ac3 0x522bbc6350029))))) (q (q (q (q (w 0x19cc00a457b8d4a 0x167e30d80148b13 0xb8a00ac6a90029 0x2417140118022) (w 0x4e00982e28013 0xae2171c5f305c5 0x156a148c2f10522 0xbdc15d42b98bf2)) (q (w 0xa362f8828c8577 0x152a14cc0390531 0x17dc2ac40298052 0xb8e2fc82e28a97) (w 0x15822acc5e50ab9 0x18042b4455b8c1a 0x15862f085768abb 0x1a722b4c6050af5))) (q (q (w 0x17a42c445778bfa 0x16262ee859e8af7 0x1df200ac6090029 0x5b431e459f8912) (w 0x106c32a45ad8c56 0x13841d2870a8b5f 0xe1c16781230606 0x193c32584da8247)) (q (w 0xf2c17682b28607 0x16de1d482ed879a 0x1c1414845b987fe 0x14942d545bb85e2) (w 0x14243f045bd889e 0x178615383188b9f 0x1e6226dc1c709b5 0x15822f7c049067e)))) (q (q (q (w 0x1e622f8c0130022 0x173c3dc45f38092 0x173e09983650676 0x88a2fbc4f30a15) (w 0x124412145fd8146 0x13f437682cf0392 0x3fc081805700b6 0x14cc2a0810f0226)) (q (w 0x157a248c53b0a26 0x242bd45138a56 0xc5230dc0130022 0x15c0ea46358602) (w 0xff40d9405783ee 0x4dc075464d8092 0xe2427a46738086 0x9643204697870e))) (q (q (w 0xfec3d84699813a 0x1a8628d85aa8d3b 0x1a9623a8437097d 0x1aa614f82b7057d) (w 0x104c21983c907c6 0x13cc27d844f089a 0x13ec22646ad8752 0xe72382c5d50ddb)) (q (w 0x18523bec5b10b0e 0xd8416747b184b6 0xa941de47b986b2 0x29c130860e8fc3) (w 0x11342d9853d044e 0x10fa410c209086e 0x132c145842d03ce 0x4260848277096e)))))) (q (q (q (q (q (w 0x18940fc88210c52 0x97c30981650e72 0x1d220f3c47b07d6 0xa943a4c1f9083e) (w 0x5941f581e70c46 0x135412f861308f6 0x26405486e083cf 0x185c0f387b09043)) (q (w 0xf9c0f6844083cf 0x123c35247b187c6 0xea41ff83ca9047 0x2741b28314904b) (w 0x1df422648278676 0xcb23bec13306ca 0x111a414c0d7071e 0x103421f482b8b86))) (q (q (w 0x20be0b483ba905b 0x10bc21686770c35 0x32c20584e2885b 0x21c07f810305d2) (w 0x44c071844f089a 0x145427784fb021e 0x1241ce858b0b0a 0x19d4338813306ca)) (q (w 0x984317809d066e 0x11f423d81f907d6 0x96c337825f0cba 0xef2043c4d503ce) (w 0x155a089c5710dce 0x1edc3f242e98b1e 0xfcc3b7440b847a 0x1fea217c53909f6)))) (q (q (q (w 0x20a419844e38316 0xb401580e68c37 0x1ede0b288088edf 0x1a722f8c0090be1) (w 0x1fee33387e5867a 0x1f92404c3650631 0x14ec29c86fd0dce 0x1932414c16d0bfa)) (q (w 0x8a2418c53909d2 0x1934419c5230db6 0x20de051823d106b 0x9dc41cc8230cd9) (w 0x3240c5823904ce 0x143427480e70362 0x14cc29d85390b9a 0x824024833d0bfa))) (q (q (w 0x20dc0b2865f0cd2 0xffc1f580a3047a 0x173441c483788f6 0xa2c299826704ee) (w 0x197c33482090bfa 0xffc41b81f103f2 0x135412f847b047a 0x20dc3db8834906f)) (q (w 0x79c11e80a304be 0x20d40fc87fa906b 0x14ec29c86fd0dce 0x97c41b87b70452) (w 0x79e0f380a3047a 0x1bf411284630f3d 0xef42cb85950a7a 0x21e0f380868ff7))))) (q (q (q (q (w 0x8f40fc88310441 0x19e412f866502ca 0x188412d86790412 0x1caa043c0870d16) (w 0x13020f3c3f3086e 0x1054223472b84d6 0x10ec2264835886a 0xc5241bc13109fa)) (q (w 0xeea41cc2ff06b2 0x12f241dc4150746 0x63a41ec43708ea 0xff4227483f8a3e) (w 0x20dc2a982909083 0xff43d28799085e 0x13fc27d86730092 0x181c29d85390a1a))) (q (q (w 0xcec051823d0d76 0x28c11e82230aa7 0x19fc10486270d8e 0x8f441448378d22) (w 0x1902414c2090146 0x19ac11e85cf04ba 0x189c363883703f2 0x134c36a48378cfe)) (q (w 0x1b3241bc8371087 0x8f42fe48299052 0x154e2a988458412 0x208c36887391051) (w 0x154c0f8828b04ce 0x154e42285330b9a 0x6c419b84e301cd 0x11ec23e83eb0092)))) (q (q (q (w 0x1b5413b828b03e2 0x14e428684e90aa6 0x28c11e88450a76 0x1b1c33f88370c4e) (w 0x95c33544e38d22 0x1f92414c1690aa7 0xb1c2ab86e30b1e 0x20a43f2c049054a)) (q (w 0x20de313833b07f2 0x10dc36883ff0d59 0xe742c284fb089a 0x1904099836507fa) (w 0xcec41b86cd04b2 0x154a41bc6270d32 0x210c41b855383f2 0xcdc1f587e4906f))) (q (q (w 0x10dc3be47e59052 0x1ce412c86d10c82 0x11ec1f587e50d9a 0x1a6634c847d066e) (w 0x107c27287b50359 0x30c11547b59052 0x66c007800702f2 0x1243da86cd0e72)) (q (w 0x62c12b82590cd6 0x9dc145823303ca 0x189c2a986990daa 0x20dc23d83eb041e) (w 0x1e04384e30d8e 0xc7439c84370cad 0x104c20f84b70caa 0x18aa043c44f089a)))))))) (q (q (q (q (q (q (q (w 0x10dc3be80c384c2 0x794084865a83cb 0x89c3a787390cae 0x28c04385b30a7a) (w 0x97c322833707d6 0x82426a847b08fa 0x15040e8877a810f 0xe74248857f044e)) (q (w 0x18ac32d83650266 0xa2c130826704ee 0x193c04381f103e6 0xcdc051864b0bc6) (w 0x135423e825f0c8a 0x21e32986110412 0x191a084c3890b75 0x1964324808704b6))) (q (q (w 0x10ec25f4007800e 0x1caa043c48f04d2 0x1c2a0e8c48f0712 0x12f20f2c293052a) (w 0x1302248c2f505e6 0xc5a271c1170232 0xe4a149c293051e 0xbcc1cd455386c2)) (q (w 0xa6c14e84728d33 0x1cae17a844c8e17 0xeea09ac1350739 0x8242fe415f82be) (w 0x7de0fb81b28f6b 0x523f2c3850981 0x1af400980090022 0xc0404a83169053)))) (q (q (q (w 0x10541db82cf09c2 0xf40b34837883a 0x1a7c2ff84f4807b 0xe940af41678d66) (w 0x210e17a844482bf 0x129a423c2f30725 0xdb61b688498842 0x212e12c82570c59)) (q (w 0x12fa426c2770469 0x18cc27a484f886a 0xe9426c46338bbe 0x122438648518ac6) (w 0x17142b783188e1b 0x215619d87d690a7 0x129c163851b0b89 0x134c23d485786c6))) (q (q (w 0x7f421b810890b3 0x113c222839303ea 0x146c27d85870f32 0x129c2e285c70b92) (w 0xa9442b410987fa 0xcec20d83f90092 0xcf4099873e90b7 0xcec09b873e90bb)) (q (w 0x1c342e0885c90bf 0x218e107822a90c3 0xcec1b18853094d 0x1d063a0839290a7) (w 0x1c160fa8705010d 0x219621181f90f95 0x219e1dc845f0625 0x1d6a2b6c56d01cd))))) (q (q (q (q (w 0x211642288698dfe 0xc6441c82a109e9 0x1bfc110486b8672 0x106c0b6886d8952) (w 0x21c6396844490df 0x171c25448738952 0x14242c148758dce 0x28c2b687d690ef)) (q (w 0x197c12b866f047a 0x42406482fd0846 0x1d041c28333065a 0x1a3c15d843708ea) (w 0x12442d868d07fe 0x1a4c242833b06c6 0x17ac2f6847709a6 0x21ee393844490f3))) (q (q (w 0xba4163487d897a 0x220612c863090ff 0x220e24283630211 0x221610b8219052d) (w 0x1e22443c0d10e61 0x9cc11982350332 0xc8401282b48333 0x13bc3d24789863e)) (q (w 0x208c34848898b16 0x9dc13886d10daa 0x1b3411a83ff04ce 0x1b8c07187a70192) (w 0x162c2c085cd09de 0xcec024839d0afe 0x27411e867f041e 0x1b32445c3650266)))) (q (q (q (w 0x223619d84050e66 0x196444588890739 0x4cc19d809d111a 0x117c413488986ca) (w 0x1fd41cb488b87b2 0x1fd6286858701ca 0xcec399c09d0e65 0x1fea446c3650266)) (q (w 0xf4c20347fb82da 0x117c3b28224911f 0x8f40b687fb08c2 0x1fee10a87668ecb) (w 0x1312448c20f0465 0x732262c6db0dc6 0xf020e6c1e902a6 0xa941fd87a70ea6))) (q (q (w 0x7ac0f684ca9127 0x22561a0871283d7 0xc8244bc2b1052d 0xea41f3489988e2) (w 0x84c10888969137 0x1612108c22b0fc6 0x5cc34247e389e6 0x1cbc1e8489782fa)) (q (w 0x227609980e48e5f 0x6fc0e0808500a5 0x7061c28894810b 0x1d9244fc4d30ded) (w 0x7e432647658146 0x173c13086309143 0x229612d866e9147 0x228c34548a78146)))))) (q (q (q (q (q (w 0x228e26a847d0682 0x3160628005018d 0xd940b781130f4d 0x98412f86310cbe) (w 0xfac453825b0cde 0xa94201868f0742 0x31e3dd84050d1a 0x228c32486f70d16)) (q (w 0x13fc163411389aa 0x21fe43f83c09147 0x31c324823d1149 0x135408986f70d16) (w 0x15c427982c6818f 0x185a452c7a70227 0x31e26a80c70dde 0x1a3a453c59907ad))) (q (q (w 0x1ab40d8879907aa 0x11321eac049089a 0x100c23d48a987fa 0x22b601382b29157) (w 0xd861ac83611041 0x8e2410c09b0f19 0x1a2c068888707c2 0xcdc19f83390c2e)) (q (w 0x22be24684bc910f 0x2dc191802301ed 0xec0f881bc9163 0xef4163844d02b6) (w 0x17542c784ff09f6 0xafa459c5d10bae 0x22d634b85bb0546 0xa8c3b885c30771)))) (q (q (q (w 0x1a5a20ec3a1083a 0x10dc35284c30916 0x22e6182831e916f 0x155245dc7e3057d) (w 0x22f615f83d70de6 0xf9a45fc17f0cdd 0xb5415a48c18656 0x22b41e448c3804a)) (q (w 0x204a462c825115b 0xcc43f784710256 0x134c15d812b8666 0xd1434485ed08fa) (w 0x20464088234918f 0xaea464c593095d 0x344095847f110e 0x221e19b86890bda))) (q (q (w 0xb541a682b5063d 0x22c413a838f07fe 0x221c23f832f118e 0xce4345830501a2) (w 0x134c19f8617066e 0x86410b868484eb 0x207e1f6881e910f 0xfb423a84370f81)) (q (w 0x129c2e083928f83 0x1a1402580f89197 0x86410b828504e6 0x231c1f082370472) (w 0x1a242f684d30256 0x132411a48c781a2 0x344391833308e2 0xd14463847e8993))))) (q (q (q (q (w 0x23362e084ae918f 0xf5627d83fd07a9 0x105c1ea81f50d2d 0xb1c084868d0542) (w 0xff4024885b0726 0x17ac341868710f2 0xd8c2698693090a 0x146c2e5852b0b8e)) (q (w 0x17242c3885f0b8a 0x1a3a1eac0c70d22 0x76c0bd86a5104a 0x105c21186970cbe) (w 0x1a0c34384130842 0x31c34884850bd6 0x19bc05187f890b7 0x7cc0ed884b097e))) (q (q (w 0x22fc0df48798876 0x1a3c22b81950bfa 0x22fe22283f1097e 0x13d4467c2a1057d) (w 0x1a9421a84430b76 0x13e42a3826d117e 0x4c41c3885b10f2 0x101442e839d0726)) (q (w 0x17342f586830d0e 0x146c2e5853d0b7e 0x217c2e384fb0b8a 0xf5432485c90b0e) (w 0x134c34984850956 0x185c063869106c6 0x110e0f88275118e 0x6540df815b09c9)))) (q (q (q (w 0x31c348841b0806 0x216e1f687948a8f 0x1a3420d85470d1e 0x17142c881f10886) (w 0x121425583d50c92 0x1a441b184d30d26 0x9d44638617018e 0x106c1fb87ca8887)) (q (w 0x1a3c1d487848a8f 0x1f2c22583f10866 0x1a3a225c5470d1a 0x5ec226882507e2) (w 0x108c27a865f0876 0x112c2098421082e 0x4c41c3868d080a 0x110c1ce83930a8e))) (q (q (w 0x161c42f83d50c92 0x12ac2e385c909f6 0x9d42f586830d0e 0x1a4c24288c70c2e) (w 0x31c348836309a6 0xebc251847287ab 0x221434282d505ae 0x18c405d80af056a)) (q (w 0xd5c1b5831f0642 0x1a34203841b0212 0x1a4c24285ed0bd6 0x110e32483050d22) (w 0xc7c2eb829f1145 0x186c1c2834d097a 0xaec21b84750e26 0x12422183ff0d1e))))))) (q (q (q (q (q (q (w 0x185c13a85ed0c92 0x31c3488485118e 0xd0423f83eb060a 0x1ca2221c4d30d26) (w 0x11d43898771070a 0x1a3c15d841b086e 0x110c20284030d1a 0x17b41a0847f07d6)) (q (w 0x1a442698693090a 0x10dc4394443818e 0x1a34347841b0897 0x12141f584050806) (w 0x215a2ebc0c70d22 0xa941fb885301be 0x4c443540df8836 0xe7421d843501ba))) (q (q (w 0x13ec2c3844510be 0x17142e385c90ade 0x17b61b18485094e 0xa7c01d81130631) (w 0x19bc1e881c50146 0x197c12b820302f6 0x1a1c2f684130846 0x1a341b185eb0d06)) (q (w 0x31c348848501be 0xcac44382368077 0xea40ca878b07ce 0x11fc01d83f10d1e) (w 0x121406f868d0bae 0x231c30b84d30d26 0xee063869104ea 0x175e21182570cbd)))) (q (q (q (w 0xff411e85ed0cde 0x1a0c343803b0c92 0x231c30b82750bd6 0x31c34884d30d26) (w 0xee221868b07aa 0x1a4213ac40307d1 0x1dc21eac0c70bae 0x5ec0df43e987e2)) (q (w 0x17042554443880a 0x175e29e82208b83 0x13d22f5c7350955 0x1132341c43b086a) (w 0x200a342c3f30872 0xec23e4729827e 0x1e1619482348e6b 0xc623b2c2a50ec9))) (q (q (w 0x31c348885786c6 0x116c3f5486b866e 0x28c3b984ab0bfa 0x14f42b787ce8fd7) (w 0x28c3f585cb0b8a 0xee422c84a68fd7 0x15c42b786e70b8a 0xec418783630dae)) (q (w 0x1b5e15283f70836 0x28c36b845b10a5 0xcdc15283450c2e 0x31c348841b0e6a) (w 0x1f263e484ae8daf 0x8f43f5c3630fd5 0x14d432483450c2e 0x1cd419b86d70d1a))))) (q (q (q (q (w 0x1b5e01d80c70d22 0x47e08f81211021 0x1a2c090c03b0ded 0x5b43c046d78dae) (w 0x205c11047358836 0x2441ab83208f03 0x6dc37888969023 0x83c435809110c6)) (q (w 0x165437e82a508fa 0xfac090868b0f2a 0x1a3406386910836 0x22ac347847b0a6a) (w 0x48636b866f0076 0x19ba40bc1f90f91 0x19ba1eac6d707aa 0x1f22435c6d704ae))) (q (q (w 0x31c348887986d6 0xf5401d847b07d6 0x197c0fc82590c62 0x19bc090864910d6) (w 0x32411b403b8dae 0x486269847c818f 0x11fa1eac4d30de9 0x1cb43b8469187fe)) (q (w 0x88236bc485094e 0x2cc07a419f833e 0x101423f486b827e 0xba617482be910f) (w 0x1a8416348978772 0x56c1e648a3889e 0x88c40884aa917f 0x21fe14f887e9023)))) (q (q (q (w 0x1a5a463c5930efd 0xc1439d48d1882e 0x234e03f844e8e77 0x4ee0a0813b00ed) (w 0x13620a0c16d0781 0x7641ec48d582c6 0x147c26f48d783ba 0x236606780f88a3f)) (q (w 0xd7446dc3870725 0x3441a1873086bb 0x1dc067823891bb 0x237e102820104e6) (w 0x2142470c43707b1 0xbfc18b48518746 0xee21dbc3b7106e 0x129a471c31708be))) (q (q (w 0xcfc07548e58faa 0x100c23f48e78092 0x17c631c85f091d3 0x49c0f7804d00ed) (w 0xebc11b82330e16 0x9d41f3846708de 0xcc0ca8403100a 0xa640268272824f)) (q (w 0xcac11b8239042e 0x6544028033024e 0xf9a093c40308fe 0xea40c081750532) (w 0xcac2378236875f 0x654201827507ca 0x8cc263844084eb 0x8e21d6c46f075a)))))) (q (q (q (q (q (w 0xf9c19583e58506 0x70c3bb8195075a 0x9d44558195024e 0x1bc2093c40308fe) (w 0x65409386398432 0xeb43c38440824f 0x7bc2638237011e 0x159a047c2190466)) (q (w 0xdac2f541ef890a 0x29c04d8620898f 0xcf41fd87648acf 0xa6610b82988bd7) (w 0x1b7c37e85c51035 0xd8c25546f18a76 0x1dde1f082ba8ecb 0x3d607a801f01f1))) (q (q (w 0x56c251824902b1 0xa7c15a83c105ae 0x15407c415987d6 0x34e06982348493) (w 0x1e1e1d083ed07b1 0x23ae21b85bf0de6 0x38a0a2c1450515 0x1da476c0c9025a)) (q (w 0x23aa069c27301a6 0x34a475c4a708ea 0x64c00a80d38432 0x23be01b86bd0322) (w 0x23aa40fc475103d 0xeea475c41b090a 0x1302478c3a107da 0x106c47848f38712)))) (q (q (q (w 0x23de1b188c891eb 0x23e601980370385 0x89a47dc4d50d8d 0x1bc43f948fd8de2) (w 0x23fe23188fc8de3 0x41413685110a91 0x76c08e83870416 0x1a9425e8227021e)) (q (w 0x172c2e6853d0a2a 0x4cc1b584ab0b7e 0x41621b8475090a 0x47620d88c711e9) (w 0xd8c10f85730629 0x15ce24287648a23 0x1e1a396c72d094d 0xd8c47e47658316))) (q (q (w 0x108c3bf49018146 0xcec10489009207 0x23fe47f87cc920b 0x1b1a483c195046d) (w 0x85c26e49098f76 0x6fc01081c289bb 0x106c43a88f48387 0xfb447b879491eb)) (q (w 0x9fc11947958836 0x23341ce427f8326 0xc62466c13306d6 0x233247bc73f01ba) (w 0xdc11b490b867e 0xbac15a490d806a 0x221a175c3230642 0x7041cc490f8682))))) (q (q (q (q (w 0x5cc0be829a9223 0x244c238822a9227 0xe141cc49158612 0x246637b8620922f) (w 0x107c48dc25f0c25 0x89c37b8566923b 0x82447885970a7a 0x183c309803b02de)) (q (w 0x98412f82530c2a 0x111248ec91d04b6 0x87c27248a7914e 0xa942b7859111c6) (w 0x5bc113421f87ee 0x15bc2c88866923f 0x992433c4ad0b8a 0x12dc10a81b703ae))) (q (q (w 0xdf439082350472 0x103420883410652 0x1d5421f82d705c2 0x103c455847d08f6) (w 0x11ac3c241d784ee 0x47c03b808303ae 0x9dc207847d0516 0x1dc09482388107)) (q (w 0x20c08fc2050376 0x20e13b847b081e 0x1ac03982010289 0x103c17c808280e7) (w 0x1332039c27700e6 0x1d4413f846b0652 0x47c145408384ee 0xbe423d80730276)))) (q (q (q (w 0x9dc23e8083081e 0xd401b823880e7 0x1ce13b80730107 0x23c208fc8890d8d) (w 0x4ee20f816f0a4e 0x2292039c4d300e5 0x121425e4145854a 0x75e01282b28377)) (q (w 0x99615182a90dc1 0x71213ac27508fd 0x9fe0be8863003e 0xaa618680d50669) (w 0xace21b83850e81 0x208a207c75309c9 0x27427645278ed2 0x4cc1b2873289db))) (q (q (w 0xcfc24280de8e67 0x22cc27b876481bf 0x15ca3b2c3a10baa 0x121435285d10df2) (w 0x108c3a288248ae7 0xd343c447458826 0xaec44a861b05aa 0xc141a084050806)) (q (w 0x1340e247698e32 0x80c2214785840a 0x5bc20f88f08887 0x22ce12f865c914b) (w 0x984317492183f2 0xcfc490877d1247 0x1bdc33c843707fa 0x249e1a08678924b))))))))) (q (q (q (q (q (q (q (q (w 0x146c1638929854a 0x107c459492b8b56 0x24a649488a29167 0x12419f88b31242) (w 0x1ce433d847d07fa 0x1d0c33f89250cfa 0x234444148b3847a 0x6ec16382a110be)) (q (w 0x173428d85870cf2 0x169c2d585b10dee 0x11d421b88a90e0a 0x19d41fe8049067e) (w 0x24a2382c5e70ce2 0x19f439c867b0836 0xff4024833f0e0a 0x19ec06f89268e0b))) (q (q (w 0x1f5a490c23d11a3 0xf6439f845f01ba 0x1bcc37185870cf2 0x169c2d485b10dee) (w 0x19f423a84371152 0x8cc0c5892107fe 0xcfc382803b04e2 0x1f5e459823d07fa)) (q (w 0x1d0420b84210d2d 0x1bdc33c83631106 0x19c433a8475086e 0x2342492c4850bce) (w 0x7d4492867d0e72 0xcfc23e87d703fa 0x11ac459823d0092 0xd5c43f831e91a3)))) (q (q (q (w 0x179c1fe81a50212 0x1c1a43fc41b090a 0xa7c2d4831f0df2 0x19e443f88a3089e) (w 0x1a4433d80df0836 0xff411e8049067e 0xd4c30d4707890a 0x11dc38382bb065a)) (q (w 0x17a425c846911a2 0xc7a43fc8b3047a 0x1d041b186790562 0x85c1c2834d05ba) (w 0x12e4239832d0c36 0xc4a451c4850bd2 0x60c2bd41138226 0x44c14f83cf02ee))) (q (q (w 0x220c20984230cba 0xbf4182867906c6 0x5de2f383fd1146 0x1d0418f83630cf1) (w 0xcb430d8385069a 0x3540bb846d0786 0xaec23a84370256 0x67425c84070cfa)) (q (w 0x5de24286770bd2 0xc84012808b0539 0xc14383457b863e 0x1a4433d80df0cf2) (w 0x12419f847702ee 0x5de43f88b3047a 0x1c1e0fe81f51249 0x1c143eb82150075))))) (q (q (q (q (w 0xffc23e867d0e0e 0x22cc11e8049067e 0x248423e470582ee 0x5de45981770e0a) (w 0x19ec06f87190cf1 0x5dc11e87bb0cfe 0x1c642f686788e0b 0x19c433a83fd067e)) (q (w 0x5dc3dd867f0bce 0x11d41594707847a 0xea414e867d0552 0xf441e481510306) (w 0x160c47b41518bd2 0xb1c2ab851b0dc6 0xaea0c1c363067e 0xa7c1e481510752))) (q (q (w 0x1c6433c83630306 0x17a41fe8049067e 0x19742098705090a 0x5dc3dd867f0846) (w 0x1d020a8c707047a 0x11d421b854d070e 0x1d1411f867d0a7e 0xd8c2f684170842)) (q (w 0x179c3388675067e 0x14d43a181510c8e 0x191c20287190cf2 0x8c0e2417782a2) (w 0x5dc24287428307 0x5de0a886470a6a 0x1ccc11fc9230cfd 0x12e43b4867901be)))) (q (q (q (w 0x54432385e9067e 0x16da0bbc1770cf6 0x14d43c5808f075e 0x654047c3a904ea) (w 0xfdc38c867d0cf6 0x191c0bb83eb07e2 0x1c64047417782a2 0x8641388232811f)) (q (w 0x5d437885690076 0x1eec368808502b6 0x11bc14182328567 0xacc0c0878b037e) (w 0x1eec05186d106c6 0x11ec06c808f0d8a 0x204c03b408f8e32 0xa0411a42b384e6))) (q (q (w 0x11bc3c2829d01aa 0x1c1606a87668b6f 0x604378829d0076 0x11bc15985b702b6) (w 0x1c1610c87048e0f 0x60437885690076 0x104c429474582b6 0x1d141e683cb053e)) (q (w 0x1b4424283630e0e 0x1ae436287bb0146 0xdc0ca81930322 0x23e23d8719011e) (w 0x1ae03580530e99 0xfac0bb833f011d 0x1034462474587e2 0xea41f187b105ae)))))) (q (q (q (q (q (w 0xf342b787a88ecf 0x1bc43ad815b0b8a 0x1d9c19587fb0076 0x1c6432980a306c6) (w 0x195c3dd83a90cb2 0x54419f84b90e8a 0xfac23f83f102ee 0x195409386ca8e8b)) (q (w 0x5441f883f70e8a 0x131e09984c68e8b 0x12143d4c41b10e5 0x170c3b847d7886e) (w 0x18fa2e1c41f114a 0x21fe368881384c2 0x220e19f80df0e66 0x220c3658405011d))) (q (q (w 0x12e430287690d8a 0x23e0938177067e 0x8040358021037d 0xaca010c74d0326) (w 0x1363c5804d08de 0x13740ba8283037d 0x54026878e80d7 0x1eec29a863900d6)) (q (w 0xe1443e404d880a 0x8bc1e583350826 0x1e14159846f08e2 0xe7c1ec474d8302) (w 0xd4c2ea847309ee 0xc341c2838f097a 0x5403482190552 0x1d1425c874d11de)))) (q (q (q (w 0x1eec047843708ea 0x8402681910316 0x1902186c0d9080a 0x166c12886e3104e) (w 0x116c24783d90076 0x1340c5830d08b2 0x23c21b84750e8a 0x36420280210f76)) (q (w 0xf340ad8104809b 0xa5c14e809b0efa 0x1fec06a85610aee 0x64419f803b04a2) (w 0x64c242874d0e32 0x65401b82bb080a 0x1c22082c475086e 0x28c1b189010e0e))) (q (q (w 0xf2a186c535080a 0x1994069817b0b6e 0x104c211830d0aee 0x1d34082820910e6) (w 0xaec0c88193067e 0x1c642428195006e 0x10dc23a8535080a 0xf441018182820b)) (q (w 0x104c21181810cc6 0x1ac415485ed0572 0xbe417785f50d2a 0x1d140478719020a) (w 0xaec0c8833f080a 0x4160bb8195006e 0x60e238822f0669 0x9a4154c24f0075))))) (q (q (q (q (w 0x60c15980790d2e 0x108421183850cce 0x15cc2f68741082e 0x1a7c2ff86b306c6) (w 0x10dc3eb86c30d6a 0x1d14047876908ea 0xaec0c9833f0972 0x4142428195006e)) (q (w 0x60e1f887d6820b 0xeda15cc6c50d86 0xc4178803f02c6 0xa4c45e82c70f5e) (w 0xe841fb80a3054a 0xbbe12f8664807f 0xe1444a830d8d8e 0x98431d43b78736))) (q (q (w 0xedc09987690d8e 0x161c2d38771007e 0x1bcc371858f09fe 0x170c3c3859b0b42) (w 0xcfc25c8475086e 0x62c0bb83b787ee 0x4140ca80370576 0x1b8c445459b811e)) (q (w 0xe742bf85810de6 0x18f4361813306ca 0x166c36682610ed2 0xdc0c5833f0972) (w 0xfc421b8475020a 0x1af4026459b811e 0x10140ca82bb0f76 0x12e401b876911f6)))) (q (q (q (w 0x136082859b0a6a 0xe7422f871f0afd 0xf22082c365104e 0x166e202878b052e) (w 0x1cfc1ce87610d99 0x70c23b828b025a 0xcb42cd855d0d86 0x11c410c80350ed2)) (q (w 0x1374119823908d6 0x12f425f838504ce 0xe7c22c841303e2 0xf643b8844d056e) (w 0x13ec2c1878707b6 0x15c42b786f30b9a 0x13419f84b90ad6 0x15ae1f8843708ea))) (q (q (w 0x1b342dbc2610c79 0x1c2642a88270e0f 0x4b439f81050e0d 0x99c19684770516) (w 0x174c25e84bf070a 0xf642d0859d0b0e 0x1c2417e845b08be 0x10dc23a86c30146)) (q (w 0xf4c15d84b90ed2 0xfc43eb83b6820b 0x8e21dbc3d30576 0x804139807701ae) (w 0xedc35a8105040a 0x208a082c3f1067e 0x99c01d859d0ba6 0x180411c87fb0f0e))))))) (q (q (q (q (q (q (w 0x81621b8475006a 0x199c2ae82030385 0x17b4133842309ba 0x18e436186cd0ae6) (w 0x17fc35987190f76 0x8141db81050d3e 0x17b2082c3f1067e 0xa42bb80150826)) (q (w 0x1e2c2cd828d0a96 0x70a014c405067e 0xa7411981c38506 0x1eec035802908de) (w 0x23e2014c535080a 0xa4035c03507ca 0x101429a87190c72 0x5dc2b581050053))) (q (q (w 0xa2082c3f1009a 0x87a014c3f1009a 0x1b8c2c7851b007e 0xef201fc5a90b56) (w 0xe8415282c70fbe 0x1b341b285b6840b 0x1b32146c73f073a 0x14c413081ff0846)) (q (w 0x4cc09b84eb0c7a 0x814359828d0262 0x1dc422681f103b2 0x13cc37384fb0b06) (w 0x10dc19f85710ade 0x1bc20ffc02f07e2 0x1514270826d0292 0x153416782a70712)))) (q (q (q (w 0x108418c874103c6 0xd8c2b985ed082e 0xbc1f8843708ea 0xcfc05182931072) (w 0x32415e80e28293 0x1bcc277833507ae 0x1d042bf858b070a 0x4cc1b2839d0632)) (q (w 0x52436682610c7a 0xbf422d845f0602 0x180435987090576 0x10dc23a83d3067e) (w 0x38a0a4c0a307e2 0x11406582c70bee 0x1a5c1c483910a06 0x10540ec84bd0f72))) (q (q (w 0x113422d830105e2 0x1d9418b88bd0ee2 0x1074152803f0f4e 0x7fc14981490742) (w 0x10dc23a833f0146 0xbba01fc02f07e2 0x1b0c15c86c70b86 0xfe1f883d3007e)) (q (w 0x17e401c806f0fdd 0xfc1a08769006a 0x54425c81050052 0xa6047804d02ee) (w 0x1ccc01fc0c30cb1 0x11619f865301be 0x1cec30d88c3063d 0x562026c341060a))))) (q (q (q (q (w 0x155c23982d50b1e 0x106c2ac8885056a 0xa7c01282bf0c72 0xadc1ee87770cb2) (w 0x1cec02684d5063e 0x1bdc38c8341060a 0xfdc2f2833f0972 0x1aa418f408f8caa)) (q (w 0x1361a08305009a 0x1954022808f0cad 0x10ec09b88b4811f 0x161c222839d086a) (w 0x17241c4851b09f6 0x129c46585c50b8e 0xfdc19f84850836 0x38e26a86f681bf))) (q (q (w 0x23c1ab80df0cb2 0x192c2f1864f008a 0x1eec32c40458caa 0xf4c3eb8407011f) (w 0x11632a83f7008a 0xaf414588ed0669 0x1d041eb8267070a 0x116c22f81f10d4a)) (q (w 0xc6418a844d05fa 0x173427786e309f6 0x162c2c085850de6 0x10dc23a833f0afe) (w 0xe7409980c2820b 0x52619f8357020a 0x1e2528253000d 0x18ac1b281050739)))) (q (q (q (w 0x524003812d04c2 0xaec37b86530146 0x1eec26a83ff0cae 0x4162f2833f01b2) (w 0x113422f88d704d9 0x1be427d83150eb6 0x16042c286f30dc6 0x97431541498afe)) (q (w 0x15342a2814910ba 0x10841c383890c8a 0x17b43a084170846 0x193c19f83630ae6) (w 0x1964242864b0bc6 0x10dc23a8045020a 0x56644287148293 0xc7c1a983c30562))) (q (q (w 0xd0418288950c36 0x28c0a441d98e32 0x78e1a6861a8293 0xd04182889503b2) (w 0xf4c15d81490ca6 0x52602285e50972 0x209401d815b0de1 0x17b419584130ff6)) (q (w 0x194c3b380a306c6 0x195c1ff86910e32 0x1d1408286590292 0x193c2f1864b008a) (w 0xcfc0a881770052 0x100444d40298972 0x41643d84c2808b 0x52613882150465)))))) (q (q (q (q (q (w 0xafa0a8c33b0fd5 0x17dc074417787e2 0x2d40be822a81d3 0x54e0a9819a83b3) (w 0x1dda0ffc0390575 0xc42dd4205806e 0xa360fa868484db 0xc0a149c401075d)) (q (w 0x18dc319429d8bc6 0xaee1f987348573 0x15ea069c00b01a5 0xbcc34b42bd88da) (w 0x79e23a81e6859f 0x512181c2f50d05 0xa3c132414587ee 0xc5e1fe874884cb))) (q (q (w 0x20621d7c33d0ef9 0xbcc09143b79086 0x9d620182748247 0xc5a0a2c3390289) (w 0x794091431782d2 0xf6602880f28247 0x1b1a1f2c5eb0d99 0x57426c44158dee)) (q (w 0xb74251441d82d6 0xaf2236c70b05be 0x1c541a6824b02ae 0x186c01a81250942) (w 0x8541828731112a 0x13e428080ca82af 0x1fcc37f84ac8197 0x1be447242bd8912)))) (q (q (q (w 0xa9443344bd8dc6 0xd8c42244e18852 0x1406152831689d7 0xb3a281c4371055) (w 0x10ec1ce8393026e 0x7f40fa82ce8a63 0x25604a86348a8b 0x88a2a5c0a30629)) (q (w 0x156636d86f90ee6 0xf022aec0470589 0xfb432b456b8836 0xfcc36545738caa) (w 0x19522b9c57307f2 0x20522bdc3fd07ee 0x17343e0883d056e 0xd5c3ac459b8de6))) (q (q (w 0x14f42b787d08b3b 0xcec25385cb0b8a 0x8ca2d0c0a306c6 0x17143c945b7832e) (w 0x16ee29c86df0dce 0xcf40d885b501cd 0x5b433e45b58092 0x28c31145d38d96)) (q (w 0x140c47845e58d86 0x17b608d80e48a07 0x17de2c885ab0889 0x170a300c4e507ee) (w 0x1ba43c1463387da 0xbdc17d83828d07 0x1a1605c82108707 0x187a34bc277099d))))) (q (q (q (q (w 0x8f4354c47d068a 0xeac19384728e0f 0x83c39082330336 0x1d61c1807508fe) (w 0xc9e17c82fb0d2d 0x59411446978d82 0xe0e1ff83828453 0x22a424582a10a89)) (q (w 0x13ec26186a5058e 0x141428585cd09e6 0x10dc1fe86950bea 0x142e2a288a88a0b) (w 0x44c2b882a109f6 0x1a941c8848b062a 0xff434a85f50986 0xd5c0034113886e))) (q (q (w 0x1b8c42a83150d7a 0xcd417e81130ba2 0x39c07580c9025a 0x1ad41c186b90a0a) (w 0x67419b80490bd6 0x1bbc30f80a30d2e 0xbdc17c88950d62 0x98435e411388fa)) (q (w 0x130e10a868909d6 0x16d40fc825d0cc5 0x8d411980c90316 0xfac2e785f10986) (w 0x2254358847b0146 0xb6416d82f905a2 0x1aa4089826705ee 0x9642f841138e0e)))) (q (q (q (w 0x198c21b81f9075e 0xb441c182570d72 0x198a261c2d905b6 0x130c35a850104ae) (w 0x1ac430f83270d82 0x11f41f58895068a 0x19dc17b82f908f6 0x1dd425341138226)) (q (w 0xa9420d83130987 0x1ae41f587168a0b 0x219203ac38300ea 0x1d435a838387f2) (w 0xdac25785c709f6 0x93412c84a30be2 0x198c0fc84230502 0x67416c82db05a2))) (q (q (w 0x1b0426a86bd090a 0x1d612b811309a6 0x1c8216cc4890f95 0xc2414d42db81a2) (w 0xf1c0bc81850613 0x2e41a387370422 0x8460c5814882f3 0xbe41e3c3451019)) (q (w 0x1f7411344a385ee 0x17c6251861e8b6b 0x1ac42fac23d02a1 0x187c17b82f9112a) (w 0x44c26a86bd0946 0x63a03ac0750cee 0x108c25441138a3e 0x65420188048947)))))))) (q (q (q (q (q (q (q (w 0x1ae428fc0750ca2 0x19440bf88628d2b 0x1d4328469780ea 0xd8c47586b480eb) (w 0x22541a286b1110e 0x194603a82f705f2 0x1ae432880290c3d 0x134c26746518a3e)) (q (w 0x17c2354c2f905f6 0x99c35486c10052 0x1ad422186628be3 0x1be4254841b0846) (w 0x1a9432885d10316 0x147c35c8075090a 0x134c37744438be2 0x1b04328c0730be3))) (q (q (w 0x1ad2221c0750886 0xf5429a86b10f2a 0x1d4360807309a6 0x2242354c51f0d72) (w 0x1e1c352818b04ce 0x1dfc2df86f30b9a 0x11d424284430836 0x147c35c86a9086e)) (q (w 0xa1c13f846c8e0f 0x1c8426e820f0116 0x12e425285f904ce 0x75a13fc075049a) (w 0x12a420983d10e5e 0x9fc35285d10df2 0x1ae416886970a6a 0x101435484850a3e)))) (q (q (q (w 0x1c1c35a81d782fe 0x1d213fc44300ea 0x3c402941d783ae 0x8ac14381c5003e) (w 0x1d423d847f00da 0x134c193401f841e 0x14c22586c080a7 0x7c1f584030d72)) (q (w 0x1d412686890912 0x7e0eb86b50836 0x474029c0530d81 0x1b60ad81d70d6a) (w 0x1644078c3f70775 0xe7c360877f0b8a 0x1ae420183e310b2 0xbec00f815b00da))) (q (q (w 0x1ad420d807505ee 0x1214225401f83ae 0x4760c1805280db 0xcdc44a87eb0d61) (w 0x9fc17b82f9110e 0x47435a801f0cee 0xd14443401f80ea 0x1ad400f861f03af)) (q (w 0x7e34a8075023a 0x4761f883630dad 0x1af213fc3430d09 0x19da168c01f04b6) (w 0x97c33182d10b86 0x14d43dd86b507d6 0x1d426a88ab0d72 0x7e029801f0d7a))))) (q (q (q (q (w 0x1cda029c5f710b5 0xa943cf40758806 0x1bdc36586c505a3 0xa7c45f42f78a6a) (w 0x20a217cc79f044a 0x1b1c320837906ea 0x181c1bd85fa85f7 0xe1c1c482cf0572)) (q (w 0x114422b886e8573 0x24439d85e4864f 0xde639d86c48687 0x884111816d0685) (w 0xdcc17d434388ae 0x15b42a5439f85c2 0xf8e22a80a3067a 0x110e2ba853d0bf9))) (q (q (w 0x147e04880a306f1 0x15b620f83f9105d 0x15b22e1c3f90775 0x1c3c112456d88a6) (w 0x17e646082368bef 0xec30fc0c90ff5 0xd8c3fc43e387c6 0x1b8c17c46638146)) (q (w 0xbe62af85570a7a 0x1e94003c12d000d 0x8f40ce80d907ca 0x21542a583570146) (w 0x115429d850d0dfa 0xf8a2a5c33b0146 0x12411e836309d6 0x115c2a5822287c7)))) (q (q (q (w 0x892275c0a3047a 0x5b41fc841b0dd6 0xbe22a5c45308ae 0xbe6051845508ae) (w 0x12e43b382b70be5 0xea41ff833b05f2 0x209217cc23d09d6 0x8843bf815b0826)) (q (w 0x157c2ab853d0df2 0x1d9c48482b70be6 0xcfc11e845707fe 0x175a275c2f90972) (w 0x175e0b6823d08ae 0x175c2cb856d05dd 0x13ac36183270d8e 0x1b4217cc2f9047a))) (q (q (w 0xf8c43f44eb84c2 0x11d417c86c50b9e 0x38c36842f9847a 0x19de1ff871887c7) (w 0xf0c0ac43e387c6 0xde418f863f0176 0xe141a9834d098e 0x1cc444a861b006a)) (q (w 0xd0438c81ff067e 0x11441f18677060a 0xbe418784750972 0x161c098839a8177) (w 0x10ec2e481fd09ea 0xd9c1ad84bb086a 0x424439877f0f96 0x42619f804908a2)))))) (q (q (q (q (q (w 0x5b43db825f0d99 0xb1c2af853d044a 0x1cec45c8091053e 0x6742bd84570682) (w 0x26c099871082b3 0x9c41f0815687c7 0xae20abc3410292 0xe4c0fe81f50546)) (q (w 0x163c2c1864d077a 0x157c2ab851b0a56 0x186c20482b70be6 0x12e4229839f05f6) (w 0xc141ab833f061e 0x1b340b683e30d4e 0x15ec22b847d09aa 0x8f405d81590682))) (q (q (w 0xbe40ce8049067e 0x1343e1834282b3 0x14c4285404d8972 0x172427d85870726) (w 0x1341ab875b0b8e 0xec0848421082e 0x17fc34f8157067e 0x12e419387190d66)) (q (w 0xbe405d81590af6 0x1360ce80d9047a 0x106c28f859d0775 0x174c36585730a96) (w 0x8742298451009a 0x2ec11e819d08ea 0xd54110404d82b2 0x1b2a084c4570177)))) (q (q (q (w 0x19520abc657110e 0x1c640acc40307fe 0x192217cc04d0573 0x14f432c84990df6) (w 0xafc44b855f0b5e 0x100c1ee8473067e 0xa7c04884530e32 0xe444282b707ee)) (q (w 0xec415a82d50c36 0xc7c01284b905f2 0xa4026873b060a 0xd43b442b5843a) (w 0xad432b81ff0e62 0xad625c8475009a 0x4cc3fa853b0445 0x19641bd862b0136))) (q (q (w 0x178c19f802901be 0x87422b864f0c96 0xd5c182804d08ea 0x23a402682b50572) (w 0x7fc0f188948573 0xad418284b90572 0x191412f865883c7 0xee43a785af056b)) (q (w 0x15c429e86e7044a 0x56416882a50aea 0x115c23f83eb07fe 0xcec051845508a6) (w 0x23a401481e30ca6 0x1f6215cc21d009a 0x15ec2d782d1054a 0x194c32c8655067a))))) (q (q (q (q (w 0x1b4217cc45508a6 0x1b9c1dc841b09aa 0xfac15282d10ae2 0x1154229847f08fa) (w 0x1b1419d804d02ae 0x78e23a82b903c6 0x1b4215cc4c310a9 0x223406142fb82a2)) (q (w 0xd0432987bb02b2 0x212061c04d03c6 0x2161d482930f16 0x30e06184030f75) (w 0x28c149c3630f99 0x114432c83410ca6 0x78c19b804d08aa 0xfdc3d440c38186))) (q (q (w 0x8e40e182de864f 0xf9c2fc832b042e 0x18e401083ad0882 0x22ac13a806b032a) (w 0x100c0f184b901b2 0x110a010c0c3032a 0x1eec23b82f70052 0xcdc10e845508ae)) (q (w 0xd04362804d0cae 0x13623a802103c6 0x1ae22a84510525 0x28c035804d0da1) (w 0x11d401083410d8a 0xc82010c1e3066e 0x212026c31f004a 0xcec3e6406b8802)))) (q (q (q (w 0xc92042c0a306c6 0x106c1dd40c3853e 0xd8c28241c382da 0x8820f1c45508a2) (w 0x7c03b42938dd6 0x9ce00f827280ef 0x42009c01f0025 0x7c0044011803e)) (q (w 0x66600f81988013 0xaca095c01f0255 0x7c06942b3803e 0xbde00f88de81a7) (w 0xe2a00fc01f0e95 0x36c160432b8afa 0x1d3c3db864481b7 0x1b6c37c88108583))) (q (q (w 0xb421a1c45108ae 0x20fc27842d1867a 0xe7e26a86d486ab 0xb1a1d6c4d30042) (w 0xd342ab88b9053e 0xc1444a861b0686 0x21bc367867703fe 0x115c38c83eb08ee)) (q (w 0xcfc024823d08a2 0x54436443438042 0x8432d823d0686 0x1da21a1c4d3075a) (w 0x21436443dd8c1a 0x8422a845107ba 0x21626983ad0686 0x17ac36443438dee))))))) (q (q (q (q (q (w 0x165a1d6c65b0d9e 0x1b0c0b683bb0bae 0x1b0c363841b08a6 0xf7c194823887c7) (w 0xc7413b8755099a 0x1ce41a183ad08fa 0x84042847b0806 0x1fb41b183e4875b)) (q (w 0xbe411e83e30146 0x100c39c8343075a 0x11ec1f5845508ae 0xbe6042847d066e) (w 0x1b2442d875305a1 0x196c29a86d30d9e 0xd0e042802108aa 0x1fe43f38357000d))) (q (q (w 0x115c32d823d0092 0x8436480a301b2 0x1b3c20f8564800f 0x1c0ce85350686) (w 0xbe423e83370dee 0x66a003c0850042 0x8d411c821703d6 0x7ae13b84cd0652)) (q (w 0x8418e82f908fa 0x1d7a1d6c007010a 0x10fc16b840d06fa 0x1334194838d0ea2) (w 0xe3613082770eaa 0xc7400383ad0dee 0xbe4042847d0042 0x1b5433186c8800f)))) (q (q (q (w 0x7b421f431d8042 0x8d41198329099e 0x9dc0f5846b0936 0x5bc12e8664875b) (w 0x106c48588f50c76 0xf7e36186c50d8e 0x14ec36686fd05a1 0x28c3fc85fd06c6)) (q (w 0xc741d6853507be 0x115422884570dee 0xbe4042847d066e 0x1f1c1a142d1800e) (w 0x11ec00386d50cb6 0xbe4168823d0dee 0xeb2003c0850042 0x36417c800700e6))) (q (q (w 0xae2003c08508fa 0x22c060402186c6 0x8862dd8220810b 0x70a15cc2150ed9) (w 0x4c14b41c388a6 0xac415782e30022 0xac614f8762855f 0x11410cc2190531)) (q (w 0x18e40354045832a 0x11d43124299832a 0x7fc09542d18c52 0xbe6168834501a2) (w 0x22c41f082190f2d 0x11fa18ec30511ba 0xc7438c4343880e 0x87c2e2431d81a2))))) (q (q (q (w 0x114c1fd87e087bf 0x11fc20181fe87c3 0xf96200878a87c7 0x115415283390625) (w 0xc4c20982b087cf 0x100602580fa8563 0x11f20f1c33903c5 0x1692204c3450992)) (q (w 0xaba000c43d0002 0xac4253440d86ea 0x115422885c70ae2 0x10f600885888563) (w 0x1ab40d481a70211 0xd8c15884f30f32 0xadc14c861107fa 0x18a431387670c42))) (w 0x1a4419b83450e32 0x1c26984d507fe 0x213 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,20937592543552548705730212672303054852),(3,7986389017),(4,128657491853445),(8,128657491853459),(9,128657491853475),(10,1134996176338190460),(14,129659803073003585993244677),(15,97318121750662),(16,37783433354946641343488020),(20,98964569792537),(29,1523770),(30,732891937394506636878170759173),(31,92367298560028),(34,1040457420017836164),(38,990910679573217413),(41,4058770142157375053909),(42,92368641532036),(43,90673421170501635002310673),(50,14942214005766452543494),(53,8523427179288354554002),(54,572025879401398375),(57,17114144920),(58,127007888580761),(59,95668115996806),(65,1556615),(66,6641530511650326749316),(67,1720444884563222575),(68,124824616366432827151122451),(70,119859250946199),(71,127554624127016),(74,12544200349672429264915),(93,38388006873144859285667876),(97,990910679572709445),(98,954862087519273109),(99,11946737687),(101,23575750718060684598444038),(105,11678146704),(109,99135164150645924733067285),(111,2576175535504918545760010079772678),(113,2072789),(116,99437395542479395497361416),(119,53198971810228306418278551),(120,1603340847750594596),(122,972865490711134341),(130,4685968450061844856894),(131,41542959220268933917647492475379703954),(132,1157552113196130357),(137,252563343764976175208785379334),(142,572025879401390165),(143,9298208468419345621017),(144,2089176),(145,37726427277001441591243410531951831103491453009924),(146,17047478427),(147,1892521),(149,139652473864342),(154,1585317652275109905),(157,3800484171886946000916),(160,107598382910851808959569961),(162,454914145603715080),(164,1532070),(165,124825206662251983023669283),(168,562996686424023065),(169,1035923583283822759),(171,1035946668396937256),(172,128108607602728),(175,13134568226422339739683),(179,564532698138107373520033136656),(187,1477237308532506692),(188,9482657895311513690246),(193,69827377815653),(199,1324114368627269666),(204,1040429380726292614),(205,1035923583082487970),(207,93089354384380973252157479),(221,14093884498194169970782),(224,14295810143),(225,107599010167705960976916521),(230,128654404575399),(232,1720444884563222559),(235,15369314457),(236,815249400431583365),(241,68727463518293),(242,1860053724232704050),(243,38387896264763852340985897),(245,9445881521098660192424),(247,208915733127197),(251,732891937394493123879929782280),(255,1884359),(258,15637995687),(264,1531943),(268,13356130436),(271,127243427466071588481736757),(272,309517654655852325396332036132),(276,11363446580124294914068),(287,98964368424988),(292,65288193085858804929790084),(306,262473817026211139639362863110),(310,459406197741830160),(313,12818972806),(314,15973802153),(319,8449568151996413976710),(326,202317052108841),(328,21878325319),(329,267426484283635806179447685156),(331,887298196832829572),(333,950348591616016516),(334,415961757322706005379592093700),(340,1417274),(342,11953940565911115702276),(343,1053968221517553861),(345,97868212994182),(346,92367298592808),(348,17114292374),(349,13134644787066249322537),(350,37782916774040687840886804),(352,1026915284315185189),(359,314468810017930061360973086726),(360,1144040759390822424),(361,923326993851793540),(364,563009334029017136),(365,12752167065),(366,986377388634980484),(367,1058434982672908420),(369,128657491853447),(372,1607842247482064964),(373,8412688192243149996164),(374,8560320698774942154884),(375,139102448681004),(379,797230053918449798),(380,139653412741144),(381,76170812597409439394734105),(385,314470320990737138909272211462),(388,959382729979379844),(390,116556554731564),(395,55529900974121),(398,127008090267801),(403,68727664918629),(405,1837537923575791646),(417,126459139784872),(421,129661795582611912733114394),(423,121510733480134),(426,1211524377943007266),(430,1585336893930405917),(432,2150165700526935801822623272443910),(438,1711436586065502285),(444,1035948870507216980),(447,138553297895580),(449,563017030408970281),(453,1576329145188302878),(454,633902378470293661020516417705),(455,139652943790238),(463,141304290852988),(470,1153061707776204968),(471,4058752117309813530649),(475,500916747792812259683756678651354122797062),(483,14899789977),(490,17114505369),(492,6235720156976914792593),(494,139652272300158),(495,115154169269925296734674997),(496,13134617764367899631652),(497,14497145001),(498,8523427210624637386885),(499,1531289301026570325),(500,202318663221351),(512,7969714099905478402181),(516,17114382489),(517,2048741263435771121737145893683208),(518,8634107672321068671133),(519,1535786853339930660),(522,140754400804948),(526,119988322805682997972582406),(534,9335119980317432512564),(535,1391682110758453289),(536,2072792),(542,70730204146695338711875608),(543,131407344877742),(549,4686036011753105326183),(562,37783433399989785114329138),(566,628949709146599426510627586180),(576,17181769881),(584,1720444884832141391),(593,208915598884909),(600,139105067114622),(606,126035128867282862048190484),(610,15384967400829246414873),(619,14499438098204019703812),(620,14647012050793696116740),(621,106179065807071620372715647736749119029252),(622,12752068771),(623,14610172612439680614406),(624,309521885896220996392001904685),(625,14093884496544901898271),(626,1603340847750488100),(627,93394131737694472273362980),(628,3481897),(629,126454374301798),(630,1531279404347662361),(631,3547417),(634,2150158270771006118235229424582662),(635,3481959),(636,14794640053176776130566),(637,3481969),(638,15089787958356128956422),(639,3514697),(640,55531041824809),(641,38387379737915390433820708),(644,3449113),(646,3514649),(647,16980598910),(648,309517654065484471737508077605),(649,2695465),(650,3547421),(653,3449161),(656,2941225),(658,3449129),(659,1715941283929243707),(661,3547433),(663,3481901),(664,58488607955410690820082828769621123078),(666,17181745321),(667,837765198806908986),(670,3547445),(672,3383611),(674,314468810017930061361174618118),(675,68727664844848),(678,14499618272979467206722),(679,3252549),(681,1585318751787196493),(684,15385147558008480768020),(685,1144003375592931454),(686,12101532535097921970193),(688,729668911339962396),(689,14610298737421724516418),(691,954846687443263509),(692,1035916984536039526),(693,13134644787616005259300),(694,1603346895064113193),(695,3449173),(699,954852191243370580),(701,15302197353),(707,3514721),(708,729666712316706840),(711,3416421),(712,3449189),(713,3121509),(716,3023207),(717,124829560814476053739004005),(719,4612172439626294001684),(720,309521886043722871594081878041),(721,208915733127260),(726,8412471988114417819676),(730,6247291675579370342920940937314324),(731,127006345150627),(732,1040457422232387716),(733,11400650846886532259876),(734,163284725334064),(736,194072191909980),(737,13134568224772870971428),(742,3383679),(743,382836757403770905),(752,12544200349672429223941),(754,8412670144302153113621),(757,454910295165706265),(758,693273020692386448246155976724),(759,180324604911641),(760,2089113),(762,562996686222598169),(763,12580931688989460824084),(766,11363577186163293044761),(768,495455339417346084),(783,1531927),(793,572013784303312941),(794,12544200349672429223955),(796,1360019),(806,10920724719606218129433),(808,2089129),(825,84628054252205135909519377),(833,1607817506322817060),(840,15504023768),(844,193519952715808),(846,881516070392496665596560441364),(848,3023177),(850,1720444884832018494),(854,128456928663761966028488752),(876,193133457167108237248782532614),(877,3416373),(878,208915598770235),(879,3449141),(880,2150158270771006118228631549427716),(881,3416405),(882,208915598884965),(883,3481957),(884,2924853),(886,233653603729456),(887,2097305),(888,309512818362206000576156958740),(889,3383655),(890,17181614233),(891,2097365),(892,3416445),(893,1387141124581662740),(894,3514709),(895,3121461),(896,11363649243757330972717),(897,11363446580124630491177),(898,1532051),(902,1711436583582261277),(905,122060287942854),(908,1900757),(909,131404391661743),(910,1071983720276500646),(913,118761350283417),(914,12752142489),(915,3137905),(916,118757793144980),(917,202317119479856),(918,1661896990164615260),(920,118761551610006),(923,15571001497),(924,17181761765),(925,14765695124),(926,118761551200325),(927,1585335794217426976),(928,38387896309803696905748568),(929,141299324780596),(931,990912329042010260),(935,1026913077574344741),(936,11745435798),(937,2924885),(938,140754603163886),(939,11342733462),(941,208915598639163),(942,8080529691030267969690),(945,1062977070912282820),(947,9371990951566964850886),(949,2072729),(951,10330573028832560971783),(952,1657394489109315687),(956,1720444882952634419),(957,11585127269531094761514),(959,208915733127276),(960,881506399244266231986234236964),(961,1387141124581662756),(964,8412706208291128754380),(966,10330428905398416384020),(968,1153025969554137233),(969,114861087508179586827198500),(971,11946737817),(973,11363460092572981370921),(974,940942028867007175288410570788),(976,139652540383256),(977,193520220766233),(979,1531279404817883156),(981,1531279404347858973),(982,140754535039000),(983,7221379649562506678158901750562836),(984,9371999959316109738182),(985,1900697),(986,11363577187812761837593),(989,2072808),(990,127006345150633),(991,990909030103982228),(994,1585317652275109913),(996,563009334029287472),(998,37783433282890696774795284),(999,841892317396766186440625659924),(1001,12101532535097787752473),(1002,12544339963460102823956),(1005,14056905430107817787428),(1006,37782916828106975730884644),(1009,2892105),(1010,14094316844858177667134),(1012,118761551593620),(1014,227807566732857310913233305620),(1016,14093884498194169839678),(1017,1387141124380196884),(1019,37783433251347905049411613),(1021,1532054),(1022,14094388937636923261046),(1023,1135028616360632473),(1024,104465551450281),(1025,118757994471572),(1027,59157542089216054855065195877165727765),(1028,12544182333623511523348),(1029,8412471985915394564120),(1030,122060287819929),(1031,1715902247910801428),(1033,139103656787996),(1035,4612172464367922946089),(1037,114860497212360430954651668),(1038,108203214782563847118823462),(1039,1612358492500041766),(1040,10330428911996291489817),(1041,1720444883556614203),(1046,131407546204334),(1048,11400340065522666471449),(1049,1337599879211679764),(1050,13577375654233758277680),(1051,31058125321384038766863754439154514044222273798148),(1052,1531273906991308820),(1053,1603340298196131876),(1054,1720444884832018526),(1056,202317387661353),(1057,202317388120143),(1059,193520221225039),(1060,1711436586065559629),(1061,12147064860),(1062,17114218646),(1063,14093884496544902504510),(1064,2048768509300306193827614299308036),(1065,37783433354946640403963924),(1067,12544348968460132843540),(1068,2089192),(1069,1603340847884836949),(1070,1585335794015641625),(1071,1585335794015608849),(1072,562996686625153049),(1073,12148048020),(1074,563017030610296873),(1075,2535603290470878943056946906439748),(1076,169882935853115),(1077,972894628037730454),(1078,37783433354930696478933028),(1080,209464347951208),(1081,563017031013466216),(1082,196271215165548),(1083,2892057),(1084,563009334028927005),(1086,38387896309803697845370974),(1088,102266728562716),(1090,108313908920452),(1091,15369699497),(1092,9298208420038216753177),(1094,55531041693721),(1095,128108406833255),(1096,12752167078),(1097,32644723786275774760517652),(1098,14899912902),(1100,990910679572963476),(1102,84628054252198538839769108),(1103,2089173),(1104,10920724717956950687769),(1106,1603338098971156525),(1107,35667370448773718028861510),(1108,202317521879081),(1109,17181761705),(1110,71335183677961896250146981),(1111,14093884494345342271579),(1115,63473212919788621643773821194632036358),(1116,120960776315076),(1117,1589827848972582980),(1118,292187098568775839153679548484),(1123,196271349407852),(1124,196271215050844),(1125,4612235516961863991384),(1126,563009332955029529),(1127,12101532535098928898118),(1129,1657384043479703561),(1130,982954919004746136508650536964),(1132,972865491113812104),(1133,1585336893997539416),(1134,14295810201),(1136,108203546859985970909691942),(1137,7221379650771543236786418746949652),(1139,10330428905398617710612),(1140,15503917225),(1145,14093884496544902135839),(1146,563017030543646756),(1149,141301472264276),(1150,309512818362205997277420748820),(1151,309521885453440587977176940564),(1153,208915733127213),(1154,4612068856834864480281),(1155,127005539770518),(1157,68726724730905),(1158,1458311),(1159,15369674921),(1160,1585384180111081504),(1161,7785341243557791547526),(1162,7859263334438789087366),(1163,193529012518944),(1164,140747689590808),(1165,139098421821464),(1166,9445872460014811914264),(1167,11363649242107862163476),(1169,139100300935196),(1171,119309091897396),(1173,913665339859621032936209809416)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2444970,get4 s2444970 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2444970 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x69e0e1841b118d 0xce415282b705d1 0x344363812b07c2 0x189c366816d063a) (w 0x100c1f580070cb2 0x69c30841a988fe 0x69e00386290c46 0x8e410c828501e9)) (q (w 0x34409582050f2e 0x100c0d481a709a6 0x134c26a847f07d6 0x78c31041a78212) (w 0xd141a086270c46 0x1c26a8109034e 0x42600384d305f2 0x22ac30883171235))) (q (q (w 0x188c37b8621054a 0x1c39c847d068a 0x184440583e0834f 0xf9c2b886e71156) (w 0x18840d3862706c6 0x1bdc23e83450c46 0xb420d3c0070e72 0x124c1c641a98dde)) (q (w 0x14d431181e30c4e 0x18840d4847d075a 0x1bbc00381a70dee 0x4f403b40078212) (w 0x1f6c25441098286 0x109402d81d4834f 0x44e017811280b7 0xddc00480130879)))) (q (q (q (w 0x6541f280448353 0x7fc46e404588de 0x8ac0be82ea8387 0x1fdc23187cc83c7) (w 0x1d9a142c0a7090a 0x201c3d3429987fe 0xac6152858f0dc6 0x1a741d183a506c1)) (q (w 0x1b8c0b683bd0562 0x54a158c2a50b1e 0x1b8c3e7415383d2 0xd1c31d41e98db6) (w 0xa161b7828485a3 0x15da174c7e50669 0x1c8a17cc17302fa 0x156210cc4710432))) (q (q (w 0x344095431786d6 0xd8629083da8257 0xa4e22e84590525 0xdde05580cd01ed) (w 0x5cc48982970645 0x3dc11581d9006a 0xc2417540f78172 0x2e4115817302fe)) (q (w 0x3da019c04f0066 0xce107803306ee 0x3de17580270645 0x1fb20b9c48f0075) (w 0xce415841d98602 0xc2604c86348563 0x5021bbc26d119d 0x106c1fc84a70b26))))) (q (q (q (q (w 0x26604c81d88283 0xe3c16a83730f11 0x225439888870252 0x78a0ecc3e3060a) (w 0x8aa0f1c22b02fe 0x1302055c2130156 0x262109c48d070e 0x7a42c040998416)) (q (w 0x100c0ca81be8417 0x189413a8610871b 0xcec1ce42758866 0xa3c1df869e875b) (w 0xb406543bd852a 0x5a420f8502805b 0xefe1c2880c8197 0xa9420d88750ad5))) (q (q (w 0xfcc06543e187ee 0xbc1b081b08197 0x1caa1b0c0310056 0xee21f1c4910e4e) (w 0xf621f2c28f052a 0x85c2db43d98286 0xc761a2831c87cf 0x76214ac29510a1)) (q (w 0xfc402941d98682 0xac61fd82b080a7 0x32a21ec4350a61 0x98c31740cb83f2) (w 0x110e06886268883 0x2d605a81850455 0x30a0c2c04f05d5 0xf4c0e140c38122)))) (q (q (q (w 0x1284157831e8457 0x11ca22ac469093e 0xa5a1e1c31f0786 0x24540f14027804e) (w 0x134057829683c7 0xac16240af863e 0x106c3bf402b8062 0x2be05783208063)) (q (w 0x20f222bc18b103d 0xff432b44638382 0x2f40f1446987e2 0xd7c17f87cc817b) (w 0x11be0b6878283c7 0x912246c69103fd 0x123c07f83890ef2 0x7bc04d880e893f))) (q (q (w 0x2c00185888943 0x12ee45683ca8953 0x124624884850d75 0x130633680730c89) (w 0x218a0e6c4110399 0x45c2f6441182fa 0xfe40b481aa8987 0xc5617f83148357)) (q (w 0xb0a263c20f1219 0x5bc27240e981d2 0x129c22c85c28587 0x13960b888d48993) (w 0x13c60b786831149 0x1c62279c6f70cc9 0x1bfc37d450387d6 0x106c48545058eb6)))))) (q (q (q (q (q (w 0x147e20d86c28a17 0x1036191840d0641 0x53e0a6814f0465 0x1e4a290c5930781) (w 0xd1c17545318852 0x6ae0fc81aa85d7 0x12fa2a5c3411171 0x786134824303c2)) (q (w 0x6a2134c2090e01 0xd1407c41a986e6 0x1b8c37c881a86e7 0x16041b783ac8acb) (w 0xeb61b785650266 0x1bd22b8c423095d 0x7d427a457382f2 0xeac17641f583fa))) (q (q (w 0x3b607682b885db 0x1c8a050c0a10bc1 0xae61a2879708e2 0x8841498461034d) (w 0x75417383c0834f 0xa6c18f42218856 0x4c0048011052e 0x3d4124400985c6)) (q (w 0x3fc08084da8023 0x4e24782450ef6 0x1e72124c36b0ae1 0xee214bc58f0df2) (w 0x14c214dc41b07ee 0xb8e37c858f02d2 0xa6a173c4d30999 0x219c2e284590b22)))) (q (q (q (w 0xa941fb841b095e 0x242a1dcc3630672 0x5e420343c18846 0xf0431287370dea) (w 0x96412b863f0cd2 0xca0bcc6d10c0a 0x2f431f4033868e 0x83c30281570a16)) (q (w 0xd040198625033a 0xce12d86d102f2 0x2f632b846910c9 0x2f20bcc26b093d) (w 0xce427040bd8912 0x67423f815707d6 0x21841a2862484d7 0x12241b280bd04d6))) (q (q (w 0x1a3c31f86d10cd2 0x93412c825b04ae 0x1f12019c0330d8a 0x101c23d40bd86ca) (w 0x101e20784ec84d7 0x91a01ec1f90079 0xc143df42478412 0x10ae012854a881f)) (q (w 0xd0a0c8c1910291 0x54c0aa810708aa 0x9c41a38149046a 0x15a410d80b30322) (w 0x302083c0b7015a 0x1fec04582510856 0x195a045c033020e 0xa411e86d300e6))))) (q (q (q (q (w 0x30631280330cfa 0x41e339826d0bdd 0x55c0ec86e50da1 0x7840e881070cae) (w 0x82400386d3091e 0x18941a080330cfa 0x13fc2e281210182 0x1b7c2a085cd0a1a)) (q (w 0x30411185330a76 0x1a3c10480910386 0xd04019867d0116 0xeac10b84728117) (w 0x70c19f8624820f 0x135417d408b8116 0x19f431280c102ab 0x646019808b0d8a))) (q (q (w 0x78a0ecc423102d 0x93c33441e3890e 0xd8c1fe821b83b2 0x1c8a17dc4d50da2) (w 0x12243e682fd068a 0xd8c04882fb0d1e 0xce40ff84d50da2 0xbf41a2832c85f7)) (q (w 0xe4c1c281ff0f9a 0xd8c19c85650b02 0x1b2c07688868687 0x1a3c36985110836) (w 0x122424288fd0fda 0x2441a1845d08b6 0x19f426a86d106c6 0xbec32b83390066)))) (q (q (q (w 0x1bbc04586c50322 0xcc0a8867c81db 0x1b1407686250182 0x3b406284eb0116) (w 0x20ea045c0330116 0x13c2b440c589ca 0x1d4408480d301e6 0x181406883d90eae)) (q (w 0x137c06284f4809f 0x22c19c8378818b 0x3b61ef84ae81a7 0x13a079c3630eb5) (w 0xe141e3404f8116 0x3cc2e485870726 0x764334824f0d1e 0xd8c06981ff08d2))) (q (q (w 0x1b42027c04f0cae 0x22c1bc804f0ed6 0x5c0b18836809f 0xa943d788e3058e) (w 0x14d43dd86cb07d6 0x28c35b86a30c06 0x204a00bc0330cfa 0x143400b86570f1a)) (q (w 0x20e429c86e709fe 0x1a3c3da853b0dfa 0x189405180c104a6 0x34c019867d009e) (w 0x5e26a808b06f2 0x19f4060815106f1 0x189400b86d10066 0x1b1200bc08b009e))))))) (q (q (q (q (q (q (w 0x19f40a8804f8dee 0xdec31f408b8066 0x22c27540d38d8a 0x7a42c087a28117) (w 0x26c00b83570676 0x18fc09980330cfa 0x34a027c04f0116 0xcc33e809b0146)) (q (w 0x17242ca84c88117 0xcc0aa867c81a7 0x94431f40f3809e 0x1fec06480e50266) (w 0x156428285070d1e 0xcc33e84d50da2 0x556027801706ae 0xd5c0ff81c10725))) (q (q (w 0x168c2e48587002e 0x22c36884d30da6 0x13c00b835702aa 0x13e19f80f30d8a) (w 0x1892045c33708f9 0x2252079c04f0ed6 0x4a4398415583fe 0x5540ff834d071e)) (q (w 0x18941bf83d5068e 0x64600b84a5009e 0x5544358129071d 0xd1c00b837507aa) (w 0xb0c0eb86ca82ab 0xcc33e81550d8a 0x17142c8804f0c4a 0xd5c3348423095e)))) (q (q (q (w 0x5561278191002e 0xc4414f83230d89 0x1c232829b05fa 0xcc33e801706ae) (w 0x4b448841918122 0x1fa418d818501f6 0x1d6c0ff85c90b0e 0x55434785050122)) (q (w 0x1894019867d06ae 0x219a0c2c017009e 0x61436241c18672 0xfdc0c883b30382) (w 0x1e0c2c885050912 0x172c29e82090836 0x1a3c3ad85c50d96 0x19f400b835702aa))) (q (q (w 0x13c31283450066 0x13c0eb862482ab 0x3cc368415582aa 0xd14401415582aa) (w 0xd5c28280910ffe 0x3cc368868f002e 0x13c31280330cfa 0x13e02786250386)) (q (w 0x3cc36884690435 0xd5c0aa8657009e 0x9741bf404f802e 0x12940ec86690386) (w 0x10c4368801706ae 0x5561f5847e81e7 0xce407640f381e6 0xd5c019867d0d8a))))) (q (q (q (q (w 0x1b4420d804f002e 0x10c407981570386 0x5e02780c1068a 0x128a019c0c3058d) (w 0x4a4008404f8912 0x854138823a8023 0x19c01b80350a6e 0x1cc2033c07100de)) (q (w 0x1be01c80350682 0xcd430683850fe1 0x8e4238826704ee 0x1ed429985cd046e) (w 0x1c01c8037006a 0x15dc03384c70bd2 0x34005800300de 0x9dc014860c80df))) (q (q (w 0xdc01a806f0472 0xae42ee406f898e 0x182401c803700de 0x156c13b808280df) (w 0x14cc2e682e880e3 0x123c00380390f6a 0x8e4133823708e2 0x3400580030aee)) (q (w 0xdc26385e900ce 0xe415c4035806a 0xd42ee8037806e 0xdc01484a8806b) (w 0x38c263800d006a 0xc005807100de 0xd7c18a4003801a 0x3639c80168017)))) (q (q (q (w 0x5a01ac3d303fd 0xf4c21f40378752 0x19e1e9819a8073 0x5a037c403002d) (w 0x65400b407187fe 0x3060cb80168107 0x5a061c6ad002d 0x1a4400b40ed8332)) (q (w 0x55e455801681e7 0x5a0c2c7b1002d 0x16e400b4127824e 0x1ae03580168323) (w 0x54a0cac8e9002d 0x56400b415387a6 0x1d603a801682b3 0x5a0cbc3e7002d))) (q (q (w 0x1d8c00b4199863a 0x7061e981ea8337 0x5a022c045002d 0xa6400b41c38e3a) (w 0x7fe1c6801683d7 0x5a10dc7bd002d 0xf4c4164017920e 0x8ee1e9826a846f)) (q (w 0x612135c09b1139 0x138c1cb418588ee 0x1c41e642998712 0x34407a429b806e) (w 0xc03b40f58432 0x866001827280ef 0xb7a139c00305a5 0xc16e42b98006)))))) (q (q (q (q (q (w 0x3b600180ec85a7 0xaca16ec0031109 0xc17b42b38006 0xba6001846c85bf) (w 0x9fa00fc003003d 0xc084427f8006 0xbde00189148213 0x9a057c003015d)) (q (w 0xc2b940278006 0x1e8c3f185ee8007 0xbf63fe823285f7 0x3e2188c2190515) (w 0x83c05a431580a2 0x1224126803a816b 0xc761a280f28637 0x89a19ac8c910b5))) (q (q (w 0xcd40ca434389ce 0x12342044335868a 0x3bc3a8435f868a 0x1c62077c1090326) (w 0x8ac038437580de 0xd1409543798e6e 0x1f741a1412b86be 0xdee03887188687)) (q (w 0x106c1fc816d034d 0xe3626188f286ff 0x1e221cbc3670739 0xf5a16ac30705aa) (w 0x67a183c2f105ea 0x1c18383db08c2 0x7020cfc2f505e2 0x9dc23e823308d6)))) (q (q (q (w 0x1c0c32743a989a6 0x135413185350cc2 0x9a413186608757 0x88a12ac2550d0e) (w 0x95431b810d821a 0x4341d5863684ab 0xe4c34c82550d66 0xa7c0bb410d85e6)) (q (w 0xbc429d84ff0a96 0x5de179839306ae 0x43410482530075 0xb12086c6bb02ee) (w 0x1014327844d0342 0xc1c1ed83a10d66 0xbd4178847907d6 0x1aec26a80070682))) (q (q (w 0x160c28d857f0de6 0x436086858509f6 0x17f20bbc3a1114d 0x1bcc29e830708c2) (w 0x12416285550abe 0xfd426a86ef0c3a 0x22f20d0c2f1000e 0xbc41d083ef054a)) (q (w 0x135429a425585ea 0x1c12a86b304c7 0x43435781a10c9e 0x1bd4357410d8d76) (w 0x43435d84d50672 0x68419f861c8343 0x12143a0410d821a 0x1acc20288590d7e))))) (q (q (q (q (w 0xbd4003836304aa 0x5da0d0c33f05e6 0xfac20286b30836 0x1aba0bbc2f505e2) (w 0x5dc0d083078e32 0xea435f41a1800e 0x17341ed81bb0316 0x12416285550de6)) (q (w 0x684327833f07ea 0xbcc17a82f1000e 0x1aca0d0c61d021a 0x17c40d0425584aa) (w 0xeae25284908753 0x14f427b819f07c5 0x1c1d585d90baa 0x1afc086848507ea))) (q (q (w 0xfb4453419f8752 0x1c1d083a98836 0x43608682f505e2 0x4341d5c1d70d65) (w 0x4360d0819f0c9e 0x1afa095c0350255 0x8f432780730052 0x874095819f8c3a)) (q (w 0x8740cf412b821a 0x1aea086c76b021a 0x1acc1d0810d0752 0xbd417880070256) (w 0x4ae1dc86ae821b 0x1d61d5810d00ea 0x15fc35f85cd0921 0xd8c0cfc84709a6)))) (q (q (q (w 0x134c35f41a1894a 0x68619d81a08743 0x18740ab83750d5e 0x1d6086800700ea) (w 0x1bc03a87bb0d75 0x121443e4075821a 0x4aa1d4c2f305ea 0xfe41d486bf07aa)) (q (w 0x1c18e86b30836 0x4ae03a864f021a 0x4ae095876b0d75 0x18742f586f70d5d) (w 0x43400686b30256 0xc1a1d4c0750c9e 0xea426a86bb0342 0xc1e003812b0c3a))) (q (q (w 0x106c2f786a11085 0xc1c1f580710d66 0xbc41d484d50d76 0x187403a864f021a) (w 0x6ec1d040758256 0xbcc17a85550b9a 0x4ae20f82c2821b 0x1ba0ddc23d1041)) (q (w 0x134c006417782ee 0xac603a82b08587 0x6120f0c48f03c1 0x106c069418589a6) (w 0xbce26a800c81a7 0xc1e03a825b0ce9 0xc7e1a68351063d 0xc1c35d82f5064d)))))))) (q (q (q (q (q (q (q (w 0x227c35f42f588a2 0xbd40b3837b08ea 0xb24031806100be 0x1bda02fc2cd0596) (w 0x1aec17882c5021a 0x17c0248155060e 0x5dc23f40618682 0x1aec30e80610c9e)) (q (w 0x17e1a0805f060e 0xd5c14f88bb108d 0x1cdc207832307d6 0x19d4178805f0172) (w 0x17e1a0830500ea 0x2e400180f710c5 0xd0402f833f0c3a 0xe03a8675060a))) (q (q (w 0x1abc0ab853504a9 0x1ecc30e405f8006 0x1abc18386bb0342 0x12aa030c47b0006) (w 0x160437c806108a2 0x1abc1b18339108e 0x18618386bb0006 0xd8c19c85c1108d)) (q (w 0xc1c35d80030d5e 0x12430e406388a2 0x160c28d82c50dde 0x17c3278363108e) (w 0x1abc18386bb05e2 0x18c03083eb0006 0xce40cf405f8116 0x1aec031805f06c6)))) (q (q (q (w 0xe00186af060e 0x113202fc17f0155 0x152a030c43903e6 0xabc26a86f50352) (w 0x1882031c497092a 0x8a2031c0630ed6 0x8f40fc81651062 0x18ec2b382ef00eb)) (q (w 0x18c06c865304c2 0x22e20983e880c7 0x7e41d783450c29 0xfac12f84370cba) (w 0xf2c038847d0c5e 0x19e4216864704c2 0x125c23384a50e86 0x2ae12d84b101c6))) (q (q (w 0x96c07bc7430a69 0x2f2055c4a50156 0x8741b280290416 0x2022086c33d014e) (w 0x246a0aac337014e 0x88c113823d02ca 0x11f40aa85750a7a 0xa7c10480a70dde)) (q (w 0x7e4291864c82ab 0x18b411e84c502ca 0x1bbc130825f0c1e 0x12cc24c803b02aa) (w 0x119c25a83cf053e 0x43430841558156 0x9840b3c62b0dde 0x98c258815502ef))))) (q (q (q (q (w 0x38c03180ab0966 0x89a055c2630156 0x556051823d1062 0x67e05583c50f75) (w 0x18e20d0c0830385 0x3c0c341a98106 0xc26f4005800a 0x61e0018562801f)) (q (w 0x13e2032c00300c9 0xc27e41c38006 0x82e001854c83e7 0x22da12ac00309e9) (w 0xc06f42af8006 0x996001826481bf 0xa52164c0030db1 0xc01642958006))) (q (q (w 0xb2e00186e0805b 0x7d2009c0030025 0xc08941f58006 0xe00180c48227) (w 0x10411982670025 0xd840d9860f008e 0x1c0fc864d086e 0x150437783f50412)) (q (w 0x824003853303ca 0x4e3cd853909d2 0x56c241846b05e6 0x5340a384990076) (w 0x12c426a82610156 0x89c3768538818b 0x183c0fc8437014e 0x8f400686ef07ea)))) (q (q (q (w 0x2ac104815b018a 0x135413084990076 0x31c07340c58962 0x1bbc3098049067a) (w 0x184a063c62d014e 0x31c11e80e78dde 0x29c113853b0a1a 0x11ac06282610c5a)) (q (w 0x126401d820902b6 0x5dc055814d09aa 0x31a062c4b109aa 0x6bc0c5818d0026) (w 0x13a429d850d0092 0x82411e82250a72 0x1c9430740138146 0x99c29e8227014e))) (q (q (w 0x10dc45486a50b66 0x31e10485cd03f2 0x39a0a3c6ef0c1d 0x29c1138533018e) (w 0x59c1048013028e 0x56c241846b04c2 0x135424c803b0156 0xf2403883eb0962)) (q (w 0x67c23380c5004e 0xeba002c0ab000a 0x1bbc30a4013886e 0xfac03881f90026) (w 0x191c130862f08f6 0x129400287430cba 0xa42e740058962 0x1612f80048027)))))) (q (q (q (q (q (w 0x38c00280630cf1 0x61a002c26304b6 0x144c2f740278a9e 0x26c03a40638c9a) (w 0x8f40fc806280eb 0xdac05d406382ca 0x2ee194884c8157 0x31608081030595)) (q (w 0x208a063c4850705 0x1b1a080c7710e4e 0x1994310825b0782 0x1bbc12c863b04ae) (w 0x2d4176855a829b 0x17c0bf830f080a 0x17c13f86c880bf 0x2e4431405f82fe))) (q (q (w 0x2d40be82ea816b 0x2d602f80b905ee 0x19b41b784290669 0x96c12b86430daa) (w 0x17c36486cf04b2 0xf04314405f816a 0x95c336405f80be 0x2004159405f80be)) (q (w 0x17c32140b58432 0x17e12c825b0daa 0x1f520b3c16f034d 0x28c2d0845d0bee) (w 0x113a0bbc33b06c6 0x20c0a4417d8b52 0x59e2148166833f 0x22020d7c2010211)))) (q (q (q (w 0xd1407a41b3849a 0x6e416f40f581de 0xd1446c40f581ea 0x7e00f813d01ea) (w 0x1592012c02505b9 0x11dc07c420186de 0x3bc117822d0516 0x3d400f81bd038a)) (q (w 0x71207ac725003f 0x864141805108ee 0x7c3cb40f581ea 0x34418a80b481f3) (w 0x3d407c81930212 0x6bc077401f803e 0x8c43c88076816b 0x3e40c9801f019e))) (q (q (w 0x1440dc8310819f 0xdcc07c80b5003e 0x8e200fc0cf016a 0x7c0da80510432) (w 0x9cc1c08008803f 0xdca004c2b905a6 0x3443a8801f0212 0x146104813a803f)) (q (w 0x5a05ac48511fd 0x3fc12a4017841e 0x149c02740cf8206 0x134042832081df) (w 0x1bdc0868664809b 0x216130862d0982 0x16d207ac3b90cc9 0x3cc33382c10836))))) (q (q (q (q (w 0x14f439b83eb0456 0x19b41b581ef0b96 0x2441a3801f09a6 0x2cc31680b90cba) (w 0x3e626a866a8173 0x103c094834f071d 0xd1c01a87130e62 0x3e405c84b90332)) (q (w 0x2e41ea866c8173 0x40e1ab840e8173 0x184c37a80b90c25 0x126c38d80388173) (w 0x9dc17384cf08d6 0x3e405c80f48213 0xefc3a040f581ce 0xd419c83450277))) (q (q (w 0x12141b18475086e 0x199c18e84d30cda 0x2e4332861301ea 0x199205cc0e701f2) (w 0x197411e86f70b9e 0x98431680b904b6 0x14d432284a501f2 0x212073c4a501f2)) (q (w 0x3e405c80d9033a 0xd043324085894a 0x39c33380b90bd6 0x191425280f908fa) (w 0x2740a24085810a 0x96c32e40e786ca 0x5443324085810a 0x19ac32e823d0dee)))) (q (q (q (w 0x197a07ac0b9010a 0x13cc425824d10c2 0x21433580b901ea 0x3d429a864481eb) (w 0x199c1dc84f281eb 0x3d6042866b01ea 0x197407cc02902a1 0x516042866b0172)) (q (w 0x19ac05c885d1095 0x17242c38145010a 0x19b424283630956 0x21433580f509a6) (w 0x121401a8462828b 0x19ac07a84d30cda 0xff43e94193810a 0x1c40cd8645053e))) (q (q (w 0x173428d8193024e 0x199c2bf85830826 0xcfc28587a31216 0x2e4316836b0266) (w 0x51433280850cd6 0x103401283c28327 0xb841a9831f069e 0x1cc444a80d7071e)) (q (w 0xd41a083050e32 0x66e07a84d306f6 0x7c40ad843703fd 0x151c0d388730c8a) (w 0x199c20d83f706fe 0x19b401484850336 0x197405c80f509a6 0x514332819304b2))))))) (q (q (q (q (q (q (w 0xea042c0850cd6 0x207404140b98ff6 0x115c11940f58316 0xb9416341458436) (w 0x66e1b587c48327 0x107c0d3c5bd0c99 0x107c0fc8840835f 0x6e60fd844e836b)) (q (w 0xc4a0dec1950cb1 0x7cc195422586b2 0x8be1a4839a845b 0xe72118c387115d) (w 0x9c156422f845e 0x10dc0934027851e 0x171c27d83f7088a 0x190a139c41b0062))) (q (q (w 0x212139c2730ca2 0x18bc319827f84be 0x9cc32084d502ae 0xace20f827e855b) (w 0xab432186ef00e5 0x18f4139864109aa 0xab61dc863a84e7 0x3bc1ba42b98c7a)) (q (w 0x99c107814481df 0x1b942df86f301de 0x227c32140ef8912 0x18f415c884b01de) (w 0x3be139825b0c82 0xfa42d383050b35 0x1a409e801084e7 0x1a644781988023)))) (q (q (q (w 0x1d0c1dc8679003e 0x4f633d847d08fe 0xadc064829f01d1 0xc1444a832f1172) (w 0xd5c19f83850722 0x146c01988e681d3 0xe6c2c5858309de 0x8ca019c049067e)) (q (w 0x2bc01282b98182 0xc1439d88b904ce 0x4c409b8303020a 0x191c02480e90066) (w 0xd5c01483f7032a 0xd6c1b5862f06ce 0xee433c827301be 0x19c42f3841b090a))) (q (q (w 0x4f430a84d30d02 0x212019c67b0e86 0x11ac05d40df849e 0x2ee26987550212) (w 0x22a2074c4d3001a 0x702074c0e90866 0x12aa082c493033a 0xe1413b84cd0906)) (q (w 0x41433f83630726 0xcdc26983410cf2 0x16c42c385a90df2 0x24aa074c2c301d2) (w 0x19ec02483fd066e 0x106c227410581d2 0x19e407389228213 0xff4084867f0682))))) (q (q (q (q (w 0x414074867b0092 0x216c159867e81d3 0x1bdc33c41058772 0x55c2d4858f020a) (w 0x4f626985350cf6 0xacc22484330175 0xfb409e81090cfe 0x191c29a81570cf6)) (q (w 0x248a05dc4d301d2 0x19fc2ca86fd09da 0x3a649383b9020a 0xee407384410cfd) (w 0x21402483410cf2 0x3a40ab864703f2 0xaa2073c0bb09a6 0x1be41a086790e1a))) (q (q (w 0x19fc19b819b0b02 0x191c0fc808504be 0x19ec05d84d30a6a 0x97431740e981ce) (w 0x191c0fc808501d2 0x2ec073867b0a6a 0x185205dc12109a6 0x129a05dc0bb0be2)) (q (w 0x21dc07240e786c6 0x396099809d017a 0x36e19e80db10ad 0x2254092875d071d) (w 0x221c06b820502a6 0x52410a871901e6 0x1bdc01982710ff6 0x2ba06bc3410176)))) (q (q (q (w 0xd5c1a9804d020e 0xe140948741071e 0x11d421b88950e62 0x1bdc01980f3006a) (w 0xc1406b866f091e 0x36405d86810682 0x3cc01940af867e 0x3dc43080b88067)) (q (w 0x394323867b0192 0xa419f85cf111a 0x2bc33c80bb0d02 0x2e4128862e8173) (w 0xdb421e88a88193 0x149437c85870b56 0xcfc0d885230a52 0xd8c24283fd0092))) (q (q (w 0x39620b82ce81af 0x212064c0c90075 0x98433f40e984ba 0x41605c823e81ef) (w 0x10f41c381f51151 0xdb42538393082e 0x4c437c85830b56 0x17bc17d85570a36)) (q (w 0x392083c363067e 0x21c1b684a710be 0x146c2e686f90b06 0xd8c24785550aae) (w 0xb2c0c680d6824b 0x254253841703ea 0xe1c1c486e30df2 0xcfc23a84370e82)))))) (q (q (q (q (q (w 0xa34072409586c6 0x16042d4885f07d2 0xb1c15082a7012a 0x11d421b8741024a) (w 0x19ec08382b703d6 0xff408283630772 0xcfc33885e70092 0x123c05786790052)) (q (w 0x25605d86810192 0x1aa06bc42301d1 0xfa4035c1a90106 0xee433d80d70b52) (w 0x2e431780950c8e 0x19e405d868101b2 0x35c25386f9015e 0x18bc057867906c6))) (q (q (w 0x1a04064848f0172 0x2e431780f70176 0x18543a186ee812b 0xee433c40af812a) (w 0x185400686f50cf6 0x19ea006c0af012a 0xd1c33c831d0772 0x25430a800d0066)) (q (w 0xd8c09d400d815e 0x2bc019c4850672 0xd1421b8475006a 0x185405d8681001a) (w 0x237433c40af812a 0x18540068035015e 0x634470400d812a 0x1cfc0134095874e)))) (q (q (q (w 0x1fc00c807d0212 0x154414882bf058a 0x212200cc20b04aa 0x11417e402786ce) (w 0x188a022c1a10106 0x1734022407d8772 0x35c08e84a70b7e 0x1214310836300fa)) (q (w 0x22c14d4045800e 0xc640ad829f07a2 0x10144438337016a 0x17142b7830f0ace) (w 0x121425585c709f6 0x1e9c311407d86c6 0x12ac2e2856f00fa 0xd8c18784850ace))) (q (q (w 0x1f4022860e80fb 0x8c14d4045861e 0x714211811d0322 0x14d412b8287010a) (w 0x188c187817f080a 0x11602286150772 0x6ba03ec17b0109 0x1fe0b483fb03f2)) (q (w 0x21b2057c8690f05 0x64c10540b98846 0xa441368551008e 0x113c0ee8444808f) (w 0x4ac37482688177 0xe6c1ae81388193 0x70c16782550a32 0x1884159805281cb))))) (q (q (q (q (w 0x55c31184370682 0x3de26a843104c6 0x1ce07b80730c51 0x7043f9842f0c51) (w 0x7e437b86110ace 0x185c042860f02ca 0x94c12f82610c2a 0x19a07bc61104b6)) (q (w 0x1407b406783da 0x1cc23e891d0c46 0x2464280827e81ef 0x1cc17986230c22) (w 0x113a039c4d501ee 0x11e2ae81fd008e 0x7da07bc48b109d 0x95c04240438086))) (q (q (w 0x41e0e78188820b 0x732042c2030109 0x21dc4734125839e 0x1cc313413b8f46) (w 0x18a400f865a827b 0x5ee04d831682a7 0x40c242873d0281 0x1354320830f05a2)) (q (w 0x40e1ea86430dea 0x9c40cb80cb01bd 0x2b42cf80090c62 0x106c0818091016e) (w 0x1bd432184d50c82 0x5b418782d107aa 0xe62056c2ad0013 0x15140078213022e)))) (q (q (q (w 0x17ec36484d904ca 0xa8c05d81fd0332 0x173427d85870212 0x17241b58097014e) (w 0x1e4c05685bf0b8e 0xef441d847d09a6 0x114c2b5801b0762 0xfac20d83bb074a)) (q (w 0x1004083400f88fe 0x3b41408289029e 0x7c082820f10c6 0x14fc12040ad88fa) (w 0x54c04b80ab09ae 0x36400785e30c56 0x2b400684d3003e 0x6c1d883bd08fa))) (q (q (w 0xeec1d284610ad6 0x3e23f83eb0836 0x94417482810571 0x3a00dc0ed0096) (w 0x9242b0400f8e52 0x3ec06f804b0036 0x3b406080cd0286 0xec10a81490ff6)) (q (w 0x11f426984a50dba 0x12e06f803a8037 0x3c230859f123e 0x171429e85910776) (w 0x2b4006801b0b96 0x106c1d8847f07d6 0x1b942c985c2801f 0x1c142b0401b8836))))))))) (q (q (q (q (q (q (q (q (w 0x183a055c1750302 0x56c05c801f0052 0x5fc006820900fa 0x190c055803b091e) (w 0x190203ec40510b2 0x1f6202807d0f76 0x113421181db0591 0x10dc1f8811d0d4a)) (q (w 0xa7c06d40ab890a 0x2ac0f5829b056e 0x161c3d1885f0262 0x173428d856f09f6) (w 0x17142e385c90c1e 0xd8c2d181d70b7e 0x1f40ce85df061e 0x18ec20288590c86))) (q (q (w 0x98c320407d921e 0x16641f4407d80fa 0x85444f8643028a 0xee431d812704e2) (w 0x3bc318863d0836 0x94c32040ab80fa 0x1f407786310156 0x1f42fa862a80fb)) (q (w 0x2b638c863a8157 0xc7430780710156 0x18ac2fa860e8157 0xd5c3a040b780fa) (w 0xc143988385009a 0xd419f83410e26 0x10dc3078007043a 0x2ac05b863b0c86)))) (q (q (q (w 0x18ea026c643090a 0x13426986f702a2 0x1f4315860f047a 0xe3a05bc35f009b) (w 0xcc4199830b0022 0xd4065c0d10183 0x2dc068c345019b 0x13603e80ab009a)) (q (w 0x18f4055c23d06fd 0x183c03e862b009a 0x241f0863a816f 0x16b43218485016e) (w 0x13431e807d0c56 0x241ea82ac8013 0x183a004c04d0c7a 0x13431e80090156))) (q (q (w 0x5f2004c07d0c56 0x41421181f905c6 0x18ac1fc8009001a 0x225431d404d80fa) (w 0x79c1c28035023a 0x1f431581f9090a 0x2400681050846 0x2dc2698642816f)) (q (w 0x1bdc073863a816f 0x113c2d486f90636 0x7e421183f3016e 0x18ac004800d020a) (w 0x13ec42040b780fa 0xd8c25780db8b8e 0x1f431580ed83f2 0x2400681050846))))) (q (q (q (q (w 0x18f405b8071015a 0x13543204009809a 0x5540a3404d8012 0x594129803b0412) (w 0x96c13f800d03f2 0x190403e862b009a 0x1bdc31d40098012 0x15f2004c04d0012)) (q (w 0x11bc01d404d83e6 0x108c06d824880fb 0x17c32d80ad83f2 0x96c36a405f820a) (w 0x964004405f80be 0x16a02fc05f016f 0xd0a02dc1f902ca 0x3a06dc36f014e))) (q (q (w 0x171404885910576 0xd1c1b584af0686 0x8f431480db0d92 0xfe40b6841b06fe) (w 0x3ca077c05f0d02 0xde431441038456 0x1a04053809b0d92 0x41e07786cf00be)) (q (w 0x42628282290095 0xc72065c3450195 0x42411e862901a2 0x12bc2e5853d020e) (w 0x1b3c02f8681033a 0x1942a440d181de 0x77c08b807b04de 0x91c122810f0222)))) (q (q (q (w 0x1fcc0b5815d018a 0x41c2a0853d0a2a 0x12243ad85bf0b96 0x182c06f803b0412) (w 0x108c02f86810d56 0xdac06884170842 0x17c03a868080cb 0x1b5426a827f0f5a)) (q (w 0x108c420406580ca 0x171c27d80d183f2 0x1b74128803a81df 0x98436a842301de) (w 0x196032800901d2 0x2e610484890171 0x196a083c2530d25 0x41a084c06504c6))) (q (q (w 0x196c0ab868100a2 0x1294032805f073e 0x26c13f81090d9e 0x17c34082610012) (w 0x12941cf847d0f42 0x4261288008820f 0x44603283dd0cb5 0x35c1c580bb0099)) (q (w 0x1ac004813107e2 0x66c39f885f0726 0x78c36785810b52 0xd8c05183b90aca) (w 0x17c340860b0d92 0x18a419f81070daa 0x444032865b003e 0x4dc46980ea809b)))))) (q (q (q (q (q (w 0x196074800880bf 0xfcc21b86ed0b8d 0x454128808c80d7 0x1d1c01180550102) (w 0x2cc09f886b01f6 0x22011c0b3064a 0xd3c37c802303de 0x4441e838f0ba2)) (q (w 0x3cc01a8895070a 0x1a400f804d090a 0x1cda008c719003e 0x244007402380d2) (w 0x5b42dd81830fe6 0x3e026841b07f2 0x3c36180cd01e5 0x3e00f80110ca6))) (q (q (w 0x96403582490011 0x7e406386c301e6 0x34082801f0ca6 0x3e0268011001e) (w 0x171c27d80d101bd 0x194c07986c30062 0x44007803b019a 0x3e1a2801f009a)) (q (w 0x10c4007801f0cb1 0x23ec3774011868e 0x4600780110063 0x1b32018c00f0061) (w 0xc41a3800f0206 0x3e01883470862 0xc4008819d0045 0x302007c00f0762)))) (q (q (q (w 0xd406c81d70886 0x4621886cd063a 0xd421b84750065 0x8e0078011009a) (w 0x15740f781390e7d 0xa4437c851b0b0e 0x145c2d485ab0b62 0x1514105844d0aa2)) (q (w 0x1c3a08389070e 0x108420b8105001a 0xce41b184850846 0xc443884a68063) (w 0xdda018c363090a 0x146c27d83b7008e 0x17142e38389070e 0xd8c24284a71196))) (q (q (w 0x236c00c40338672 0x173428d85870532 0x12142df85c50b92 0x168c2e384fb0842) (w 0x108c082800d000e 0xc421d84350066 0x1a7c2bd86550672 0x8c18e81950bfe)) (q (w 0x441b180d9009a 0x14a008c345001e 0x14040de8019886e 0xee4082841f068a) (w 0xafc15b80ca8047 0x155c1fc82a50672 0x181c35386590562 0x3c0088023001a))))) (q (q (q (q (w 0x3a011c01f009a 0x3e00880230772 0x3a008c1db088d 0xd8c257400f8ed6) (w 0xc62f8800e8047 0x96400488cd0c22 0x196408284230672 0x3c308403384b6)) (q (w 0x194c1a0890b0242 0x108c12c80090066 0xce082825b0cb2 0x194a023c12d0f45) (w 0x14e32c86550772 0x90c12281c7019d 0x9ac0f0802c80ab 0x74a016c209000e))) (q (q (w 0x8340af814b0346 0x1a60b483a50392 0x22035c09b0451 0x20604d800984c2) (w 0x4d402d841901c9 0x13ec0bc81e1089e 0x15042e685870a5e 0x1fcc299853b0a72)) (q (w 0x7e40b280070412 0xd9419c8075014e 0x3e1ea800e811b 0x1042059c20f0435) (w 0xcf405040bf817e 0x1ae11e806a8143 0x89205ec33b0179 0x11d404a40c185fe)))) (q (q (q (w 0x31e24e804c812b 0x132065c4d30099 0x9f402640cd89a2 0x35e13b804c819f) (w 0x13206cc2790099 0x133c02640e584f6 0x3ae265804c81d3 0xe3a026c4cd0099)) (q (w 0x42c1be40f38972 0x8d4194804c81f7 0xcc409480f28207 0x41e099813a81e7) (w 0x160c41d85450735 0x141c28483690b1e 0x4cc0dd840b0276 0x1240b683f90136))) (q (q (w 0x9240d9410b867e 0x33c0754111809e 0x10cc21b8115818e 0x4a61b581d88243) (w 0x132075c0d701d5 0x36403b404d81ae 0x16443c0407781ca 0x172c2e2853d01b3)) (q (w 0x36636f80d881cb 0x1b1a098c0cb0ddd 0x4941194137801e 0x4fe1f581a6824b) (w 0x1bbc0ca83e90195 0x13ec4858623068a 0x1b0c1b784ad0b8e 0x122405b81050846))))))) (q (q (q (q (q (q (w 0x96c366824d0d1a 0x3c1e086228287 0x96c36680b70286 0x2b432a4143820a) (w 0x96c36681050286 0x23432a40ad816e 0x19ec34f85ff003e 0xca43a8408d815a)) (q (w 0x11f40ab80390287 0x8f437786228073 0x2b433d80390caa 0x188c09983948073) (w 0xe40f485810dde 0xe141ab847d066e 0x143c075804d096e 0x2b433d8009014e))) (q (q (w 0xa6401686228073 0x17443778541026a 0x7a429985070b02 0x29c00382230132) (w 0x123c056867b0412 0xb61b2847d066e 0xa4311808d04fd 0x11ec1f580ad005a)) (q (w 0x94c3468009005b 0x1bdc36140398072 0x3ea01cc039011b 0x2417082d70dee) (w 0xe601c8495096e 0x1934040c0811065 0x8f413f874f03f2 0x2b433d86ef0c46)))) (q (q (q (w 0x50c11b40998caa 0xb423e804d01d6 0x2412984b50d1a 0x23404c81570072) (w 0xa4311402d89aa 0x23600f86228073 0x26601689030d99 0xd8c05781090d19)) (q (w 0x19ec3a7802d0d9a 0x4fa057c065015a 0x108c311847b03f2 0xb4366800f0196) (w 0x2b433d874f0caa 0x2be05786c300ca 0xb436681510119 0x23605780ad0cf6))) (q (q (w 0x4240f882d90d19 0x2be01686cd0516 0x1b0c07dc0cb0ded 0x3bc04c408d811a) (w 0x195401686cd011a 0x56438c40ef80ca 0x54427d86c307d2 0x7c04c86230b8e)) (q (w 0xb436680650846 0x67404680ad0cf6 0x3b4361408d81de 0x8f4311800f0846) (w 0xb436680650caa 0x26604680ad0cf6 0x12f40578581008d 0x179419f83f106c6))))) (q (q (q (q (w 0x3ec21181570d86 0x7c06b86230196 0xb436680ad0cf6 0xe2023c09900ca) (w 0x23404c8047003e 0x37c3464039815a 0x15e4097838a808f 0xc0420e839d0726)) (q (w 0x78c3e686f10b02 0x29c19c84890402 0x3c06f86c30d1a 0x19ec0ec869f0bfe) (w 0x1b3401c836b015a 0x23632a83fd005a 0x4cc04d823d0275 0x2b433d808d0c46))) (q (q (w 0xb4366803906d6 0xc0c454408d8caa 0xa6409a82a1034a 0x2c18c8285016a) (w 0x3c36180a70672 0x1a7c2ff81bb0c46 0x121432a836b000e 0x172c27785bf0b9a)) (q (w 0x171c27d85c50ade 0x2340f785c90b0e 0xb436680ad0cf6 0x11a005c01f0072) (w 0x108c2c086f90eb6 0x188c099890b0f46 0x1b3401c836b0016 0xb61fb800b805a)))) (q (q (q (w 0x45406781250495 0x25c0444039818e 0xfe420d80da808f 0x72c02a408982da) (w 0x150c296824300b6 0x107c0b480d90526 0x236377807280ab 0x196400780230ca5)) (q (w 0x26644787ba8047 0x107c004801f0045 0x2c45285910b8a 0x26600f80988047) (w 0x92404c87ab026d 0x164437e85c50046 0x3400588a50b2a 0x223c06584808047))) (q (q (w 0xca011c023033a 0x8ea011c023003e 0x8e011819d0196 0x94c04d80510075) (w 0x2c00480730133 0x1052056c00d0046 0x1b7402886270146 0x16442e281090076)) (q (w 0x34065841f114a 0x52409080f4815f 0x189c04d80510076 0x164437985c50492) (w 0x32c1f688a50b1a 0x1c01180ad015e 0x22028c00b001a 0x14401186110132)))))) (q (q (q (q (q (w 0xea04cc00d0016 0x31e36e80af8212 0x171404c86590492 0x14420f88a50b22) (w 0x189a028c00b001a 0x84401d4099818e 0x26411e84f10356 0x165c2c8852b0b8a)) (q (w 0x189a04cc41f114a 0x14f42e2806b0492 0x26445285970b22 0x2c0068051015a) (w 0x1ae12d80518046 0x189c1dc86f70299 0x6dc05888628133 0x2fc26e8891002a))) (q (q (w 0x142c44486c701ae 0x2dc019809908f6 0x67411d40158196 0x8c028806b002a) (w 0x1bba00ac0cb0016 0x1bdc3294023819a 0x240ab8611080e 0x54066841f0046)) (q (w 0x146005800d02de 0x1ae00a80cb02ad 0xa5204cc00f00a5 0x3840788397045e) (w 0x184404980dd013e 0x17242c885870132 0x1b7405c859f0b8a 0x196420f81090076)))) (q (q (q (w 0x340b7806b0bc6 0x2049c0510016 0x3f401c4001874a 0x89c087803b040e) (w 0x26c29e8515057a 0x92430885cb0266 0x32c04c841f06d6 0x144049806b0cb2)) (q (w 0xe6005800d02de 0x35c075846b0e49 0x87c2d584490866 0x107c36380c90672) (w 0x107c0fc82d903f2 0x3c084802d0076 0xe4005800d0196 0xd5402e40518012))) (q (q (w 0x6ac01e8043038e 0x1a40ea81d30442 0x14e429684e90dce 0x8f413480d90a66) (w 0x7e420f816f0c4e 0x7e41fc82d907f2 0xe40048051083e 0x2bc0058015001a)) (q (w 0x147402384d6807b 0x314089818f0236 0x170c017845f00aa 0x79427486e70356) (w 0x72c0e385330a72 0xec03e82090392 0x7540e9805904a6 0xa4c296805b00ae))))) (q (q (q (q (w 0x107c0fc83f901b2 0x2c0b78007002a 0xbe006803d0072 0x8c017823d00e5) (w 0x1b1a011c039001a 0x29c449402f8252 0xb420f802f06ca 0xbe005816f001e)) (q (w 0x39412480750c4d 0x10e1fc841f02de 0x10c11e88790c4d 0xbc20f81f907f2) (w 0x3401c803d0046 0x7c32940238016 0xcc00a8156805f 0x8a00ac0cb0046))) (q (q (w 0x96c0114039816e 0x189c444847a807b 0x4c4011814d007a 0x32c37b80390196) (w 0x8c43c80388047 0x7e400583f9083e 0x8e0328015802a 0x1eaa01cc01504fd)) (q (w 0xf63f9853b0dfa 0xec00f865902da 0x10e33f80a701be 0x2224023c0cb08f5) (w 0x1b1c02186c70c4e 0x5400580230072 0xe600a810501f6 0xe4021c3b90015)))) (q (q (q (w 0x1e407f82c880a3 0x1561338077048a 0xa2c074812d122d 0x2ec222843300aa) (w 0x3c2fd83f70a8e 0x171c27d85bf0a82 0x106c25785c90b0e 0x54042836b0016)) (q (w 0x202ac0390912 0xaf441d83bb014a 0x106c15e80970836 0x82406580548003) (w 0x194a025c0150096 0x12e028804b001e 0x1f241ce81190591 0x161c09a83930176))) (q (q (w 0x172419b83eb09f6 0x12bc23e847b0b8e 0x12c2ed80cb0836 0xdac0058015001a) (w 0x2025c0390046 0x17ec34588730176 0xeec22c800f01be 0x16a42c883e50576)) (q (w 0x22425782970b8a 0x8c1b583f90836 0x340b68039002a 0x22448c40018016) (w 0x3400080cb00ca 0x12c0058039002a 0x2c28580228003 0x5408280010072)))))))) (q (q (q (q (q (q (w 0xa8c29084ac8003 0x23ec0a6401586e2 0xe242a9820a8047 0xe6148826d0aa2) (w 0xe2025c16f07c1 0x16ac15f80c10372 0x10d427f86fd0b0e 0xce42ca85910876)) (q (w 0x1b1c152812b0c02 0xb40b7841f0d4e 0xb600580010c66 0x194c09587530f55) (w 0x1354004863302ae 0xb400680010016 0xe6071802d801a 0xe432c863306e9))) (q (q (w 0xb400680010016 0xbc0148620805b 0x2c1fb804b02ce 0x340168001090a) (w 0x21cc0148274805f 0xbc00783f702ce 0x340b788f5083e 0x2c000802d090a)) (q (w 0x107c00c8000805b 0x223405b40198016 0x65426a83450c4e 0xcc005801902ae) (w 0x660168023005a 0xd042cd824d02e5 0x107c1f485a7060a 0x401680190016)))) (q (q (q (w 0xb4019801906ea 0x2c20f844a8033 0x6fa017c001090a 0x20c14180d505f2) (w 0xbc03780b3002e 0x2c1fb83b9029a 0x5e00c802d0066 0x51413386a506e9)) (q (w 0x4242800b041e 0x4442df86f30b9a 0x640168033002e 0x364014808c802f) (w 0x6d436388fb0b56 0xfe40b4841f0a02 0x5c0058001001a 0x36401480728033))) (q (q (w 0xfe40b4841f0002 0xa403f402d8016 0x6d42d5802d0c4e 0x2c0068019001e) (w 0x8a00cc001002e 0x6400b800b0a02 0x744043826c805b 0x86401d80790202)) (q (w 0x62c448814904ce 0x189c02485ef035a 0x163c28d856d01c6 0x16a42d585cd0a56) (w 0x3c0da85a70b66 0x420f8019005a 0x5c1fc81f902d2 0xe0c00b40198016))))) (q (q (q (q (w 0x6400084850016 0x5c00f82b4802f 0x129400f80528033 0x5c13f40198032) (w 0xb600b8064803f 0x7c3638627111a 0x12fa00fc0190016 0x17c18180030022)) (q (w 0xbfc180876f071a 0x13ec1da828f0556 0x842e684ef0b22 0x17142e3817710a6) (w 0xa405185bf0b96 0x121402280e70676 0x106c00b81050002 0x2001c0070016))) (q (q (w 0x2c1fb841b00da 0x56c07286dc8023 0x440cf81ff0076 0xc310802907ee) (w 0x214082800d0836 0x6400080170016 0x76c41a4003803e 0x17c165829d01ee)) (q (w 0xaac17f8301071a 0x13ec0b88163076a 0x214c01085cd09de 0x16fc2e585c702ee) (w 0xcec01480a3000e 0x184420d800d01ce 0xcc32585e30ca6 0x6400f84850006)))) (q (q (q (w 0xcb2001c0010016 0x661a7801181e6 0x8644c80251171 0x2a00ac4270029) (w 0xf401d40258156 0x10c00f816d01be 0xb4053800b061e 0x7e00b8105001a)) (q (w 0xbe363800f0c4d 0xc8c1ab829f0281 0xe61a083050e76 0xad4016850b0015) (w 0x3c00b83750c22 0x6416a8010807b 0x401a8341060a 0x181c085403d807a))) (q (q (w 0x5b4016823d0942 0x4082800d007a 0xe2021c00b002e 0x12141b583430122) (w 0x7c021802f0836 0x3401e816d005a 0x140c0058017020a 0xbe00b827f0002)) (q (w 0xa5409180c50695 0x29404b803b002a 0x117c1d183a501be 0x6c3ee85bf0686) (w 0xdac0f7851f01a6 0x42fd802d090a 0x2c001816d07f2 0xbc082800d000e)))))) (q (q (q (q (q (w 0x5c1868017003e 0xf2000c01f005e 0x41400686a7004a 0x1a6c0078619002e) (w 0x5c13f8001003e 0x2001c17f0003 0x30c000400b87a2 0x5629a8000801f)) (q (w 0x200bc3c30001 0xa6c000401b8976 0x960388000803f 0x2016c0370001) (w 0x98c000402f85e6 0x60028000806f 0x1c62002c1651141 0xff40d34039804a))) (q (q (w 0x344211872c807b 0x1261fe81d88087 0xa40b281f90079 0x1b1c31086530846) (w 0x1842025c00d0072 0x1261b180f90092 0x104c0c282d70035 0x7e4031803d056e)) (q (w 0x189c047802902ca 0xb4032804b0092 0x32c093800d0072 0xd14012847b08fe) (w 0x6e05b802508fe 0x194c1b58029020d 0xe42b386c70c42 0x215a016c00d0036)))) (q (q (q (w 0x56c2b7801f053e 0xd940f780b50b8a 0x189c009808e807b 0xe42b3802d007a) (w 0x32c093800d0036 0x9423f833708f6 0x4e012847f068a 0xb636383c10c41)) (q (w 0x242c02280430065 0xd9408284850846 0x7e41fe800e807b 0xa7c00f80030066) (w 0x16042c286e30632 0x189c04e81330f46 0x6c0168365007a 0x11ec0658039020a))) (q (q (w 0x94009847f066e 0xbc012847f068a 0xec30f826a801f 0xdac0bd85050a0e) (w 0x108c43940138136 0xb3c08b839a8037 0x10640fd82af04aa 0xac2268061084a)) (q (w 0x11d421b823107d2 0x16042d485d1001e 0x7e00783f10aae 0x9611c821700cd) (w 0x173404a82310595 0xae00784370de6 0x10842e384fb07d1 0x9e0078485004e))))) (q (q (q (w 0x641a98021002d 0xc141a087190022 0x3c01a8011912a 0x340098064802f) (w 0x19200cc029067e 0x3400c86c7021a 0x7200cc27f002e 0x10415380a900f6)) (q (w 0x1cfc015841d0272 0x1be42c3830903de 0x169c2d485b10dc6 0x82c0c388a90a2e) (w 0x18441c483870a8a 0x4740228741082e 0x1214013833906c6 0x18642ed86270c42))) (w 0x34003827f0032 0x3c1f88437002e 0xf 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2072827),(1,12148088997),(2,10920724722355265675289),(3,98966248087596),(4,2072604),(5,129757942939812),(6,1474612),(7,102),(8,14295810175),(9,4612082365984479092761),(10,2097321),(11,1745023),(13,563017031013433389),(15,1873567269880610861),(17,116560380264532),(18,8818399449579932270695),(20,98964569792537),(22,9298113859839137783837),(24,153),(25,12148080680),(26,1630311),(27,2072745),(29,1523770),(31,92367298560028),(35,1900670),(38,140754267390078),(39,208915598368813),(48,1657381844389584941),(50,360476),(58,238715522013962265),(64,10958505421279081037849),(69,202326045352039),(80,1531274456545304581),(91,1482780),(94,193519750979609),(101,2105470),(104,202318528487465),(107,1564798),(117,140754267521150),(129,9445858984955896807550),(130,1482796),(132,1531932),(134,572003885477240857),(142,572025879401390165),(143,9298208468419345621017),(148,563007131046191133),(154,1585317652275109905),(158,10201563160),(166,140751716917332),(170,25691629246889055574327321),(220,1657384043479932945),(241,562999987106652180),(256,15385147555811403472916),(278,38084668604584081062232070),(326,202317052108841),(334,415961757322706005379592093700),(365,12752167065),(388,12544200349672429494291),(470,4612082381925787050004),(471,4058752117309813530649),(637,3481969),(691,954846687443263509),(695,3449173),(707,3514721),(877,3416373),(881,3416405),(887,2097305),(891,2097365),(927,1585335794217426976),(986,11363577187812761837593),(1092,9298208420038216753177),(1125,4612235516961863991384),(1154,4612068856834864480281)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2444970 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (w 0x3c21b84850035 0x343da803a8033 0x1b1c00f86db0212 0xfc400c80090d4e) (w 0x260078029067e 0x1d401680370ca5 0x5c0068009021a 0x1c00c813d000e)) (q (w 0x1e018800f07e2 0xc240b081190539 0x232c030873f0142 0x18443298363120a) (w 0x161c2e2856f0912 0x171c27d81b90b92 0x3c21183f1009e 0x13c2e384fb01a2))) (q (q (w 0x42437b83370076 0x32c00a86ef08fa 0x260068065000e 0x1c0658015007d) (w 0x1404086c6802f 0x5940fc823d02aa 0x1bdc01d8209027a 0x1c065800d0212)) (q (w 0x1bbc004801700ca 0x194a002c0070196 0x4a004c611075a 0xcdc2b38009047a) (w 0x3437786f708fa 0x1c0658015000a 0xa34097822c8027 0x16a409a873f0726)))) (q (q (q (w 0x188410081e30b02 0x159c00480130bb6 0x1bbc23e86f7066e 0xdac00380cb002a) (w 0x26007800d000a 0x3ac08183290049 0x11f406b8015009a 0x3600780070196)) (q (w 0x34000811f0c4d 0x2400286ef0dee 0x600380cb08f6 0x108c08e4005816e) (w 0x12940008105005a 0xd4008800f000a 0x22c0054007801e 0xcc14f84fb0006))) (q (q (w 0x2f40fc83190b0a 0x22241b283af013a 0x443718023000a 0x10dc1f8833f003e) (w 0xd426a86270d4e 0x3c0038001020a 0x1bdc444814c8007 0x96c31380050013)) (q (w 0x4003800308f6 0x4a408240038062 0x54019804707d6 0x400180cb016e) (w 0x140048626800b 0x32c023825b016e 0x35c16d80030002 0x10006)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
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
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h30 h36 h48 h56 h58 h64 h91 h92 h94 h96 h100 h107 h122 h124
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u56 (R u48 (R u36 Z2028 36) 48) 56)
  have u43 := (R u107 Z2170 107)
  have u112 := (R u48 Z2435 48)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u124 (R u121 (R u107 Z3028 107) 121) 124)
  have u60 := (R u124 Z3052 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2444970 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u96 Z1213 96),Z2677,Z3928⟩,⟨(R u71 Z361 71),(R u96 (R u94 Z1636 94) 96),(R u124 (R (R Z3103 u92 92) u123 123) 124),Z4033⟩,⟨Z605,(R u57 Z2074 57),Z3427,Z605⟩,⟨Z906,(R Z2379 u112 112),Z3759,Z906⟩⟩,⟨⟨(R u65 Z64 65),(R (R Z1310 u30 30) u58 58),(R u56 Z2767 56),Z3951⟩,⟨Z455,(R u36 Z1723 36),(R u121 Z3150 121),Z4092⟩,⟨(R u71 Z740 71),(R Z2166 u122 122),Z3508,(R u71 Z740 71)⟩,⟨Z976,(R u57 Z2490 57),Z3791,Z976⟩⟩,⟨⟨(R u36 Z157 36),(R (R (R Z1419 u27 27) u32 32) u60 60),(R Z2856 u120 120),Z3978⟩,⟨Z487,(R (R u36 Z1840 36) u40 40),(R Z3234 u64 64),Z4131⟩,⟨(R u96 Z798 96),(R u124 (R u107 Z2252 107) 124),Z3589,(R u96 Z798 96)⟩,⟨(R Z1020 u92 92),(R Z2567 u58 58),Z3874,(R Z1020 u92 92)⟩⟩,⟨⟨(R u7 Z315 7),(R u96 (R u94 Z1542 94) 96),(R u57 Z2927 57),Z4006⟩,⟨Z562,(R u101 Z1901 101),Z3327,Z562⟩,⟨Z869,(R u48 Z2340 48),Z3663,Z869⟩,⟨(R u7 Z1145 7),Z2630,Z3898,(R u7 Z1145 7)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u57 Z1242 57),Z2700,Z3936⟩,⟨Z410,(R u96 (R u94 Z1648 94) 96),(R u57 Z3112 57),Z4055⟩,⟨(R Z651 u69 69),(R u121 Z2100 121),Z3434,(R Z651 u69 69)⟩,⟨Z913,(R u48 Z2392 48),Z3763,Z913⟩⟩,⟨⟨Z88,(R (R Z1314 u30 30) u58 58),Z2771,Z3959⟩,⟨Z460,(R u36 Z1728 36),(R (R (R Z3180 u30 30) u58 58) u64 64),Z4100⟩,⟨(R u71 Z749 71),(R u107 Z2203 107),Z3514,(R u71 Z749 71)⟩,⟨Z987,(R u121 Z2516 121),Z3827,Z987⟩⟩,⟨⟨(R u36 Z161 36),(R u94 Z1482 94),(R u56 (R Z2882 u40 40) 56),Z3983⟩,⟨Z493,(R u37 Z1873 37),Z3247,Z4139⟩,⟨(R u1 Z814 1),(R u37 Z2278 37),Z3611,(R u1 Z814 1)⟩,⟨Z1028,(R Z2588 u122 122),Z3878,Z1028⟩⟩,⟨⟨(R u71 Z320 71),Z1568,(R u121 Z2940 121),Z4012⟩,⟨Z571,(R u37 Z1915 37),Z3335,Z571⟩,⟨Z877,(R u48 Z2344 48),Z3703,Z877⟩,⟨(R u71 Z1167 71),(R Z2645 u123 123),Z3904,(R u71 Z1167 71)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u121 Z1270 121),(R u101 Z2742 101),Z3940⟩,⟨Z440,(R u37 (R u1 Z1672 1) 37),(R u57 Z3123 57),Z4063⟩,⟨(R Z677 u30 30),Z2126,Z3447,(R Z677 u30 30)⟩,⟨(R u91 Z945 91),(R u48 Z2439 48),Z3778,(R u91 Z945 91)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u91 Z1384 91),Z2799,Z3964⟩,⟨Z476,Z1758,Z3186,Z4115⟩,⟨(R u48 Z765 48),(R (R u107 Z2220 107) u123 123),Z3545,(R u48 Z765 48)⟩,⟨Z995,Z2541,Z3831,Z995⟩⟩,⟨⟨Z184,(R u96 (R u94 Z1529 94) 96),(R u57 Z2919 57),Z3989⟩,⟨(R u107 (R u91 Z529 91) 107),(R u101 Z1889 101),(R u96 Z3294 96),Z4160⟩,⟨(R u65 Z847 65),(R u101 Z2313 101),Z3644,(R u65 Z847 65)⟩,⟨Z1077,(R Z2593 u122 122),Z3882,Z1077⟩⟩,⟨⟨(R u71 Z328 71),(R u96 (R u91 Z1580 91) 96),(R u121 Z2944 121),Z4020⟩,⟨Z587,(R u37 (R u7 Z1971 7) 37),Z3375,Z587⟩,⟨Z884,Z2349,Z3712,Z884⟩,⟨Z1182,(R u56 (R u36 Z2653 36) 56),Z3913,Z1182⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u121 (R u91 Z1277 91) 121),(R u56 Z2757 56),Z3946⟩,⟨Z450,(R u101 (R u65 Z1698 65) 101),(R u121 Z3138 121),Z4084⟩,⟨(R u7 Z714 7),(R Z2143 u58 58),Z3472,(R u7 Z714 7)⟩,⟨(R u91 Z961 91),(R (R u48 (R Z2459 u40 40) 48) u64 64),Z3784,(R u91 Z961 91)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R u91 Z1392 91) u92 92) u123 123),(R u56 Z2813 56),Z3970⟩,⟨Z482,(R Z1791 u43 43),Z3211,Z4123⟩,⟨(R Z779 u32 32),(R u48 (R u36 Z2234 36) 48),Z3568,(R Z779 u32 32)⟩,⟨Z1002,(R Z2562 u58 58),Z3861,Z1002⟩⟩,⟨⟨Z264,(R u96 (R u94 Z1538 94) 96),(R u57 Z2923 57),Z3997⟩,⟨Z546,(R u101 Z1895 101),Z3321,Z546⟩,⟨Z859,(R u48 Z2330 48),Z3654,Z859⟩,⟨(R u7 Z1135 7),Z2616,Z3886,(R u7 Z1135 7)⟩⟩,⟨⟨Z334,(R u96 Z1588 96),(R u124 (R (R Z3099 u122 122) u123 123) 124),Z4025⟩,⟨(R Z597 u92 92),(R u101 (R u71 Z1999 71) 101),Z3386,(R Z597 u92 92)⟩,⟨Z899,Z2373,Z3753,Z899⟩,⟨(R u56 Z1195 56),(R u56 Z2660 56),Z3920,(R u56 Z1195 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u96 Z1219 96),(R u124 Z2682 124),Z3929⟩,⟨(R u71 Z362 71),(R u96 Z1641 96),Z3105,Z4051⟩,⟨Z609,(R Z2086 u43 43),Z3430,Z609⟩,⟨Z909,(R Z2381 u112 112),Z3760,Z909⟩⟩,⟨⟨(R u65 Z65 65),(R (R Z1311 u30 30) u58 58),(R u56 Z2768 56),Z3954⟩,⟨Z456,(R u36 Z1724 36),Z3155,Z4093⟩,⟨(R u71 Z742 71),(R Z2167 u122 122),Z3509,(R u71 Z742 71)⟩,⟨Z977,(R u57 Z2493 57),Z3823,Z977⟩⟩,⟨⟨Z158,(R Z1469 u30 30),(R u56 Z2866 56),Z3979⟩,⟨Z488,(R u36 Z1842 36),(R Z3235 u64 64),Z4134⟩,⟨(R u96 Z801 96),(R u107 Z2253 107),Z3593,(R u96 Z801 96)⟩,⟨(R Z1021 u92 92),Z2570,Z3875,(R Z1021 u92 92)⟩⟩,⟨⟨(R u7 Z316 7),(R u94 Z1546 94),(R u57 Z2928 57),Z4007⟩,⟨Z568,(R u101 (R Z1904 u69 69) 101),Z3328,Z568⟩,⟨Z873,(R u48 Z2341 48),Z3665,Z873⟩,⟨(R u7 Z1146 7),(R Z2641 u123 123),Z3899,(R u7 Z1146 7)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u57 Z1245 57),(R u37 Z2703 37),Z3937⟩,⟨(R u65 Z415 65),(R u96 (R Z1657 u92 92) 96),(R u57 Z3116 57),Z4056⟩,⟨Z652,(R u121 (R u107 Z2102 107) 121),Z3436,Z652⟩,⟨Z917,(R Z2408 u43 43),Z3764,Z917⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z1338 u92 92) u122 122),Z2772,Z3960⟩,⟨Z469,Z1729,(R (R (R Z3181 u30 30) u58 58) u64 64),Z4101⟩,⟨(R u71 Z751 71),(R u107 Z2205 107),Z3515,(R u71 Z751 71)⟩,⟨Z992,(R u121 Z2523 121),Z3828,Z992⟩⟩,⟨⟨Z178,Z1499,(R (R u56 (R Z2883 u40 40) 56) u64 64),Z3985⟩,⟨(R (R Z519 u27 27) u43 43),(R u37 Z1879 37),(R Z3259 u123 123),Z4153⟩,⟨Z833,Z2299,Z3613,Z833⟩,⟨Z1032,(R Z2589 u122 122),Z3879,Z1032⟩⟩,⟨⟨(R u71 Z321 71),Z1569,(R u121 Z2941 121),Z4015⟩,⟨Z572,(R u101 Z1936 101),Z3336,Z572⟩,⟨Z878,(R u48 Z2345 48),Z3707,Z878⟩,⟨(R u71 Z1172 71),Z2647,Z3907,(R u71 Z1172 71)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u121 Z1271 121),Z2753,Z3941⟩,⟨Z443,(R u37 (R u1 Z1677 1) 37),(R u121 Z3132 121),Z4064⟩,⟨(R Z678 u30 30),(R Z2138 u58 58),Z3456,(R Z678 u30 30)⟩,⟨(R u91 Z948 91),(R (R u48 (R Z2456 u40 40) 48) u64 64),Z3780,(R u91 Z948 91)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R u91 Z1389 91) u92 92) u123 123),Z2806,Z3966⟩,⟨Z479,(R Z1760 u100 100),(R u94 Z3188 94),Z4120⟩,⟨(R u48 Z771 48),(R (R u107 Z2221 107) u123 123),Z3563,(R u48 Z771 48)⟩,⟨Z996,Z2551,Z3832,Z996⟩⟩,⟨⟨(R Z189 u100 100),(R u96 (R u94 Z1530 94) 96),(R u57 Z2920 57),Z3990⟩,⟨(R u91 Z531 91),(R u101 Z1890 101),(R u124 (R u96 Z3297 96) 124),Z4161⟩,⟨(R u65 Z849 65),(R u101 Z2316 101),Z3651,(R u65 Z849 65)⟩,⟨(R Z1098 u30 30),Z2594,Z3883,(R Z1098 u30 30)⟩⟩,⟨⟨(R u71 Z330 71),(R u96 (R u91 Z1584 91) 96),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4021⟩,⟨(R Z593 u92 92),(R u37 (R u7 Z1973 7) 37),Z3382,(R Z593 u92 92)⟩,⟨Z892,Z2361,Z3713,Z892⟩,⟨(R u56 Z1186 56),(R u56 Z2654 56),Z3914,(R u56 Z1186 56)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u121 Z1279 121),(R u56 Z2764 56),Z3947⟩,⟨Z452,(R u101 (R u65 Z1703 65) 101),(R u121 Z3142 121),Z4085⟩,⟨(R u7 Z722 7),Z2148,Z3477,(R u7 Z722 7)⟩,⟨Z966,(R (R u48 (R Z2460 u40 40) 48) u64 64),Z3786,Z966⟩⟩,⟨⟨Z141,(R (R u91 Z1393 91) u123 123),(R u56 Z2815 56),Z3971⟩,⟨Z484,(R Z1814 u100 100),Z3228,Z4128⟩,⟨(R u96 Z787 96),(R u48 Z2236 48),Z3569,(R u96 Z787 96)⟩,⟨Z1003,(R Z2563 u58 58),Z3866,Z1003⟩⟩,⟨⟨Z267,(R u96 (R u94 Z1539 94) 96),(R u57 Z2924 57),Z3998⟩,⟨Z557,(R u101 Z1896 101),Z3322,Z557⟩,⟨Z864,(R u48 Z2332 48),Z3656,Z864⟩,⟨(R u7 Z1137 7),Z2619,Z3895,(R u7 Z1137 7)⟩⟩,⟨⟨(R u7 Z336 7),(R u96 Z1589 96),(R u124 (R (R (R Z3100 u92 92) u122 122) u123 123) 124),Z4028⟩,⟨(R Z598 u92 92),(R u101 (R u71 Z2000 71) 101),Z3388,(R Z598 u92 92)⟩,⟨Z903,Z2374,Z3756,Z903⟩,⟨(R u56 Z1198 56),(R u36 Z2663 36),Z3921,(R u56 Z1198 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u96 Z1225 96),(R u124 Z2688 124),Z3930⟩,⟨(R u71 Z366 71),(R u96 Z1642 96),(R u57 Z3106 57),Z4052⟩,⟨(R Z625 u5 5),(R u121 (R u107 Z2093 107) 121),Z3432,(R Z625 u5 5)⟩,⟨Z910,Z2382,Z3761,Z910⟩⟩,⟨⟨(R u65 Z70 65),(R Z1312 u58 58),(R u56 Z2769 56),Z3955⟩,⟨Z457,(R u36 Z1726 36),Z3158,Z4094⟩,⟨(R u71 Z746 71),(R Z2169 u122 122),Z3510,(R u71 Z746 71)⟩,⟨Z981,(R u57 Z2497 57),Z3824,Z981⟩⟩,⟨⟨(R u36 Z159 36),(R Z1470 u30 30),(R (R u56 (R Z2880 u40 40) 56) u64 64),Z3980⟩,⟨Z489,(R (R u36 Z1843 36) u40 40),(R Z3236 u64 64),Z4135⟩,⟨(R Z806 u112 112),(R u124 (R u107 Z2259 107) 124),Z3608,(R Z806 u112 112)⟩,⟨(R Z1022 u92 92),Z2580,Z3876,(R Z1022 u92 92)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u94 Z1551 94),(R (R u57 Z2929 57) u58 58),Z4008⟩,⟨Z569,(R u37 Z1911 37),Z3331,Z569⟩,⟨Z875,(R u48 Z2342 48),Z3666,Z875⟩,⟨(R u71 Z1161 71),(R Z2642 u123 123),Z3900,(R u71 Z1161 71)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u57 Z1253 57),(R u101 Z2729 101),Z3938⟩,⟨(R u65 Z424 65),Z1659,(R u57 Z3117 57),Z4059⟩,⟨Z665,(R u121 (R u107 Z2106 107) 121),Z3437,Z665⟩,⟨Z921,(R u107 Z2420 107),Z3775,Z921⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u91 Z1378 91),Z2784,Z3961⟩,⟨Z470,Z1737,(R (R Z3183 u30 30) u58 58),Z4102⟩,⟨Z758,(R (R u107 Z2217 107) u123 123),Z3530,Z758⟩,⟨Z993,(R u121 Z2525 121),Z3829,Z993⟩⟩,⟨⟨Z179,(R u96 (R u94 Z1527 94) 96),(R (R u56 (R Z2884 u40 40) 56) u64 64),Z3986⟩,⟨(R u91 Z522 91),(R u37 Z1880 37),(R Z3260 u123 123),Z4156⟩,⟨(R u65 Z840 65),(R u101 Z2304 101),Z3620,(R u65 Z840 65)⟩,⟨(R Z1072 u69 69),(R Z2591 u122 122),Z3880,(R Z1072 u69 69)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z1574 u27 27) u32 32),(R u121 Z2942 121),Z4016⟩,⟨Z576,(R u101 Z1937 101),Z3337,Z576⟩,⟨Z879,Z2346,Z3708,Z879⟩,⟨(R u71 Z1174 71),(R u56 Z2648 56),Z3908,(R u71 Z1174 71)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u121 (R u91 Z1274 91) 121),(R u56 Z2754 56),Z3942⟩,⟨Z444,(R u37 (R u1 Z1678 1) 37),(R u121 Z3136 121),Z4082⟩,⟨Z700,(R Z2140 u58 58),Z3458,Z700⟩,⟨(R u91 Z952 91),(R u48 (R Z2457 u40 40) 48),Z3782,(R u91 Z952 91)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R u91 Z1390 91) u92 92) u123 123),(R u56 Z2808 56),Z3967⟩,⟨Z480,(R Z1761 u100 100),(R u94 Z3193 94),Z4121⟩,⟨(R u48 Z773 48),(R (R u107 Z2222 107) u123 123),Z3564,(R u48 Z773 48)⟩,⟨Z999,Z2557,Z3833,Z999⟩⟩,⟨⟨(R Z190 u100 100),(R u94 Z1536 94),(R u57 Z2921 57),Z3993⟩,⟨(R u107 (R u91 Z535 91) 107),(R u101 Z1891 101),(R u124 (R u96 Z3303 96) 124),Z4167⟩,⟨(R u65 Z853 65),(R u101 Z2317 101),Z3652,(R u65 Z853 65)⟩,⟨(R Z1102 u30 30),Z2613,Z3884,(R Z1102 u30 30)⟩⟩,⟨⟨(R u71 Z332 71),(R u96 (R u91 Z1585 91) 96),(R u57 Z3010 57),Z4023⟩,⟨(R Z595 u92 92),(R u37 (R u7 Z1974 7) 37),Z3384,(R Z595 u92 92)⟩,⟨Z894,Z2362,Z3715,Z894⟩,⟨(R u56 Z1189 56),(R u36 Z2657 36),Z3918,(R u56 Z1189 56)⟩⟩⟩,⟨⟨⟨Z61,Z1288,(R u56 Z2765 56),Z3949⟩,⟨Z453,(R u101 (R u65 Z1704 65) 101),(R u121 Z3144 121),Z4086⟩,⟨(R u7 Z725 7),Z2158,Z3500,(R u7 Z725 7)⟩,⟨Z970,(R (R u48 (R Z2461 u40 40) 48) u64 64),Z3787,Z970⟩⟩,⟨⟨Z155,Z1408,Z2832,Z3974⟩,⟨Z485,(R u36 Z1822 36),(R Z3232 u64 64),Z4129⟩,⟨(R u96 Z790 96),(R u36 Z2238 36),Z3570,(R u96 Z790 96)⟩,⟨(R Z1017 u92 92),(R Z2565 u58 58),Z3868,(R Z1017 u92 92)⟩⟩,⟨⟨(R Z269 u5 5),(R u96 (R u94 Z1540 94) 96),(R u57 Z2925 57),Z3999⟩,⟨Z558,(R u101 Z1898 101),Z3324,Z558⟩,⟨Z866,(R u48 Z2333 48),Z3658,Z866⟩,⟨(R u7 Z1139 7),Z2623,Z3896,(R u7 Z1139 7)⟩⟩,⟨⟨(R u7 Z339 7),(R u91 Z1592 91),(R u124 (R (R (R Z3101 u92 92) u122 122) u123 123) 124),Z4029⟩,⟨Z599,Z2064,Z3390,Z599⟩,⟨Z904,(R Z2377 u112 112),Z3757,Z904⟩,⟨(R u56 Z1201 56),(R u56 (R u36 Z2666 36) 56),Z3922,(R u56 Z1201 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1235,(R (R Z2696 u100 100) u120 120),Z3935⟩,⟨(R u1 Z398 1),(R u96 (R u94 Z1647 94) 96),(R u57 Z3111 57),Z4054⟩,⟨(R Z647 u69 69),(R u121 Z2096 121),Z3433,(R Z647 u69 69)⟩,⟨Z911,(R u48 Z2385 48),Z3762,Z911⟩⟩,⟨⟨(R u65 Z71 65),(R (R Z1313 u30 30) u58 58),Z2770,Z3958⟩,⟨Z459,(R u36 Z1727 36),(R (R Z3179 u58 58) u64 64),Z4099⟩,⟨(R u71 Z748 71),(R u107 Z2200 107),Z3512,(R u71 Z748 71)⟩,⟨Z982,(R u57 Z2503 57),Z3826,Z982⟩⟩,⟨⟨(R u36 Z160 36),(R Z1472 u30 30),(R (R u56 Z2881 56) u64 64),Z3981⟩,⟨Z492,(R (R u36 Z1844 36) u40 40),Z3246,Z4138⟩,⟨Z811,(R u124 Z2265 124),Z3610,Z811⟩,⟨Z1025,Z2583,Z3877,Z1025⟩⟩,⟨⟨(R u71 Z319 71),Z1553,(R u121 Z2939 121),Z4011⟩,⟨Z570,(R u37 Z1912 37),Z3333,Z570⟩,⟨Z876,(R u48 Z2343 48),Z3670,Z876⟩,⟨(R u71 Z1165 71),(R Z2644 u123 123),Z3903,(R u71 Z1165 71)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u121 (R u91 Z1265 91) 121),(R u101 Z2740 101),Z3939⟩,⟨(R u65 Z428 65),(R u37 (R u1 Z1666 1) 37),(R u57 Z3118 57),Z4060⟩,⟨(R Z675 u30 30),Z2117,Z3439,(R Z675 u30 30)⟩,⟨(R Z943 u27 27),(R Z2432 u112 112),Z3776,(R Z943 u27 27)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u91 Z1381 91),Z2796,Z3962⟩,⟨Z473,Z1755,(R (R (R Z3184 u30 30) u58 58) u64 64),Z4114⟩,⟨(R u48 Z762 48),(R (R u107 Z2219 107) u123 123),Z3531,(R u48 Z762 48)⟩,⟨Z994,(R u121 Z2529 121),Z3830,Z994⟩⟩,⟨⟨Z181,(R u96 (R u94 Z1528 94) 96),(R (R u56 (R Z2885 u40 40) 56) u64 64),Z3988⟩,⟨(R u91 Z525 91),(R u37 (R Z1888 u5 5) 37),(R Z3262 u123 123),Z4157⟩,⟨(R u65 Z845 65),(R u101 Z2307 101),Z3635,(R u65 Z845 65)⟩,⟨Z1076,(R Z2592 u122 122),Z3881,Z1076⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z1578 u27 27) u32 32),(R u121 Z2943 121),Z4018⟩,⟨Z577,Z1958,Z3339,Z577⟩,⟨Z882,Z2348,Z3710,Z882⟩,⟨(R u71 Z1175 71),(R u36 Z2650 36),Z3912,(R u71 Z1175 71)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u121 (R u91 Z1276 91) 121),(R u56 Z2755 56),Z3944⟩,⟨Z446,(R u101 (R u65 Z1692 65) 101),(R u121 Z3137 121),Z4083⟩,⟨(R u7 Z713 7),(R Z2141 u58 58),Z3470,(R u7 Z713 7)⟩,⟨(R u91 Z958 91),(R (R u48 Z2458 48) u64 64),Z3783,(R u91 Z958 91)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R u91 Z1391 91) u92 92) u123 123),(R u56 Z2811 56),Z3969⟩,⟨Z481,Z1765,(R Z3205 u122 122),Z4122⟩,⟨(R u48 Z776 48),Z2223,Z3566,(R u48 Z776 48)⟩,⟨Z1000,Z2560,Z3854,Z1000⟩⟩,⟨⟨Z261,(R u96 (R u94 Z1537 94) 96),(R u57 Z2922 57),Z3994⟩,⟨(R u107 (R u91 Z538 91) 107),(R u101 Z1892 101),Z3319,(R u107 (R u91 Z538 91) 107)⟩,⟨(R u65 Z856 65),Z2329,Z3653,(R u65 Z856 65)⟩,⟨Z1125,Z2615,Z3885,Z1125⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u96 (R u91 Z1586 91) 96),(R u124 Z3095 124),Z4024⟩,⟨(R Z596 u92 92),(R u101 (R u71 Z1997 71) 101),Z3385,(R Z596 u92 92)⟩,⟨Z897,Z2372,Z3739,Z897⟩,⟨Z1194,(R u56 (R u36 Z2659 36) 56),Z3919,Z1194⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1302,(R u56 Z2766 56),Z3950⟩,⟨Z454,Z1712,(R u121 Z3149 121),Z4091⟩,⟨(R u71 Z736 71),(R Z2164 u122 122),Z3501,(R u71 Z736 71)⟩,⟨Z971,Z2488,Z3789,Z971⟩⟩,⟨⟨(R u36 Z156 36),(R (R (R Z1416 u27 27) u32 32) u60 60),(R Z2855 u120 120),Z3975⟩,⟨Z486,(R (R u36 Z1839 36) u40 40),(R Z3233 u64 64),Z4130⟩,⟨(R u96 Z796 96),(R u48 (R u36 Z2241 36) 48),Z3582,(R u96 Z796 96)⟩,⟨(R Z1018 u92 92),(R Z2566 u58 58),Z3873,(R Z1018 u92 92)⟩⟩,⟨⟨(R u7 Z306 7),(R u96 (R u94 Z1541 94) 96),(R u57 Z2926 57),Z4001⟩,⟨Z560,(R u101 Z1899 101),Z3325,Z560⟩,⟨Z868,Z2335,Z3660,Z868⟩,⟨(R u7 Z1143 7),Z2627,Z3897,(R u7 Z1143 7)⟩⟩,⟨⟨(R u7 Z340 7),(R u91 Z1597 91),(R u124 (R (R (R Z3102 u92 92) u122 122) u123 123) 124),Z4032⟩,⟨Z602,(R u57 Z2070 57),Z3401,Z602⟩,⟨Z905,(R Z2378 u112 112),Z3758,Z905⟩,⟨(R Z1203 u32 32),(R u124 Z2675 124),Z3927,(R Z1203 u32 32)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
