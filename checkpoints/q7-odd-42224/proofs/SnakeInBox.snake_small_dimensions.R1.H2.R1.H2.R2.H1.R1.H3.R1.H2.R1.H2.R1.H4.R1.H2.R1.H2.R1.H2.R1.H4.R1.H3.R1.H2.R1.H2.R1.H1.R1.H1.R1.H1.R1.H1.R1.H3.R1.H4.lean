import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2478241 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 12080021511) (lf 155653) (lf 155653)) (lf 125905424130211) (lf 128106595147973) (lf 7315726385)) (node (node (lf 385055) (lf 136350985551916) (lf 385055) (lf 385055)) (lf 129205167022243) (lf 46734814781461) (lf 141304224653533)) (node (node (lf 7822230218758660702340) (lf 16912449615) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 12282388627) (lf 15101305037) (lf 3326241)) (node (lf 6375612447) (lf 103916399665325) (lf 1062975421309026468) (lf 3195229))) (node (node (node (lf 4630585349) (lf 15033171975) (lf 4630585349) (lf 4630585349)) (lf 8412526040113757855876) (lf 1925315) (lf 2023635)) (node (node (lf 3288604689) (lf 13087719478) (lf 3288604689) (lf 3288604689)) (lf 130304812884133) (lf 122059885166742) (lf 17249009888)) (node (lf 6715326495144419672198) (lf 846777897163571348) (lf 53332690051161) (lf 3375413)) (node (lf 2214846489) (lf 2621488) (lf 8121032745) (lf 3359079))) (node (node (node (lf 188423) (lf 10201194520) (lf 188423) (lf 188423)) (lf 819750800901554310) (lf 13758931085) (lf 206716307046488)) (node (node (lf 1812127763) (lf 125356808634426) (lf 1812127763) (lf 1812127763)) (lf 16040583343) (lf 6376104027) (lf 3383707)) (node (lf 101715631349911) (lf 9076653869361651925142) (lf 1013431976714698912) (lf 3375425)) (node (lf 2617548835) (lf 55530505183301) (lf 128108407095464) (lf 3424627))) (node (node (node (lf 110511187370117) (lf 116559507521576) (lf 110511187370117) (lf 110511187370117)) (lf 8560118005452542083208) (lf 101553310987325458780586000) (lf 1007723)) (node (node (lf 10268876947) (lf 16913031292) (lf 10268876947) (lf 10268876947)) (lf 1466419) (lf 53332555767885) (lf 3211543)) (node (lf 981886983952621714) (lf 1116994424628641944) (lf 57731139018789) (lf 3162443)) (node (lf 29140078338083) (lf 125908377182341) (lf 7315693613) (lf 3473789)))) (node (node (node (node (lf 1204357) (lf 12482723847) (lf 1204357) (lf 1204357)) (lf 99517413531813) (lf 128106595131529) (lf 202317387923504)) (node (node (lf 1433745) (lf 12080144436) (lf 1433745) (lf 1433745)) (lf 26941055131685) (lf 12544200349672429731860) (lf 1153060609606910172)) (node (node (lf 30238650327059) (lf 136353669906516) (lf 30238650327059) (lf 30238650327059)) (lf 1482805) (lf 16980353237) (lf 3309861)) (node (lf 10805829787) (lf 139100906021037) (lf 1612345847780524070) (lf 3342687))) (node (node (node (lf 10000343173) (lf 16643981319) (lf 10000343173) (lf 10000343173)) (lf 30239724216359) (lf 5436448837) (lf 2056371)) (node (node (lf 9731940489) (lf 116560447045686) (lf 9731940489) (lf 9731940489)) (lf 8707709976289488486540) (lf 1108007568218308758) (lf 3227907)) (node (lf 48929945346069) (lf 1499191) (lf 53332690018337) (lf 3506485)) (node (lf 6509830169) (lf 21475229728) (lf 7047258153) (lf 3539303))) (node (node (node (lf 1237127) (lf 125354526933016) (lf 1237127) (lf 1237127)) (lf 26940786647049) (lf 1695823) (lf 136905775456441)) (node (node (lf 10403111059) (lf 13423370312) (lf 10403111059) (lf 10403111059)) (lf 401455) (lf 6376087579) (lf 3178765)) (node (lf 720660063086346376) (lf 101717107974313) (lf 827491) (lf 3506497)) (node (lf 6644097059) (lf 55531042086981) (lf 13355992207901063921706) (lf 3408249))) (node (node (node (lf 7379382255801213173892) (lf 138549740404776) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 25841543503907) (lf 6107603027) (lf 16980599003)) (node (node (lf 14295408787) (lf 123158724870216) (lf 14295408787) (lf 14295408787)) (lf 3557187603) (lf 12839366271999406669900) (lf 3375385)) (node (lf 14832328845) (lf 1414197357163462682) (lf 13134550210374361710628) (lf 3342667)) (node (lf 24741763391493) (lf 8412670170696942895236) (lf 68726792429645) (lf 3383707)))) (node (node (node (node (lf 1335431) (lf 1597575) (lf 1335431) (lf 1335431)) (lf 125906229469349) (lf 876621) (lf 1007699)) (node (node (lf 1433759) (lf 13893009460) (lf 1433759) (lf 1433759)) (lf 11068262641749675245580) (lf 121510330785989) (lf 1153060608667254972)) (node (node (lf 100615582834835) (lf 138553498501216) (lf 100615582834835) (lf 100615582834835)) (lf 169328347856916) (lf 6510338139) (lf 3408169)) (node (lf 10671579287) (lf 16980091061) (lf 860261) (lf 3490145))) (node (node (node (lf 11074117765) (lf 92369177608216) (lf 11074117765) (lf 11074117765)) (lf 3691307043) (lf 7315497029) (lf 1126035161941164210)) (node (node (lf 11879456905) (lf 138550679928886) (lf 11879456905) (lf 11879456905)) (lf 3288719403) (lf 66526426865737) (lf 3293443)) (node (lf 48930482233365) (lf 170427993604118) (lf 53332287299617) (lf 3424567)) (node (lf 15100813471) (lf 680003) (lf 8121032777) (lf 3408241))) (node (node (node (lf 22541666164741) (lf 98967321215016) (lf 22541666164741) (lf 22541666164741)) (lf 10920940892388331929608) (lf 1712335) (lf 140754200477880)) (node (node (lf 46730922074131) (lf 14228676692) (lf 46730922074131) (lf 46730922074131)) (lf 401453) (lf 14967070931) (lf 3244303)) (node (lf 828750302635262088) (lf 136901614297257) (lf 811043) (lf 3227973)) (node (lf 11476983971) (lf 117111747322053) (lf 9224444023324234498218) (lf 3506553))) (node (node (node (lf 9731940485) (lf 11543273516) (lf 9731940485) (lf 9731940485)) (lf 10994736881380318601250) (lf 14698586323) (lf 2072701)) (node (node (lf 14295441557) (lf 14227767375) (lf 14295441557) (lf 14295441557)) (lf 3959840803) (lf 15101305051) (lf 3490073)) (node (lf 990879889287708812) (lf 138001528610971) (lf 128108474425541) (lf 3342673)) (node (lf 55528088969221) (lf 927851487757353094) (lf 139104127639725) (lf 3506559)))) (node (node (node (node (lf 873787397950718084) (lf 1105999) (lf 873787397950718084) (lf 873787397950718084)) (lf 125905692565637) (lf 1794253) (lf 679987)) (node (node (lf 1187857) (lf 136351522422836) (lf 1187857) (lf 1187857)) (lf 95119232770189) (lf 117112082825364) (lf 3129438)) (node (lf 12282175639) (lf 103916265447573) (lf 15101321375) (lf 3195179)) (node (lf 14966579351) (lf 105015911309471) (lf 991337) (lf 3391845))) (node (node (node (lf 13221798021) (lf 102264782405656) (lf 13221798021) (lf 13221798021)) (lf 100616656707747) (lf 14832771277) (lf 2039929)) (node (node (lf 1204243) (lf 12482895930) (lf 1204243) (lf 1204243)) (lf 16040468655) (lf 53332287234073) (lf 3449251)) (node (lf 10330573015638421454856) (lf 135802102669463) (lf 12986944727638820388896) (lf 3391803)) (node (lf 15100813457) (lf 1728707) (lf 136904835899593) (lf 3506545))) (node (node (node (lf 79791760605864921497911300) (lf 13087604776) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 128105521225897) (lf 1712209) (lf 1024123)) (node (node (lf 46732801155093) (lf 15302418532) (lf 46732801155093) (lf 46732801155093)) (lf 97318524526761) (lf 1810525) (lf 3178773)) (node (lf 12550660251) (lf 136901614280857) (lf 1053967672365564066) (lf 3342663)) (node (lf 1351717) (lf 117111478853765) (lf 68726792478821) (lf 3375485))) (node (node (node (lf 13758734477) (lf 13892943916) (lf 13758734477) (lf 13758734477)) (lf 129205167038635) (lf 14698569875) (lf 208915598770268)) (node (node (lf 12147925125) (lf 15301640271) (lf 12147925125) (lf 12147925125)) (lf 12148170915) (lf 123709890928845) (lf 3326235)) (node (lf 990895282853150860) (lf 9224227824150620029082) (lf 130307497435301) (lf 3424597)) (node (lf 88253503491431971867082756) (lf 44535120437257) (lf 139104127393965) (lf 11274616839))))) (node (node (node (node (node (lf 286739) (lf 12080701492) (lf 286739) (lf 286739)) (lf 99517413499043) (lf 110514274869385) (lf 7047094321)) (node (node (lf 9961593105864873607174) (lf 138550008840236) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1053937981860438178) (lf 51133264076821) (lf 141304224653501)) (node (node (lf 1237015) (lf 16913129596) (lf 1237015) (lf 1237015)) (lf 12550824099) (lf 16980386013) (lf 3178789)) (node (lf 2080595991) (lf 12685107381) (lf 1062977070777794724) (lf 3244381))) (node (node (node (lf 2483200005) (lf 15033491552) (lf 2483200005) (lf 2483200005)) (lf 1368103) (lf 1925339) (lf 2023603)) (node (node (lf 5436088337) (lf 109963377180726) (lf 5436088337) (lf 5436088337)) (lf 130303739076749) (lf 135254830104726) (lf 3162371)) (node (lf 1253401) (lf 828761849185206420) (lf 53332690051153) (lf 3391797)) (node (lf 6509830175) (lf 2621472) (lf 7047028777) (lf 3408231))) (node (node (node (lf 319495) (lf 13892780056) (lf 319495) (lf 319495)) (lf 1384489) (lf 15906611405) (lf 206716307046488)) (node (node (lf 10134659219) (lf 136351925076026) (lf 10134659219) (lf 10134659219)) (lf 1450033) (lf 6241869907) (lf 3178761)) (node (lf 88520954912905) (lf 9076626847213796245654) (lf 1153045214564941984) (lf 3408193)) (node (lf 2885984291) (lf 55531042054213) (lf 136355079848104) (lf 3539315))) (node (node (node (lf 92919001391241) (lf 123156577386536) (lf 92919001391241) (lf 92919001391241)) (lf 8560118009301034123400) (lf 123709085556937) (lf 1007707)) (node (node (lf 99516071190675) (lf 13422420040) (lf 99516071190675) (lf 99516071190675)) (lf 3691421747) (lf 68725987057749) (lf 3227927)) (node (lf 10805797013) (lf 1116994424494424216) (lf 59930162274341) (lf 3195211)) (node (lf 55528357404707) (lf 8412670172896167502018) (lf 8389501005) (lf 3506557)))) (node (node (node (node (lf 1335429) (lf 12483354682) (lf 1335429) (lf 1335429)) (lf 95119098552453) (lf 1044945627757707400) (lf 202317119488048)) (node (node (lf 1695889) (lf 13087703092) (lf 1695889) (lf 1695889)) (lf 59926672416811) (lf 12544182333624451366932) (lf 1153060609606910140)) (node (node (lf 10256524826167014998022) (lf 138552693194836) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 29140480991253) (lf 16980353229) (lf 3326245)) (node (lf 10805829783) (lf 16980091067) (lf 196819561267238) (lf 3375457))) (node (node (node (lf 11074084997) (lf 16644104312) (lf 11074084997) (lf 11074084997)) (lf 3154452519) (lf 6241787981) (lf 1859795)) (node (node (lf 10805715085) (lf 123157516910646) (lf 10805715085) (lf 10805715085)) (lf 8707709974640019669132) (lf 53332287332425) (lf 3252619)) (node (lf 18143619768329) (lf 170427993702438) (lf 53332689952801) (lf 3522869)) (node (lf 6509830161) (lf 1597507) (lf 66527500738633) (lf 3359083))) (node (node (node (lf 1368199) (lf 136349643374616) (lf 1368199) (lf 1368199)) (lf 10920688686960707141640) (lf 663631) (lf 141303956185273)) (node (node (lf 7748434236364146507923) (lf 1695811) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3288703017) (lf 14967087323) (lf 3326221)) (node (lf 828750302635278484) (lf 101717107974297) (lf 7181475939) (lf 3522881)) (node (lf 11208532131) (lf 55531042021381) (lf 15906726115) (lf 3424633))) (node (node (node (lf 7379454313395251101828) (lf 98967589650476) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 32438613270563) (lf 5704933395) (lf 16980598971)) (node (node (lf 117110136283283) (lf 125357748158536) (lf 117110136283283) (lf 117110136283283)) (lf 3959873587) (lf 12839492374438441861196) (lf 3408153)) (node (lf 12684894357) (lf 11585104749883086422042) (lf 13134568224772871192612) (lf 3457357)) (node (lf 55528357437477) (lf 8412670172895966150788) (lf 68726792429613) (lf 3408255)))) (node (node (node (node (lf 1335443) (lf 13422362631) (lf 1335443) (lf 1335443)) (lf 125905424130181) (lf 12175328519692063703106) (lf 1007667)) (node (node (lf 1695903) (lf 116560312827956) (lf 1695903) (lf 1695903)) (lf 11068532859376786292772) (lf 121510330671253) (lf 25636585566)) (node (node (lf 10268893331) (lf 136354743648356) (lf 10268893331) (lf 10268893331)) (lf 1387137825643986964) (lf 6510338079) (lf 3424553)) (node (lf 12819095707) (lf 16980091053) (lf 8121032805) (lf 3514795))) (node (node (node (lf 13221601413) (lf 94568200896536) (lf 13221601413) (lf 13221601413)) (lf 3691372583) (lf 7315628109) (lf 2040055)) (node (node (lf 14026940553) (lf 12482797626) (lf 14026940553) (lf 14026940553)) (lf 3288719399) (lf 48933972287513) (lf 3326211)) (node (lf 48930482233353) (lf 105015777091763) (lf 12986944728738600517712) (lf 3473719)) (node (lf 123705863954585) (lf 811075) (lf 8121032745) (lf 3441009))) (node (node (node (lf 22541666230281) (lf 100066832859176) (lf 22541666230281) (lf 22541666230281)) (lf 10920940892388331913224) (lf 1695943) (lf 136905708339384)) (node (node (lf 46732801122323) (lf 15033172035) (lf 46732801122323) (lf 46732801122323)) (lf 3288670225) (lf 16846151899) (lf 3260687)) (node (lf 1269787) (lf 136901614297241) (lf 15772459235) (lf 3342661)) (node (lf 15235080355) (lf 125907840344261) (lf 1941613) (lf 3539321))) (node (node (node (lf 11611021453) (lf 13087637548) (lf 11611021453) (lf 11611021453)) (lf 102816082665643) (lf 14295916691) (lf 1711436586065690716)) (node (node (lf 99516071190661) (lf 14228774996) (lf 99516071190661) (lf 99516071190661)) (lf 3959840787) (lf 139103053766869) (lf 3522841)) (node (lf 990895282853200020) (lf 138001260044443) (lf 130307497681093) (lf 3277139)) (node (lf 29140078338053) (lf 1646665) (lf 139104127590605) (lf 3539327)))) (node (node (node (node (lf 1089541) (lf 1695879) (lf 1089541) (lf 1089541)) (lf 125906229436549) (lf 1794255) (lf 1666398938913718322)) (node (node (lf 2214731785) (lf 138550545711156) (lf 2214731785) (lf 2214731785)) (lf 130303739125925) (lf 990909030104334484) (lf 141304224751841)) (node (lf 100615985488019) (lf 101716973625493) (lf 14967070879) (lf 3309867)) (node (lf 14966841503) (lf 105015844126878) (lf 860233) (lf 3424613))) (node (node (node (lf 7231862348606289805445) (lf 10201096216) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 100617059377319) (lf 15906513101) (lf 206716307046488)) (node (node (lf 1543675923) (lf 13893058618) (lf 1543675923) (lf 1543675923)) (lf 11745452199) (lf 66526963769369) (lf 3482023)) (node (lf 10330573015638421438472) (lf 105015642841255) (lf 141302345490653) (lf 3440955)) (node (lf 123705863905425) (lf 1859779) (lf 136904835899561) (lf 3539313))) (node (node (node (lf 84122371432581) (lf 109962437656616) (lf 84122371432581) (lf 84122371432581)) (lf 6789194545579406164104) (lf 6510223437) (lf 8389615723)) (node (node (lf 46732801122309) (lf 16643981379) (lf 46732801122309) (lf 46732801122309)) (lf 97318390276241) (lf 53332555817045) (lf 3195157)) (node (lf 12550627475) (lf 136901614182553) (lf 1876069) (lf 3424585)) (node (lf 24741763391523) (lf 125907571875973) (lf 68726792478765) (lf 3391869))) (node (node (node (lf 918828891648401540) (lf 116559775957036) (lf 918828891648401540) (lf 918828891648401540)) (lf 102816082649251) (lf 1744981) (lf 141304224768237)) (node (node (lf 14295408773) (lf 15302516836) (lf 14295408773) (lf 14295408773)) (lf 12148170899) (lf 139103322218709) (lf 3178785)) (node (lf 1302559) (lf 9224227824150619963546) (lf 1062977070778040516) (lf 3490133)) (node (lf 88255274378863047984037892) (lf 99135754527527676485877828) (lf 1067481769849749676) (lf 11275395112))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 12214255623) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 125905692565667) (lf 128106595147913) (lf 202317388120144)) (node (node (lf 1187975) (lf 100067638165556) (lf 1187975) (lf 1187975)) (lf 1053944579064422562) (lf 51132995510293) (lf 141304224522429)) (node (node (lf 30238247673875) (lf 123159530176596) (lf 30238247673875) (lf 30238247673875)) (lf 12550824083) (lf 139103053717709) (lf 3227941)) (node (lf 6375596059) (lf 139100906021045) (lf 196819561496646) (lf 3277149))) (node (node (node (lf 4630683653) (lf 15301640199) (lf 4630683653) (lf 4630683653)) (lf 25841275035683) (lf 1053962173398220994) (lf 2056419)) (node (node (lf 5436219409) (lf 12214460470) (lf 5436219409) (lf 5436219409)) (lf 6936768500368374268044) (lf 135254024700054) (lf 3187075)) (node (lf 18143619768341) (lf 846776247694688404) (lf 53332690051105) (lf 3424565)) (node (lf 2214797329) (lf 21475229728) (lf 8121032805) (lf 3424615))) (node (node (node (lf 581639) (lf 116558433779736) (lf 581639) (lf 581639)) (lf 26940786663461) (lf 15906480269) (lf 206716307046488)) (node (node (lf 10403094675) (lf 138550948364346) (lf 10403094675) (lf 10403094675)) (lf 3288719405) (lf 6241869851) (lf 3211529)) (node (lf 101715631349897) (lf 9076653869361651826838) (lf 1153045214430625952) (lf 3440961)) (node (lf 6644080675) (lf 46734143692805) (lf 1925227) (lf 3252619))) (node (node (node (lf 110511187435657) (lf 125355600674856) (lf 110511187435657) (lf 110511187435657)) (lf 8560118009301034107016) (lf 1008921229322190992) (lf 1007675)) (node (node (lf 117108257235091) (lf 13893173320) (lf 117108257235091) (lf 117108257235091)) (lf 3959857203) (lf 68725987057741) (lf 3277079)) (node (lf 14832378011) (lf 1531963) (lf 13134568226422340206660) (lf 3244363)) (node (lf 55528894275619) (lf 7822338331541218279556) (lf 8389500973) (lf 3539325)))) (node (node (node (node (lf 1597573) (lf 1597447) (lf 1597573) (lf 1597573)) (lf 125905692598437) (lf 1044949476249747592) (lf 1657384043480219696)) (node (node (lf 1302663) (lf 109963242962996) (lf 1302663) (lf 1302663)) (lf 26941055082509) (lf 12544200348022960848916) (lf 1153060609606779068)) (node (node (lf 10256632915856606773254) (lf 125359358771296) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 1387137825643986964) (lf 9298167940976811344076) (lf 3326247)) (node (lf 12819112095) (lf 12685058221) (lf 196819158614054) (lf 3408225))) (node (node (node (lf 13221568645) (lf 16912449543) (lf 13221568645) (lf 13221568645)) (lf 3691323431) (lf 7315529805) (lf 1859763)) (node (node (lf 11879456909) (lf 125356540198966) (lf 11879456909) (lf 11879456909)) (lf 8707709976289488437388) (lf 66526963769429) (lf 3260675)) (node (lf 48930482233367) (lf 170427993702422) (lf 53332555800609) (lf 3359031)) (node (lf 10625756950164884619280) (lf 565315) (lf 66527500738601) (lf 3285391))) (node (node (node (lf 1630343) (lf 138548666662936) (lf 1630343) (lf 1630343)) (lf 10920940892388331929636) (lf 647239) (lf 140754200477928)) (node (node (lf 1220629) (lf 1695939) (lf 1220629) (lf 1220629)) (lf 3288703017) (lf 14832853203) (lf 3162383)) (node (lf 828746454143238280) (lf 136901614297269) (lf 6778806307) (lf 3547567)) (node (lf 11476967587) (lf 97926090784102505085681668) (lf 15906726059) (lf 3449251))) (node (node (node (lf 42334217707533) (lf 100067101294636) (lf 42334217707533) (lf 42334217707533)) (lf 10994520702001000833058) (lf 12470404363979179180050) (lf 16846250171)) (node (node (lf 10268876933) (lf 136352864600136) (lf 10268876933) (lf 10268876933)) (lf 3691405347) (lf 123709890978005) (lf 3424537)) (node (lf 14832607393) (lf 105016045559979) (lf 13134568226422339960868) (lf 3178833)) (node (lf 29139809902597) (lf 1630279) (lf 139104127639781) (lf 3441023)))) (node (node (node (node (lf 1597587) (lf 13422878792) (lf 1597587) (lf 1597587)) (lf 99517413499013) (lf 1695949) (lf 811091)) (node (node (lf 1695919) (lf 123157382692916) (lf 1695919) (lf 1695919)) (lf 90673421184014633310388236) (lf 120960574963908) (lf 3129466)) (node (node (lf 100615985504407) (lf 138553766936676) (lf 100615985504407) (lf 100615985504407)) (lf 169328347742228) (lf 12913153249393756454942) (lf 3457321)) (node (lf 14966579355) (lf 1135011022429913260) (lf 7047258185) (lf 3539297))) (node (node (node (lf 11074183301) (lf 98966247473176) (lf 11074183301) (lf 11074183301)) (lf 88858040197222780681601030) (lf 100344827939109294114897932) (lf 16712130743)) (node (node (lf 11879587985) (lf 13087752250) (lf 11879587985) (lf 11879587985)) (lf 11879702695) (lf 66526426865689) (lf 3350935)) (node (lf 10330573015638421454868) (lf 105015777091751) (lf 12986944728738600517664) (lf 3522871)) (node (lf 10805780625) (lf 1614019) (lf 7047028777) (lf 3457393))) (node (node (node (lf 40134926082057) (lf 102265856147496) (lf 40134926082057) (lf 40134926082057)) (lf 101716168335497) (lf 1827023) (lf 140754200363192)) (node (node (lf 29138736029701) (lf 15033983072) (lf 29138736029701) (lf 29138736029701)) (lf 401449) (lf 14967070875) (lf 3326223)) (node (lf 1270064574955216914) (lf 101716973658265) (lf 15369789603) (lf 3211591)) (node (lf 15235113123) (lf 112713432342661) (lf 7315742821) (lf 3187075))) (node (node (node (lf 11610988677) (lf 109962706092076) (lf 11610988677) (lf 11610988677)) (lf 102815948431523) (lf 1794259) (lf 208915598884972)) (node (node (lf 117108257235077) (lf 15033172047) (lf 117108257235077) (lf 117108257235077)) (lf 12282405043) (lf 14832853205) (lf 3195163)) (node (lf 990895282853200012) (lf 7010609527555859234970) (lf 130307766132933) (lf 3375445)) (node (lf 55528894341157) (lf 44535120453701) (lf 139104127590573) (lf 10200743943)))) (node (node (node (node (lf 1409359877) (lf 14227767303) (lf 1409359877) (lf 1409359877)) (lf 8412526040113757855906) (lf 1925327) (lf 2056439)) (node (node (lf 3288473609) (lf 102266795671606) (lf 3288473609) (lf 3288473609)) (lf 130303739125901) (lf 120960574849172) (lf 17249042680)) (node (lf 12282159251) (lf 103915996881045) (lf 1008928926708908190) (lf 3391789)) (node (lf 8191210140627843104918) (lf 105015575691422) (lf 860201) (lf 3457381))) (node (node (node (lf 1105927) (lf 13087473688) (lf 1105927) (lf 1105927)) (lf 100617059360931) (lf 14832738501) (lf 25233924200)) (node (node (lf 1812111379) (lf 116560715481146) (lf 1812111379) (lf 1812111379)) (lf 12819226795) (lf 66526426767385) (lf 3514795)) (node (lf 88520954929301) (lf 7010591510958326464662) (lf 141302345490593) (lf 3522875)) (node (lf 1008894837821472912) (lf 1613893) (lf 128108474212521) (lf 3359091))) (node (node (node (lf 92918464454789) (lf 11274936360) (lf 92918464454789) (lf 92918464454789)) (lf 8560118009301034123428) (lf 6510223433) (lf 8389615707)) (node (node (lf 10182836929063844724740) (lf 16644595832) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 97318457409680) (lf 68725987057755) (lf 3227925)) (node (lf 14698373275) (lf 833265998702641304) (lf 59930162520101) (lf 3457353)) (node (lf 29139809902627) (lf 125908377247941) (lf 8389501029) (lf 3416479))) (node (node (node (lf 253969) (lf 123156845821996) (lf 253969) (lf 253969)) (lf 129204361715875) (lf 48933972369477) (lf 141304224768221)) (node (node (lf 14295670933) (lf 16643981391) (lf 14295670933) (lf 14295670933)) (lf 12550856883) (lf 15101305045) (lf 3211553)) (node (lf 2214846491) (lf 9224218816401005428890) (lf 1062977070778040484) (lf 3539285)) (node (lf 95119098552483) (lf 99135754527527676485877768) (lf 1135037413930401964) (lf 11543085063))))) (node (node (node (node (node (lf 1106053) (lf 12214919222) (lf 1106053) (lf 1106053)) (lf 125906229436579) (lf 128107132035269) (lf 202317388120112)) (node (node (lf 1302673) (lf 102266661453876) (lf 1302673) (lf 1302673)) (lf 1417261) (lf 12544200349672429731908) (lf 139104127525053)) (node (node (lf 30238650343447) (lf 125358553464916) (lf 30238650343447) (lf 30238650343447)) (lf 6863008549520194945170) (lf 14832804045) (lf 3260709)) (node (lf 6375596055) (lf 12685107373) (lf 196819561496614) (lf 3318163))) (node (node (node (lf 4630814725) (lf 15301927012) (lf 4630814725) (lf 4630814725)) (lf 30239321546787) (lf 1679437) (lf 2056403)) (node (node (lf 82209907429036952849055752) (lf 13893025846) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 8707709976289488486564) (lf 135254830006422) (lf 3195139)) (node (lf 13745439023113) (lf 846777897163456660) (lf 53332690018385) (lf 3473717)) (node (lf 53328528744465) (lf 21475229728) (lf 7047258185) (lf 3457383))) (node (node (node (lf 1122439) (lf 123155503644696) (lf 1122439) (lf 1122439)) (lf 57727112241189) (lf 8707854109071898083468) (lf 141303956299961)) (node (node (lf 14161191059) (lf 13422362691) (lf 14161191059) (lf 14161191059)) (lf 3288719401) (lf 6376087635) (lf 3227913)) (node (lf 6789122479188201341064) (lf 9076653868811560468630) (lf 1859683) (lf 3473729)) (node (lf 3422871587) (lf 55530236715013) (lf 7315742763) (lf 3375481))) (node (node (node (lf 110512261243017) (lf 136350717116456) (lf 110512261243017) (lf 110512261243017)) (lf 1400875) (lf 1728595) (lf 16980599019)) (node (node (lf 12147925139) (lf 116561655005256) (lf 12147925139) (lf 12147925139)) (lf 3557187619) (lf 68725718556749) (lf 3326231)) (node (lf 14832328853) (lf 1414197357163462698) (lf 13134568226422340206628) (lf 3260747)) (node (lf 29140078370853) (lf 8412634141899923931268) (lf 7315497005) (lf 3359103)))) (node (node (node (node (lf 1204359) (lf 1105987) (lf 1204359) (lf 1204359)) (lf 99517145063557) (lf 1044949476249731208) (lf 1007715)) (node (node (lf 1433735) (lf 12080242740) (lf 1433735) (lf 1433735)) (lf 59926672416805) (lf 12544200349672429617172) (lf 1139548160517701820)) (node (node (lf 87421443301523) (lf 136354475212896) (lf 87421443301523) (lf 87421443301523)) (lf 169328347856932) (lf 1826911) (lf 3375401)) (node (lf 14966595743) (lf 139100905971885) (lf 1908841) (lf 3440993))) (node (node (node (lf 10000375941) (lf 16912539772) (lf 10000375941) (lf 10000375941)) (lf 30239724199971) (lf 6241755205) (lf 1728691)) (node (node (lf 10805715081) (lf 136351656640566) (lf 10805715081) (lf 10805715081)) (lf 1433647) (lf 53332287332377) (lf 3285391)) (node (lf 18143619751945) (lf 1396146124410372118) (lf 53332555735073) (lf 3408183)) (node (lf 10805829785) (lf 581699) (lf 57731139051561) (lf 3375473))) (node (node (node (lf 1122313) (lf 94569274638376) (lf 1122313) (lf 1122313)) (lf 10920940888539839889416) (lf 778319) (lf 1153058410315186360)) (node (node (lf 29138736029715) (lf 14227767363) (lf 29138736029715) (lf 29138736029715)) (lf 3288702993) (lf 14832853147) (lf 3211535)) (node (lf 828750302635278472) (lf 101717107875993) (lf 876643) (lf 3178821)) (node (lf 15235063971) (lf 97926681115941660810297348) (lf 15772442795) (lf 3473785))) (node (node (node (lf 1207006482650996740) (lf 102266124582956) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 10994736874783114616866) (lf 1745107) (lf 16846119099)) (node (node (lf 12147957909) (lf 138551887888456) (lf 12147957909) (lf 12147957909)) (lf 3691405331) (lf 139103322218715) (lf 3473689)) (node (lf 846764701211852940) (lf 105015911211163) (lf 130307766132963) (lf 3244369)) (node (lf 55528894308389) (lf 12027628456416746422278) (lf 130307900350637) (lf 3473791)))) (node (node (node (node (lf 1597603) (lf 1695751) (lf 1597603) (lf 1597603)) (lf 125906229502117) (lf 1679555) (lf 811059)) (node (node (lf 927837191354318982) (lf 125356405981236) (lf 927837191354318982) (lf 927837191354318982)) (lf 11068532859376786243596) (lf 120960574963860) (lf 25636585566)) (node (node (lf 10671562903) (lf 138555109113976) (lf 10671562903) (lf 10671562903)) (lf 103916265447589) (lf 15101321435) (lf 3522857)) (node (lf 12819095703) (lf 105015911309487) (lf 7047258153) (lf 3375461))) (node (node (node (lf 13221666949) (lf 100065759117336) (lf 13221666949) (lf 13221666949)) (lf 96218610196643) (lf 14027432133) (lf 2023607)) (node (node (lf 14027202705) (lf 109963645616186) (lf 14027202705) (lf 14027202705)) (lf 12819243183) (lf 66526963769417) (lf 3416479)) (node (lf 10330573011789929414664) (lf 105015777091735) (lf 12986944728738332016672) (lf 3359035)) (node (lf 15100813465) (lf 1630403) (lf 66527500509225) (lf 3482023))) (node (node (node (lf 79791760533807327459983364) (lf 11274838056) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 128104447402121) (lf 1958095) (lf 2056315)) (node (node (lf 46730922074117) (lf 15301640259) (lf 46730922074117) (lf 46730922074117)) (lf 401425) (lf 9224371956933029675162) (lf 3490065)) (node (lf 10671579283) (lf 136901614280873) (lf 15772442787) (lf 3227975)) (node (lf 8338730055520019054755) (lf 125908377215173) (lf 8389501035) (lf 3219847))) (node (node (node (lf 13758472325) (lf 11543371820) (lf 13758472325) (lf 13758472325)) (lf 129204227498147) (lf 1728659) (lf 208915598884956)) (node (node (lf 117110136316053) (lf 15034081376) (lf 117110136316053) (lf 117110136316053)) (lf 12550840499) (lf 16980353243) (lf 3244315)) (node (lf 990895282450497676) (lf 9224227824150620029098) (lf 128108474179749) (lf 3391829)) (node (lf 55528894275589) (lf 48933703852103) (lf 130307497500845) (lf 10201653272)))) (node (node (node (node (lf 2483101701) (lf 14228185172) (lf 2483101701) (lf 2483101701)) (lf 8412490009117514285188) (lf 1794243) (lf 2023651)) (node (node (lf 5435957257) (lf 12214362166) (lf 5435957257) (lf 5435957257)) (lf 130304007577765) (lf 135254830104774) (lf 17249042656)) (node (lf 12282224791) (lf 846777897163571364) (lf 1843297) (lf 3522861)) (node (lf 1318945) (lf 21475229728) (lf 8121032777) (lf 3539301))) (node (node (node (lf 73735) (lf 109961363914776) (lf 73735) (lf 73735)) (lf 783718705347707014) (lf 15906480325) (lf 25233924184)) (node (node (lf 3422724115) (lf 123157785346106) (lf 3422724115) (lf 3422724115)) (lf 12819226791) (lf 1794139) (lf 3547567)) (node (lf 101715094462613) (lf 9076653869361651925158) (lf 141302345474209) (lf 3350935)) (node (lf 1335331) (lf 46734412161093) (lf 136904835670185) (lf 3391859))) (node (node (node (lf 92919001325701) (lf 13892911144) (lf 92919001325701) (lf 92919001325701)) (lf 8560081976655523119240) (lf 6510223377) (lf 8389615675)) (node (node (lf 10182981044251920580612) (lf 16912449603) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 97318457376912) (lf 68725718605909) (lf 3277077)) (node (lf 120409073868947) (lf 1116994424628740264) (lf 59930430971941) (lf 3490121)) (node (lf 55528088969251) (lf 117111747289221) (lf 7315693645) (lf 3441021))) (node (node (node (lf 385041) (lf 125355869110316) (lf 385041) (lf 385041)) (lf 129205167055019) (lf 51132995624981) (lf 139105067180253)) (node (node (lf 117110136283269) (lf 16644694136) (lf 117110136283269) (lf 117110136283269)) (lf 12282388643) (lf 139103322218701) (lf 3244321)) (node (lf 2214846487) (lf 9224227823600260169882) (lf 1044961022799544484) (lf 3178845)) (node (lf 99517145063587) (lf 99135754527527676485861384) (lf 16040706222) (lf 11543830572))))))
set_option maxRecDepth 524288 in
private def p2478241 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd0a3b2c765082527d64fa8aee960706a4580c2d500aa094c57fc13b0e2a1edc3774afd941e1c4257dc6270c3a2be608c84a495ef0f0c2d3856c95eb088c1264191895e06a409a40c981920642579c5e10acd2bc62b4861509152bbe25583c3091d2bb616883a895d704641a04ae98b721932573c4b300aa04ea572c119069e0d02571c0cd02f12b8606c848a925b24b431f4adf84720cfa56ec3dd0b0107a60f482528ecf1e14357c4130d5e1d9a56dc079055906460c881608de31f443c986f0927718942a9893b0d112b661cf8ad792961bb256ac38904f20aaa569c2e512e9260e0d9898295a316d422e83fc959f04641a14acd897a1912565c22d06552b2625b8640958f163c562c5490ac924b64968310958719d4560c96307412afe0208043065d2af62b3860f0ce92aee2cb822d04992ae630989d2956f0b8c4ab4ab5925a0c3a554c4f315512ace27d849c8443036418a421d843a002c1104ab18b4a177431d89310ce92abe2dd821304c12ab605a80968db3001406f86a30faa1b62555c3dd09292aa6238849a954f084c1f0857e954b145c23a849e9547067c1d14aa188e2125254fc2010af92a762a9857a953703d424c476187a21252352c6a50ec2104a54cc2e5061d2a5e2a48566952b1f5c3534a9385ae117c3064a918f9a1f7a26ac59d124906560ca84d50a392a3e06c84b3062218642454a8d8cca0d9a545c6130d2d2a2630786130ad22a1e4a2830e950b22640f7891295071f7c3bcc7cd0ef12a0623384a294ff184c33b4a7d94de025c53dc15907320de2537c27314dd29e61eb857a94ef284430647638ec6104a53ac2eb06d129ce2e98a718cb219d2537c39706ed29b6256863e8d831b0439b836894d71a843464a698cca0da2533c27506f929960788a638a122986237849694bf0e741bc46b58d6a1da252ec189148b0de41be818d1489296e16c809694b30e2c3464a5786b616fc32a4a5581e2052214bc291052e171c1384a538c56125a4b8c0e706411d2e1d4874b12e218fa528c09d01360ea2527c5bf1461118e2318544949b26843ec4a4b84c6072c13249c589c614e23d0c9c50f4129264c3848a948f18d43294a45857a025a521c92d0c79290631e892d143d28fe1c78a3d84060c9251dc5f50af928e61018a328d6f1adc3e4863e946f10fc21e8688946b0824519c38f063d28c61ab8a06945f1a6c4edc6330c991c8e18a89db0e4528b63ce863d14571aec3e74a298cb217ac33a4969875225a42b640e581ca11cc24c4799943a1e644f44a278cbe19da512c7b70fc1288e1eb857e944308e417f8342943f0b8c1894a1d8a92164c2b44a1b803228661da83b70815285e4a28568868b188c1a24a15856e284e0c68096925f1aec3934799925e1e62508c7b1141f1f743cc4a0d83fe0c7a505c2f9063d28262388496940f18cc3294a05881a102c21b83ea8d7314e435c878e93bf18ac2aa89df0931280e3a28a018d721f2c4f149ff8b4a27ea4a6c94d074d27f635c87cb0c7927ee1d3874b12e218f24fcc6e10deb1f5c37a471d8fba1c724fbc2fb01c60c824fac539136326c43bb496992d21e624f9c5f50d1527c6495874293df03940a647198fae1c624f6c6290d1d27ae316857c93d3164c31e48d191a20062321c5990c85279e1ad83551131279634d865493c7166431e49e1903e23cc04b49df81ca00624eec47301951e6e3e6879a916b22d4405801893b71adc3a1839e93b303dc0a649d786b20d5443349d58b7a0d54108826093a726341d049d1869a18d432849cf86ae16ec32a49cd93421e2a4e5c9530e1d27262ab8630938f18cc32849c58fd21eba396c72d0fd21ba24e1c08308261b3c3eb8762937f26fc39649c188de0ef424c49bf8d821d041d149bd89fa125a4ddc5090d1926e627d849692af255c1d049b78e921e463c98790936b15dc24c49b386b2194a4d8c7dd0f1926be23784a4935b0b541d049ab8e8e26a635d87b50c0d269e4d087ae934b0bec0758320931b1a543f3c98d0fcd1e963e687a48e6b1afc39a49a38b7615f24d0c7e90fcd267e16a83a6933b1e943e687ec933719ac31849998f9a1f2a4cbc191019204824cac5090d1d264e3f687318f9a1cc24c8c4710c61263e0d483a6931b1fa43a0498b8d7e1caa4c4c46f093d1ef630d86770f7a1fa43ec49878d7a1ca24c2c0e508e6125a4c1c1bb012d2606360846712ff1ef430d497d8106016436687d50d8525ee07e832492f31d6436ac0830d6a1b524bbc073012d25d60f3830e92e707d418749718d7e1f4a4b7c1ef061d1dee49b87de8d7b1af43bd496d85ca0c42142c2ad0552073414249678352259a4b5c963074525a63ee874292cf0e8c4b2c67712c71d0c4b0c7dd0fb5257e1a9865092bb1e5c4adc7e90f412566116839f12af0cac4aac74112a71fa439649518012004c10f494f874625363e5894b8f9a1d124a4c00501061a9c3eb86ce8d570014354c6ab0d51251e2b389458e4e250e3db879c92830b8c188493f8d7e1d2a49ec7dd0eed24ee27784ff084924e600284130d521f143b249378d721c9249ac65f0ce924ce33a863d12631f6c497c7dd0f9124b63e4892b8fba1c8a494c1b90362025a493c8b7118222f41e184868843108400c4925845a248e2c389218c2e0caa48fc2330b0d24761eb84949237220448cc2d10741) (ReplayFast.packedGroup 6 0x24ac3974b038cde135a56ac8a3097a20da52eca5d108e12f44744a5d897612dc41f4a1987e212824eec5530c6123861828303083d237617382e90d552366337881106f1235618289dc91a3177443248cd899e19bc41ec83d11930c0c1be48a18c4e1262445c62f093521ce171832c90b30b8c195483d8cde107c408881f860a0df2408c15f083d2036479827504f200343f4c0150f851f761da849a8faf09cc13a8773012d1c0e35186ab0e061d942f481fa8fab12e458147cd870e297235cc4b70d711f160468a188033208c00c47bf905e1efa3dbc7f70f6d1ed641587b48f5b201c3d647ab90061eaa3e1c81f11a11e9e41387a68f271fec3c947878ffe1e1a3c0c8150f011f063348ad4884b206c212473f807a1cfa1dbc04d076d0eae40783aa87e3114c1f8477390361dca1f7c44d075e0fba212c8110849005e00b8424801b00342124015802a109200cc8d500311efe47080188f6f20f400c47b591ba00623d6c8a100311eae44580188f4f236400c479390b200623c3c87300311e0646480188ee7233400c473f901a006220fc41f00310ede1db801887570eac00c43b98772006220bc41700310ed61da801887770eec00c46b38e7e1aca386c73f0e191c2e39f870a8df31cfc37c46e78e7e1b9a365c73f0d9500163c380048d5b1eb435647078f5a1c1a382c7c50e091b8e3e286e28dbb1f1436e47578f8a1d5a3b1c7d70ec51a9e3eb86a68e9b1f5c3c046db8fae1b6a041c7d501051c5e3a687168e3f1d3438f46d18f9a1b423adc7cd0eb51b363ee86cc8e731f7439c40a78f26029a3afc7930ebd10d63db84348ed71edc3da475d8f6e1e9a36bc7b70eb917263f485c88c371f0c30d46d18f82186a366c7bf0c3517263d585c888db1dcc23644358ed610d2053c6d7014d020e36680828d631b4404140058d620012356c6ad00091ace3598004960716d45814b0180822c8a53ec5b51601297617e8a7c8aa30ecc2a846b98b621ae250cc09314b9277e1dd89de940b2864502497d807e25f258ac4f9162924ee1dd893a821f06bc0874b358c66128a56ac471166929be2f88ad4947f0bf45374a3985f228fa4eac2eb065917fe03389d4846b010c11a446d876211b228ac44f0a290f361d683cc879f0eb41e74059807e016202bc03f00ad0fbe02283ee88c3112c230410d80820432085c041021501a6023806888cb0be451c43e5876a0f92035c04700d51146228846482430124090423f809608fa120c04b0481147622a851c87c70ed41f143e7876a0f9a1f4c3b507d1115e22b85fe8ab30eec2ac43f1876e0fc20cac4550329265e0248996942b11542288a14976f15242c34bb58dca1b4e3698082952b001454a86e08d4f1a9c002405d80ba096a5d9c7390fba1faa5d8c0cd02e528562a088f68e7b1d3439e47378fd21cda05ac0b514292ebe19f8141068d2eb630b8566975704741a04ba98c2e0c4a5d3c2db012d25fe3f4897e974b174c1554ba381a625225d0c27506ed2e7e3368376973b09dc0eb46a982aa001435486f697372d5c5ccc9a10f8d2a461b782a48f971f2c32c8a90972f143c24f47778c6e047c1a0472b8fa61f243a687dd0e561ddc497c92f062128965128676972b04642504b6391762d8a5c8c2fd070e2e425c9c2fd172319b413c8376971f20c40f78848971b16ac320470188d224e235ac481090d104e20986b50e011bee37d8082896312c425688e88df71b343ea86fa894f045c28c84a1894218842534b8b8cb219da5c4c6a50e9d1b4e3d686d286f7174c156437586f618a41ba4b878ba619ca5c2c4ad096a211a5c1c1d904bd2e060f7887e96ff0b8c5654b7d80e605ba5bdc74d05c61cac18843eb876a0faa5bcc2e30b5a07bc58c410f81c2043c0a54b7780ea082c15544818c2a12042b44b758226128a392c6590e492dce140837c96e307d40f3886496df04640a74b6d819a0c425b5c611090d2da62d9863c96cf196435bc6b70ced2d9608184a296c7202c04b47258e4a2a46548867696c3040c5afc50f09452d76109857c96b707f413a82a496b3056c0b94b578cb21a5a5aac073036a05e2351c7d50d4600123a8c7c50ea12d4e159832a96a31f2c3e687b28d8f1f143634b4f8b7e019c2074b4d894a129c23a851c96970d5c1934b4992b61c3a5a3c311168b261c2444b4388de126a3b4c76908252d061ab8652967f0bdc1c08324967b1a7c3284b3b83de16a41294afd8a92165c55d8afd0acd2ce62e9868e966f0b8c1974b3589e6135a509c4fd09391f6e1a18341057e284a35bc6b70fb52cce4a7863e96631264597c62f06491e3e191862f09311ae622e86450d721f2a204c78f0a7101a6016840900d12cb63ce8566965716fc033840a8aa3153c2a889389653138c2444b278c221222592c2e3061d2c8e083810512912c860f78a1e95070f0c562492f8c32122238ac92f0e29289654184888f3b28943ce46f38bba19d2376c7cd0dd91afe35f86f2963f1d0c1d146cf8d9e020a58ec5490b092c6e1ad865096332ad43204b1781fa0c8258ac6270a8a10dc24a4b138e8a1cc45654b1180f20aaa515ca2b0e291aee35d8714961f17e456d494d929a1912142c089050910e621d84390d211c4e3e68712961b085c192494b84a60e9c4a58712961711740d483ff074e2c264a5875a960f117429c4b05823a)) (q (ReplayFast.packedGroup 6 0x122c5f68774838f215433286350652215c42e83f3188221942c88be30a921fac3f78a0f0eba16142c383ef04461d643ab833f06861c340cb839b055e08d40e381c10d9a159c63384690bbe1d922a1c8610a8620c2629c00d002e00543c9454381b231b462988630a86143c06c896d0e4226845e94c7381b231c64b68c6f97da1c82629c0d918a531b634d8c5310c531ae1448a8c8193032463547e78fce0e8a635cbf5118927d622e89f498b30c840e5803501ce1efa064c0c918b131a6287869298cf17542a5856698cb11a426d848898c7182c295869898c317543034c5598aa1a3a62fc091010e0b7a62ecbe318b7269c3034c5997ea230a61cc6670bda1a3a064c0c917ea22f23f4c00d0fd12fde5f3897497130e4434647ff97120f323dcc1a905aa30e2064c0c917ee1ee43ff4c578d2231562e9860698a331444b64b8183ce2e023dcc7b905aa315c62a8c15118207bc5f3822098ab163c16a85b9182a22dc02a8bb118a9315e3dc8c15113a18d43264c5590de079c11087158e2a094a629c96d035231464f883a2988f311c25247b98d36036416a8c510f7222fa57fc7410fab268434c47b983520b5406c87d50f7223040f7872295e31a5430983128f73163c2dc87b9116d1f5606c82d503522bc43ea88c10726314a578c86f03ce1c8a3eac4af035222cc40482d501b22bfc02887d50c260b9c17486ad0dca0e9c3a0874513421bb434b81910a2604323eac0d905aa06a42578aff009e07bc3ea88b70b520c4c39487270d7a250c3b58af1077a103c22c860a95ff2bfc59d4c53917617d434786250cce19a42bd857d17ca07641e987d5116d31465f3896c989f15242cb85668ee31acc3b847ff8ffe03245fa889d13a2221a626c5f30bda308e4488c22989707ac2b34c4985ea094c12881d904460c8c1a180cd020604da610c8910d1a19a43338691180a17e46104af3914e005c00680150f59121616a81a909091ffe0648bf717ea2274443869b117e06a41a682d50c6a16743dc88b7188223042a487ff071e0ea4437874303d6178450785668fff152417a834d0c6a30ec19081d9019a00d43ff834106860afc0e5823e8fff040c08e8191116a1bac2328a0f15e621ba3dcc45d0c161eec3d987b90d7e1ffa242c4850751311e08f8c458a3a127a621c2bf047d31062dc8652987f1f9c1d044858e921e443a2875b0dda121261ec34d0ca530ee1a682f5063d28ce10b8a329873199461bc98d074d30d606980db127130c616a8c309867136c270876898632f9c54c4ba3835607740f68ba2985f283c3d8860693a719944e94c2d8b5e0f0c5784c2b89c230a25f2c00d17c92f660068bd897f323fc6028bf89853144428989c2834f014c0d3813a984f01542da8252979700345e54c2588d61222611c017002a00343d54c21802e00543d54b138452304c19540c98192242442588c3182a032446182eb18422c4c4404c218192245c44c832906c211941c7826b06420c9c0bc862905461a3a135c0f901ce1ed2064c0c904d6242c42688c5182b036460c896c84d70b8c13588bd107230545d8886f1836307e1658be792561d0c1d04bb187260c3645d8be684d70b8c5d88c1f1832306c40e88cf11e221ec5ff81e70e820c344a98737134203541354c1f906630765ff8743125625d260dc0d9062130664958c038e8626b25d8c2e30726199416a83a10e821d0c39b892b06d20c440a98bb08193032460188c496272c4c5ff426b93aa04141354af78bc22bda135c26b00fa2f82585c05505aa16d45854c1785f21efa064c0c90726300c45d8839182a2f9e6028be6982b1a6c45f8bef83522fba609c7310fda1a52608c01912e30bec4b84c0398061cc43f68be2981f116c4e14c0d8942128c026847508ee005c1dc4c0b8a1e0fb42504c0988aa114c24f471b800a1c6c1374c0786ba271a602c68d0d22199c33485f900192fee3a08bed93422f8a242c1a909092f8e33286949797005400b87868fff1d6c3c8848481932f2c06487ff1792202a4fcc15513f2042a064c0c90d362f8c43788bf059606a45f64ae78c56127a242c4af00aa16d422e8ae707fe121429c4be397c62fea601c2eb15952ff62e9860c97f72ffc43e84638352267a064c0c910d62f2444340c986520e4434686910c4e1874333866901920e445fd8bfd132e06640b980e70241032657485fb08c611140ba80c9180306542514bff85960e825fec3f1093d2fee1f884a497f31a3434886670cd217e45ec4be185d62f844ea4bf790722fd63328bf385aa274a5f8c9a10d292fbe16a8bed874e2fae3a08be992a6256c26a4be78d1a1a4433386690bf22f9600b80151169256616a895897c70bac5894be197ae0caa5efc50f15012f761db84a495a3015425c8ad08fd3005c3f44bd784522f5a135c2eb0cca2a341b4869704d62f6e26486a88def1bdc0aa4bd9802e00543da4bd7844e2c0254bc1eb152d1026376840897ab0b443064bd38cca1a5a5e8c57f0afa10fc1f24bcf87522f3656b813a979720cc41c8bc985960bac5e3cb1307412f161c3807305492f0e3138496978324340f288d311ea20844a44bbf8592175c4e1425584460cbc081814904aa052a5dec2fd04ea07f411c81d70c3e0d0c19f8115072e025c03182db04b52eee13a8b9f002d2ee600c84bb0f6d2c8e17188730622) (ReplayFast.packedGroup 6 0x5ac55983bd12d135fe27d869b087e10ec559816b0a891956150821c8aef1a6c45d86550aee22f427d86890cd2199c5e18be502d62c522bbc69b0caa15dc4608a2f1ad635fc4438357071e0d3442a8d8190de346c44e4d7f8d3635dc32a4d7d85c62f9c1874d779aee21541a8835b0b7e227441c88b705c612cc1e18c1b151e1ca43f586bd0d2a18445704d778b1e35da6bdc83905c60d4c44e4d778a9235ec41c8353113a346c6bb4d7b83de036418a87271286159c6bcc5e11aef0e4c4374d6b8d36271a60cc97f0e412f1e60c83148cab22ec34586910cd2199c27f8be48aef1a6c2bb88bd0caa21542dd89da9277036459145778d3622ec49d84fb0d12189c30e8d6b092a15dc32646558d36195441c8bc7110e359e1ac89c6978f1a6c319865106a6227453ec2e305aa2f1a32ac2430d3622ec49d8d67024629f445b85b915d219542be8635062e0d7253ec12308f6090c34d8d670ce212cc1c885030726221c43780d903ce29f40cf8ca49aeb199c5f24d7387c200d42c14d6f89722f3a6aacd6f061a17c46aa4d718e8a0e826b7c68b0d22199c6aa4bcf83520b5402a8bce9adb247c5804d6b917619a43338d5d15ba2f926aac8bb09e635524f5c357042216ec6b58b4b06461a0c4f54d3b8b3a0b5469d4d6b86ae08442dd83230c46193a6b4c3590ca1359e45d8d670cd2199c6ae8be509fe1a426b3c68d0d1613bc6ae4d6589f61a6c3464b0b89722c2a6b1c2d5184d35866a683a89abf081410c84209abb22ec2f685f317c9354e191878f05f60be46a94d5b820635662878a189aaf18bc24b4d558a0a2f926a9c3e1076935460d183a29a9f06d40a74b418b7e2d021d2c3a50c1a35363b587469a9718cc4c44d4986ae34f26a3c6a7179b1d541f7472381aa1c8c1d4801f179934de06a8d3702761bac495893d0626009c5704d4583ee0c4a69bc01f004234da5d0c3031741350e182815b06f135060d481050d4e1b146a083a70e8a1d243768791027614dc04f845d00b1350615982d7160134fe33288c49a7b082417b8381063d2a3e495893d151d34ee1168d3a9a7334e41d34d3b874e161c69cc75d0e8d34de52483129a6b161c2c2822b12f325e41f74d338456270a698c18b0241290e52183109a5f13f4696c0f1092d34ae1168acb0b161d743994d29892a125c693c03707cd3496450843d1785348e30986949a4318dc08c89ae9a3f0a040eb4d1d85fe0c041da4d1b83d60b342f08afc85db0bb417786a69a3307ac57e4d1787ae15fc68ac62b0931269e4d386049a2707bc688cc190441343e2ee87e194e226a43f04d0d85ea0d341c683211876080c6714c4b989617ac685c9430fc219d2684c5dd03de19d43bd830e9a0f085c1c68c3a989717ac6254d0586d2030437cc36706d2171c0aa86f90ed119562dc86549a0716e461e4d01934e182a67fc2170436081c67c4cfd84361e1a67dc633188133e64b8878699ef03e43d64c3d8c6a30f267ac38d01ce0c92679c34d05ea0c8a678c2fb05f21ed2677c607048a161a4b3c4e312cd33b625684e30d6d33ae235848a99d301cc0bc4ce78a1e2d5a5cccb990d2d33960bf81870a6905f60be83a299c703e407387c299c30bc42a686cc85e70bcc23586cc82fb05f41b44cdf85d63376083832c99b71d942a686aa99b3177446047578eca1d5c1f74cd780ea05e266ac2fb0f6d1d9e25e88e689d31d9c274418383060da2669c0e701f20062668c4e70bc619ca667c44b089e14ca666c2fb0f592afe1d883ad090d1db655f8804844f1db423040c9994a21540648599044d332e1688cc9993618fa663c2d1109d089e4308831096a19140f4cbed0f8d076e0ed86ab00a207a20edc1db044e09325ebc32b17ae0cb2662c1a50d61330e2aa83ba998315542c04cbf80a207c41294cbd80ea00ea65dc2530382094253ac66514e9071e63381c71973177c3b14cb78bbe17542b187690d6611ac068848a8eff1dfc2754cb59206005c00680150f7d32ce0d483a28fd323cc3f44cb197fe21aa657c6670cd2308a4a6c5b305aa06a44a64cad8be2308a655c8dd0ec932a631f87d3194f24fc4d64ca599420322651c20315b6005a650c5b3193f0b5464ec63d19371f4c64cc93f0741325e3138b3898f331e424486af8f0a1aba64ac24d003e0942649c0e701f21eda648cc2b05d6227a647c4db0a69323628f86390d41322e020803f02713226192832705ea0d82643c5b305aa2532642c3b9077618c2641c44b089e14da3c2c489085e122a357c6af0f0a13aa640c3b1075a122a63fc1a1074531f616383a098f717d43474c7988d213042444c778a3e1a8254ac0d912d9043654a810c98eb060434b4c6d889e1a4a615c3b1076625fa603c6650873144c34b41c798ce15b41e487628193032442a886910ce071c6158831180e150c0d4886307221a34333866918a610e42a24c5390be314a615c8310d36218c519c1a90a851c364ea872d0321150e5fd83a2846b036462841c790aa150c42888611062071c2a189d110a1071e1a682f510aa071c42d869b10c606a4257834d05ea30ac51988650e1a08d2519cbe30fe624fc1d282d11466213a615c0cd07220c82386c6150c32117425781a910ae1fe442e83c30b4e2f8c3f987eb0fe224fc39e893d141e1e441d28a8d15de159429b82d70592171c61542358786))) (q (q (ReplayFast.packedGroup 6 0x20e44c787410e8e26843b586950d32182c30785130a55135640488b9113a0b8c6a081a3035634ac26a87ed1ac234d634a860f1a6934ae1f68d2a9a830b8c4ac47bb87fa0c1c45f8809116622e442a835b06a220e444e81a905c6362445e84af01b21eec3a087430e8a254c4ad89a112561bb442c88731b0e0c4c09d81030382007c250850f1a811eee0d483a70caa0b5c3dd4d89861a0ff41a8889d060e22fc1ad88390352191c2378d890fce361c3d487351b171a645b088729b1311bc2528d4b0332147409084f30186125a6c3c3ed1b0b1a5430785848f77202445988b90eee1e543dd87f30d32144c2888d830a721a543028661086630a26c1cc0f1b03198434a477785c622cc45c898b0d7e1cd442c887304622c0406a8313003e04ea26ac7310f4a1352364c4a1094a2d34317819b0eed020e04186c900dd35fe3ea878a9af70b5c1d44d79874e35343044c3f987e1a62680c2c91a021a624d8c9b1090d1d6e330875a9aef267c42a492783de230236bc4e118ad195616483a687fb0c1c31986530b1e195445f880b101222cc45c83fd10aa16fc2dd83f1116e23042a4845d0dae0b5c164892718ae1fc43f787910eba1dac2c386050446175469d8c29077a0f0c29988bd09b22aca62bc6950d321984614492788ba15242ef83c10c0a28442b246d7916e117430587af0f761ec44d0893f127a1a5434c83a70c22143c2928d4b124d0ff636b889d060e18cc32988bf10160b541fe88c10b720fc445b8be70f5e1eec4d0893f0d32263c2878b9510710ff636b889d060e18cc329865518ae0ff23adc66313850ff616a858f117e1a642878d77116e11745f387bb0f6624fc3ad898f074e20e40cf81190942053c1f6804f07f935de28982d50b1e202445c83f30a9214ac30587af0f76256c49f8d351a7306ac1d3452b85aa117c2958d391a69315e16a8c3e976303bc19046d78c66194c2c78bb10dae16fc42a822d0b0e1ea43d287350fda348c56546d7860e18cc3298655117e202c45b83f108ba358436b8c571a9620e428781a91aeb1a644e685369ac31ea43d287350fda1a5434c86130a1e0cb46aec10309411b5e45e88b708ba2ec42c78809116622e448f8587044608b442a85bb11820f0c69d86950d32184c30886610a1e1284081832d0e5e1ccc4a9893d0dae1d0449383ff09c229446144d3b8fd61fc43f78a0f0ebe1dac2b483ff0c16076402782c304b52ec630785490d2a23043f987ef0b761cd43ae84d510a919561838633117e194c5d8889d0caa34ec45b84b9095620e462b88bc9a77163c2dc85bf118221542a482d5045a34ec2c3853112b61ebc3054c57860e11bc4d78d4b0206045c287851d0d3213cc3f984970e6a03dc62b4bb1860e18cc3298bb1117d346e27984969763163c32a8d1b1aba143c45b86990b7e1fcc3f78855127e1dac16a8bb08cab163c40583ed07e235542dc85bf0f52230442a893f0a920b541d385310ca9357625c84ab1072348445e4d558b1e202c1f683f10b0a16e42a488c09a3712846a58119117a12bc41c4c4f87b22a6a607c45f181d2ec61d385310c15294e0f78c4e92d3136c2708c34861b18cc3288307117e25a445b845d14a60b44437830d10aa0d6c1ab83511072221c44e81a909720b8c68d88bd18361ca43c8853909b22ec268dca5305a221bc1c98d5498af21cc4434a53860e22fc4b488b708ba166c529860a8cab195430549b7874e255443949ab936e0e9a4b4c30d10aa16fc4ed430d85aa25a444e830d1356221c171839317ee21ba5f3c45d0b6a182a57ac9f1062126ae1c8830c92df11744d5464985aa2f9c171896e8aef19a4279868c8a8b16e44ed430d8c9215dc4608af518ae22ec18685f90a89315e46089691b012bd64b4889d0be2346c4374ac7861a21ba4d5c4ab0a7125a631a89690b1e19324b4c63512d226aa529cc990f7525a616a8307117e06a46b08307117e25a431a82d514a635e4460864d0b7222dc54bc45d0c15294e4b485d30c9125a631a89691357257c41c496985aa0c1c45f81a90f43358430343a588ba0e9232ac7a10b09192645d86910d1613dc2858d748aef15dc34686910cd235722bbc8bb09ee142c6ae8be50cce1a2a2a2c4f717c90c1e34d830713b5101e2cd89ab07410c1e34d89c70aee202c32483071aba16e41f88aa4860f230418388bd080e15141c78d77110d151618388bd118215dc2e9886f0a8a1e7c4c58655110e0d5c1a6896910a919560fa830f044235ea2a2c86f0b1e2b1c1e188b70b7e2a5c42a44078a06163c2bb869b11760c34346886f0cd2199c5f2843b0a8a0b440cf83a90e8e1dac62b4307918219242c785770ba622ec27d8655080e0d5c1a885bf110e2274171854915ea0ef421f83e70aca002400580370f3e0c1c529898b13220c3c5f281f50be221ba57ac4fb156711bc24a44078aee23042c785d310aa101c41c835906a6221c44e81ef05c60c3c39389430ada0ef40788ab2880f215434d84fb0aee195434688c10ba6101c1c7834d10de25a644e81eb05962bf232ac8bb0c4e19a43338495087e2f92203c8550aee19541c988c1110e07bc27d858f0aee174c34d886f059635fc4b485450bf617342e584071566125406680e901f618bc18a88b50e4e075c35d8af4880f163c1de84070ada22dc3cf8717184d25a62bb85d3033e) (ReplayFast.packedGroup 6 0x386e1c18e1a874b06a41d24e2988e6388c31783229c4707fc10783b8954f2a9c1f08e230aa6389e28384f50019386e70d86749c4b126424b843d07cd0b76024804b0685097617d80e7064502c612e80b105b92b7e17f8ade9c472a9c07d862b093538862f28a709c3f088c5854e1d88761142295c6590bba14aa66acb4b064207fc1078cd49c37197c1834a0d85f2283270cc0f91c25385e07387a69c2b19ac17b838506f1384e1078b4a9c2313645c44e0f89b21a32706c43f07d5382e168887a9c130b4443f4d0b8bba342c7004e07892e125407583b49c0b173c141c2bd0505380e2e682829c0317746c8443988721b3a6c8c5491b2137fe52582409bfb17d42c14dfb8bca21b26fcc38d064d37de16888329beb06ac1b381c3056225226f9c0f1093900a60a58029029d37c6005823e974f0bfc1db40b184ba02c41304b05856e2e9a1a2c30116090cf61a2833c97332e6431f4def88de13ec6944ded91fe17b42f98bd8955b06245564deb80aa12e409d44d788ce184463484d69bd319ac3378cb4857f0af415f81d69417081c5054de788f2031426b4de5871a25ea32dc65b0bb219d230ac48b0c2a159265bc563196e11a4245446d8eca11b4330897e9b8b11742994cdb8a96336a5d4c1f50bd63714187474f892a125c1de80cd175215a2351c6a30e9e0f326f1c93114e1375e111825e9b4f05440c5814c942f125c24a80cd077a285c18a4d87860e19144614d418c2e16b40f78ab50c79336627d8a6097df0c3c30b8568972f07943554b3583de15b258fc09d013e1832561c7411965202e32c8ac28bb7196c2ed86748f1f25842718b8a8a57164462d430790161e3c6a0889d060e2314295888705c6306c6de87208a570c1c4628dd70c662fbc42a83571b0e22dc507865319b214aa405c8bd101622f458f8bef10aa0c1c462863308de194c66c8b970fb229c258fcd41113a22f445f8bef10aa0c1c4628357110e0b8c2378da716460c440818721166a2684673480b963e147c4054b1f88de1e3c5f7885506ae221c0d48b1f1a8222741718307118a24ac4b086591b492efe16b85e3177d202e3198bef10aa1e3c0918d411016361c1f88dd09bc326fc4394da58622369433b4ddf85f20bec45a4ddd8f5216226edc4731379376636b853b092d375e32c8dd58fd61a526e9c22d0661273634b89cd0a69374623786331a9626bc36b8199092e373e265851c9b9b03f44de4dcb8fd6283c2b24dc981a2035c3534dc789be270a597c38d01fa2cbc4de4be984a22fa43874dc58c2619d262dcc5b0d29370e6d987e50ced37064a98da89b670b8c49f898b0e6a36cc1d04dbf8c66361a695cdbd0e811e3e41c8bef10aa1e3c695452b8b1e16ec4608549150615942b3852b117934ae18388c50cb2363c695835b060e231466c86530c3e174c2f285dd10de2304104857c99b30c1c46285bb19b134ae443835b1a82227418388c50cb20e841d18d2b033e0b0c17186591b7a1c84187831103b2033412e8c1304a936f632c8bf09b7716ec3294db98c4212626dbc4dd0cba19da6dac6770cea10cc26e87649b670cac122830e9b5f19641718db1065609141878721126e26843ef8dae9b631964397873112c21fb46d7c6770a4a2d5a6d6c5dd0ad936ae32c85dd05aa2b0a69cc2d31a7136a63a083a09b4f03344de495f8c6a257a6d2c0cd1b47136424b4da1862a0c3c06a88dc9b3f1b3c35886a711ba033c1884d9d975a0c3a204c4090275366e31a83510b76193a6aac4e3168b03645a287e50fbe262c3bc892e968b036453f8677183618445a24d0b8f36342a5cbc9a112b60c1c46286590d2635545cb4d0b8fbe29c2544c1ef0ada2a246854bb78b522eda560c2d51581365e2eb8d969b330b245df89c31b2f196c33a4d9593422d5a56bc3a315ae04e26c9c45d0b3618126c8c5910acd363e5388d8d97e21f626c4c2230b15361e2df86529a8318d46a0865306a22fbc42a4d6188de24726a0c307118a19645f788551a5716ec4608beb8d2a17745f54bef85aa1e3c1d04beb949a29c25e7c4a306860afc0cd839a976f07bc1264b1d8b222c72585c591176d2bd607b82171aa522e616a87e08f7718ac30f8af88f1f1d044d08307118a196434a477785aa2fac1d0452b83b20ef407e878e89ab25ac53843e587ca17cc21e84858d1e18942be43fd8aaa15fc2be85f307c90c3622e8536860f0c1c45f83fd061a1354443835706b2215441c8485161612e445e83bd179e11bc066849889ab0c341fe84d510720d6c42a82d50a56227418388bf16fe1ccc3b58be689ab14ac44e82e3060e22fc26a86468daf129424f819901860482323caf5196514ae18383fd061a22fc1a8834d06a62154443883909722f3c26ac0cd01b2298c45e430d89aa0c342c888c0861b0c341fe852b10aa0d4444e8307117e0d6c41c81a906ae221c45b864b101222cc45c864705a20b5c164886f0bea08342c183bd07ae22f406c84af0eee1df43f986d7091d191e18683fd06a2227418388bf06b620e40d48357110e191c3258809116622e44db83a70206041c3a0874712a626843b588590d2a1a6411986610cc6143c60784a30c1218ac23b85d30afa2d7410088b48a57167426ac3fd060e22fc26a888706ae0d641a6885510722fbc44e44d58f760b541fe8307117e202445c84d506a6)) (q (ReplayFast.packedGroup 6 0x764748469d8586343a1f4c01116b60b6c52d436386063a541c3844717421894008800b14ce2a0c56e89771d3201e434e82751a4a0334078824314820d8c32b861d0b420fa431e8e8f0f920cfc4b081cb174a19d21f4c3031d2a0e1c2238ba10c4a00440058a6715062b744bb8e9900f21a7469280cd01e229042a48b690f8e1f243e7895b141e1dac70085dd07d129065d0861d04ea0c0c48a889b03de164c121836316d229043e488b1141e0cfc52981cb17491a762238977070e2e8431280110016299c5418add06063a545428e99122e342c4894447888e3a644bb869c888f3a741c3801113763a6c74f8193088e2c145ad444786063a5474e83870022002c53382751d5225dc745844703b20a941618c9d150a219a223ce9d070e26ec008800b14ce09d475489771d4a25dc1c380110016299c13a8e9d1d523ab42238ca110c9111e4bb83870022002c53382751d3a3aa474d8e9f06e23ab42e982a903260adc04b80b70556073c74585dd10d22da42a487c9141e15a41de84570ba2005c28384469d5b244c2ee89169d4b0e1c4dd8e8b1d223a9445c8915145b28b46c84ea59172245a74dc3870022002c53382751d3a3aa44bb80b51d360aa415285d303b23a2c7488ead12520e5c45c8ea49d5b3a440c6819f1d5a06d404b839709aa3a924ddc66b13753ab67488ead1222213448b84bb190d3ab67488e8b11713a9616a8ea49d5714ac4324ea9840a3a4c1554d2b9a5626b2753c2d510a13a9643488b115fa2452751c69f0c992b7610285f715b93a8616a886292ef11bc4bb4e9f84ea00440058a67070e05d44648507002d3a4e2f78e929d3b09d4008800b14ce0e1c181807900e6005c2ab88c90cda064c3e6839d057e0b0415185d09d3709d4008800b14ce0e1c18181fd16b62f1403c80170aae232415f8193012d3a66008800b14ce0e1c33585090d1e3a5e2fc85f1002d3a561018de49d2717dc00b49778022002c533830312ee3a2400b85570cda18cc3184e9190ca342c4344e8f912e29f44564e8b8b3a16444324b11892a059c24c497784ea00440058a67070e0c0c7458b11040a155415f8e8f07ba005c2f788c90556064c4bb4e8f8aaa081424a85810a0e17bc00b4b119d1609d4008800b14ce0e1c7128b11092a141c0b388c9002d2c4613a83870606004400583e7087e10f42208b110552073c05a82b702ea0dc40c986310c6a0e72745c2750022002c533838717422a0c3358d250a0e033407880fd092a0ef421f83dd162207640fe8e8b10d22134477889b122a3a346b187111256283c3a74e8b9d16214442d88650b4e36b44a283149d173a2c746c5a90b6a23aa745ce8b106a2a244244e8b9d161c446b1888d151223aa745c92b141e36b418a88969d130f4428384949d0f0f6407d84989d0b1a2c221868c93db27b41924e8382e605dc055807a9d0324ac4b08a7f062139fe17b83209cfb0e4c2fa86690d1d299e1c3815d0cde23845334cb781b2351465b83129cf703642444c2781a23092515c5b3159a28ac6134e79864e0c7c17c8cf68eaf1d5c2c24e7787c2222a73ac2171bc939ce0ae81749ce3081c1924e6f80ea0ab2666c2f919991b060a986c09cdb154c51148c98cda2322735c273054939a6337815d06f12e7e2e68b9e96eb11dc5ba4b5981c60e0c0db8b589ccf12ec31f4e6583de1c0a6caccb31b2a1d026d0c98b1b41139627286789cc7196432d8a710cee17a426e89c2832f065c19f81d7057a0e6a730c1ed03ba1aaa37dc6fb03592fa647785b505aa0154458822d17d1397e4b88a0d1c321efa72ec203042a1efa72dc549045a165c2c487a90f4a1cd43f68e5995162b2a713c4971c4e389209cc1390e5a0cc2004c46f13121b5c0cc8e250012048272bc0af04bd366617186469b0705740bb4d1f82ba2c0a68ac62b0af529e653c83d71a29112e2258d8298f3320463c4757875e1d5a5ddc0111775057e007815e99df155c68f4ca585ae366263cc44f18f10fa62ce8cee87830eb41e043e587ca0fa2607c44b181d328e1c68ca29853113c6144757889e1d5a351c3ad0d450ff600583fc988f090c6524bbd8c6e311a5ddc34f17792a0e1818bba8fb70b743ed4a4786a2291a0afc66f02bd017616d805c8b2b16545414af98c6e2be268fc3031a3d33d617d8cf48f8b021c3e243458c6e0d12715c6371c55338e07e8ce2992703bc6494bcb90f22f2a5f2c8bb17c92f6647f8bd89bd319b46f44ddf85ee377a1f8c04d07e1230e18388c29cab074411f4bd18b3a0b541264aaf8c3e2f42120c05f155e099415a82409ca703cc10783229ca3187c2dc8a229c9f09e41be4e4d803a1b62725c62306ae0c8a724c3d70931391e2f8868a87f711742cd83fa9c8b26fc42c4e4389da13e400b43c7878e07dc2b44d2f8c4234ba6aac4af1aa92a262ee8a889c8311bc48448d9872617c434844d18336134428e4283897212ac4258d211211057e0af83050026002421188d905060df271fc61f0af938f62fa82ac9c7703ec3da49a7934e1a6202ec20b00b91d5e28887569c730bfc18087aa9c6f16f42bd4e3587ae2a762de8a9c9c6717b43454cb783ca32da718c5e11c5a284650886049c5f18bc24f4e2d83ea17846c84d3b8a921fbc69d875d1c3d38ae23b811d095124e61c3815b02ed0f061e083c71271065e1a18197067d) (ReplayFast.packedGroup 6 0x27d6229845513e92ebe01288dc974b085c59f4b5b83561b525a7c29902dd2c161058e6e805f082c01782ac95fb206c049808b0ee61f5c0fe82a695cf08c43534ae385d60caa55bc203042a1dca525ca0f0b2928b64c58a9893eb18dc4c4432f81760cba4a2c2cf138523262c98a2c8f8b0d2418f464f8686030c3b945fd870a296a22bc17502f2056c07c8772880f07bc529894515310e9628584f7002d09d626c85091cf623ca054c5fd0c6602a2058c93f123102a6335838b05822e9418180a90d1e1364284850b09ee09d40588ab70aae0a042e880ad06ed02c6181841d0126025444888f711e623ec0588af3073a2a1c5d08878816308e405842758aaa2bf2058c35118c636fc42188e5035212bc06c89f4815319ac1c582c10ba602a420a841d0126025447b80b10a121a044798275073a0d446cd864f11f6163c2df88e50b2a11745084275874a19ac5d085fb0b7615141fe40b18cd60e2c16088f7174a224420d80950126022c20e8415001602c4579839d05c62e8443c85fb00f60b445ad835b108606f457186468163105420e83a508a6025422a8303047202c413a8ae703ad02c611c8351016217ea1d2c20103fa17ea160c69b0a061a32056c2c108ad02a6181866b0716101c55b828106ee23240ac855705722e9400585d30bda2ebc70680a9015a0e7404482bf1c3a07641d28b050b7e276c5a786810f890e9670488971afa22b2056c3510472318c6df8b05074a194a054c00b00f602a40568089073a0d4411c8c631b7e292c58283a58b1e382448688eb074a21225d7c407156e0c0c3358557087711bc318440785720e2c3358ba506063a14285869b0d1e174c2f98445087e10ec203863103a6073c0ea837706fa05640ca8495175e0fc424f4baf8022002c00985bf169e04040bc81bd016a395a203cba5175e36fc2378b051c12101c4754bcd8446318a582c591160a0b4470588750b2a1e6c3d98a6710f92c162c886070f62283c5e68b0510f6165443a4bcd912616544464a778b4e117453b4baf974a0d441ad864b08de1f16181800b002604040bc81770f8a06f40ca8997015e128420783f0956f0ae41c5866b174a0c0c0058013002e057427b837d0d1e3a0c0e8827b03aa17ec058899106b60402543c2e31c5a07d454345fd974a240c15c889b11060b4458289150aaa08042dd857d0afe10fc2fe8cef044608e455b88b0960b17845824ba58706296a5adc0b112af088c4ab4b059c5a164461740b1840216ec0584afd8402268a55ece2d0f361ecc55ac591155b1784168860694cf117430249638742258c5144a5b86ae28324d4c9a910cd272e55682b5175d22e644b85dd0e1f30bc6c843e9833e0e9a15cc2b701320e1c008800b14ce09d455a8ea90e1e22e452d80b5139607f41f482ab02b20ae24e5c011070e2ad40058a6704ea3aa404c870f070e272a541c9f11281296e5ad89ca91731c3c04c8671070e00440058a6704ea2ad4754837502b20fa445c8a5a8e1f34ac04c42b7870e00440058a6704ea2ad400b8a830aae19b438782a90ba20adc22b470f8022002c5338017070e2ad413a88c902b20fa475480990e1e272a520c0ef064d272e3388a4104ea0a9445cc2c31d551c3e1c38ab504ea00440058a67002e23240ac83e91d523a2c04c85d3117104ae393893712861f7c55e40998022002c53380991d2e09d41c38ab502560a94101889b16b621a475489150ba60b5414f439f92a6040c439429f8b5230bc529412b80160e1c0088a6704ea2ad47548099160a3a5c48b85d306060a7c095886907d205641ba837d016a37a415cc44302e904ae1618915070e0ae444d8b3f01de213444d8c3b11621524116889b187622c45f4870f0b520b0c1288afd03e206fc09587330eba2c2a095c0530b520b0c46f8901066204ac1cf874112b635b2387c2c30b522bf40f883f311be20b4387895312b615241168acb0b120bb45e642b98b5209d418181ef057230bc5d242b98e22283c5294099870e09d455a82a91a160ae413a8387156a0aa41618da9070e2ad413a82ab03b20aa416180110016299c75489150406226c0fe88690606272c45888df105a073c4ad89a116161a5434c822b0cae198428783770f9a174405a8099016e005c2138c29122214042a042b98572115a6f1c7211a4b254c4d0887316c21a5a685c3870cd61a3c1c3827500222ad4154866b05560c0c1bb82b7039e002c533850b002e115c2e84c638c6a0d4c5674c35957e034c3534abb8e8a1ecc63183a693972aec4e58b7e974b09342b382230a8e075a582c3870022002c5338275156a3aa45d28b5b0552174c74b8915160a21a25d2cba50b660b0c64e42278d4a089a5d2c363070e00440058a6704ea2ad475482c3174a080c0fe81d9037e217442b88510ff2219443085a50c7a1f1c3e987c90f9e26844c58a0f0ed6319c30386950bbe184c3318c3506252e961c380110016299c13a8ab51d520aac2e98e97122a16944d4c63d13521f3a582c5ad0c7a1f3c3b582d50c0d2ad6008800b14ce0e1c03c8e9d150525de31e869d85c62ad2223cde30c790d8e74c897704ea00440058a67070e111c5d08a8306ea189403c8add02b20d8c1f48865160a21a434e859310cd2c161c380110016299c2238a8300f209d41ba815907d20d8c5d0862515ba3a6452dc2a51483)))) (q (q (q (ReplayFast.packedGroup 6 0x1292721c04900960cf2715c5031209389e34685f11c1f13dc3f44d27877a349a0b8c4d902e13536168898e812b12cc04a4d3b872627ca693c4d9093934564b08da4970307bc486400988de00242524b7196e22e0442744918c5612442c045758aea1a22651c3d71a2a2472606c3930a121a3c45d84950bf20f9a1d2c4fd1ac1022e04583a48573022c15c49cb8116272a15bc08b056d30260458e26980b022c74b4bbb81163a4a5a6c08b1c850266045809886c7022c1b14aa781162a9a364c08b0d912bf60458ca2801b022c00640158116005252fc08b180929160458bba946f022c60640178116005a05ac08b01691f6e04587da942b022c5a649838116260a508c08b14891f3604587cc812f022c04b4929811624a24a3c947061d27d60b78179099e05824ddc0fb12070f7c24e48ff8ad60ef424e48fb83ca1c0a47bc0d9032123ce287869891cb1a8470748cb871626ea45dc495006e125a448c4f30a0a2f62131c495092e28dc69340b3816602dc131487987123a92392c725061d210e333866917b1205e23a8d1e8faf199c7234773819a03640b14455884613cc0b4445388de2e2c26c891c88930f5c24e441d90f631ec48344159212142448b41699216141c27a8cb482c72984485412185fa0d0a04ac3c315c1022e04588ff02c6278a049c5b11599022e50a89030116114c04a809308aa10546a5863311e604841ad8e9f1b7e0e743288dbb0ca6128424f88e50d3623ec1f1858f022618bc31388f7078611742558d3b17c622ec20d85d30bc221e41c48ba106f21a3c3b981690fae082c02f803a883728442ca412188a611546a588f3142a240c045841b02420d446df88e5083a35ac47b441d8b36174c4218a151206117430287b1141e165447d85f5102d106e319808b08a6115420e8449011636fc472859b02422854481869b11ee022c6df88e508ba210c0d4881708360b0c453481788ba06a443c82d1114d106e22a84531c56285448188430d36352c20d8bbd11ee06a44798a151206022c3178a35112208d445d8389160a2bf2090c121102d229e6a683a6902f18cc60444498c66022c2298455138e10761a88e7a82c7058c47f87c712a6022c2298455083a0d441ab88a711223574439441d82c623fc0f488bb0f9e1dac3e887910f9224f43e389a10116232c40b8453089211544fa88f71a9636fc47988e50956166c22e860b083a0b5c16486950d32149462b8611077e121a4faca151206058c6b588fe88af1a6c328441d942a10546f489030b36117430586050a720b442e984d910f20e24347416393ea224452f8eb9083a2854481808b012a024c20a8de905ee0e143478ebb04122cfc1ce837706f22e8414e816308ad3af6010897c9d77174c3e7876b10f20b442cc8606883b2854481808b083a10541a482f5146a3aec45d8de9070a1a3c18f82110bf53aee3e389a106ca3aea327c3910c9d3aee5f188ba94bf27d44488a5f1d7307a445d4a5f8fa624fc48c8879142a240c1c284151bd20bdc0458095012634f41048349167e059c52f4d0b8d421a2a4faceb91a1627d44534ae58c6e0bf45724eb991e6342c4538eb701b23a7c4214eb78fa6262c3e389a11d6b348c1884d0b8fa624fc1d082c905ae262c3e38953164a342c4a04eb3835635ea384c01f12f90016002870903f13ac630083a090bf174c223408b8116217a757c63d12661f1c3e987c90bc63aae39b893f12c20da41d0817d0cee13146524ea985a214aa74cc2d10fc13a3e1688e989b3f0b246cf4a158cb2285472bc7e70d29285632c8c3f142a35b66c68b8a987f19646c74a1589b2067c4658817089228540d1852509ba2efc61f4d138cb23632685c0231196205c22483a310e6216405d817f19df07044a444e58bc6139264dc07502ed022e16a808b11fe206e64d8b688ddf179433a464f81de35b216fce6111ba034c188427580ea03b40bc408b9d1e193c4488e570c72090c40d8453012a024c04584551a9638ac74f88f3108609d447b869b12060b7c16a8d1311f616744e987e11186174c2f288791a160e1c67742759d3e210c22984551a9623cc257851f1cae193c44880d90c72106c16a81a90d3e08d4461838b0cd612845de810308ce064437586ef127a1dac2ce827518a93a96335868e95832b045c54e9f88a611545ca4ab789b22e2a4dac2d517ed193e3278383156d26ce07b83591366354c4da8e95840e086c68cc47307712ade5fa88ba8c9f2adc32789031d3621e2327ce950486025468c8e8f069a0bd461d8a0b0642086c3274d19956e21e416a8e95048623ec2f08e9f1a32229a74fc41d082a17ec04a8093069a0bd461d8321006a087c0e681cb067e0e6c335837d02ce1a3a55bce8f08a6115461d8e2b156d193e11f864e9d3b03cc1934e9b8b3a0b3474cc5e50fc13a5631a8e8f8eee229a4d5c9ab0a71395e72b889108a611544e3834d06b218cc73dc49f0243114c0498455024139be0cf80c89caf18e416a8bf710f234ac481841513a60e8446187431bd2283c72b4bf795722fda72bc3890d16174c2fa8a5311f535366a6860a8243128423b81209c1b0bd41a583229c03079c18a4d6d85ea0d2c19047d79036024c04580ed01c2059c3eb837c95d718dc5754d0b843208143b94cef854e0ab403a87d6985f0e141904be98136068c02b86c70d61) (ReplayFast.packedGroup 6 0xedc10e87950e2e2f4210ec039081e11644e2821c8af7013404b81d9080218dc31f8ced0fa61f4449f8791043a2e9c1db823d068e0e5c6bb421d8c6e00e4018840f08b214dc29c850f09b2128c315862708ea15ec10e87cd118a05841c981768af738742bd43d380d60fcc08c8637008a0fb422683ef15f21eec57d8a1509421d64317846708ea0244043817b035e143c0ca84d102920d1c0278061044608fc72a81cb06fe0f4c31f88671186199434b87f3127e0e8c63e8b5a87a71f4c3e4898b127a05c449383a99532362442a8597118105c62bf857d077a0f4c5dd848700f605c2137c06b0c6e300408c858f0752011c030840515f22bec50a84a10c5e119c1dc809102f6143c0ca84d1068e39541bf826f1ed61c843a087c70c76361c47e88db1052219c1d1896d153231f45d14f6b8b1e3612137c1bf07e60fbc3aa87190faa219c46186651e3e0b947ac86970fe624fc39e8c7d04de2a323eac7d50c7d249e7b5892710a93dae3e9898b089a0ebc0228df1817a25b26c4c71713162a6412788548fab1f543e343a980d618dc6008119069605240cf81af036a28541f6804d012e0ea45d383b7047a0d1c1cb8d8910ce230c20081d9150a155415f4d898b1e18fc6c287c6875318dc50a804d012e067c1d4440193e20e8a1d4c637142a10041f68d89007601d42c78637075236143e3863b10ce079c4404d8592b626846c24d8983b2163c1d4cdf10c76219c61882d511860ea417e83970e820d1c4ad8d889be31f1c3e9895b1316161430b830e80d7046431b83f115f22854250862f0122021c0d784d102920d1c6f8806a84b707f412d82d905b6025a7b4c3a30742028416286fa9ecb03b47b24f67923221f27b2c0e100313d860ff820f0f85051e02f80ed1ec2051c0d78096817b008c17286650f8e1f4c39b893f06d20e8c05e83a09ec7067c59947dd87721f727b0c063036a051a779c1af1de53d7e05887d291cb184447284889d93390c764833c9ebb183c2c34f5b8a4a0e8a7acc54f0d9a375260ccc1915313d5e75089d298870bf40908c4306813bc63358ef09eab3144461492f925624f44974da9934236a27a1c66b05fa3d0a2e8c2790ba13d4e5aa80968137026c37d4f3b8cca0b941d18c7d1e753d465ff88629e870a047a141d183a23d0a7a7c5091e9b19ac7a5c38b14d53d2630e8a6a85030e2c33583770502022c5354ee7808e3b9a5bec00f02b62df404b4f478c6211d46028d0a83a30d1c0e883769e8b13dc0b949f593ea064c0b74f43868e0ddc15d823e9e83085400c4f3f85960ea279ec21b0f7d3cee0be83a11e73028437d4f37871231ea79ac5f91d493cce168874a9e5f3cbc4304f3180ea1f0a797c8f1119e207445e82e50cca0e8c54c896d06d20e840f680bc9beb03c47924cb187462a644b683a103da37d2144c393071618fc3e9893f051232c442842898c7e1f4c4c5893f0f8e1cdc7978855109e0b943328a9906ce0a241d04f2f8c7e1f4c4c58f2f0c7e1f4c49f8c7d0f9224f44c587c713423ccc33283a315322ffc603896d18da1a5c0d581dd0ffa14947984f3397fe21ba798cc350d9d3cbe0f680db062925a61e18a0f127a07bc4b44c2d8d421a4203bc07702f125a62b486b5185a152c2a689688d6b0f0c507893d0d6a2bba796c5ed1a153cae0d1853499db19646764f2981c603cc3da49f193e22a62793c0e101da1efa791cf2317fd3c9607080ed0f853c8e3a08743134224ac54589749b530b2c6d44f1f83ce3c7a05fc65909c619dc3f2898b0fb226841878315017e0b9c06d86a70d9e144c5ab4f218cb2138c33b87e5131624fc3ec873705ca0e8c54c896d074237d60698df49e3f307c54c4f1d8d4227ca78dc5f11a1534160ff820f0f69060e0c18d049e330c8c1078e249e2f0d3459e4c01860211dc08e8c0101953c0650683211e020c7a78ac0fd14c53c4e0ad80ca9e230e841d18df5061d02f605e8df49e1f141477d4f0d8bf20ab277dc00d002e3bea785c0ed1e0d3c26076805b1e0f06d40a44f058bde1602781c5b715912a6e1f08a9a9e0300d43da443d887a143277fc3e10432160277ec3d517b132f60768cbc9477083451d4efb802a1eda77cc14b02a2045c03180969def204c46388e311d62e5c3584ef585920e82779c1b5012d3bc61c4868a9ddf03b407087b49ddb13e45ec4eeb8bea16022fbc5810bee17bc5ec84ed1541104e20981ac9dd327741ee4df5834637d2773c065012d3b9616a8be69db71dac76d453d80be00a40a680b5006a096a12bc11906a236fc523865107e22be4250862f0a7a318c12b814e9dc7194c770c5bf07e13b7e39b8a8c9a5b2acc333866907b9300e26c8d2c8f1f1e3c6014edd92c22e2a606c46f18193b6e3a389ac8ecf12d43b34b4d89da2d3271dc0e91c753b6627b850b15e5302e0818c0a9daf13dc2858bd89dab17e45ec4ed38bda1602768c4f517b13b3e2828ec29d9b16c42d288ea9d9711ec28481689d9308ec04b418b82e605dc0c580ab03790de61c583789d1311bc7444ec788ee18c25d3c301174d2d3627c8b4d001a00541db89889d8b0f745594ec3802a003400b801887bb0f841ee8ec1884a3afe00a801707693aee2aa86309377141c4dd4eb9915a31ec436412b82560c3a74fc4fb1ac13a5e1ec849c9d270bf43184e7b872631ea723c049009a)) (q (ReplayFast.packedGroup 6 0x1ac36480af029a063e0308ba6815f18dc08c814d029602bc3ed40918a120e4c5e1868e80cb0194048890901e204640328091031e242215fc4310d450246032834b01220afc0bd80f1112505ee0bd80f110c105ee5b480f102f50afe032834b057e224c08c818e868f07bc54c42bf8232019415f818f10c10afe048806516d205ec0c7c637135e11bc1f884a3092e126426584030a3a063c0a4417b8fa6262c49f87c70e6e3cba048c0650696024444980f102320d2c048885100ca224c0bd889b16d21f1c4d0863707a505ee1a5809100ca224c17e866b0c6e30044d7846f0c6201341f884a3092e1264265850507b20ed42ab8c22812301940bd886101e201940bd88611e9e21a408c806b012211bc42782bf0fbe26644f48e4910c90afe2378b8b1452136448e886482f701942d08b690fa6262c38b817b024603c44678f2505720afc43d417b823205ea15fc2cb03ce25d4129831505ce0ba401f8e4c82f7019415f853701230e1c15c82fd0c6e01ac0bd8347012207420bdc637073205ec0268a148a6f2da43e9893f0c6e2ffc5b487c71342220c43d83d388de2d7c5ab42bf87160bf43358a7b0c6e01ac50a82bf009a05ea032c065027e03341a583d311fa236c414886711321cec461866518a209bc3be87f30c6e1a5c29b850f0a4a2a04244473b86960f4c44c886700ca033407680e10f6a0ae444086d183ce307c18a43d380ca0d2c256863f0f8e26841e985478a8e16365f188868a8f12b431f87c9127a1f4c4c5893f0f8e26840668ced12da231442a896d17fe21bc1c986950c26195c3088313091207bc26c8c7b11810f4e1a584ad0c7e1f2449e87d3127e1f1c4d08065019a0f4c4288ced10d20e2c33588e50d2e3d6c39543d380ca0f4c1a5888f100204fc06680ed01c21eac15c886b0596151c2bdcced1135151e31b85a105fa12b431f87c9127a31943e9893f0f8e26844ad838b0cd629ec50a83a707da068c0d586951902183c30886610b121e1469943d3895a33b431f87d31316019406683d3019a3c9c15c8e0111050f4e256863f0f9224f43e389a1071619ac472869483a30bf40e842bb87461d043a189a112563ad2032c065095a0d2c43381190a6e230c15d83d28a6f12b444c882911b623f415a43d38c6e0afc48b837f8cb208fe2718d6c812308fc313866f0122147425143338cb2138c33b87e5127e079c79f81ab017d0afe1c58f42857712b408c84ab11da0d2c44c882b1052236c47e817b11860ad6332828184de09de3f98be284df0b9449f898b0e7a32c210ec7c70fa6268449f869703a714a41d1417b87320e5c04b8ee71e0d05c629b80a5074d01961a5811900ca226431f87c71342074c3e4893d0fa61c5c4ad88510b42223c400806b04de0234043817b035e052413b821d069618dc6008119029201843d5804f07e6223c4008af90f7612844e2846708ea06542688171068e225c111854904a2162416982c712f109de02783f3023218dc2028af9094213441a3822304a20b4c16389791ed509be1a58119113218fc3e388510b4218dc50a821d87da36120e9c6370c5e0bf425188870a1e2f4a0cec511191d019631b8c0102320d2c035826f07a6087415a804f00c20aec19a819d00ca219c3da88c31e3e0b9444082770446074c14084030afe244c54285490b2e0afc6ee428185ca20a446d88fd0c6e2be457d84670666245c2718f2101b62d1a13bc6650c6e0d1c0cd84a3094218ac233840303ae15fc1338913151a15240a2c6d10e7501960ce806b056a018419a82bb00ca051410e86371802046413b8280833b01ac15a8061066a0aec0488145043a18dc6008119073205641408347033a219c3da8e550a1e0ae41bf88810cae0fae6d48692866b18bc5d38af8850318dc08c804f19da18fc3e9871705021f2449e87c712b60244035806500c20d1c111823f03a60cd4201857f057e0ea42a485930b110ea63e9898b1182209446b88f91be10cd603581190c6e2be457d84a108ce11d40ca8171057e2dc4199886903de2452199c3931e8d0afe4c583a884ef18fc3e4893d19da011c31b8333066a066c0c984a30c56119c23a83b903ae05c415f8277146e01e44fa839310d224540f7857a857f2dc42bd428181220bf41cc8347044608fc04c8281110621a416581e704950aee03582b500c2087431b8c01023228547738ba7076e08f41a382bf0a8e18ac2aa84a30a1e3a2c2c2899d0d310ad610e806b0c6e300408c834b08f605240cf81af036a28540268097056a286c5d3823d068e0afc31585550946143c28e841907d6103c22c8d74856b18dc50a804d012e067c00d8f6311fa236c4148867056a230c78f84011e422204542891707b637f215ac2fd072e0d1c11182b5057616345d188808b1b067c79f87410e86256c49589750c2e16325d1c075070e0a92493cde9142108760358637180204640ec821d008e018449389c5174e0edc0e583470732066c25184671746219c46186651e3e0b9454c88810e4208144bf854912252e8e0ec857a938b046431b8af9094218bc1dc84d103960d1a493c061023218dc50a8ee7174e0edc11e8347072e15ec4338c31118515ee31f87c70fa6262c54c88550b42361210ec1d900d618dc6008119069605240cf81af036a100450a804d012e15ec43388c305fa0e5c1a38223047a) (ReplayFast.packedGroup 6 0x1e3e25687d48b13219c256863f0f8e268439b89531ada03bc34c850f0b12321c19286b58c462d922c4c0ef05f611dc0898f0b019621540a98a7483bf1ad448481df0f1e245a0efc0650d6a0d7c09188c903be144c2878913121220a446d822d0b2e152464d85490b2e08b45658dd305de040c08584a10dc20fb4176858912ba07c20efc91300b624244b2882911b603bc091822d0b2e152465e8e5b0f2e077c1f7875503e20bb464d8aca83e307c469941df8b2e0c2425589250b2a07642e9832513da0b8426c8acb03be1cba464c90912ca323c28780ef18ca254c3a08bff110228e4586821719ea1ed414488c907e1323e484896501de319439887ed0d3131961168acb1ba62b8c170810311860c946048c19840e086c3da4b719342348a5b2c2e10c5e2d941964057992a015a5afcb571a7e2e621afc35f16be21846a7886696bf0d7c03286b51212370c44c46b5983201921afc06500b60d7c5af885d10ae1fe4430886710a229b43e387c9017a254c42a8873071619ac7858103191e219435a885b0b262dc415c879301da319235ac8651e16219c25688510b562dc415c86b501da1e4a5afc0651832226460e839316be2a146854b5f87262d7a60ccc1916d1307644c888105c63072685cc311bba230a64dc7330eba161a632c06102992dfe0768c9a96bf2dfc39887ed1b523c72464c06116bd019602d80651961027e04f853880cb016c454806501de016c4578a6d0f8e268463288ad1c5e22bc1c882f70cd60c940ec88c90ba6342a632c39118ca38be5f1889c98cb03bc17b8f0b18ca0c92144c6231c5d019602d88a910a622bc53687d3127e12b4452889f100a0d7c44280bd17fe227443682b905123c2c3d6806101da01940a84f0b81c237c2144c853115e22a425682889d9f13cc767494f929e29b25adc1a316b525ae4b58b8a96d72dac34a4f078082010c1984c65840e319275ac15902e539fe2848391162e18a63148a6a9cb3195c5354e5594d630e4313866907ba126a726c66b14d5390e01983e68d6b0ae443385ab0cd60e2c6f8879300ea29ac26c850b09ee1ad462981d914dd2dc65b889769be30c146f84c2f85ee30ba70ec0ef1bfb0e0c73f4df1822630226efc327141625c479e4ddd8cd629ac78d8ed69b87245c32c84e31b851b7e0c6839c83bf0f0c49e86b515de121c0ef81f108d61ab436f80dc851329b43e9893f0f922214402889f114a228c67680bd17fe16dc4b488b1113a21b445682890cd63c726d4c6570d2936260ae8f449b0f3a841d04d7785ee266a6bac5f51de135b61c88d4f99da21a269dc215064911160bc868f088a01ea254c2f905f618bc3118ddf076e1994254850f173125961c18391071a230c48b88810cca2ffc27189649a670f2c2b4443d80ea05e40b7803b099e10f268cc87f078621d265ec9531342396260cc5a1183132c645788a919da22c2647ca6b0a1613dc7968c52990f086c103879298cb086c3d64c1f871e2c32492c5a3183e19144848913115e0f0c2a48569124a1e5a60fc5a30f92306450788af115222b41e18a1c98331f1c492c95b12a62492604c4771e252f46712803909312f3e01181c10db12e8e17382e90db11b16362805696bf0f6c10c8cbc93970bd41a78afb139628da57dc06700be011c07b832303fe084468c8e2495031f6c0a54a3781ee05341918e53009207fc71183b5093127be4ad89a10b0e183c349436d84722b7c2aa819706da075a4e5c0e3022205322a3c3f11a4104862ee893280d727bc07a83b680b718dc02d834f1396019c51b834f023201ac2a38a2101da0eda025c049009602340478e4302420e6a51bc11101c205324fac0bd14d9272e02d834f07e2151a4e2ca990e4224dc39b87451e75251e1728c188807184c307894680b7016c31a83530ca21a7c3278402933b189c3368c0892f30e2443548e587461d043a189a112562a2c18744038806016a3ddc93f15451b263ae8b1c880b2fd418344038c6a0d4c3298119080601ac3648307019a0fc42028665029e067c6288ea7186d1b2631a83530a8f0464364453785fa19ac15c82dd190910c6237899a817b1f4c4c580bc86e70b4c0d5874a817b25b405e8a9886e31a8469d43418702220a032c19f190d016e091806511ea2084431890f00b60dc445f834101de22521b8c065121e016c4318b690fa624fc5ff8f65057221f202dc05b1eae22fa1a0cb690f8e1f4c39b893f1e75016e02d8862866f19640c7c63d02f72fc43e3405b85fa208c5b487d30f9224fc4b08bff10fa0ae41c3818f122219ac0bd87cd147e29ec0da8b7d02a2016c00c418f870e0bf44118a711716174c26c8b550f9a1874336866f1d8601e40bb817906e60dc44e582a882f70e1c17e88230cd61f3451f8a7b036a2d545be84f70a160064761805b1e160cdc5c8406b8c6e046436480af029a063c1f84065886205ec032806b01ea18dc08c846f066a2f3c1a04281929e18f211fc5e50cf105ee0358431050205ec48488c3122e199411f417b8a6e03bc0bd453781de14da140c43100d6151c46189090c9e1994433882911b623f414088988e771fcc34a45478a8e193c0bdc17b1125151e3278537895a18fc3e389a10a8d10c6032840385fa18dc08c86c905ba310c090834107e208f41cc80971dce353a1e9c385063d01ae03286370232))) (q (q (ReplayFast.packedGroup 6 0x202e2f2880a86bf19641af4aff99a625c47a08326805700ac431805b0a192336431850d8eee22aa0b7c16f02e601e414c88cd0a192b063198a6109320f5c1f88d4b094a06646e744278aae1e82144cd5b0d2d00e63178473190e0c8a015c0390512109c01580f110d2196402d885308de18cc53084d90d6a214469289ed8fb219da01cc05b0056109c1448039158211bc31989ed13592b0635a88848ddf1d0c4b086ee86c70d8c1c3862f0c4e11c423983b906ee26ec13c800c933b237c32c8c2a807300ac078842714c213d4283846f0c660a2402d8ac1167a00e418386651a4a2bfa01cc0f108de12647238f0b070e0d8c1da8a9b1d0e01d40068039133a09e415582a50b960b0c62f86310a3a37045b24b3d85c62cf43a087431a4a24ac32c897511052cf65ff83a1074636bc4414ac189b22b044584aff8e8226b253ec43f0bf529d617c83b493db1d044dfc953197a2d846e949a797c60c1a3d0c3031335109e213802b08de0a244d3886710d2214407b87a0934f0a244d3802a9363254c4d0832d1ab62d5a4d3c46f1942245c6018ac092d30854210495581120e72213c05b005611bc144842710ce21a407887a18f4221944f489258cb21f4c10e893f16ce3d6c5cc47a1892e126426c83d716ce12dc42d442788de29f44578805113e2294458865901e20ad445685ad03de350431e89330fa61f242ec898b141e25846da830f062a2ebc2b442b5892e126426c83d716ce12dc451428994ca00aa032c6a11de101865f8878a80570184430802b06fe21a2015c06100b60194015850f0c662dd415a885101de0d641c88289064e0c84329819f190e0be42c788650f26085442785e105a21e8215ac50f0c662dd4289885310c2048c21385290a4a0ad42928529124a1cbc39989530e6224f43ae87410fda246434a8be3109e183c3088307090e0ae43c980bf10ca3a2c1e48756924b149429481ab0a261fe442e887310b208cc1188b5b0d6225a43ac86e30e0a1dd43be895b127e262c48c89a6856b06ac42988610c660fcc3fc885710ba0fc42cd84a1093e040c23388730e5e1cc449e87ed1576121c34a82c90569109e42988610a1e18cc5ba85130a22048c4df863310e621640818233094618ac23a87e70ff2215c34a8be30cc20c1c607842705ae229c6bc858f1d16174c2be81d91af9109e3fc885710ba1ac462b86e3084e042c62980d315060e2c48c83a7109e0b0c15c82790be21e4c03a82a887d31d6c34a402b80ca01844aa885101de0d644928391064e25c4190830705f219943c98697042a00ac3f9884f02a224fc16883e892ab0184430805b10a601943fc885d02461a643f987ef127e262c39a875d123221cc42c884f020608cc11883930746068c0d58b5b0d621d643718705134e18cc4aa49a782160fbc00080d3163a07ec50f49698ff2217435886e3021625960698c2492ab1a643f8879107e612ac22e859b07e237144d384a509b2325a3cfc2e312a625fc42c82330eb51d564e685350c2226c239dc6b511351c6e16a8513074e229c3a0845d08be256c4d08d348d6b0d64299458985aa149e57f83a6881f199457189930d2d0efe4aa8b64851303bc1ac83bf064e054417c828900560eda1dfc0ef06b20c82030c77700c10d7e6d9873a8667030438d42df87220e4c43542b5877e1d6a070c66b07160384182815b1a860df413c82730dbe05bc0b9807909ee0052137c30502b6393c00a40bf8cd60e2c63d84f70a1601d410c8a6f00190186032805b11520184287805b0c662dd428982b512ca22c42718659114a227c40286770fca24fc1378c7d060e0ccc43682b90f5a006c69c865909c619dc3f2893f18fa262c35882df017d0ad62c48885081e14a429388a5113e201415a82d5136a0e9c436874706be1dac45685a90c15103e2c488850a1e1444452889f100a103c15ac2b5060d103e3198b75114a227c40282d5136a21b41af82b9115a1eb40f785a900361ad4207879f0f52071c3aa83ef1639103e16a88a5100a048c38b840f04562eda35ac5a912d211743d8860a8a6718cc59e406180b6018429986b492cb22141ac8b3c8a671624299888492bb19ac1c5880706ee0de413c827302b23b647a9458981de0d641c8832105ee1012299c4ab114a227c40281231e461624436830706be0ae478588ad0f5a006c29987f30d3114ce2d482d5127e103c1d385311a01103e16a893f0e2e0e9c5f48b3a80c3016c03043eb87da2c7214dc66b071609e414d8ed90d1d018635a8061110a03bc1ac8391064e0c8417b8ccd060e085433283eb10d9018640388a5113e2014791858910da0c1c1c982b90cd635fc03084d90d1e17e42f88af302ba2dfc3d688e101c2350c1be8173057a1b7a030c66b05720e4c29a8061033e1eb4070830502b60df40b982791db1018603a80ed072614d42998dc5033e1164451817900c23b640a885f114de3bc401c864b081d249607783591bf91e3e2358b468d6b22c42718b571dba1faa2c4c6650d2e09bc3f9435f8bea0e4c33582b91e161a3c3d68ed9043201d453741df87da3572043ca83074501ee043807a80cb0d7c03281df10c2219c256863f0f8e254c6b680ef0b1221943c7850f0d6a0c940ec88c98a92164c256863f0f92283c3e389a112b628741e183c90eae1a523eac1ab059e0e9a3abc6610ead) (ReplayFast.packedGroup 6 0x1e3e50e80dc8213226408484ad04bf18fc3e389a10d320516292894e82132264256863f0fa21e443e4893d0f8e26844a98123143a0374177810881bb03741964109913212b431f87d3127e21ac3e389a112a6223c40081230dca317a043c109021e00ac0a283711102097c241852d010d0dc625588ed1052236c47e82e30056016c09183711806244c46180c10e421d04592894114ee0e841d18d5103ca034c35381ab0a521b3c159840e8183199417189530e6e26844398369180e1a5c06084c913f1097e41488db11fa097c370c7210e8225046a880d31291097e255882911b623f40918953134221cc12f891303ea2c9439489370d7a1d141d083a31aa21b9416782c50a52034c2358697091a0f243ad425f92a6216443989a111da019c41488db11fa048c2de825f04622c944a081f301a61a9c370810b0d3b144c34c41458212043c41488db11fa0b8c015805b02461e3c440837112261a7426c84e109b62604390874114ee261c461896d08fe034c3328cdb028a1e7a4c3c3710ce2300c04c80e10f6a017c10580ed00ea00ec79a83e293033d240158371122620a446d88fd05c6016c4a9873710e61d544c0898719b63964383498781b60f2c5248a7693030dc448980c11302300c53488c29303034c47683c3186a1df44c5896d1c9a230a3aac4670c223492383c2e31302349234ec913110220a446d88fd05c6261c34e87210e821dd43c58965143a1c1c39787550e72300c3cf88c28e0f21cc3838858943b144c795479f8cca3c423aac7310fda244c47683c316d51a761718913130e22044a989a110e6216434e878d127a259438385130346301c3aa88c30786300c47647079052236c09187068d3b254c42c887313420b8c489898702461e7c34e498781b60f2c53b8987091d1e7e171822e8f1f20a446d88fd0f1e244c0fa8b250e421ca449b895313421af43a2887307420e8c6a886e5059e0b14069846b12ca1e145ad478f8eae136453586691bda30b23abc82911b623f4171822f0eae1d046a889488eaf0b8c117882911fa254c4d0887310b21b943a18749125e1e4406d869c8dcb0e846a882cf058a2ed4085469d9052236c47e823100f908be069878e82e301f4085822f17690426256810f0c7e1f1c015805b0246042434e81710da613647a48a6b0c4e195c69246d3895a18fc3e389a1089e254c42c88731e0e1f443c887c9127a1f4c49f8abf12ca3394085807d0dca08bc36983a983560e9c052853882e312b431f87d31316036c1d48a1e8213043c256863f0f8e254c43989a1089e216478387d10f221f2449e87d3131624fc4ad82e30056048c50e83f300ce2ebc5ba887f10e2164c2a4823114ee01f4069846b02121e143cf897f03561d5c0b84a7781b6351250ec4ad0c7e1f1c4a9885910e61f2449e8a7716ea21fc68c887110ea30d450e81f715cd29de57784d9095a18fc3e389a1089e254c78382e314ee29ac59e865718552bbe256863f0f8e2684227895310b221cc78387d10f221f2449e8abf12ca339459e887514ee21fc57780db0e0d326e1aa8a0d13ee1f0c7b08e9c992f19c404c80e10f5532561c985f5185a142c6578f1c991f0e44643c0ef12e2341419344a9872203bc1aa8bb1064e083c2544bb186aa2ec206ec0dd18cb122436dc6110d29037605d810b0dc21b6c06e802516d5317e691832c986b034c675407d8d661ab435386e50216020403e8ce5087219846194c038726019c338809901c21ed4105807514de3b5c5bf815d01da3bf401d4baf8b7a1b8a1b8c5f5072630b476b866706e10ea6338801b03ee0ea404c80e10f4d113e227869895cf29b43e389531e0e1f443c887070a26068c186470782162b9c370469d94da1f1c4a9885910e61f4c49f828705c6090c2ad869d038224b46a880db01a6042c0fd87070dc92e0e1e18a1c92931c843a08941164a0e8406d81e1059e0b144a44b7585c629b44a7892d0f8e1f4c0d180db01a6254c4c58f0710e62c9408581e103ea1b8446b86a68dc71f1c3e98953127e262c42c83a1164a088c1618b8284bf20a4390893712a61d1443988591aa20e84111823305860b3c358825f0dc6084c100810b01721ed253bc88110ee1ff44388a6d017a21bc1c5866b14ed2bde1c58d88943b283c50e4a7794d613dc2858f2d1795043e015805b16ea0d6c0878baf1109043e5ba802b06b6016c454810f10da18cc6df8dbb114622b40fa8a158bc20b4453b8af68e030d6c31984770226194c77084a4821f016c0158b7506b6300c45688a9100e19c40878a15184a1eb40df80a9060e0b9433288a5113e20143198dbf0ca6228c2c7845d17c6152420d87eb05e617542ef8a0f0d9a0f1c3804c2587260d6c601805f01da01d46d38151007606d404b8dbf05b23c341f14a15841607f43d6410f80560d6c087835b0c66044c3298ee11429300e6dd85bb0bea083471f4b7580b622a40158b75110a0d545d74b7580b622bc40388a5113e2014338802b16ea29b443680bd0726227404c80e10f5a082c076807514de3b640bc8b55035e025c5f4c2d91cd52ebe5d7839112e207fc10787ac975f0e444b88e7896eb22bc25688a5113e20145b2ca6d167b1f4c49f8d510f8e26841d083a3058a0b3c35886cf167a13845adc5250eb61a5a59ec7c9127a1f4c4c5872b01b630d446e81e1061d)) (q (ReplayFast.packedGroup 6 0x42467680dd115d042645880dd82120e1c0f9407d81ba000403e810f895600ac08784e31716074e3ec87e5134224fc0e98b56821f103c477407d80fa00ac00080dd06fe043a03ec00101ba10d409182e307c619642718b8b045e18cc39287d90fbe1f8c4a989a1133a1d5438387790f223c1c439844f1652071406d807c87c7000406e802b086a103c1ad86331b7624544178901105a237c171812311de0f0c0a483e3060e030439087410eea2c9453b83111aa20e8c61a81e5019a067c0d586a71df20abc36743e3905e3c2c04c8f270f7e017c03a820b087a369c01d81b5012e0f8c16c843f15b50526480882d11be220c37081f512a62c940a48872886b016c01584350956103c451443580b600ac458840d081f1a7c52b440d80b600ac2718b8b0fb21f7c3bc89a106b618cc6dd88ad11460f0c243846719ce18cc1ad8ee3093d05c606d8170821f0d6c44d8a5b079e27dc3df40dd800200ac02d8cb10246037425684ab122e23b42718067028a220420d82e303e61c945c5810f03b210343f2414597161f643f289a1127e2d5c2948aec81bb32c40918145122e138c06e841b05c607cc5c58725021e1f940ec805f081b03b43dd843c81bb048c08480dd081a103c03380ef064e05340898d04828b32c42548145081e0d5421a414594da1f4c49f87c712a6048c67681f310e620bc087810300be03b403a820b1e12051421e44a98246042406e857b081a019c67680ef064e05340ff820f02261efa228c0cd064d106e4f3841b113110d6207841b8412290206ec40f081a03bc193840f04220764091841b122e2204682891309c63c2c2f58a29118613543ec87df05d6068c6d889a10ef2037220dca6d0f9233b44778b831229103e44d8ced113110361aa857b13cd07ce0f9865909c633b433b88c301821f62084c40d09c633b4084440d922e237c416890116ca220a0f9c91711be20b448089f51189043e78582b90f7e33b43da400183e60004087837187160e4c18382f39c16274a08bcee1140d043e0f9802b193607cc015800106b6224c08786331b7e194c6dd88e70b1e241c22e8e3110f6045c14740b7927e262c39e879e8167019c2df8b2b081a10dc2288089016e37fc05941f3800200ac08781f306e20e4417943ff85a20f962f08c5a86e300ac000810f03e60f941c8837087cb0e2c147c35b02460a3a1bcc5a70bc211745ea41f3821e0004015837903e50ede6df888c86f30de4179c35b095636fc44682e306b6048c3198dbf1b7623ac543854910ea045c183866501822f8c4e987210e821fac16b82c9153229dc6a882f31ded07ce000802b03e60de61ad89f714b60f3c1db80ef06f22d2c03385bf042228121e7c0f31c250de61ad89f714b603bc70c8b4b0f02076410482110f0e28543d341f3821e00ac00081f306e30d6c44788891002200c3198dbf0e02194c6dd888d0b1e225c22e841b078615242f085d50bbe21ac08b828d060e1eac33282eb17c606fc3f587f1141e0bcc366875f0ad211a41ff8769003e1aca0f9c10f000200ac1ad812303e60a3e183866501821c843a0896d074603340cf814b0206304c43941f380560004087866b06b618cc3298ee11b7636fc1718195020621cc4a98741022e246443a87fd03e5045e319835b0ca63b840ca811700921c043388099051a0ee420f8c44851b082c61241f38e621fb4227872f127a254c68c887f186a1a5430881f2832b19ac25284a10c5e0654268837883f316ec2fa820d017e0f942c141f390e21c843ba879714ee121c26c84e109b61a3c66d85d3035f169c2b241498e5224dc35e8745186a1b92000c02b000207e40158001121206bc25b88e700ce043c47888cf103a048c4498149071607ca0a4c0011212224c01581af096e239c033810f11e2233c40e8123029207ce45e80c1017a1c843a0863d15320e8c1d0858f03b214a41618dd7081d05260008909112606bc25b88e7021e23c4467881d00563c2c0a4810310e61cbc39989530e6224ac3a087ed06e221ec3ea8b251aa20e8c1d081f303ea0a3c14685290a5a14c416286970daa1d6c3a983cf08690dc6033867101321f0c792820b00ea00ec53783d50fd2057427b8b7e82933c2c484814910f6097e7af89e2829319c404c81490f861d1405f899913d2241a0d7c001021e242401581af03f30e4464d41af91e2233c40e86710246224c171863f0f8e1f4c05e8953127e22f4439810307163c2c0a4887b0dca02ec496414981321f0c792800700be082c03a8f09029205160cf81af074e025c1618e6a810f154c2f6857c8003043c000802b07220d5464384ad0c7e1f1c4a98087065a040c254410b895a18fc3e389a112a61f443c887c9127a1e3a043c2e11761000608781230002021c44c84ad0c7e253c3e387c90346254c4d0893d0716221c33282eb1732149406e40878002043c0918087095a23f446d882906e2042a043c393010e097c47e88db1052042e440838b118603043704087810e04263ab8880810f0b8c49680db0da50006087802b0486048c0438899095a18fc3e389a102120a1c4a484d91e92325444b8001028a2a2a000c4ad0c7e1f1c4d08953111e222419681030a9630cc373870b0d3a042c001800103f2232434c454b8cc2152c5cc8bdf12fd252644c84ad0c7e1f443c887c9127a1f1c4d089531a46) (q (ReplayFast.packedGroup 6 0x2e1408b43fd856635541b9c4af07fa245a159c84b19da213211ac2b30002212c484890f035208d4461866b06e613647a5437380020acc425890f121212bc06c892f0e8632ca159c0010566211c48280d9170a18fc3e9898b152a22fc1b9872a87ff1a641d8c6110cc231e2159c001048218fc3e987c90d7e24f4130826505660ec41fec63f07c71f4c1edc93f19650ec631f8001108202f441c837387160ad2159c001048218fc3e9893f056632cc42242b38002090431f872b01b21f4c35f82610f9224f413287d10f22333c4b280db06e620c405e8839071619ac5b282b310650dce31f87d3127e35444c5837318fa1ac473088dd061d0ad626c8e4c8553142c27b87e9101a17c415442b3851a29aa147cb7d02f201d43db428d8ce20264335850b09ee09bc77d87b70be209e45bb426587620eb44678ae110750986020881d11ee1fd2120c4bb170a2112117c0ef1bf102ee2dc85830afa0f6c661403b804621cc05d803a82db0f5c5988e950931042607a89de80770e841d1885901420acc6774001805600040b6803b0182225201dc16d000200ec488805b115600ac1178109121d08be6de87210f8e1f644a0863d14e203342c7859f0b26174c4748a79121905b6000803b00b622ac015816d121e08bc35a8894845f00ac000805b115600ec0b6890f06b62444482882111a623d41218123043a0b8c32c882111a623d4121846708d211ac3198dbb1a4a243439087d91452196c53b8b2511f629c210ec65905c63d645f887210e821f645928941043a29c45c5802301a6137c27387030aa2070430d873510b105b6488890502da12c4033822f112a0d5432c80ef02a2067c72b422f8cb22fc439087d91282120c5c5421d87463da40bf8c75132621ca0b6c911022f1964059c17b0c7d00ee532800100b600ac01d835b022e02cc474859b02da2254120822f056a22fc1c7890d0cca0ffc43e416d80b600ac01d835b022e02cc00088ab104223d409182e302da074c45f40b386b602ca0e9c66517c6274c3f982d7059224fc39e83a302fa1bea0b6c00100b600ac01d835b0ce222ac054816d10fa0b445438d7d121a07642dd8dbb03a62aba0b6c6710152208c070828d003100ee000890500b600ac487803b112a22ac1aa816d117e0bac1fe83e304c208741c7887d04ca243433281650a92164c31e87c70fa61f2439b897f127e283c546847d07420a2c2b2421d86aa283410e426580ce0bac1aa82110bfe0a3c13243fd82da22fc258816482db0d540b642b78622044e5f8872080770004487805b115600ac01d88bf0226019c1f186e3056e27a448643e38b1e0f560f4863c856f243c45580670b7a1b8c4f1403b8002243c089802b056e00ec48643cf862224ac3e489e88077000402d88ab104223d40158123007621f40fa8b250e4224dc4a9874510e60e8c0bf8f6880770e2c03380e105723d9400c820b00ea29bc01d83d51d86057427b8176856f16f4335838b1e1629ac27b850b1d8617b42a981990afa080400c411380b600044558905104223d409184b10c7e1f1c4a98112856b0d6c2dd821107fa074c00c82fb01c60c8a130c20f00be0994130828f8586255a117c35b14b608ba120c35b0bfa0e14117c3cf043b27dc00c41f385a2274a0e9c5bb06b609020dac5531da506662a985ed16b905b61c282f7141a27dc729801882cb07a431f411390e6216431f87d3127e0e841d182b3014205fc37d407d88e2346a000c0010056030403e410f8422354a060c35501ee11bc24c8497022605b42378499064e0c844d28a0d041e188c72383b480fb0304015807d02130d6c29940dd93163452060c07d0182226c084889881830004237805b00fa00ac091819905c6037448b882b0cb203c40878953018226c469288731186019c311861d0206125c52a81b502da0594508410f8cb20b8c39087d91b49037623781d308f6048c08781f30cb203720f9c901105a237c078846f1d12313c24c83d7122a07cc46280bd13d107ce6f887bf056e220c0fa859312ed074e23d812301e2043c25b88ef03a6368c5c5410f85c618fc49687c70fa624944a9899d131620b442c810f10e5066645888af033211bc07882b5115a196410e81d30c7a29c45c5855f0a5a148447241998cb211bc07882b5156222b20b8c0f715f628dc23981498646084478c411386aa03dc0a8814b008e017c57d811314e9051608b846f0c6636fc6a589af1b76066428e841909e634a2032c5f100c9043e59280bb179d01f6532800180fa00040878909028a1ad4449414580b601f445482e30002242c015810f12120d6c47888cf103a18cc6dd8907028a1d043ec83a1074635440d58db116a6398a0a2c633121619642a48706821f242c084c659124a18fc06ec1d30cee148429687e716ad01f601580dd0002103c06e800100fa0dfc39d407d800201f406e810905c6016c0918633021e051432c84e3171608bc3ec87e50fc6254c4d0899d0eaa24fc3c8885910e61db46368b471aa20ea40b8414580560d6c3198dbb0212043c09188ef122a0f0c0a48387051d042602d88b1114612ac20640dd80fa000402d80dd021212b448b889909c605141c6888082130374091837f122e22c444d8a6d129e1f1c4d08383118a2d7c17585250215037609180dd095a22bc48b84e3028a07cc1c3888081bb) (ReplayFast.packedGroup 6 0x2834649446b872211b4240437f875220c2099c0330266000441a837f08d620c4236c39114b6324a235c37f006604cc000883508d6212423685a905aa000438785e11066080c649446b800200cc41a846b08db11b41c2840488d7081c649437f806604cc0008847106a11ac424837f10620d5c240838f106628546df883e89030d5c66a437f89020e141bf848397f60c1a240c3a908eb0bd41a6832088d700cc0998001106a11ac4f5883088d700cc0998001106a0e44235846d98760ea2235c21b040e1edc17d8321069a0ea63bb88368267000442388350d42212c5368b850f8e1f4c4d0893f06fe04cc26c8da90d1904ce4258a6d0f9224f43e9893f0f8e268441a837f18ca212c53687d10f221f4c49f83a90f92283c49e87c7134226643fa883b019a11ac42485a50902319c24383c90d3204cc614446b909629b43e9893f135a20d4418821106150dfe1c78df707410c2e4188835064e0c941a482e1021620da154c5f30d1d09862dd85f5090908d634a80590cc21a9436142218cd6296205fc5db128900ce05f803300022114482890b0cb206564c68cb280a3014409d410d92563a0418884df195502fe0198235000202fc0868001017e036434f89110cb234ac4318195115607e60898940832b19646cd8beb121904ce1648aba817f211c036c37f109900ce0198001046a01b41c58307120a28cc42240a7817e1622043c7431256021a036c033120a000442281a9046a01b42a1830680db029c0008033108a241465987490f221d1c3b5874312561d044d0823500da19ac21a813305860aa434785f10fd2057423a8b030a1e146c5458b6d061504ce482819503f2098445440a7800200cc422890519661d1c3b587450e261d0c507892b0e82268411a806d0cd610d4430822105aa0bf451f8a7b13c201cc09983151ac6033406a80a68617057457b817700e606f2154c2b90cd613dc154826f1e610656319890503520e9c4db87410e8e1d24081895b13421dac3c881f911ce16fc0ca83ed0d322c742878907094618ac51d41f98cd606a41f984b908ba2c1c0fc84d9120e1a3c2d38bfc844322a417188450352256443041338cd60a1c0ec81ef14de383c20e40bf8b3a1c6a053c635057223c44678c010f8602fc48385a918c21a5430786630ad2159c2ef87fe80db0004019884510f624146a6874312561d044a98e0b026622a44398941025221146a6874112a621cc09381a90e46041c08282e31c8a1d243a1892b134223c4467881d164a078435586ad0d2a08cc30786610cc62c042368c0f00da029a099c0010066211448282350266218411084b904c302dc473422190f635343a089a11c1606a439182211a46191a110c87b1a9a1d0c49587410352033c110830b08d508864d0887b1c1623c4467881d061e078435586ad0d2a183c331846d0bce116c6bc413390f6382c5fb4033846a0004019884702660e4c43e822107160c1a110ca95126e1d1448c4133800200cc4238235026631cc45f413381b2098425988e9095621f41108727126e1aec3a283a3026604b449d88aa844319ac21a80d91282088445581d9016e120c43184f71cfa2e02255c6d11232218c3a180b71256250445542618cd612ac43e843509621d0c39787a30dd61fac13044b181b220844698671125624f44978c1b0442186417382e903b22b843c28483004e12fc355878309d512ae1688919053b1d0c4958ab9183504ce33584350572208c3e680b700e604ca130c66b086a208c13088ab05c621cc08281070962067c0d284ab09ee0574132829d0d1d12ae33582b91046234c47a8ec304de12ac210886300362f5a258c2e30cd6036441088d311ea19541d38ea105ae12ac27b815d09ae0fa463d87851a6e2f043be898b143d12ae33582b910463b0c137848304161082130c66b086a0364411867105fa1f340398261033e099476184830b8a076434c8af10e521af436d8c7889531b243f744838cd60ae44118ec304de29bc03a8420854f17c413c82a68267218c75083a7033e04cc1328b3b1d8609bc48680bf08410a7603a829d1079099627b8e7284c318d41d3813505863a8408183510686088c585890d041a38f20c8c5a70b5225f2019c033000204360d484af01b20e8c32387410e861d14309861905c60b9c17489a1125624f4376869715c2088413282610322144c013810c887b138422d8538851b0a341f4437598ae0a3634c82c90a4635e213bc65518ad02de1a88dbe806700cc1c98001051a20e463887f51076210406d80d304ee0b9405b42bb8cca044c54c428d800200cc1fe843d051a0dd420680cd033e0aea21ec831171e26b416a843c806700044198033071611f2019c001106600cc23ec1f3107100ce0008235106624643a1892b05a200cc043cab9062100ce4198671019a11ac0ec81e703ea20c442485bb015200cc28584f7010e3bea038c5530af900ce335868f187217cc77d815d02be2bdc0bb87b7006601c4003857f0c5a2842235c2d1123210f63a1892b15720c3a21ac50b081f17e4347440d8cd619c404c868f0bf217c477d815d02ea01d414e881f0f6d0ff63358671013231ec05f850b09ee09bc3db43758cd61a3c2fc85f11df606360ae8af702ee01cc14e81bd031a0dd211ac001046a2114482890907c70f8c7334235846a00041fe890f1222)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16a4157c5e10e1d04e6431839110fa04e41a6850c8267121c1c8806f121e04cc0008b850c7e1f2449e87c71342254c2438671055e0dd44558f33081210e61ff86948813049462f437586ea0fa617a8349141a334c1904375921e00045c2863f0fa624fc7a843438d5e2c9a157c06f121e00045c2863f0f8e2684243887d014f029c5f188be8273119457f40a785ee208c33582b914d610d466984f7064a3b0c1378968813b0e14062406f890e0e440378133090e027406280a7068619ac0d484af05a20e9c15781a9095e033409c4343814e19ac14381a9095e0b441d380a5055f0a6c10fc45f09b21a3c2e98d78814b06a425780cd0e8a1bb409a87490f2210f464587411342113c335824b09b21a3c2e980a514b607241ba40a58cd613643478103089e06a405282f70cd618d41a68c3b0686012c01a81cb043e32142f685f302be0052134c1a9095e04e63a286ed026a041c3a48791087a1d044d0844f0e8624f409c866b0496136434785d319020a32093c44f17ae15443098438814f30bc1ab866b03520b44053826909b21a3c2e9812704d212bc0d483a70e921e4421e87450dda322c3a089a1089e254c3bb88570d2a0a343098cdc84d312bc0d483a70e921e4421e87450dda322c3a089a1089e254c14d8a1d0eee215c34a83e90c261342053c4af03520b441d387450dda322c3a089a1089e30bc1ab8475014b029c429409d80de04cc2438001013a02941578268834f06a40d382d315b10abe33281a905ae30da134c30709b219ac34785d303520b5c093c45f1af102960008133090e01bc04e80a51466049a0e4c0e701f20eaa093c3070cd60bdc0d484af04d20724093877705ee21b440382b901ce03e43198c84839306a425782af074e1d143768c8b0e86283c3a089a112a60722157c30705ee0abc16a812787b6296c1ab8d49024e0c7a1edc84f0572039c198c0f90f2509a617b8635069a11d461d8269006a33fc19882d5074e1d143768713026a040c1a18223039609342d48e168663213c0738536814b0004099848700de02740d484af019a02941d387410e861d144a989a1141e1bb46458be30393113c23a84e109b206a4183866b05ee1a3c19285d30392348c1968107051a0ecc4388ba50a4d07264368a390546085449c87ac814b0334052847508fe035c157866505920b5442e885310ae0bac34a87f30fd61cd436689d50656072458042af814a1364183866b05ee1a3c19282d5109e0ae4151821512721e4a04fc7450e921bb43c8809f02750a6e16b845f135509a6052835714b630ec14a8127806a33e204ec09d018b28cc18340a594b60d5c5a58321041e082417d8786813b06a425781270536031c13480c5014a027420442698ffa352416a87f8818f144c50e89cd0f1a24f459340c5824e0a6c17b866b055e09a452d83571a920c7c01a8787018a031c3198e1506fa38146bb4269895e09a40d484af1906067429c82d510ae0b244b7844b0fe61fac35f893d02763af424742af895e09a41908357035212bc641819d0a72092c16a884f10ae307c15742698f161e344d08268855f219421e852284971d043a189a1127a092a09cc041007e010c09c429b87b60bdc066832106ae0c9433581a9095e14d428782d5109e28e410a8435095609bc3c9422985aa214a093c1a9095e0e9c3a087430e8a1d244a989a1127a1bb43898791143a14e422f84af1916113c17b866b0496033406b822908ea0c841928abf1c2a0ddc1ab8997039a0a6c1578551024e1b3a157c2f7109e08546048792849712bc6324229895e113c17b80cd08ea0c841928357157e08a421e83e88453033433582af073a1b7c0c9837d0536049c5a7884e824f08a4125812706610a6e14d886c8aa30bb45eb454b85ea0d2419045298d1a19ac563429585ea0d2451a4269927a3192037c48702661a8429488fd11b620a4298888105a206a41d38741134201bc26c8da9171101be25781a90e921e4421e819d0e8624f438e874113420b4450e853908be0fa434a86570c221984613868b09121da42e980d70d961acc0378269052914c65fc87d71dad14a60d4894e8a4f0eb42b588d6897f12bc4148c8b0de229b2243c033097e121c290c38b05be146e0f98306890f00cc44a8133090e214425f81a9111e2224400851b09c214843c58795134224fc13b452180662254099848710a212fc28d84db09c21364290888d0332225c2938307134e1fcc49f87350a51148e30185228a5306a44478889100236fc1a8888519be16442914527912a3a942e98cb30e86283c6c8419990a222540d48261033221ac16885268a4300cc44a8133090e214425f851b09b6138426c81a9095e223c4448801061a143c2898199112e169c50a886b0a420c1c332898d0a470e9c32a827705ae270c3f58a0f18cd14863358ea5095610d465641998a1e21440cc830704c207cc4354261841a09820ccc5bb0c6619c405484ab0331146e28d83db87b61e5228dc1a9095e287429c843d160e117c1db8351110a2b0c26ac88f111220044a989a116e20fa4268c233065506663358c4d0d1e142c611855303321eac1828ec6897f00cc44a8133096306a425788991cce1f443c887d3127e1f1c4d0888f1112200421e8277874e0b5c13b44ab89ee205a243c13300662254240c1a9111e2004053446d8722) (ReplayFast.packedGroup 6 0x144c352830d0d86016204fc5d30bc21a3c44b86251345027622f86088117000423d8033009e20d406b80d1035212bc0368133113601844288521000a32cc3a087490f22014426c89a1111e222440086950cc230cc35981e30332225a028c43d05360272002c04f08f600cc000806d113620d4030885102661484257888f11122004435800501160c1c332805109b2136c2708261112e120c33288510352223c4448801074e195416b86950fe61fc43f786bf0e6a1e443b5813b003e027c2898cdf061a22141a883b6813f270c4be81910baa299a028c4af0352031c028408b800a013c23d803310d604cc000883500da226c03088510a4212bc0d4888f111219ac21a808b09b2136c2708ea504c2174c2f888971846057465987410e861d143a389a1127a1bb43b584d70276122c00f83c30ac22a4c11a408b849632ca002c04f08f600cc4358133000220d4036889b00c2214429081a9111e222440080cd01a2035c04583070cca027c26c84e108fe098444b800519c21d0c3f58276813f2fec33284af0352273428885130536034432a86cf0dea37240aa82f103860dac39c8dd48117013c23d8033000201b444d85210cd610d404584d91d4a17c40c68c22811711ec019804f000220d40308851095e06a414d808b0e821d243c8843d013b28744b783b706a21354442408b996620d2030c04f08f600cc00084811069013e036804f00c20dcc1c880610352253c09981d90116013c0308001064a0bdc1708c89064e0d240d484bf095e236c67888af1186006c332855119661d043a489530e6e1e44196832b06d206740e081050d51022e036804f00c20dcc0d484bf019a02741c8808a813b12bc31f87c70f92268449e844f19020272045c0cd0266013c030808b035212fc25788db11fa219c13581bf141a0d244578cb30e821d1412589a10dda136c27081350276041400f86ab1b021d9204ec1a9095e1f4c49f87c7134202742708276813b1f2449e8b2702f5022e030804f00da0dcc1c880610116118c3a08745134226645368be31185022e099804f00c200040ec806d06e6090c64480cd056a1622030c04f00da04cc0ec847b00660004426884b00c20e44045830b064a1364314408b8002013c425806d109a01845c288310c7e1f4c49f87c71342210441d87f508f600cc066846d069220dc04584d909c23d3441c86650d2e149413b408b8c7e1f2449e84890c32042a030c001009e01b4426813303b2090c1c88c891926022c17c80611071022e000804f10962e140b24061909a19ac535816716e6022a027c06d024e0d5c02788690722076c062812703b60d341ab804f10a601b443484af035204cc0ec82f70cd60c9406683db05a20e9c134821f013d014603081a9095e0a6c125865512de10f413b87f30d7e1c2409d404f83b612bc0d48127069a01b4099804f19661d143a486ed0f22322c028819d07060274183404f83b6013c3dc8306809f07140ed84af0266076417b8325019a069c02782691965013e0ed8127095e04cc0ec82f7064a03340d381c50cd606a41a68357100e08a43a2824b0dda38446f5813b014a192c451804f01ce03e415c8a1a845308a44c741c583b612bc0d48127069a01b409981d9105a237c48088b10abe0dfc18386650aa209140668325049211fc0e2898d131d07161758665058e0b4c36785391b92071436642498c6606a429a850f077e118a122c1a9095e069c225898f0492091409d872d15c50dfe036812703b60d3445881a9095e237c480813303b20bdc19280cd034e112c659425d906e0d5c3bb883083b700040938357069a0dfa093c06d0a4e0c1c09380011466076a123c25d064e283429141db909a11ac41841278a4e0c1c03681330af606a425785c50bfa32cc3a287490dda1e446458051033a027604e8cb30e82268460387450e261cdc4a9866511be22c4093838d05d62754571888306d2041412381db0ded17f6293857b0b8a0c1c09981d9063e0c9c311862f05f60be40668e790e1a040c07c8bdc8b8b01b409981d9000211ec61d8cf3019a32cc12584d902d6311a2bdc06d02660764000884d07220c7c19382f91925149e09981d905ee0e0c18f43d385ee0f4a036c65912ce19c403644878572324c59f42b38a4e2202099c47b006601bc1598487026617141ab857a8bd70e0c72f45db871a0c7c1908971006a080c3df45c588f601bc29982b28b4f0bdc1c18c59063d14de1c08217063d04ce23d81330a6d162612584628afb34f45068cf88af70acc019806f090e0d342b5c8690acf1ddc458455f835212bc3c5879512a6268449f86bf131e0144093455199be264c603444b895e1d043a2844b0dda014229cc72f0dd601445f0412785a60b1c093405181ae0142225c9a112a6112a29bc06f00db000403644879136138c32c8001106a06a425789cd0a22144c34f848711361964447888910021e543c6893f12c20e845df8672890f226c41a84e3035225bc243888d0a8a225a23bc477023a128a293c2b904d50ace000806f0565148e07c87be85670acc0998372890f19642ee8695149a19ca09cc0550b6e094a099c65912cd01be099806f090e0e4409c837594b60d5c70c8c10827301bc243813302720dd446644d192a6374a154c50b0551112e6918bd686eb0e4423a8c3b19a6081c48688630596)) (q (ReplayFast.packedGroup 6 0x69e03686591a561fe442b885d034e21440df81cb81b21a543f987eb127e262c4b08e8107420e8c54a81c599a2137c16481a1177e0b5c367871905a232943b187d90fca153c2e4898b04da0b9c60d41bf90ba215c3fc8659000a147c418835310a6087434a87f30fd6262c4b0894108fe19da0d3c85d10ae1fe432c83591062067634a81998fe61fac49f89610cb233441d08ef5074619dc6cb82d70342371a0c8c4f10a02062e137866d0029043667a8cf7167d01b6036856b00da196469588530ff2215c42e86950fe61fac49f898b0e6a2584710810d10a205be59288730746250401dc17f00750436427838d12e2007c18f832705f20cc2045c2f70a6d01b631a806d01161fe442b885d10d219640b788510236310442d8dd509662d1427380d9151e0f14086416f8cb205bc6c7410d92c2365c08641378a92312a045c06d0c6a001428f82d513a60c1c695818b113603640458c4111de12cc02a86d1110602646218103026e1ba437589a1127a10e2045c08b1229062e0c5810b122a169c1c183451bbe282c291418b85fa176c441406d8c6a001428f806d031620c442887f910ba21a4329858f1d1e213c0c6830705720464621418d85ca074a0c5c06d1a56213416a89d3060e0bf4057889b019a3c9c15c81838da2220a0abc50102f1046e43480bf8cb2029e4688d8e814b2c2c5a48bb6813b0334045c1ef178d01b60368cf3013a340c10b808b10d2216c427816f0b363a62045c06d19e6027410d820705ea18d40458d2b0f7e2fd40888c43060d02760368cf303b23a4403682f5015e046a036c2f5014a01b468188ef10b60b542ce89d3060e1f8429b85e510e901b60c58e8b05ea046c07980e318c6029c48a87bf05aa01b40e589d31106027461d40a7814e30ec0e58dab0f4d029e16a852b17ea1f8418385e5070221fa052c2f507e6055c0c180a518c620c2052c2f507e60fc404585a3014a183c05380be83070fcc0ab8183031703bc418418385ea022c61e858f04460fcc1f882d507421d0405389ee8117213416a859d17ea20e404587e082af18d409d411b909a36ac42440cb8236055c065416f91a21794683884e82cf18cc6dd4155955a178452587b0829718d412b413b8b82194a09ac21504061ed208ac9830296054408a8ee6826718d46dd41278bc23172085c59700d9039e1c784651e520c82062c8eb1452031443a40d1871a106a063c87f018b082411740bf8d321fbc3ae8bcd0b0d029e2878b94814b0b5434a87eb0fde24f43ae876b0c1602bc6318af9019a088c233858b07ea0fdc245409f875e0ecc2c2409d87020c1a045c5370bca20ca037c8690f2619ac0e6837680db07ac15740619a0a219a02cc3850681007e00f820903fe083c3c3401f909e08541018792800b001402c847b0066225403080050002211c23d8033112a01641c6887d11a6208447a806f1156007c036406f800a11ec019889500b200044238383117e196446988f505d601bc3a0874312a61cdc4b089d519be0da433b8675020a131427386f880df001423d8033112a01640008847070622fc1758659071a21f441088f507420e8c63f82c5059e1b543c4806f0e5e1fac4ea8b57081204b428a84c709be2892037c6590e722584546828b0ce9007e002801f10c611ec019889506ae01641c6887d05ea18d4037874312c228a4486821106da334c679406f88f600cc002889500b20e347b34059800a007c431847b0066225400080590116244403781d9013a243c5c2863f0f8e1f4c39b893f013e0fa445f88ab05d631ac1d0409f800a000402c847b00662254045891100de076400f8863013a243c5c2863f0f9224f43e389a105ee0c940668438813b0d5c1e9851a81170164002801f10c611ec01988950002211c469882111ea0dd4036c90f170a18fc5b387d30f92139c26f893f12c20e841d182c5034202fa02cc00508f600cc44a800110fa01644878b850c7e1f1c4d0806d014e2442036c00500b2243c0008b85108e18fc3e489610fa624fc469882111ea196463f8b670cea0e8426f8bbe80b311ec0198005112a007c431887d06ae296c57f401f88f600cc00288950002007c1c6887d059601644878b8519910166002847b0066225400f805900c30e44488405988f600cc0028895003e0e3443e82cb07421d0c4b085e51c3501460d286ce803f001400f8ca1121d007e002847b0066225400f81d91876143200fc47b000a01bc488865900a2001423d806f1222007c18386590066225446988f500c2334c23a805880c3001443e847b00de244400f83070cb200cc44a88d311ea080c61d805991560bac6898b8b0cea139c26f80590e82254c39b818313a901661218d86803f001423d806f1222196400f80518dde2ffa00fc47b0066001444a82f7000221f415c8cd3064a085400c804f09b2007a027c15b031624e406580790c4e11e4137401f88f60014411806f10fa00cc44a82b919a60bdc19282150032056c0b7819f000a21f4002847b00de244415c8033112a334c5d2890d0cb2007c1d3874312c21774339401f84863a82002c47b0066000402788350962000423d8033009e20d425781a9111e2224400806d113604cc0ec806110a214840028cb305a21d043a287470e922684376876b0f22067421e805109b2027c045813b003e027434a828d0cc2) (ReplayFast.packedGroup 6 0x11fc0fc418d80ba212c082888111fa20a40aa8225000a147c689822f031a230a117cb8b09b220ac5228387045e3bbc1cb83991ea508be17e8b8b09b206dc1c38b911cd20b1c5ec415582aa08bc25a8116865719640bd41a5834a35ea0aac22f00ba236c41488fd02a90c3610482b3167d0c2e34a85491b95055e15c882b1cd20ddc6a1827304f21ed44948bd900ea055a117c659044a01741178307866e363433a898d1d610bc61048486851f3ad4147422f9096344c0688e21110103460688898844b08bc11242d38cc2198c169422590d2017465089168137026c0d682250d561bfa169c611068508be02e8d2b0ff2215c42e88671a2619645388b8b19a2137c4c683a107463294300822f18e90b1e03c8eef02f1026e01f809a858305e415ac0750f6908a610b8228831f16640c74269934209865f1885484af2fd44614247896a02ca117c9fd0fd9089e31b8ace839719640638bf310c90416168880a80db0d44099405d80da01742dd8005145e04120cec35b13c904160ce805d00da16ec523810501b2072c0fc80d9000a147c4a0893b0e421ca449b89a117e21af43a28699074604b41d841f98cb207e20e5c8b1114a201444f8094833b04140368243000a147c0ce835b06a221343fa883b108220dc32c821d08ce344c3198b8b08fe03120cec05d02ce01b2082c06d00ba16ec0028a2f0209066634d89ce820b01b402e81050c6636ec1ab88891002223c44d81558cb20672082c06d00ba16ec0828a0680bb0554002805d00da066447585bf145d06660aa8199112e08bc45682e3000a0174338851f039612cc06c8c1b0e421ca44d08bf10d7a0ffa0e5c155000a017434d806d038a21220d0c72112810666002819900b90556002805d02aa01b40e5822703420364517858f0b7e228c17189410e42268447981de83431a6c28f81a114ae238c4098268844f089c00241cb800a01740aa81cb07862a3c3f5869b17c60982117c00500ba089e34d806d06a2271a0e5c0050d3601b40d081c586b6271a0d0c69b0a3e1fd4420826883331a6c0368357138d055602e80050d3601b43198a2f138e16fc7708357154a22340aa886b0a060b7c46c82211845044e2df89e4820b0d6c1ab8834818b378c4a040958cb2072a02ec0c5000a01741838665012a225c08281131529041647c88250a3e063204ac095018e31cc44d4095800a147c063882d1202063444d405d818a0d9402e8915104a235c47c8897012a036432c86950fe61fac49f89611d020e840e283a2812b196447c882500da001428f88490d2a1fcc49f873507420e8c16b82c90df605fc439814b115901760cc80c71136036448088df105a01b40028591157a220c02e88b105c608bc04a86990fe61fbc0d0898b0e6a1d741898d45065a2c740f281051a8d025633186610c220b8c2a4859101b2240446f80050a3e143c04a83f303be1c843ba87970f5e0c4c11385df0ac61a943bf848c844f1594303860507920b5c11341df92a636140ef832c812b23bc1f8809509420e7c3ba422f85c6152434a87f30fd61fbc39a86cd0eba0cb42338b1d02060fb415a405d8b220364417890111be20b428f863506a202dc47784b30572068434a86990cae143c1d887cd08ee1dd43df895b1c3e01720d0c3c3096603643f987eb131624f450780950c2a186465b4051834201420ccc06d03320d6c063884c833301b400280c7109a226c55e888305723c9c0db838702a2017c0e987be818f177461f40c5818a01b40638307045e245447c88d7104a06645f1422f80da0c1c332835717c616443f587ef12c21dac55686f3110608241c68246818f3524063891510fe382440540c78b220d5c2f583831d1e38642be40c580da095c183806d06ae2f8c3f58961018e293c06240c7922a212471080c6818b2f8c3f589610cca01b41ab82c1045e0314477422f86ae19945f187eb12c20b043f7876b0b222ab42a48a0f078616542b485dd03b208bc44142c18de6213212bcd4906ae387412b428b9d1e21fa0aac59b02a9095e42688491d5220ca036c00500da1a6c12b8307051611ec09186710a86140c73742b58c661292145c28b000a01b4418885d0ff2147c14e8307056a063442842b5800a01b434d8d66855f19ac1c48ef1044217c434684ef18a50a7634d82568537257c3bb88ac851b1a6c12b8c15060d0a2e002826f00d909de2f98bca84df1a6c12b8404846b1a6c4e8422189fe17e434840c980aa12cc74680c9112e22b431a834d04690326746827704de0b5402a81230d3619c423d85030722088416080c90d22199c334819f15e6252c2fc81eb10d909de34d8ea700aa048c338847b0a060884064819f129607ac43582df184109be746834d0c6a0154259823484db15343b8423585aa08d2134c18d04c30c1c12bc5030441092e3bb8884849308a4124801f09e211e468f4249909e0e3411483db0492007a086c86d100e0e3417b82b9021a092c18d866f02ba13c40b981b91421092e1c1886d0572043410a831b0f5a09260c8893900f2062a122c1a1198908d66b886ed0e263122114c84f07b62cfa10fcf071009083e1d683b30ac9078e0c08f3883b70ae40bc817300ea056c3d541d382b606440b941bf807e010c12841a7875a235c2d48a8880db01b40d388690eee22c41a683531136213416a829d0741))) (q (q (ReplayFast.packedGroup 6 0x1be03b809900b20174002809b1406001402e8059013201dc04d859900b20e2c002850303e2038402e809900ee026c335851f045e028c16b82c900de18f43e3895310e626840c3863d0f8e254c4d0844f1e0e0552037c38b036e03b403782f7176108be31e87cf0ed60b4462a406f8716140c0db867110a20bdc077822f16b205e4192803100dd05564d081548147001402e8059013201dc04d89e30f8e1f3c3b589a112b6147c05183a683e3001402e8059013201dc04d8a0300ee20c4070800500ba016404c809b0a3e246441983db109227a43e3895313420bc441a887303e20b5c1648275030f061c34c4275934221043fa815483e3001402c891910660e2c0f841cd8cc632e2070c00500ba016404c8077013620dc4f181b70a060e2c3e9893f123221b407082b904e9026e457884b036e140c1c580d10136220448c874312560b8c1c5866b164a0c440fa80cd12262bdc112409b8716073203bc2d51036095c16a8099000a016402e809b103601da076c86b0a06325c07681da82ff05fc63a8613065901de42581b70a060e2c03b8c1d039b038415c8eef058101de1c58503036e19ac17b8b5901de08bc1bb868f15ee0c940ab8077039a380a04dc0590cd6026402e8005115e201441b89e3036e140c1c585b3060e1f1c3e987c9134224fc4c58717141e08bc442891901363ae2117c38b0cd60bdc077868f02f20c940b98031054605644aa844483db2fb40e3c7c713c506364f181e91139055636a878902aa1a52068c86710960f0c44c4099831a026406887410e861d1439b89a1125626640e3899913c6078e163805d118620a446d866505ca25b454c869706ce0da406d81c30685071e02c805d13c6193c44c40d181a20264002851f00ba0e8416b82c901a6166402e80050a3e026406883a105ae0b240f680d28303113c43787fd0301034e1d188c3105223f40e340d18132034c0c680050a3e016402e83a105a203440f18a010fd9078e1d082d10592113c1478295110e20040c0c66503c5034606888808147113c34a860b0c0e027c34c86610cc610b405181810825026602c800500ba063404c859903db18f43e389a1089e256c34a822f00863d7204cc66b0ce2193c0db85030716226404c8881010e0b4448c80cd0e861d1c57b892b141e1dac7168c551572244c2c7830f1bda076424240d383da280c06980050a3e0d141ffc3a1074626b416b82c910ba1fe442a81c78df6071c33282e50d2e05f65d9817c868b063402c83a10c9e3a9a0f6c0d3031a001428f805900ba230c433882911b623f4332864f113226b44e282e50e821d0c0ee81ed0e6e268449583690d2e0b1c1a1c18517b5034e0c6805900ba0014069859906890a3e5f1886e831b0174425818d13c607a441c41e38d2e071e1d181e30741063602e884b0b3201641c580050a0619ac02e884b0a3e0d0c31e818d051e1f1c3e9883505a2268449f898b106628fc15c81c686db08041b643fd859a042a169c65905a5055e1c3815686db0bfc1b6419785fe065a1fbc5910e1d076e1c381da82e30d540b843e9800e14f20e9c38703a50f6e1c983fc87930e4c29843c586aa323a1e1c355190d051e003814684b7004412d4191870e0642065c301019504ce1a98132877f0e4c21a426587160992153c389054d0ede17e8a7a83170e1c0c543b38b72328a1d8c4f71cf90a0e25b8282873f155456e437f8c6e11da120c51f04810dd627d8ece86e711ec22a436b8882390a189c2f519990a3e02e884b0c7a1f4c49f891910660e2c00281f18a060e9c0cf840c838f246441988410fea0e841d182d70592067c37d828f18ea03343098310831b0d242368c2e81a7063402c409b83de026c1d683b30ad1026e16a83a7089e001428f81ef176e2cec52881f1062629dc069809b18ea183c3318569038e0f0c36241f18c26185c1748c7503e2026a0c6c00500ba0d0c1a2863d0fa61c5c01f87c71342113c49f851f03190d16335867110ce140c327838b113202644da8880813320ac04c87cd1dde2d521a1c05d1096327c4184341909616cc4184337870a25e2043c91905a2021a198c5170a81039e44088990696039a13ac2750f590c1e1c5866b1a8620dc0db85030b6618f43e9893f060e0c0c3d68bff01da335c4364307871619ac6a1883717fe21b45d0895d01da1eb2176cc4d0d1d0b1e069827f85d20c4201fc03f00861fe416a82518b660942112cded0d1d01de13d827f1dde1ed403b8bd880b30174002851f012a237c4808917058e12d431f87c70f92268449e805901b20496169869480b30254163889b00b222c441688df1202017448b84b50c7e1f1c4a987d3127e089406b805187463bd4028812505da0cb2112c4b5000a147c31f87c9127a1f1c4d08438820f12d431f87c9127a1f1c4ad89530b3202cc49186130c2208cc118832d1602041c06b87850eb501661128349012a0b1c02e8917096a18fc3e4893d0fa624fc3e389a1000a147c0598be30d3223141d082d1110601641d8820908a10b1e04a805d122e2404416822e82df1f1c3e98953127e262c0b7422f800a147c2cc821d8c7a1f1c3e989a1127e063634c83a10746060416b82c90df5055634c86630a29025632c830700ba20a447e815511b6025402e8155044a090c0c688af1a262e2c02e88fd1052236c002851f043a) (ReplayFast.packedGroup 6 0x19643bb82d50b3a201c62d8af51bf5039e01780e38eee0b5429588ac81c3006c051802f01b2218464d8167120e1644063890b070a0e3c461887b1c16049a06cc7771151028e017801b108a212c1d48831014621346b5814481470ea441880c702ce212202dc0fd0a120e4424b862f064100be00d802f0146016c48489cb10cd016e051802f0036036402d89cb0c9e21a202dc6351216115c02d40d985ea006c051802f010e218409980d7818e241a051c02f0036211442588310146213411a8144814718d44188dbb018e2122017c2f50612006c01780a301ae242448b80f701ce0c8c61788c30cca0b2c00084fb130a3064489859707c9035e051802f00360bd431a82dd0486000422b890b01ee26cc1918915027604540448a8102223974068c3fd1105028e00d802f108a3c54426408781ee02ba03bc4330df101be2378bd080c3165c2a485690f3a19da02cc597026d00be01780010036016431a8d2f12110166017800105ea006c02c80610646081c10b821b1d361e1c6ed887a80c3006c01780591d36095c1218e8b05aa343c489887f070211d202cc00105ea03dc07980e30f86242416a852b1d3630f4483887b0b72081c2aa808b07e2065c11e8aeb094e0e6a017c2f50036211458b838d1d3620ca00dc06f00360364051801b005e01bc63988c2803700bc00d806f110e1994123801b00c100be00d805900de00bc25a863f000a1f4c3e7893f0ed6028c06680d90a0601dc4358aa303b501de1c5866b05a20e9c0cf8af705da225c2d28aac805f006c02c806f024611ec002805d1132036403b802f010e2202017c503071620ac33582b9005e034c3da807501a20b6c16c8097125205640ba40d390560c140ad8d4306fa0af413c8929073a05d40e9819b00f2379c5ec40d1871620ac1058075054e0a9415682730bf224a41328bd8805f140c1c5882b0cd61f3401781b900e60b6c0ba817902b60dbc0808035178901de02e8059000a140c1c5866b00de006c44c80d910ce1b444408c7b150a3442017c38b05fa39a43358d4310561f3415c815717260b6c3da8ed5005d018602e889880370164037801b096a18fc3e3895300ee028c06683910a96087c00d806f096a18fc3e3806100b201dc05180cd0fa624fc1c8854b01a6035c4d0844f12a6014406840d39166199464840d18a9638ba03bc061003601bc25a863f0f8e268403b8260814701bc25a863f0f9224f4640806f096a18fc3e389a1089e1f2449e80050a3e0164338812480c301641c282f7003601bc25a863f0f9e1dac3e4893d0fa624fc3e389a1000a147c03b844f034a0184051834901a212d431f87c712a63c1c4d0844f12b6041c2cc809e81a30e14335810d0b320b442818c5481470c8450680cd03920b4c0594061870a19ac31c85990a061a64347850f0ba6018412440998b9e07542ac406185a226a200dc0a300ba22bc002806f00ee219c47e88db105201641c8850300c2026425980d111862f8c3f987ef127e1cd43ae81a51236275466f8ae3041233d4118823316021b5400d87590f6a0fbc0708b1d1225034628183910cd6034434782d11672034c34a86990c26143c2558ded1226164455681df0f5d026602c8077014601741c88061115e0014281851f00de219c47e88db105219c404c88c305d619945f187f30fd624fc39a893d034a246c4ea8cdf15c6082467a823104662c04367801b01ae1d343da80e1122616442a483cb0d9a0c2c24784690bbe13aa070c209072230e42fa83b1090a096457e409980b2017400285030722147c03b88670cd61a3c2e980d105a20264069c7f30fde24fc3b583a70c0e18240cf859108b2244c1988dec8133174c17b839111fa236c34a86990132143c48984ab1bd9034618688808133164430383f70f62076449e8099064901864338a0d12e209ac03083268147017402c82f500ee219c1a4839112e23c0203bcca100ee0174050c777115d01de03782d500ee12d4664407785aa01dc4e988c280ff067c623407780ba20ac00280590cd60e1403b8399072e025c03f85030d1e026e6f68517095501fe02c838510560b54489810b11020acc281892919d101de02c838500ba0bd416a807700fd026606682d28103003400b8c8480ff0e1433582430c6e074408e82f51226042c4408ba1026a1ed407c832480ef016433585031cd20892037c05900ee01bc03f87410e861d1439b89a1125626644f1805d1096219c1e281e3113101fe03780770132001428f805900ba02842cc805900ee0174002851f013201bc48c809b0146034407080d30142140c31e87c70f9e26843b5844f01da03bc0aa8c7b02fa01fc04082c917c619540d688b311821a5430386fd18c207320bec00500de034c02e80590a3e026403b80a10c7a1f1c4d0844f12a63c1c1d083a305ae05fc37d41558f8e254c17189a1089e3c1c32b8c2b02dd03be037805900ee0174002851f01322464050809b01460344070863d0f8e26842c640ed8f8e268422789531e0e21c40b7886a81c32ec4077835505f6007c19340d380ba0164002851f013201dc037818d0141034602e8059000a147c04c807700de028413481c68143246404d80d107460e8477a80a101a5028e02e884b0b3201bc41c805d07aa212a04dc39307420e8c43b886f0ffa21b416b82c905d6199437d817d0301)) (q (ReplayFast.packedGroup 6 0x3140fa888302fb20bc27e82b908de04da062c0c5105e11bc054813a82e30024092891511de00ac06b805502e224440d4817c826f04dc24b417d922a23bc2d781ef05aa252a0b8c5af03de00ac2378d630e2224ac50784fd0e9d04ae27e882f02560ae41c38399072e04ec494809708e601cc3df816381f605e2092c00901ae196423786330142391c06388ad024a21941a88a470a66271c1f8858f135e352c08e850f0a763a3c3498a61156622ec43f87f3019a0ed44c582b902af25b4461412581ae00ac06388eb0c6611bc723805502ae049448641578012035c063863308de391c09d89bd019a1b4443f82b904ad055651482cf0fca3684358412589720492095c36302a9047e07480fb0031002606b802b0246002444d8157025502264d089530cca0a244ea40698596252a004c0d70056048c0638897104e11bc319816310ca0d5c2998a07138e163c77089af1a96002408f853b1566052c1458adf0472096c6a4839b011201a20b1c0d711d600ac091815700120fb40ac813f121904960d4812482b311bc6e6415788de373408a41338266002205ac2b9100613f409d847306c61eac07d820b00ea076c0bb80b51521055615c813a829722ec703413f85aa2b44584898e827713f44de8137892a22ec07483b482673b84751412b87e20022093c2f707062c5a092cd951ab62b5a08ac6351e2d0026319800881af017406b890a82270b24122411194e21e74529410f8c3204ac39285d9098613a2085c2b919c504262768eec82030f5c2de8a230212345a073c66b1e6d031615d88c2815b03d474b405f87c2017a052c9171d5a30fa02fc0f5093900ae015884b0002017c23d80f11c8226f202fc02b0097006c484403b8cca251a015c05f007600ac1ad81668057017c062803b000200ac02583f101cd012e27d869b15d2188448e402b8056017c062803b014a012c4348567105e000431a83530ca60b544e988c305fa2fdc44180ad09da13e46f481011969012e015805f018a00ec0528d2b0096041e0508852820327742f784731abe1242056c2fd01e6041c08080ad06c5041e4c282fd01e6040431581070bde1742083c47107ba127407a83b9073e005a080c4950ae218c2079c6270cda19bc1ee8494814b21443bb8885009718d41a98c410a8d00ee062805f000200ec0258915014a21941ad809c814b017c02580010076245434d829a809700ec02f80c50002012c1ad809d000211ec07884fd02c5027634d84fb0226040422b404b8056017c06280f30076012c000851f157a0274434884f0d360abc4618be30fe624fc1ff409d957a07bc16a877718620fdc458886d1186174c34d8ef08097000431a895f06a6012c34d813b10d207bc16a8c31014a231411182fd013a0cfc1cb8114807700ac02f80c501e6196408380c7104a235c47c810b115a07e434a87f3127e262c39a83a3164a00ec439410b82960002083c1070215043605088ac821734ac43241078056017c06280bf005a03ce44b8001018e226c34d84fb01e60d6c0898b1b0203188430e826281e7031c44d80010d36257c076c24b10a1039e34d8633138e336409f89ae818b017c062800100ba039c45480ed01e6242c08085bb033904063bb886081e7017432c835f10c20d6c2dd8dbb020a1a5443d87eb041a25845398e3e81db017407388a90002241c063890b0d3619240e2886081cf0174000863506a6115c485865901ce241c0998bf310c1039e02e83530c6a000422b80c7121500b60f7802c818b00ac051c01b1125017e015805f1062028c42680e70b76017442280c50c6628bc3268dd107e235841eb850509e61a0454e8efa81cf00ac051884d00be20c441a884900ba211407380c5106e11bc3198dd107da2c743d487a50e6a1fb46c540e780ba2114070c0c508de33643198a2f1dc21b5a062c63506a2115c0a240a380be20c441a805d108a031c42485bb148e20dc050c6330cb211bc0508d2509b227b2050c65908de298406680c480bf20d4695884d07520174422850901460284423805d108a0b542ce8edb17ce017c30340a380ba2114284884904862e3c16a8abd18620fdc41988390ba621e2050c63500ba211434d84fb0c9a163c0508bf510720bf433586890ade17cc2f689911df5028602e88450d3613ec4248243171e152450b86270d12174c20388cb1071017e41f85d3076500b632c85a91a12177430b8b2d14e100ae015802d10960d2c05089d680b70e3c09a8324809f30143474039809e00be28384f5031500b61a6835904b900ae00d802b121200b402d8916805b028c00d802b121203dc415802d10ce043c0638912805b028c00d802b121203dc01788af105636ac4898d5315ea30644408473130a2ffc24c84d90e821d0c1eb896114fe26c2015c0a301c200ac016800101ee03b441788691c52039c02f402d800203dc32c802d01ce363401c40e79b760844725403981ee1fec01c8af5092e213c26c823e80bf125c02f81510a7e35a452b862302e1017e033805f1c4900b607b8659018e1a5443288270fd638a44b084970932136433c85e510fe08241918e4b05f20bec328802d0f4d00ae05180e1005e090c073802b01ee03b42b340ef8bc207ac3a187450e8e283c389876b0ada094c1fc860c81db115c31089b8805b14fc016815081cf028c070802f01ce) (ReplayFast.packedGroup 6 0x21ea034c9610de5019600d887a80ab0e0c1c3886a80670e0c0514009805600cc04d88c30cca064400480c900ca00cc27d8069110201546968c7a80ab00cc00480c900ca3364066846f09f6125402a88990136230c172866506d60c446288721033e1b040ba406980d2026e019800900ca03247a7866b08de13ec3478495087e026c6f74065801200cc032839311010196032806983e6230a032c38b00110156019800902d6059c0c0805500ca244a02ac03300aa059c0c0847b02d6002433880691102082420a862912f501a6019818108de05ac48788ed02fe049202ac03302ce05ac00480c900aa019623d8671082a055202ac0c908de11ec01988ed0056219c02a816702d6243c0d480090ce2048c48985af00d22204032841501fa0f245358b43191239fc333867b06d6076409a836102f2252c06581bd05860a12032c66b14d601944484181806605ac002890882ff1d1c3b5837882d700cc00d89091c8237320b3c3910011055607e8e54828b22040fa89f1123103be17a8349030103260258033801200ac0918033019203840a2835102fd02761ab8199013903260198009019218cc02e81a11126147c34d8a2f0b763b844838aa5157a21ec7158393044223643f440c98066002400d8357072238644b88a5b0f8501b62e6837c806700240158123006601b400d80c910c101b601980090056048c03680c982ce1a6c51784fb156634b42ba407f80360682036c02b001209bc0e2801b120a0b542da80ee806700ac004807f01920554428803310c606a43198a6300da03347aa415580fe002400d8f1510c1032634d805d0192218203fc02b001201fc0e488c3039a05ac0ce888d11d623a40f78154833b0b5402a8a63019a35bc44a819d1219073678a816a839318cc036816b9d1a071400d82d5120a03be0d4845d114d01fe31980090056048c34d8457053a230c077835d065201fc064c46f19b237bc27d8263092a2c5421f816b0d2101fe28f807f038a0a3406440ef8c66115c34d834d01de11bc66c8def09f6125418c843f0d2103be00d8e8d038a22a4483881d119e0bac3328b1305aa01541d087410e8a1d1c07789530e6e1c4c3b589d5151a0da465f8cbb18c20cca0e2c01b11cd06860198892833b07bc2d78715068d01fe33881231126241c0f78e2b00fe10020aac1a9080102d61c88b1680db11bc723866b0a1230341c581370d1e2acc3d0855714f9002601580091056245c32c80b5115e01b444c801b121239040c882e3137a26c406681a080db002448b865900da2424720898d024b00ac6598dcd121d022e17b808a816b002448b8155105623f40158125033a22640e28881041a006c4848e41016a230c03b82e51966243c09d89bd04720bfc2aa80cd03ae0c441338edf0e41067600481550c6e0494108834905ea0c7c191836d04d504960aa8009122e23f40158867016a230c09281c51102067444c80771359071600481ad820a245a0cec2f51ce9065e21984e8816b00ac0048155122e196417e81250c6e02d40c8c195121d063615c838702f2074c15a40b588de02d408481858cda277205ac3f101690496004804a81a7049415c850700f226ec0694181934a3c020aac009014904fe51481f512c61f941628155127e31fa092c38705fa2e447348bd881a71ed4074893880d307ac03440958322034a045c38312f501b604a891680130024045806d0b7603ce3198ea280db01b40458009005621a407988c30cca23bc02a8911097206a441783a315ae1d0408189a11ab21a5a079c869122223bc09180f300ba242c6e883ed027d03ce02e81251215022e03680090056048c00d890b011616ec52380f2811701b4434856700da006c48580090c6a2fd446182fd07e211bc55280b509f232d46f489dc80db022c03680090056048c0b3c16702ff0fc46e8416787e2047203bc2e50cb21d046158076823b18d42378e47135e352c5de811d0996134c55988bb076a347475d41258c6a11bc72382fd07e22b044d78d4b177a030c265866f156622ec31885550769041e33783dc81170024036808b0b76291c015812301e70fc406ec46f0c66352c6ec89da8117022c03680f301ba230a03bc2e50cb21d043a18737134224ac4b0836916ae25b45388a27030a1324067807681bb0b9432c8be30fe61fac23780dc81e701b4004808b01e619645f9810681e70fc417e863509fa02d6079846f154a2774762408b80da002404585bb148e02d44618167110a19641f88c13024902d60b386590d2a1fcc49f83a105a221ac1c380b482cf0d5c0b3408b80da002404588c301da2fd44e982d1109e085c597412593aa040c31989ae81db2fd4428408b8012022c09280ec8267041442741258cb234ac34a87f3127e0e841688229109d022e004808b1a562142045c34d187a022c2c78d2b1d1e213a036c009005604cc02e881d11e2233c092806d00a322a432c869503f21fcc06a893f0e6a0142092c05d024904ce09985bb003628c4449417181ae036600d80d88267006c092cd2b10c1035e00d8860801300ac06b812502e221a4004812302fe18cc099417f86a214ca004c12502e221a4004891501ae00ac06281f703ca05fc0c088c2830f13f4637877312d90606332882d11be240434a87f3127e262c4e981a518fe367a0bfc1250012245406b817110d2)))) (q (q (q (ReplayFast.packedGroup 6 0xed202cc02d0149014627e882b01a60ae41cb8e3b12520632025c02d035900ce025802d8012014402c809d001200ac091803300a202dc02c80e11ba20fb43198b4100c201a40168d99019a298a016c02b0012048c01986331682014405b805901c237441f68061121a12a4016406980560024091803300a202dc02c80e11ba20fb445680c51155018644788011112225c44a81a90b22029a02cc009006616fc4ed80590d3d01766ca8cb30a1e1d043a184a312a625840818a7f065901660048051074a002401980590b7e03ca02cc009006616fc028863308de391c05b8b410056048c06e806907da018402c80a10b2213f409d8d850ee602a4390815680b3031c44d4051806618cc0048b410b7e014400d8a2f03410146019863300122d0401580a300ba23c440e88cf00a2242a016c009005a0164455890d0ce200cc5f18695150e1424461865710fa3a9405483bf0be2047c03e8ec280d32454086889680c322c406388ac80670024015812300660184034807f1ba20fb404d8863017633ec78a835c817706a442b87f910ba219474580a7963a36143d287410f5e1fb40d2865518ae116c2ef860481370024015812300c201a403f8dd107da1434053835d19f6026a053c00900c201a4319846f1c8e00cc0538cfb0a8a3584560831b0d0203ac05d40a780560184034807f0246374428683ed01373a2c16a898f1b0a1d0203fc06908de0024019863300c200b4015807f10c606a405385b90a8a358408e8ac10a0a13cc340867d1ae6026c62940a78012029c2a188c280ff01a4004803300fe02762848d6081372e9c4ee407f80560184004803300d218cc016809d00fe026c053c46f1c8e0bf44cd85091d123a9409b85cb057217ea04ec0331e2a01a204dc7b9118501fe7508895121a2af414f81ef10fa174c61888c30a1221e2034c06102e201fc00480d7069a33ec00d89071a1a0ff443d4061806600b4004851f0d36016406b854501b2274400d80a3120e2af45fa8e2b0a51016627d8d650c4e199c334803b917612541e88ec0806700cc00480590076226c02e890b0a6600ac091835d122206a42378869105e18cc0168e87013624542cb854903de285c200816906e6230c33682fd0c620edc2ab851d06fe0eea02cc0330076226c02e890b10d200241d28915014e15aa01dc02b006621a4319803b12220454458805d1966242c3a0846f137d00ee019801b02b2242a019c02b024601a4004803300fe14cc1ae846f1d0e026c01d885d0ff2215c431885110ca32cc09f8d9500ee213c28788c305720dfc3c9403b80123a242378659005a00ac0ca847b0cb2234c47a8895121a07bc08880590b2e15242f4887d142e043c26c84f500761ef40308ec311860b841de866d04f22c441be409b8d3e1512034c033022a00ac034846f0c6603f453084d9013606a44b54069805600cc32c805d032a2412019c009013a0e9404e847b00660324034811a813b0174430805d119e23c428f809c8067002401680bf01a2032c01940d18c6611bc72385b919f615146b0816d0a762d3418d8e6c8197002468181ca817f006c004886105aa1ddc29588a91a06241a053c1ef1862230c0958abd110501a628f81a700d2027665387e50fe629c46cb8b8b0bc613a42608b568067038c05f402d801200ac0918033005a18cc04e85bf148e2d044ed801b0d061a140d083b314c2374406683ed014e06a4065838b1ea9032e44b80c58b22361456140a7912a22ac48680c50b223614390409d805a0274015838b1466230a04ec009005a032c00d8033013a2414053854481970e4401640c5964a07d41c9887c814f1a0c34283b2813b00b40198863121a22540f78c310249026e32c8863115626fc4f6402d8066002434f8545001200b42df803301e500b6016809b118603b41c680ca81373a2c1c180551136225c4288ea703d622e2019c0330056048c04d80e100660e2c46183930195026e019805d06e100ce01983090012026c04e80a7018a16fc1ca820d09fa288c315891c818b0314004809b013a029c41783d70b7e13f45538a130152247407483b8818b1964004809b014e363422940a7814e2454019809b013a03140fa8883005605f40c388c2814f002404d809d016e00cc063810c80d3196463688f900d21faa04ec009013a16e404d80330612029c43484fd123a0ecc3158a2301a20a841ca40d187ae284c06683870305029e04d8009013a344c229409d806600b6016891510d207bc61888c3070e0342016c02b0cb2027446180a7005a26b447c8076813b02741c38132813b00b465387e51c420e1c43f409b80ba242c019805d119e23c440e802b0a3e002404d886100a302dc028409b8cb2233c4788ca70fca1fcc5388b8b1b2e178c27484c10d2d00ce019809b013a00ac09180e110a22fd4092c38b11850276019809b013a0e141c788c301972fd466389d2813700cc04d80c9074a0022064c89b018e225a04dc00901360f5c0648317063a36e462040c98b72394468b83191881026e04d8383118603241c68882819300240648b410c423732064c66501920b541d0874312c21bcc1c6887e81930e34427409b801203f46e68a130c420ef45a082d107421d0c50789611c42245443485e10b5207ac2b640338066230c051809b071e006c179409b8146006c485838d020a) (ReplayFast.packedGroup 6 0x1c09b4089800e0222080c0070201052e003814a82db001c0b641a5800e38a20d0c0070fb906760038e228333001c68e4197800e357a0cac0071021064600388e08317001c1da4189800e0eea0c3c007083d05be0038a1a82b3001c210413b800e0ee2077c007082d025e0038a18811f001c508408d800e277a042c007012d011e003847b08423b2c6fa87dc8023004402380088023002400d87c3024600445dc4047808e18fa030c65b019e2ea453f86770cf20c3c0c5865d03ca3992023c03d0f7e001c02387ab00361f0c5b384d919c61f72023c0070cb21f244b087d31316006c3e183bb076a29c42e98b6709b21f74066831503b2160455887a6807b001c338801b0f860ed42108ecb1565004600383b90275003e00387b7076a0ee425a8bb901de1f0a003c0090312011c00388030c7e203c40c803d02dd001e0038085011e0234007815913c1003e23d8186800f000400380471665001e0088061000e003c0d48018831b085c2a98f04831703546a2404d85c6290a024c16f0c79011e023882f009a01242cc863d031a1282023c18713c61f4c4c581890316011c40a84bd0fee064466c404783163a7c413804713c6062c3e48a0f0fa6262c3e389a10329064606680f70321065627d8189011e0234042804d0092128466c8ab30a1e03341de8bd30a922d8c2b285d300b206464a0880283170044003800f00022ee2023c58f009a011c20583d70b4a209a0c4c08f011a021402680490312062a0c6c50f1735062e00d89af13c1062631b8806830f0044003800f00361f0a0c2c5991265060e07a890283031f4c3e4898b141e05fe4b981f50bc22eb20bec4e3144d05de1c9899481b70834775405d81b601740138314819712ec0d48f3280631064065815d00623a0a0b8c0ab1e7d04ae32f83a1025619d20b1c07502c505ae5bd87d282cf30e41f08aa9001902ae31e87cf0ed61f244b085e51b2e24cc33c860d0cba14bc0554161977633020abc2e50cbe3aba089c3a302260e820aac5dd035d054e4988678819f033c13f414d8fa6262c1728c1b0f9225843e3865f05ca289c32d8675086613a42ae84c312fd01ae033834f0c6e04646908a2100d60532039c15d02ee01cc03a88e0827b278c00440c3827a030c69840a38c5e028a0a2c3d907a23afa09fc79910fd04d6168864516a21832099c62b0aae00ea098c07d092e1884051412d83ce0932095c2c306f504a617c8a3c820f19b408341258ea21dba090c315061e033430b88fe823b18fc3e489611c41046e00d8844822b13cc787402d8c7200b2088c5a51b59043e25e8b8c82131774084410d8d221a343348c0482131694201893281f3106421185fa81e716a44fe40ef89f6125201cc0e9007103b625e8b1881c3086c076407b82e605e4070803100f503b610383b881c706240b040e188e611c40b040dd8cbe18f449987c70f921cdc4b0836706d219dc2e384c5032d036632f863d0f8e1f4c75587c881af06ec00040d381a604b40988b2281a737841d18129150503461c983bf1c4e1a2a01cc387060a00e2065c4f51b0501c62f7807081930c045d540c5944e1dec4b640bf875e0eb41fd88c68177141c27a8ec2816f1d9432e8db4815710ac27440a983ee2e5a053c177015605ca052c2f504121f12034c32500d20c82051c425002a0202050c0f91a75027611b81d680db19b403640798cda393a039c17702e601e40398926813724e403c818a812b1f1c4d08c6c80a3006c0048051120e2074478851f0b4a087203fc2d11939018600780070f6d017624586191259014600080051089012e32c85a5024100ae17a834b15d50026019804b0a1200cc004802d00563584489402b805a012c01980510056141444884fb1086016c78d88808057012c0198051005a00240158ab307a2210c535402b80a200b401588af009600cc004805d0d1e01fc44c82e3150e22042f885f900c22f64461807d0cca033415b407f809601440198009005a0174347805b110217c42fc8bd908e2373202dc2d107421d1c3b58ab480a300b4028807f113101461c8804a805700b4025803308f619c420a800900663584025802d00a200ac44086a1079100ae0168051121e00ac0d4804b0066244c02d889903ea10047a788c280b7012c78a803280a3012c338803308f600b420a89130012017402d889900fe1a3c04a888100a20efc2f888c317b21994172807d019a25b4390873713420da434b81530a1e1f0204ac02d1226016c55e889880ff012c016838b07260514461405b801200b4025803300ba19c423d841512260bd41c880fd1b9a03bc4bd868f142611cc43381d90ba60ef402d85a90ada22043cd87b3155901de31b899a80bb13ec31387611085016633583850d1d012e01680090056245c019847b0096243c02c83d700ee22bc6598e410e821d0c6b0895312c2136402e867914fe187c2e98acb1c6e219a03bc02d122e0164015804b121e06a401988fd001201fc44c83a300ee230c17e847b1c8218dc6b08e89030a3b4203fc033001201641eb802d122e012c487847b005632cc3a189611c82358424c84d901fe03ac33c8c190f6a174c660406984120d82025c009005a00cc02c806907ae20ac02588810bee086410287b508e604ea034c62b0aa6042448e406189fa20ac15c83871c76284c5e183d9012a)) (q (ReplayFast.packedGroup 6 0x214419800901fa02c40d281ff07c6047c09b406386922834031854a815f213c6958882810b0064435406f804e213a035c509026d00c6037806b10ea049c184805501fa00c417b80090422081c10d884f0f0e16dc239815b092e126446a811f020e3ba4081833910da2b2426887c680df01ac07e806e80d70c2402a80fd03b205b400489c1027d018e4d280ff0f0d01762f68276805713cc55040299a4e19ca013c34f005600a405781430c6e009a015c02b02320d3c19d83e9066900a60158119069e053c014806700c60cd4113823b010a066c1f88b94805718dc08c834f15d618bc0158335094600a40aa81b11d9100ae035802b0ab605ba015c0090c7201740f583f1050600aa02ec119069e0cf411d8067034e2dba015c119005601ac1a7833d04762bac3168ae50c6e032451081eb0b322b243e987c9127e262c49e896100ba051c3e1405d828e0eac39f87ab116a062c0ac818701de1e9c0be82c700ba32d40f080db0f0d07ae00d806b11cd00de01b819882e706c40b9808483c711cc09d41e1953235440f086ab07420b3c16281cc83b702ec4c2416781fe059a0a8c06702a1071e63b868c838716f451140d79aea039c63b80ba8027004c0a5402796de046406b87da804b009c0128314830b13740e940f38ed6250c2b681250c1902ae2d280a903b6073416b89fa81330b943e387d30e6e24fc4c5836707420e8c54c896d019e0ac40e181db00461aaa019c0331c1621ec04c880b1215026604c83850066382c4e988bc813300240198e0b0b3221ec46780990156242a04cc099038a3a1434585ed01e61fa2080c101010902ae05589fa81e713dc5c440218b4a18f407987d30f921ecc38b8a0f0bc207ac16682530ada183458f802107f2049204cc9070066016c43d40338066174c04c890b071e061204cc38d005a24240e380a5005a026445e80330bc624242cc81e3115100ce019800883c70bac40e88cf01b100ce2cc8033088e242a019c38f0066061634586910cce19a428587e8806700cc48585f90be21fa433480d0806700cc4848099117a197c0c241df8066057448440338c7200ca04cc00903c6057417b83811216077c33489f30d1a133c266837d013218c20f1c0090c3a0574068890a83bf0e04485866b12161a2c74285f10fd105be091805081430ae41c382f719c6001404d80a10f85057632c818e800b19bc0ae8004825705bc09581bc816f11c40ab891c811f023c05b4049811e0122030c08f00c1044e04781128157023c05540d9811e03620edc08f048902f604780bc83ab023c1e04083811e020a0e9c08f1385074604786ce839b023c35841cb811e2efa0e2c1c50011071e6508860838b00d4335801b037707b445e4035838a199c33483dd0c4a160401a81bb038e005a01ac6690cce189c01a800d0393141424d41bb8376071e2828d2c837719a433381ba838b19fc69641bd802a005c006803c8377005401e41418282030c19141b988de34a20dbc2d5145500c627a8030836702ec71540018a8200020d8c1bb000106be0d8800082e706cc00041718a2e00020b7c4ef0001055e276800082ab1464000414d89f20002095c4ff0001047e27e8000823b06dc00041018372000206ec503000102ee27d8000814f189c33386690075023e0478008812b2504187802303f5023e047860f012a278a047c599011e256c0e3408f889a1612046c0fb0c4e37a428383df0935021e1eb808c807318b41f0888b0b0213645c3401985ea0d2c043400180023a84431802d1036243a002c0a7011e05ca000c1af0002001447a88d3024600b400d890f120a02ec48680dd0412082c44a8019117e27a43e9814d1459006600082b90072006206ec0bb121a0014016890f0036241447a88d31042169408083f300c2225406e863c80c316942ee801b13d2042449987d30f9207dc0f2860f1316283c4b08565019e018421786a2820300b448780bb121a1694002801b120a048c47a882111d2297456687d30f92262c507896101ba225408480cf1b2e2ac40f2860f0cba0f040aa40dd8f9225843e9893f000200141c6808b1bca22fc0de8075025502ee00d8905005a243c000800511ea234c10680bb11d204042d888950116379445f82e101b902ee000820d07ae16f42bf80710c56155405d811f0935040600d8905121e048c0008101117e0ae41c38039023e006403a83e1023a02ec5a1411d84f217bc1554101800a23a42d888f511a620840ab40b185ea0d24191400180022254016890f01620474108890d0b4a0404002412588520f34092846081630014000889510fa179400d890502de02c43f2416f800a022c49a88be823b218c43e802d121e001447a88d316d21f4c49f82cd0b66006c0b8410190fa179422340018002002443e8101170a241452e81c908de00142f281c5121a0f5c24c80cd0622184c0c24101800a047443e40e587ae019c0808201042603940b741c992561f244f141c583ea04220c4c555031106f617c82fb003100ee1ba803a80d701ac2a341ad87162652002c005005a06b4488412193d217840fa87d30f92262c5078120835f000442341ad921e1a844f187c713422f8c46588be825b3adc4f140e1859a04b2002c00512090276181827b0139001e00380e080e7001c0394145800e05120d3c0071de502060038080826f) (ReplayFast.packedGroup 6 0x160a032c0090c7231dc08d8065024e12dc237883f123a04543438e3480cb01940368114824f002431c8c770236232c0b28838823320c46548008822307142e9811b02ee0e2c23e8012821f02ec3474109805a18fc44c4103804e2212080c0fb01d21e9a077c5b30011038e102801281033924224862f08e611c4221808081b707144f940d9841a004a058c2d10b62327201dc8970b56223201bc123005a226425d84b5097a224c44680d90176358444b80b10c7a1f1c4ad803b07d600da01dc02d113218dc02e8884806f02ec5598a61014e11bc24f86d702e200dc01d89c900d503660168899113612ec25a8893097a223408f8d61112e02c42ee8446816300b42d28898813b3bc4009407785fa090423780768127071406e8e7a811706bc0804085819a290a03dc1c500ca0aa4707806d8cce38ca031c63700c5018633581c5118101762cc89a112a6063c3098d85065a302c34c405787b203fc24c40318cba137435b402983960e82009c00913c6004c19588828027006c009401f92b6254c48f82331241006602b8250802721ec03d886f0cd6002431c80190026024c4358337003e00a43478c3900ba17cc042815f02ce21d4077878707a602c41b04029803e20cc03d886f012621ac17b80d90032002431c84d909e602ec282868103522f2c35c887507ae38d40da836101b603ba00fc0930051004e43d80d901c61a0400985fb010a3a2443a40138026213c16a801910da002443f89e90f92283c3e98717131624fc03d886f074e00c44358b21167601840978832802701ec43780130c5e0c0c0354013801221fc4f487d300f621bc06c80e3002621ac2e586810d061f24507898b0b4a2e7c0368193086201ec43780190c420e743a7806b03b20272009c2430d021a0c17b81030026007c045410388e606744bd40e380f621bc33581ac81b301ec465886e81ab02d42cc8008816b197c17589330bc60362057c0f706aa0542049c01910da002443887fd0b320122014c86b01fa0b7c284847b005102260c7800880f707b40044029816a21d40148089064900a643d809310d603f401488830a1201f409f868f093a125c21f83d908e63a0c071807a805321ec43580fd02da21fc0ec809310de002432f85dd13d21f24507896100520442049c03110d5022659882f905f60f643c3408581260224437838b0cd602143474089812602d4419801910da002443f810f0f8e0fcc04440939566006400480b5015e0f7404988830c7e1f1c4d0865908e20fcc3498be30a1e21bc0848b028127040c30e80b51066006404987cf0ed60354437838b0d1e174c1f98d9302e21f04084c997012d035605a80d51065040e23883e1016a20cc08481191106071431885730d1e0e2c0814119815e02d441983e108e20424004863f0cb21f1c4d0811910de041c3188555032a31a45814119803221b400480af0c7e1f1c4d0895313aa2d845e941098322040e43780d58cca05ec049c0930011001e0038324816b298406680f710d600644368009015e16c40b58640815f02bc05a800908de12f44198497003221b400480cd01ee013443540b58b620022057c009096e136405d88830b6200243e5863c81570074011824e80df0bbc1974065838a1a32031c2ff1d7500660048ca10031018633580090b5a06b428485d3166a0ef46f94019801200643fe806f1066019443f806110ea16ac08787d30f92262c507896100c6220c32d80cf0de604242ee860f0cba07940ea856480c701bc419806510fe00240308875021e1f3c3b587c9141e1f1c4ad85ab003621ec031866b035a174c2a48b1d0aca0fd430240858bf610fc559406180320214441806f003621ec031883300ca21fc0308009015e19ac0d687fd10e2174c2d2863f0f92283c3e9898b127e033c6ce8c7f015502be1648cc9001102161f9806510fe01bc4198009010a0062030c06f003621ec4198063001212ec23780af00c205c468f40af801212ec08f4061815e002403788330c6e006c43d846f097a019443f8063003221c43fe80611106109c09b40af80de006c43d8009106611bc25e88750976019443f801910e21ff401d806111050196004855b00de20cc00c87fd0b32278c3e387d312b6268449f898b0d2a184c7ae8113061e0c4438281c101aa07ea012c30f17de367417382e9004a0afa031c065109e02d403180af020602ec00c886f05ca00242378497019a0f3a081c063015e02ec004887f020612f46b08874820721bc062c165001102be00c886f001221c43fe84bb017a18fa031c0191106018c43a886f015e21fc1eb846f1ac2126426c80cd018902be004808590e21ff40304063801221bc32f84bd0c7e21c43fe80988033002405788750032220c0318833097a045a018c0310115018e00d808510f500660578875003621ec4358063003102d601388328033002417a884f003220cc08181d9036d02be435801b10f602bc05a8119063604fc31b8126827f189c3338669028a07245e5412790d6006c43d8119024e073c17a843a824f21ac00d887b010a02bc031884f106604fc093894d001104fe00484bb024f02ec237814a8233006c43d886b05ea02bc081c39112f502d643d82f5016903be1038cfc81b711cc07583231c922542064c0bb14c102c62aa81c280c70e4403140af90d6006c43d80af0692))) (q (q (ReplayFast.packedGroup 6 0x48c02280a700c223ac25e80c48143022448a409780360084091866b0089024e45688c108de18dc7494073823e3582022c009006205dc2e980730b4a27a43e387d30f92256c4c58a0f1b3a083c03d8045163901ee4f487d31316033c49f80a9022501ce004807b09e605dc0ae867103da058403988c0810714140d8407b82ee064c06d4073831e01cc07480fb030d018e3338167132a014a002c3050009016607d80e90f7d010e0e88719052e010c041841104e1010e14982910bce020a020c04100862cdc402405380360082028c5a5030218f2019c31517460c3a010c1df00421d144cc813c804300840d683a08043016445e890b02aa00cc00480dd0142224c010866b083a169464e40339216016445e80090c720e2c63b807b00a20f8c00440219216016445e802110c200cc028890700a6024c40e88cf0586018c0aa81a70fd201cc066800913d21f4c4c5893f0226033c054831481270554335814f02a200f4182815b06fa046c0b5808b02e9018e0aa866b02ce1a3a029c1b3121500ce161802110c2242c02c88bd001218e40d6819701ce03640c88c770255008600480ef0c7a1f3c3b582d50c16242c02c88bd001203bc031890700a218f43e987c9141e1f3c3b5809305aa00cc01080970e2e32fc467881d018607640a3814b0272094c01e805301720494230826d0ad1030e4858059117a0024031890701260e14019802105ee030a04bc2f7070a177c306809703b2030e08583248067024c0198c8d0011025e214842d0ad9024e44980090c72018c077863d0fa6241c0f787c9141e1c5c4c587cf00a2242c02c88bd0cd60b540bf81b7167632fc068805318ee06cc0e180f280c703bc004890b0c7218f43e98093035a326202ec2d51036002202cc0090c720d940dd400f88e2055c24b400b82ca06ba000c4bb0ece047c09187670016048c02c876702460004005c1210231000600788ef00ba1d9c23784bb000223ac2aa8063092a072c08388b705ca25b452189371256163c3ef87c9126a2da42e98a9f10b5000600788ef00ba002c00087670ab60f9c24e80cd13d21f4c3e4898b12c225b45d4818f116d01763b3846f026d003e00081230ece11bc25d80bb0372298445d8495038a017445186370332018c774800f02e2379a02cc0d315a900063b3846f0976053402c8097092a10dc00080c30c6e0fc44c4412181fa298202cc4bb0246143c3b3846f039a23ac0a681cf11de3b34040863d0f8e26845e988b7032a01640908118839f12ec3b3846f039a012c47541cd829a2aaa0e5c0cd0393047c53040c3818629820ddc1bb121106d60168898833b041444d402f82a20672002c02f000902de2378e4881570f5c05b80aa81b7059c0da4077838a01da049c16101b631dc049406f928208b403741c38ba6065204cc6650131038e0ee82e7163102ae07180aa81ff03fc0d7862d030903ae17d80eb030906d600b81b4838301b40ae85808137222c24d812901360c920dac015001a004600887b68137051c0f14005800a026a040c43f08861252009c081002503e614380f881430284009410b8216004a0d8c40f002506be77f80128137026c009417782ee004a0d6c2871c15058e0b18012834f2c3c009407380e6004a027c04f002504be0978012825304a4009410d821a004a034c069002506765f48012805f00bc00940a5814a004a038c07100250346068801280f301e4009419b960a004a073c0e70025065e6ba8012832b21e40094193877e004a0c8c2a7002502460488012831f0ae4009418d974a004a0c2cb0d002505f60cb801282f7297c009416f947e004a0b6ca39002505ae14c801282cf17c400941658bde004a03ac075002505861c9801282bf17e4009415d8bea004a0aac389002505461058012829f07f4009414b8406004a0a3c21500250516104801282870e1c009413f871a004a097c5571739036e06d8012824f155c11b827d03ad046e139801281cb16f407240258fa61f244c58a0f0049021e0c584988103085c07b83d7010e22840c68db90102160208cc0371069021e3158c4f010d02ae0b0801280df02ac03786d8822f0be47384115871e004a088cd5107420b240e640d785a227fa036c217002501967818b511dc900c60328031018a20e2018c031109a01b40048639023631dc465403181ae0022014c0311aa200a4538406d801201b442680d780ca045a036c06d0cae002403280b280db01b442480d70127024c00940d780120194665406d8012019408d85490b2618ec3e387c90f9e2684507876b17c62ab441c801300da0462044c15d001101de63d801280cb0194044406d870a0e2441a8abd0025019600485990c72046c32b86590cca213441c863d0f9e1dac036884900ca035c00982d10c0e174c088810e80db01b441b80090b3218f43e7876b0f92283c32c884d0cca20e430786570c72046c55680130712046463b80771de21a342e58114823302ec087840f0ba617c40de8565077a00aa036c00900bb166431e805d0f8d01960328009023620c403681c5023212dc3bb8bf508de20fc41b8839123a0bf431b89dd022901b641882d5001218e41a087f5107621345b4844713f61f4c3e485e30bae06ac0d1893f12c231f40c28b8a80cb0024032884d0cb202cc004811b096e166441f8e8f07ae16f4009820d10be) (ReplayFast.packedGroup 6 0x2344f1885b118e204c3e38037003e0092014c59900fe00a40184037800207ac45140298002190c3e8875f0f8e254c04683f1017e34840208028806300044288103007a221c000805508de298403980750a0e00ec61140258f9225843e9893f1b2e3acc2728db71aa2074a008c1230001001e1c8807b01fa1424192868f000e018424d40018012097c02980090c7200c4000804b002200da000c03100ee009432c8009010201e400080b2802b045400a403b8076063c0ac40158106018c0488093002901666dc805900b501e6028811f0116127403c849480b7021402d400788e6001a044c88d118e012445140778a12058403b407d81ee01b47064063810601f4044808300f60454048868f0316124c0b640298c7e1f244b087d3127e00a202dc05b0932228403180a2802b062400a40959cee0052049c0ff002902460758014811b02dc00a408b81560052044c1c10029021e0c280148027004c00a408582fa0052041c15d002901b6036801480fb06bc00a407780ee0052003c007002901ee0e2801480d3039400a404f809e01a201cc039002901c6038801480bf017c00a407395360052035c3dd0029019e0c6801480c7059400a40618af2005202dc581002901662a9801480af084400a405187ae0052005c01501d611ec07e8129030a1efc00581691ced012e00a806d01fa04fc6444045802a03f40c2818d01d6045c45a800b1cee0114025404f8ab60052025c4f517c900be31e8931156d00160c78004802b00bc0638014808b03f428383df013500ee182806a806f00dc09f80a4806f04fc07e8062806705141aa813f148100360a6800c805f02843388014805700ac1a58355116221a45e488c505ee0e0c192402b805e12b425b802111de0c8c2378057005500be0178e0d116100be3bb88691ebe29b432280210b3e23bc1aa8067139602bc07289d901ee2454237849900ae0ef4015879903b20502015c2fb182d0046004802f006e18bc00d80210056048c17c82fb002200cc5994037803600840d4811e8067015c000402f80560bec17c801b0042048c008862f117500ae01780330ce2006c010850902c200aa017c02f006e3d7c0844033805e226c019803b110e00f471c8884807b200444480d5036900ee18283030f5500ce017803702121f4c49f801b004218bc659811f117500ae03b8014804b00bc44d401580a6012c00a8915113600bc4268009105a237c0158049116211ec012802710d10096004863d0f92283c3e9898b005e07bc6a08033078e0092015c5a500110056025802b0012005401d863d0f8e26842c680530a1219ac1c580730d1d0056004863900a6011400a88eb096e03144608061011500560228053001218e40288c770a120584086868d02f61a442bb8667007a057c00a4045805e00c40048053008a014402780bb0112189c03d404f80a600bc01881db017600f407a81831aae01640b08086808b0024766863d0fa624fc029802f0062076c05d882511ae01240f488ad1182018417e891902aa013c0438083007a03d402c402b8012012c02980850176029c022802b005e00c40ed80ad007a097c027c155009e01f4066812c805701140048053014e02ec44b85a50c7a1f24507805b02aa065404380830ba606f401583bd15890116022808d00b6225a046c2d1001201444e988c0808b0024029804503da2302022c0090b4a18f43e389a100890226078816100fa013a022c0a708de2f8c443807b00890216029800900960224018802f1cce225c3e389a10b1a06a40048639010a035c004408582aa31dc042408b8a120e2c0e3408994ca014a043c66702ce043a042c66b010602742bb81670379012e0258f1500a5020600483e30061012e00480810096327c434404b8102012c64e80088097021400480810c7a1f1c4d08053010e0d5407b8be3118a0bdc025408780a600240408085010e067c31e87d3127e2134659811f01fa11bc24d836b02f20b4409f408785020022042c08100a60024140819f015e03f442681a90391020600485a51229005e0a9863c801b055c07b800d002e005409d808680f703c408f849680f303ec0f1407589ea2822039c46f010206e2035c15b00f100662d9801880d30b8c04a4063805a01a202ccbc30261012e0d28148800f18bc003400b8aa6002a01dc03b0369000625e8000806b219c43487f910ae02d442a402f80120f8c025863f0fa624fc044801b004200bc48c83a3006a067c08f882d11be016404c88c480b3063c0a18059000b058c00281a0806b006c0108123006a0112025c4bb0036008401784bd00e60002017c02f00a200bc065802f0096006c0108063020a2452031c46f023e2304030838b00d61a3c0e5808101f206e409980930b320132025c8d7104a02644f1402f8036008409180a907c600bc172804b02c2011403180a70cd206f4766815f010a0242025c04b105a237c04c89e8805f006c01080a900960f8c08f807b118a050c0c78059000a1efc03a8163011a022c0b7802f116221a40698b7880f702a41f1801b0042048c0228097014e20244598ecd116e27a403d80ed0fa61f2430b82e705d224fc50783c70d56044a054c01b0042209446b80a9035212ec73380bd0e961f2446082c312c2050c04b818f122a04046958a71000a21942e9819b0f4d02a6050801b0042)) (q (ReplayFast.packedGroup 4 0x12746ab81a100d6049c0b98255025e02c404440058002000c44d819d007a221c08f811d02860012001c02d002e001c48b8001005a005c003800b000603dc02e800110d2015c01540078002000c07b802d002e001c28482f905f60254023400b800600b400b8015027e002a001c0090006168416a801913c627ec3e981a30356262c38f8717037e00440f389751c022b4c070825305ce08ac00e8042802300b400b8011000201dc078847b00a2298424c807502d2141c239805880330004016801714ca226a008c00100220fc400185a1005a005c23d8077113620b446f88ef16d212dc3e387d301c6254c4c5871700de0062001c00114ca000400182d10b3200b400b886913c601a43e788ef0ed62a5a001c001005a005c23d8077113620b4434806907e2000c00ccd211161000e00889e30fa624fc759898b0b3225dc026811100461b7438280df0006013a00bc009003200942cc863d0f92258400b801e804b166400c8671004a005e16885e50b32005c4fd852d0a5e04d2012c00101ee01f40338033006a214a00fc00101ee01b409f8045010e197c3bb803906250066004800101e2166400f8b690f8e256c04f801116d21f4c49f899f03463acc3e489611b6e13946cb82430e2e00fc16a808f03a61b1c11580650031007e2cc8029096e) (q (ReplayFast.packedGroup 2 0x170c038800c800f03040004005800203c465080030192166431e87c912c200144348ab714c10016000800514c2001c01388b0800f166401740058b3218f43e3895306520014020800711be0122003c5990c7a1f4c4c58005164a07643e387c912c22adc00089530652010417180690b32000c007898500be) (ReplayFast.packedGroup 0 0x360084004825f0002001400380f7000600b4009806d14c2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478241 : (runProg 6 (evenMask 217) (s2478241,get4 s2478241 0) p2478241).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H4 := by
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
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
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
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
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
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
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h30 h31 h32 h43 h51 h56 h58 h63 h78 h107 h108 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u115 := (R u51 Z2594 51)
  have u55 := (R u63 (R u56 (R u51 Z2811 51) 56) 63)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u63 (R u57 (R u51 Z3010 51) 57) 63)
  have u127 := (R u63 Z3211 63)
  have u64 := (R u63 (R u56 (R u32 Z3273 32) 56) 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478241 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3903,(R u1 Z5 1),(R u1 Z5 1)⟩,Z894,Z1847,(R u56 Z2872 56)⟩,⟨⟨(R u7 Z314 7),Z4014,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1067,Z2126,Z3198⟩,⟨⟨Z490,Z4128,Z490,Z490⟩,(R u121 Z1277 121),(R u78 Z2370 78),Z3475⟩,⟨(R u7 Z714 7),Z1531,(R Z2592 u122 122),Z3743⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3925,(R u1 Z39 1),(R u1 Z39 1)⟩,Z916,(R u101 Z1899 101),(R u121 Z2937 121)⟩,⟨⟨(R u7 Z342 7),Z4037,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1120,(R (R u107 Z2218 107) u108 108),(R (R (R Z3315 u96 96) u120 120) u127 127)⟩,⟨Z540,(R Z1337 u122 122),Z2436,Z3563⟩,⟨(R u32 Z764 32),(R (R u32 (R (R (R Z1628 u28 28) u30 30) u31 31) 32) u64 64),(R u51 Z2656 51),Z3784⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3949,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z969 u115 115),(R u101 Z1938 101),(R (R (R Z3076 u28 28) u58 58) u59 59)⟩,⟨⟨(R u1 Z398 1),Z4059,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u71 Z1175 71),(R u37 Z2278 37),Z3341⟩,⟨Z578,Z1390,(R Z2483 u108 108),Z3614⟩,⟨(R u1 Z814 1),Z1724,(R (R Z2696 u115 115) u120 120),Z3837⟩⟩,⟨⟨⟨Z182,Z3990,Z182,Z182⟩,Z1020,Z2033,(R u63 (R u57 Z3116 57) 63)⟩,⟨⟨(R u78 Z467 78),Z4100,(R u78 Z467 78),(R u78 Z467 78)⟩,Z1235,Z2340,Z3424⟩,⟨(R Z651 u69 69),(R Z1445 u96 96),Z2557,Z3661⟩,⟨Z869,Z1758,(R u56 Z2766 56),Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3907,(R u65 Z21 65),(R u65 Z21 65)⟩,Z901,Z1860,(R (R u56 (R Z2883 u55 55) 56) u64 64)⟩,⟨⟨(R u71 Z321 71),Z4020,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1077,(R Z2140 u58 58),(R Z3205 u122 122)⟩,⟨⟨Z505,Z4137,Z505,Z505⟩,Z1288,(R u78 Z2374 78),Z3495⟩,⟨(R u71 Z733 71),Z1535,(R (R u51 Z2618 51) u59 59),Z3757⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3933,(R u65 Z63 65),(R u65 Z63 65)⟩,Z922,(R u37 Z1906 37),(R u121 Z2941 121)⟩,⟨⟨(R u71 Z361 71),Z4041,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1126,(R u107 Z2222 107),Z3321⟩,⟨Z550,Z1341,Z2442,Z3569⟩,⟨(R u32 Z777 32),(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),(R u56 Z2660 56),Z3792⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3954,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z982,Z1958,Z3087⟩,⟨⟨(R u65 Z424 65),Z4080,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u56 (R u32 Z1191 32) 56),(R u37 Z2291 37),Z3372⟩,⟨(R Z594 u108 108),Z1422,(R u57 (R u51 Z2490 51) 57),Z3618⟩,⟨(R u1 Z827 1),Z1729,(R Z2722 u55 55),Z3859⟩⟩,⟨⟨⟨Z189,Z3997,Z189,Z189⟩,Z1024,(R u57 Z2070 57),(R u121 Z3137 121)⟩,⟨⟨(R u78 Z473 78),Z4107,(R u78 Z473 78),(R u78 Z473 78)⟩,(R u57 Z1245 57),(R Z2351 u14 14),Z3432⟩,⟨(R u78 Z687 78),(R (R Z1470 u30 30) u31 31),(R Z2565 u58 58),Z3670⟩,⟨Z876,Z1762,Z2770,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3914,(R u65 Z26 65),(R u65 Z26 65)⟩,Z905,(R u37 Z1876 37),(R u57 Z2924 57)⟩,⟨⟨(R u71 Z330 71),Z4024,(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1097 u30 30),Z2148,(R Z3210 u122 122)⟩,⟨⟨Z522,Z4151,Z522,Z522⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),(R u63 Z2385 63),Z3509⟩,⟨(R u71 Z742 71),(R u78 Z1545 78),(R u56 (R u51 Z2648 51) 56),Z3762⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3940,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u51 Z932 51),(R u37 Z1911 37),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u71 Z366 71),Z4048,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u7 Z1132 7),Z2237,Z3325⟩,⟨Z559,(R (R (R Z1366 u28 28) u31 31) u59 59),Z2453,Z3575⟩,⟨(R u78 Z788 78),(R u37 (R u1 Z1677 1) 37),(R u56 Z2664 56),Z3827⟩⟩,⟨⟨⟨Z155,Z3981,Z155,Z155⟩,(R Z995 u28 28),(R u101 (R u71 Z1988 71) 101),(R (R Z3101 u108 108) u122 122)⟩,⟨⟨Z444,Z4086,Z444,Z444⟩,(R u56 (R u32 Z1197 32) 56),(R u101 Z2313 101),Z3385⟩,⟨(R Z598 u108 108),Z1429,(R u57 (R u51 Z2503 51) 57),Z3635⟩,⟨(R u65 Z849 65),Z1749,Z2748,Z3863⟩⟩,⟨⟨⟨(R u78 Z284 78),Z4003,(R u78 Z284 78),(R u78 Z284 78)⟩,(R Z1049 u5 5),(R u121 Z2096 121),Z3158⟩,⟨⟨(R u78 Z479 78),Z4114,(R u78 Z479 78),(R u78 Z479 78)⟩,(R u57 Z1253 57),(R u78 Z2359 78),Z3437⟩,⟨(R u78 Z700 78),Z1489,Z2570,Z3696⟩,⟨Z880,(R Z1814 u115 115),Z2788,Z3885⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3919,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z909,(R u101 Z1891 101),(R u57 Z2928 57)⟩,⟨⟨Z334,Z4031,Z334,Z334⟩,Z1108,(R (R Z2167 u108 108) u122 122),(R (R u63 (R (R (R Z3236 u31 31) u55 55) u59 59) 63) u64 64)⟩,⟨(R u107 Z529 107),Z1326,(R u107 Z2415 107),Z3519⟩,⟨(R u71 Z749 71),Z1591,(R u56 (R u51 Z2652 51) 56),Z3776⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3944,(R u65 Z71 65),(R u65 Z71 65)⟩,Z945,(R u101 Z1933 101),Z3052⟩,⟨⟨Z387,Z4054,Z387,Z387⟩,(R u71 Z1165 71),Z2241,Z3333⟩,⟨(R Z571 u28 28),Z1377,(R Z2461 u64 64),Z3591⟩,⟨(R u78 Z799 78),(R u101 (R u65 Z1703 65) 101),Z2687,Z3831⟩⟩,⟨⟨⟨Z164,Z3986,Z164,Z164⟩,Z1014,Z2011,(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z456,Z4092,Z456,Z456⟩,Z1209,Z2329,Z3412⟩,⟨(R u78 Z628 78),Z1436,(R Z2537 u115 115),Z3651⟩,⟨Z864,Z1753,Z2758,Z3873⟩⟩,⟨⟨⟨(R u78 Z293 78),Z4007,(R u78 Z293 78),(R u78 Z293 78)⟩,Z1058,(R u121 Z2109 121),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨(R u78 Z483 78),Z4120,(R u78 Z483 78),(R u78 Z483 78)⟩,(R u121 Z1270 121),Z2366,Z3449⟩,⟨(R u78 Z704 78),Z1496,Z2586,Z3710⟩,⟨Z885,Z1831,Z2799,Z3899⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3904,(R u1 Z15 1),(R u1 Z15 1)⟩,Z895,Z1848,(R u56 Z2878 56)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4015,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z1072 u69 69),Z2130,Z3199⟩,⟨⟨Z493,Z4129,Z493,Z493⟩,(R u121 Z1279 121),(R u78 Z2371 78),Z3488⟩,⟨(R u7 Z716 7),(R u78 Z1532 78),(R Z2593 u122 122),Z3745⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3926,(R u1 Z43 1),(R u1 Z43 1)⟩,Z917,(R u101 Z1901 101),(R u121 Z2938 121)⟩,⟨⟨(R u7 Z343 7),Z4038,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1121,(R (R u107 Z2219 107) u108 108),Z3317⟩,⟨Z546,(R Z1338 u122 122),Z2437,Z3564⟩,⟨(R u32 Z768 32),(R (R u32 (R (R (R Z1629 u28 28) u30 30) u31 31) 32) u64 64),(R u51 Z2657 51),Z3786⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3950,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z970,(R u101 Z1939 101),(R (R (R Z3077 u28 28) u59 59) u64 64)⟩,⟨⟨(R u65 Z415 65),Z4062,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1182,(R u37 Z2281 37),Z3351⟩,⟨Z583,Z1391,(R Z2484 u108 108),Z3615⟩,⟨(R u1 Z817 1),Z1726,(R (R Z2698 u115 115) u120 120),Z3841⟩⟩,⟨⟨⟨Z184,Z3992,Z184,Z184⟩,Z1021,Z2048,(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨Z469,Z4103,Z469,Z469⟩,(R u57 Z1239 57),Z2341,Z3425⟩,⟨(R u78 Z679 78),(R Z1446 u96 96),Z2560,Z3663⟩,⟨Z871,Z1759,(R u56 Z2767 56),Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3908,(R u65 Z22 65),(R u65 Z22 65)⟩,Z902,(R Z1868 u108 108),(R (R u56 (R Z2884 u55 55) 56) u64 64)⟩,⟨⟨(R u71 Z322 71),Z4021,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1080,(R Z2141 u58 58),(R Z3206 u122 122)⟩,⟨⟨(R Z515 u43 43),Z4138,(R Z515 u43 43),(R Z515 u43 43)⟩,Z1296,(R u78 Z2375 78),Z3496⟩,⟨(R u71 Z736 71),(R u78 Z1536 78),(R (R (R u51 Z2619 51) u55 55) u59 59),Z3758⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3934,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u51 Z924 51),(R u37 Z1907 37),(R u121 Z2942 121)⟩,⟨⟨(R u71 Z362 71),Z4043,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1127,Z2234,Z3322⟩,⟨Z551,(R (R (R Z1363 u28 28) u31 31) u59 59),Z2444,Z3570⟩,⟨(R u32 Z778 32),Z1659,Z2661,Z3801⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3957,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z991 u28 28),(R u37 (R u7 Z1962 7) 37),Z3096⟩,⟨⟨Z436,Z4082,Z436,Z436⟩,(R u32 Z1193 32),(R u101 Z2304 101),Z3380⟩,⟨(R Z595 u108 108),Z1423,(R u57 Z2493 57),Z3619⟩,⟨(R u65 Z840 65),Z1732,(R u101 Z2732 101),Z3860⟩⟩,⟨⟨⟨Z190,Z3999,Z190,Z190⟩,Z1028,(R u57 Z2074 57),(R u121 Z3138 121)⟩,⟨⟨Z476,Z4108,Z476,Z476⟩,(R u57 Z1248 57),(R Z2353 u14 14),Z3433⟩,⟨(R u78 Z690 78),(R Z1473 u31 31),(R Z2566 u58 58),Z3675⟩,⟨Z877,Z1763,Z2771,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3915,(R u65 Z31 65),(R u65 Z31 65)⟩,Z906,(R u37 (R Z1888 u5 5) 37),(R u57 Z2925 57)⟩,⟨⟨(R u71 Z331 71),Z4025,(R u71 Z331 71),(R u71 Z331 71)⟩,(R Z1098 u30 30),Z2161,(R (R u63 (R (R Z3232 u55 55) u59 59) 63) u64 64)⟩,⟨⟨(R u107 Z523 107),Z4155,(R u107 Z523 107),(R u107 Z523 107)⟩,(R (R Z1312 u28 28) u58 58),(R u63 Z2392 63),Z3510⟩,⟨(R u71 Z745 71),(R u78 Z1546 78),(R u51 Z2649 51),Z3763⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3941,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u51 Z935 51),(R u37 Z1913 37),(R u121 (R u107 Z3028 107) 121)⟩,⟨⟨(R u71 Z367 71),Z4051,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u7 Z1135 7),Z2238,Z3327⟩,⟨Z564,Z1368,(R Z2456 u64 64),Z3577⟩,⟨Z791,(R u37 (R u1 Z1678 1) 37),(R u56 Z2665 56),Z3828⟩⟩,⟨⟨⟨Z158,Z3982,Z158,Z158⟩,(R Z996 u28 28),(R u101 (R u71 Z1997 71) 101),(R (R Z3102 u108 108) u122 122)⟩,⟨⟨Z450,Z4089,Z450,Z450⟩,(R u32 Z1199 32),(R u101 Z2316 101),Z3386⟩,⟨Z599,Z1430,(R u121 Z2519 121),Z3641⟩,⟨(R u65 Z853 65),Z1750,Z2753,Z3864⟩⟩,⟨⟨⟨(R u78 Z287 78),Z4004,(R u78 Z287 78),(R u78 Z287 78)⟩,Z1051,(R u121 Z2100 121),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z480,Z4115,Z480,Z480⟩,(R u57 Z1254 57),Z2361,Z3439⟩,⟨(R u78 Z701 78),Z1493,Z2573,Z3703⟩,⟨Z881,Z1818,Z2796,Z3886⟩⟩⟩,⟨⟨⟨⟨Z35,Z3920,Z35,Z35⟩,Z910,(R u101 Z1895 101),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u7 Z339 7),Z4032,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1109,(R Z2168 u122 122),Z3302⟩,⟨Z531,Z1328,(R u107 Z2421 107),Z3524⟩,⟨(R u71 Z751 71),(R (R Z1603 u96 96) u127 127),(R u56 (R u51 Z2653 51) 56),Z3778⟩⟩,⟨⟨⟨Z87,Z3946,Z87,Z87⟩,Z948,(R u101 Z1934 101),(R (R (R Z3073 u58 58) u59 59) u64 64)⟩,⟨⟨(R u1 Z389 1),Z4055,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u71 Z1167 71),Z2242,Z3335⟩,⟨(R Z572 u28 28),Z1378,Z2464,Z3593⟩,⟨Z802,(R u101 (R u65 Z1704 65) 101),Z2688,Z3832⟩⟩,⟨⟨⟨Z178,Z3987,Z178,Z178⟩,Z1017,(R u56 Z2025 56),(R u57 Z3110 57)⟩,⟨⟨Z460,Z4097,Z460,Z460⟩,Z1220,Z2330,Z3413⟩,⟨(R u78 Z631 78),Z1440,Z2541,Z3654⟩,⟨Z865,Z1754,Z2762,Z3874⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4008,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1060,Z2117,Z3186⟩,⟨⟨(R u78 Z484 78),Z4121,(R u78 Z484 78),(R u78 Z484 78)⟩,(R u121 Z1271 121),Z2367,Z3469⟩,⟨Z705,Z1497,(R Z2588 u122 122),Z3713⟩,⟨Z887,Z1839,(R Z2802 u120 120),Z3900⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3905,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z897,Z1854,(R (R u56 (R Z2880 u55 55) 56) u64 64)⟩,⟨⟨(R u71 Z319 71),Z4017,(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z1075 u69 69),Z2135,Z3200⟩,⟨⟨Z496,Z4133,Z496,Z496⟩,(R u121 Z1280 121),Z2372,Z3491⟩,⟨(R u7 Z720 7),Z1533,(R (R (R u51 Z2615 51) u55 55) u59 59),Z3746⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3927,(R u1 Z44 1),(R u1 Z44 1)⟩,Z918,(R u101 (R Z1904 u69 69) 101),(R u121 Z2939 121)⟩,⟨⟨(R u7 Z344 7),Z4039,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1123,(R (R u107 Z2220 107) u108 108),Z3318⟩,⟨Z547,(R Z1339 u122 122),Z2439,Z3566⟩,⟨(R u32 Z775 32),(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),(R u56 Z2658 56),Z3787⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3951,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z971,(R u101 Z1941 101),(R (R (R Z3078 u28 28) u58 58) u64 64)⟩,⟨⟨(R u65 Z418 65),Z4063,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u32 Z1184 32),(R u37 Z2285 37),Z3352⟩,⟨Z589,Z1392,(R Z2487 u108 108),Z3616⟩,⟨(R u1 Z821 1),Z1727,Z2700,Z3854⟩⟩,⟨⟨⟨Z185,Z3993,Z185,Z185⟩,Z1022,(R Z2061 u120 120),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨Z470,Z4104,Z470,Z470⟩,(R u57 Z1242 57),Z2343,Z3427⟩,⟨(R u78 Z682 78),Z1447,(R Z2562 u58 58),Z3665⟩,⟨Z873,Z1760,(R u56 Z2768 56),Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3912,(R u65 Z23 65),(R u65 Z23 65)⟩,Z903,(R Z1869 u108 108),(R (R u56 Z2885 56) u64 64)⟩,⟨⟨(R u71 Z327 71),Z4022,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1088,(R Z2142 u58 58),(R Z3207 u122 122)⟩,⟨⟨(R Z519 u43 43),Z4147,(R Z519 u43 43),(R Z519 u43 43)⟩,(R (R Z1309 u28 28) u30 30),Z2376,Z3506⟩,⟨(R u71 Z739 71),(R u78 Z1543 78),(R (R (R u51 Z2620 51) u55 55) u59 59),Z3759⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3935,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u51 Z926 51),(R u37 Z1908 37),(R u121 Z2943 121)⟩,⟨⟨(R u71 Z363 71),Z4044,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1128,Z2235,Z3323⟩,⟨Z553,(R (R (R Z1364 u28 28) u31 31) u59 59),Z2448,Z3572⟩,⟨(R Z780 u14 14),(R u37 (R u1 Z1666 1) 37),Z2662,Z3823⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3958,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z992 u28 28),(R u37 (R u7 Z1971 7) 37),(R (R Z3099 u108 108) u122 122)⟩,⟨⟨Z440,Z4084,Z440,Z440⟩,(R u56 Z1195 56),(R u101 Z2307 101),Z3382⟩,⟨(R Z596 u108 108),Z1424,(R u57 Z2497 57),Z3620⟩,⟨(R u65 Z843 65),Z1734,(R u101 Z2736 101),Z3861⟩⟩,⟨⟨⟨Z263,Z4000,Z263,Z263⟩,(R Z1044 u5 5),(R Z2086 u43 43),(R u121 Z3149 121)⟩,⟨⟨(R u78 Z477 78),Z4111,(R u78 Z477 78),(R u78 Z477 78)⟩,(R u57 Z1250 57),Z2356,Z3434⟩,⟨(R u78 Z694 78),Z1475,(R Z2567 u58 58),Z3689⟩,⟨Z878,Z1765,Z2784,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3916,(R u65 Z32 65),(R u65 Z32 65)⟩,Z907,(R u101 Z1889 101),(R u57 Z2926 57)⟩,⟨⟨(R u71 Z332 71),Z4027,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1099,(R (R Z2164 u108 108) u122 122),(R (R u63 (R (R (R Z3233 u31 31) u55 55) u59 59) 63) u64 64)⟩,⟨⟨Z525,Z4156,Z525,Z525⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z2404 u43 43),Z3512⟩,⟨(R u71 Z746 71),(R Z1548 u96 96),(R u51 Z2650 51),Z3764⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3942,(R u65 Z69 65),(R u65 Z69 65)⟩,Z938,Z1931,(R u121 Z3029 121)⟩,⟨⟨(R u71 Z368 71),Z4052,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u71 Z1161 71),Z2239,Z3328⟩,⟨(R Z569 u28 28),Z1372,(R Z2458 u64 64),Z3579⟩,⟨(R u78 Z795 78),(R u101 (R u65 Z1692 65) 101),(R u56 Z2666 56),Z3829⟩⟩,⟨⟨⟨Z161,Z3983,Z161,Z161⟩,Z1004,(R u101 (R u71 Z1999 71) 101),(R (R Z3104 u108 108) u122 122)⟩,⟨⟨Z454,Z4090,Z454,Z454⟩,(R u56 (R u32 Z1200 32) 56),(R u101 Z2317 101),Z3390⟩,⟨(R (R Z621 u5 5) u14 14),Z1434,(R u121 Z2523 121),Z3644⟩,⟨(R u65 Z856 65),Z1751,(R u56 Z2754 56),Z3866⟩⟩,⟨⟨⟨(R u78 Z290 78),Z4005,(R u78 Z290 78),(R u78 Z290 78)⟩,Z1054,(R u121 (R u107 Z2102 107) 121),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨Z481,Z4118,Z481,Z481⟩,(R u121 Z1265 121),(R u78 Z2362 78),Z3443⟩,⟨(R u78 Z702 78),Z1494,Z2579,Z3707⟩,⟨Z882,Z1819,Z2797,Z3895⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3921,(R u1 Z37 1),(R u1 Z37 1)⟩,Z912,(R u101 Z1896 101),(R u121 Z2935 121)⟩,⟨⟨(R u7 Z340 7),Z4034,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1112,(R (R Z2169 u108 108) u122 122),(R (R (R Z3312 u96 96) u120 120) u127 127)⟩,⟨(R u107 Z535 107),Z1331,(R Z2432 u127 127),Z3528⟩,⟨Z754,(R (R Z1604 u96 96) u127 127),(R u56 (R u51 Z2654 51) 56),Z3780⟩⟩,⟨⟨⟨Z88,Z3947,Z88,Z88⟩,Z954,(R u101 Z1936 101),(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64)⟩,⟨⟨(R u1 Z392 1),Z4056,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u71 Z1169 71),Z2243,Z3337⟩,⟨Z573,Z1388,Z2471,Z3596⟩,⟨(R Z809 u96 96),Z1712,Z2689,Z3833⟩⟩,⟨⟨⟨Z179,Z3988,Z179,Z179⟩,Z1018,(R u56 Z2028 56),(R u57 Z3111 57)⟩,⟨⟨(R Z461 u14 14),Z4098,(R Z461 u14 14),(R Z461 u14 14)⟩,(R (R Z1232 u96 96) u120 120),Z2332,Z3415⟩,⟨(R u78 Z635 78),(R Z1441 u96 96),Z2548,Z3656⟩,⟨Z866,Z1755,(R u56 Z2764 56),Z3875⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4010,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1062,Z2119,Z3187⟩,⟨⟨(R u78 Z485 78),Z4126,(R u78 Z485 78),(R u78 Z485 78)⟩,(R u121 Z1274 121),(R u78 Z2368 78),Z3470⟩,⟨(R u7 Z707 7),Z1498,(R Z2589 u122 122),Z3715⟩,⟨Z891,Z1843,(R Z2803 u120 120),Z3901⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3906,(R u65 Z19 65),(R u65 Z19 65)⟩,Z899,Z1856,(R (R u56 (R Z2881 u55 55) 56) u64 64)⟩,⟨⟨(R u71 Z320 71),Z4018,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1076,(R Z2138 u58 58),Z3204⟩,⟨⟨Z499,Z4134,Z499,Z499⟩,Z1282,(R u78 Z2373 78),Z3493⟩,⟨(R u7 Z723 7),(R u78 Z1534 78),(R (R (R u51 Z2616 51) u55 55) u59 59),Z3756⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3928,(R u1 Z45 1),(R u1 Z45 1)⟩,Z919,Z1905,(R u121 Z2940 121)⟩,⟨⟨Z360,Z4040,Z360,Z360⟩,Z1124,(R (R u107 Z2221 107) u108 108),Z3319⟩,⟨Z548,(R Z1340 u122 122),Z2440,Z3568⟩,⟨Z776,(R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64),(R u56 Z2659 56),Z3789⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3953,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z974,Z1957,Z3085⟩,⟨⟨(R u65 Z422 65),Z4079,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u32 Z1187 32),(R u37 Z2287 37),Z3353⟩,⟨Z593,Z1393,Z2488,Z3617⟩,⟨(R u1 Z825 1),Z1728,(R u37 Z2710 37),Z3858⟩⟩,⟨⟨⟨Z187,Z3996,Z187,Z187⟩,Z1023,Z2064,(R u121 Z3136 121)⟩,⟨⟨(R u78 Z472 78),Z4105,(R u78 Z472 78),(R u78 Z472 78)⟩,(R u57 Z1244 57),Z2346,Z3430⟩,⟨(R u78 Z685 78),(R (R Z1469 u30 30) u31 31),(R Z2563 u58 58),Z3666⟩,⟨Z875,Z1761,(R u56 Z2769 56),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3913,(R u65 Z25 65),(R u65 Z25 65)⟩,Z904,(R Z1870 u108 108),(R u57 Z2923 57)⟩,⟨⟨(R u71 Z328 71),Z4023,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1089,(R Z2143 u58 58),(R Z3209 u122 122)⟩,⟨⟨Z520,Z4150,Z520,Z520⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2382,Z3508⟩,⟨(R u71 Z740 71),Z1544,Z2647,Z3760⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3936,(R u65 Z66 65),(R u65 Z66 65)⟩,Z928,(R u37 Z1910 37),(R u121 Z2944 121)⟩,⟨⟨(R u71 Z365 71),Z4047,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1129,Z2236,Z3324⟩,⟨Z557,(R (R Z1365 u28 28) u59 59),Z2450,Z3574⟩,⟨(R u78 Z785 78),(R u37 (R u1 Z1672 1) 37),Z2663,Z3826⟩⟩,⟨⟨⟨Z141,Z3980,Z141,Z141⟩,(R Z994 u28 28),(R u37 (R u7 Z1973 7) 37),(R Z3100 u122 122)⟩,⟨⟨Z443,Z4085,Z443,Z443⟩,(R u32 Z1196 32),(R u101 Z2311 101),Z3384⟩,⟨(R Z597 u108 108),Z1428,(R u57 (R u51 Z2499 51) 57),Z3632⟩,⟨(R u65 Z847 65),Z1736,(R u101 Z2745 101),Z3862⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u14 14),Z4001,(R (R Z269 u5 5) u14 14),(R (R Z269 u5 5) u14 14)⟩,(R Z1046 u5 5),(R u121 (R u107 Z2093 107) 121),(R u121 Z3150 121)⟩,⟨⟨(R u78 Z478 78),Z4112,(R u78 Z478 78),(R u78 Z478 78)⟩,(R u57 Z1251 57),Z2358,Z3436⟩,⟨(R u78 Z699 78),Z1487,Z2568,Z3691⟩,⟨Z879,(R Z1787 u43 43),Z2786,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3918,(R u65 Z33 65),(R u65 Z33 65)⟩,Z908,(R u101 Z1890 101),(R u57 Z2927 57)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4028,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R Z1102 u30 30),(R (R Z2166 u108 108) u122 122),(R (R u63 (R (R Z3234 u31 31) u59 59) 63) u64 64)⟩,⟨⟨(R u107 Z526 107),Z4165,(R u107 Z526 107),(R u107 Z526 107)⟩,Z1325,(R u107 Z2409 107),Z3515⟩,⟨(R u71 Z748 71),Z1590,(R u51 Z2651 51),Z3775⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3943,(R u65 Z70 65),(R u65 Z70 65)⟩,Z944,(R u101 Z1932 101),(R u121 (R u107 Z3041 107) 121)⟩,⟨⟨(R u71 Z370 71),Z4053,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u71 Z1163 71),Z2240,Z3331⟩,⟨(R Z570 u28 28),Z1373,(R Z2460 u64 64),Z3589⟩,⟨(R u78 Z797 78),(R u101 (R u65 Z1698 65) 101),Z2667,Z3830⟩⟩,⟨⟨⟨Z163,Z3985,Z163,Z163⟩,Z1006,(R u101 (R u71 Z2000 71) 101),Z3105⟩,⟨⟨Z455,Z4091,Z455,Z455⟩,(R u56 (R u32 Z1202 32) 56),Z2325,Z3397⟩,⟨(R u78 Z626 78),Z1435,(R u121 Z2532 121),Z3645⟩,⟨Z859,Z1752,(R u56 Z2755 56),Z3868⟩⟩,⟨⟨⟨(R u78 Z291 78),Z4006,(R u78 Z291 78),(R u78 Z291 78)⟩,Z1056,(R u121 (R u107 Z2106 107) 121),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨Z482,Z4119,Z482,Z482⟩,(R u121 Z1268 121),(R u78 Z2365 78),Z3445⟩,⟨(R u78 Z703 78),Z1495,Z2583,Z3708⟩,⟨Z884,Z1823,Z2798,Z3896⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3922,(R u1 Z38 1),(R u1 Z38 1)⟩,Z913,(R u101 Z1898 101),(R u121 Z2936 121)⟩,⟨⟨(R u7 Z341 7),Z4036,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1115,(R (R u107 Z2217 107) u108 108),(R (R (R Z3314 u96 96) u120 120) u127 127)⟩,⟨(R u107 Z538 107),(R Z1336 u122 122),Z2435,Z3534⟩,⟨Z758,(R u32 (R (R (R Z1627 u28 28) u30 30) u31 31) 32),(R u51 Z2655 51),Z3783⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3948,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z966 u115 115),(R u101 Z1937 101),(R (R (R (R Z3075 u28 28) u58 58) u59 59) u64 64)⟩,⟨⟨(R u1 Z395 1),Z4058,(R u1 Z395 1),(R u1 Z395 1)⟩,(R u71 Z1172 71),Z2276,Z3339⟩,⟨Z575,Z1389,Z2477,Z3613⟩,⟨Z811,Z1723,Z2693,Z3835⟩⟩,⟨⟨⟨Z181,Z3989,Z181,Z181⟩,Z1019,(R u56 Z2031 56),(R u57 Z3112 57)⟩,⟨⟨(R Z462 u14 14),Z4099,(R Z462 u14 14),(R Z462 u14 14)⟩,(R (R Z1233 u96 96) u120 120),Z2335,Z3417⟩,⟨Z644,(R Z1442 u96 96),Z2554,Z3658⟩,⟨Z868,Z1756,(R u56 Z2765 56),Z3876⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4011,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1064,Z2124,Z3192⟩,⟨⟨Z486,Z4127,Z486,Z486⟩,(R u121 Z1276 121),Z2369,Z3471⟩,⟨(R u7 Z710 7),Z1499,(R Z2591 u122 122),Z3742⟩,⟨Z892,Z1844,(R (R (R Z2857 u115 115) u120 120) u127 127),Z3902⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478241 ok2478241)
