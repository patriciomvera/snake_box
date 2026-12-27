import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s2478513 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 92369446043676) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 29140078370853) (lf 1614019) (lf 128108474212521)) (node (node (lf 1302673) (lf 105565599039546) (lf 1302673) (lf 1302673)) (lf 1044928033423917192) (lf 14027432133) (lf 3129406)) (node (lf 7822122132367603810436) (lf 3557187603) (lf 6510288969) (lf 3547567)) (node (lf 990879889489084556) (lf 1126004372998078618) (lf 53332690018385) (lf 3187075))) (node (node (node (lf 10000343173) (lf 98967321215016) (lf 10000343173) (lf 10000343173)) (lf 125905692598437) (lf 125908377215173) (lf 892973)) (node (node (lf 9731940489) (lf 123158187999296) (lf 9731940489) (lf 9731940489)) (lf 3288703013) (lf 1958095) (lf 3514795)) (node (lf 819742003801809030) (lf 3825639445) (lf 136903761928345) (lf 3424597)) (node (lf 14966579351) (lf 532533) (lf 8302034753247350751392) (lf 10200743943))) (node (node (node (lf 1368199) (lf 105564659515436) (lf 1368199) (lf 1368199)) (lf 3154452519) (lf 99135754527527676485877828) (lf 811091)) (node (node (lf 10403111059) (lf 13893173320) (lf 10403111059) (lf 10403111059)) (lf 4228259887) (lf 5704933395) (lf 3490073)) (node (lf 119307280507029) (lf 11437260579666835947542) (lf 6510321749) (lf 3539297)) (node (lf 106113677910173) (lf 96111964126363120197550110) (lf 59930430971973) (lf 1597447))) (node (node (node (lf 110512261243017) (lf 13893009460) (lf 110512261243017) (lf 110512261243017)) (lf 26940786663433) (lf 876623) (lf 16645021878)) (node (node (lf 86321931657363) (lf 125359358771296) (lf 86321931657363) (lf 86321931657363)) (lf 3288670225) (lf 119311307415701) (lf 3473717)) (node (lf 120409073885339) (lf 35737953558581) (lf 1008927827197264028) (lf 3285391)) (node (lf 8265006124671624741008) (lf 4362477601) (lf 1612345847780524070) (lf 85772107743256)))) (node (node (node (node (lf 1597573) (lf 102265050841116) (lf 1597573) (lf 1597573)) (lf 55528894308389) (lf 1613893) (lf 136355079848104)) (node (node (lf 1433735) (lf 12482895930) (lf 1433735) (lf 1433735)) (lf 58827831861283) (lf 14832738501) (lf 17249009888)) (node (lf 30238247673875) (lf 12282405043) (lf 53332287332377) (lf 3375433)) (node (lf 2214846487) (lf 4362559541) (lf 12986944728738600517664) (lf 3416479))) (node (node (node (lf 13221601413) (lf 11274838056) (lf 13221601413) (lf 13221601413)) (lf 99517413499013) (lf 117111747289221) (lf 130307833233612)) (node (node (lf 10805715081) (lf 13423370312) (lf 10805715081) (lf 10805715081)) (lf 130304007577771) (lf 6510223433) (lf 3211529)) (node (lf 13745439023113) (lf 12148162724) (lf 6376104027) (lf 3359063)) (node (lf 35736342749209) (lf 434221) (lf 9445746396616225063072) (lf 11274616839))) (node (node (node (lf 22541666164741) (lf 13892943916) (lf 22541666164741) (lf 22541666164741)) (lf 96218610196643) (lf 114912455598217) (lf 2056439)) (node (node (lf 15944596496403) (lf 16644636744) (lf 15944596496403) (lf 15944596496403)) (lf 11745452199) (lf 14698569875) (lf 3375401)) (node (lf 88520954912905) (lf 105015642841239) (lf 6241820749) (lf 3457381)) (node (lf 88521223381137) (lf 106115691372719) (lf 13134568226422340206628) (lf 13422878792))) (node (node (node (lf 7379454317793297612932) (lf 16644472884) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 89464347826477860678582280) (lf 1794253) (lf 141303956185305)) (node (lf 117108525670547) (lf 106114751783081) (lf 990909030104334484) (lf 3408183)) (node (lf 981886983952621714) (lf 35737953558553) (lf 6510338139) (lf 3457393)) (node (lf 87650737709102135901454371) (lf 141300197630113) (lf 860261) (lf 100065759117336)))) (node (node (node (node (lf 1597587) (lf 109961632350236) (lf 1597587) (lf 1597587)) (lf 95119098552483) (lf 46734143692805) (lf 1941613)) (node (node (lf 927837191354318982) (lf 125356808634426) (lf 927837191354318982) (lf 927837191354318982)) (lf 102815948431523) (lf 14832738445) (lf 3195139)) (node (lf 3691192343) (lf 12550856883) (lf 136904298930389) (lf 3539273)) (node (lf 6375858207) (lf 3959857197) (lf 141302345490641) (lf 3539325))) (node (node (node (lf 7231862348606289805445) (lf 13892911144) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 8412526040113757855906) (lf 8412634141899923931268) (lf 16040935630)) (node (node (lf 14027071633) (lf 14228676692) (lf 14027071633) (lf 14027071633)) (lf 130304007577741) (lf 123709085556937) (lf 3260687)) (node (lf 31338296188949) (lf 12148048020) (lf 14832853147) (lf 3490135)) (node (lf 35736342700049) (lf 4362592315) (lf 6778806307) (lf 12080021511))) (node (node (node (lf 40134926082057) (lf 16644407340) (lf 40134926082057) (lf 40134926082057)) (lf 819747502366670982) (lf 8560262142083443769540) (lf 2056419)) (node (node (lf 15944596496389) (lf 15034081376) (lf 15944596496389) (lf 15944596496389)) (lf 8781505959783715651750) (lf 51132995510293) (lf 3506473)) (node (lf 7969714099905612644488) (lf 135802505322647) (lf 123709890977949) (lf 3408231)) (node (lf 123705863938193) (lf 864796144299262110) (lf 128108474179749) (lf 14227767303))) (node (node (node (lf 112711552966797) (lf 13087719478) (lf 112711552966797) (lf 112711552966797)) (lf 128104447402149) (lf 1794243) (lf 136905708339416)) (node (lf 117108525703317) (lf 106114751733905) (lf 1540282755513466902) (lf 3522871)) (node (lf 121506840682651) (lf 31339638497305) (lf 778331) (lf 3359091)) (node (lf 11476983971) (lf 1153027620231053472) (lf 860201) (lf 13087473688)))) (node (node (node (node (lf 2483101701) (lf 123155772080156) (lf 2483101701) (lf 2483101701)) (lf 125905692565667) (lf 97926090784102505085681668) (lf 7315742821)) (node (node (lf 5435957257) (lf 109964048269376) (lf 5435957257) (lf 5435957257)) (lf 129205167022243) (lf 778319) (lf 3350935)) (node (lf 100615985504407) (lf 12550824083) (lf 136903762026649) (lf 3244369)) (node (lf 10671579287) (lf 483373) (lf 123709890896033) (lf 3441023))) (node (node (node (lf 319495) (lf 16644374568) (lf 319495) (lf 319495)) (lf 1368103) (lf 113263053914246) (lf 202317388120112)) (node (node (lf 1543675923) (lf 15302418532) (lf 1543675923) (lf 1543675923)) (lf 1062946280693907596) (lf 1008921229322190992) (lf 3375385)) (node (lf 84628054252196339615170568) (lf 34638441930775) (lf 53332555817045) (lf 3408225)) (node (lf 87045020344130017658339344) (lf 4228341815) (lf 15369789603) (lf 12482723847))) (node (node (node (lf 110512261111941) (lf 12080144436) (lf 110512261111941) (lf 110512261111941)) (lf 26940786663461) (lf 8560262142083443769480) (lf 1859763)) (node (node (lf 46730922074117) (lf 2031823) (lf 46730922074117) (lf 46730922074117)) (lf 3288703017) (lf 12544200349672429617172) (lf 3211569)) (node (lf 972865490711117960) (lf 1107989974220161174) (lf 123709890863261) (lf 3539303)) (node (lf 123708011454617) (lf 4362592313) (lf 1062975421309026468) (lf 15301640199))) (node (node (node (lf 647199) (lf 116560447045686) (lf 647199) (lf 647199)) (lf 128104447385737) (lf 7315529805) (lf 138004414546106)) (node (lf 99516339626117) (lf 1466419) (lf 1777753) (lf 3440961)) (node (lf 121506840682645) (lf 138001528610971) (lf 1843297) (lf 3506547)) (node (lf 24741763391523) (lf 565315) (lf 57731139051561) (lf 116558433779736))))) (node (node (node (node (node (lf 1106053) (lf 94568469331996) (lf 1106053) (lf 1106053)) (lf 24741763391493) (lf 1630403) (lf 136904835670185)) (node (node (lf 1433745) (lf 12482797626) (lf 1433745) (lf 1433745)) (lf 1044931881915957384) (lf 14832771277) (lf 25636356158)) (node (lf 7822230218758660702340) (lf 3959873587) (lf 6510288921) (lf 3178821)) (node (lf 990878240020267148) (lf 1126004372998013082) (lf 53332555800657) (lf 3219847))) (node (node (node (lf 11074084997) (lf 100066832859176) (lf 11074084997) (lf 11074084997)) (lf 99517145063557) (lf 117111478853765) (lf 7315693613)) (node (node (lf 10805715085) (lf 125357211287616) (lf 10805715085) (lf 10805715085)) (lf 7315234853) (lf 1712209) (lf 3547567)) (node (lf 819742003734659206) (lf 3557072917) (lf 1117015867454554312) (lf 3473749)) (node (lf 14966841503) (lf 4362444829) (lf 9445746397716005191840) (lf 10201653272))) (node (node (node (lf 1630343) (lf 11543273516) (lf 1630343) (lf 1630343)) (lf 3691323431) (lf 99135754527523827993837576) (lf 811059)) (node (node (lf 12013756563) (lf 116561655005256) (lf 12013756563) (lf 12013756563)) (lf 4228243495) (lf 745555) (lf 3522841)) (node (lf 88520954929289) (lf 11437233557518980268054) (lf 53332555767837) (lf 3375461)) (node (lf 123705863954589) (lf 106115691405495) (lf 57731139018789) (lf 1105987))) (node (node (node (lf 6198790635083801870468) (lf 116560312827956) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 31339370061861) (lf 12175328519692063703106) (lf 141303956300009)) (node (node (lf 99516071190675) (lf 16644833376) (lf 99516071190675) (lf 99516071190675)) (lf 91880723694654925561987088) (lf 990910679573217476) (lf 3506485)) (node (lf 102815008776339) (lf 31339772813353) (lf 995415378645057692) (lf 3375473)) (node (lf 1335331) (lf 11806208975238511067168) (lf 196819561267238) (lf 92369177608216)))) (node (node (node (node (lf 1204359) (lf 105563585773596) (lf 1204359) (lf 1204359)) (lf 55528088969221) (lf 46734412161093) (lf 1630362445917470762)) (node (node (lf 1433759) (lf 13893058618) (lf 1433759) (lf 1433759)) (lf 10994520702001000833058) (lf 15906480325) (lf 17249009856)) (node (lf 1677910035) (lf 12550840499) (lf 48933972287513) (lf 3408201)) (node (lf 4228128799) (lf 4362559533) (lf 12986944728738332016672) (lf 3441021))) (node (node (node (lf 11074183301) (lf 13087604776) (lf 11074183301) (lf 11074183301)) (lf 125906229502117) (lf 125908377182341) (lf 130307833233580)) (node (node (lf 11879456905) (lf 1695811) (lf 11879456905) (lf 11879456905)) (lf 95119232770189) (lf 5436416017) (lf 3162383)) (node (lf 31337759301653) (lf 12148162708) (lf 6241869851) (lf 3408215)) (node (lf 53330676293663) (lf 434205) (lf 1859683) (lf 11275395112))) (node (node (node (lf 22541666230281) (lf 116559775957036) (lf 22541666230281) (lf 22541666230281)) (lf 100616656707747) (lf 119310502109321) (lf 2023651)) (node (node (lf 29138736029715) (lf 14227767375) (lf 29138736029715) (lf 29138736029715)) (lf 12819226795) (lf 1744981) (lf 3408169)) (node (lf 119307280490633) (lf 100617327796375) (lf 6241820701) (lf 3506533)) (node (lf 106113677893785) (lf 106115691372703) (lf 13134550210374361710628) (lf 1695751))) (node (node (node (lf 86321394720901) (lf 102266795671606) (lf 86321394720901) (lf 86321394720901)) (lf 89464347826477860678565896) (lf 1925325) (lf 1153058410315186392)) (node (lf 117110136283283) (lf 106114751766697) (lf 990910679573102740) (lf 3424567)) (node (lf 1286173) (lf 31339772715033) (lf 6510338139) (lf 3482023)) (node (lf 11208532131) (lf 106115624206496) (lf 7047258185) (lf 102264782405656)))) (node (node (node (node (lf 1597603) (lf 10469629980) (lf 1597603) (lf 1597603)) (lf 99517145063587) (lf 55530236715013) (lf 7315742821)) (node (node (lf 1187857) (lf 16644522042) (lf 1187857) (lf 1187857)) (lf 129204227498147) (lf 1695823) (lf 3227907)) (node (lf 3691241495) (lf 12282388643) (lf 123709622493337) (lf 3195211)) (node (lf 10805829787) (lf 3959857181) (lf 141302345474265) (lf 3359103))) (node (node (node (lf 1105927) (lf 116559507521576) (lf 1105927) (lf 1105927)) (lf 8412490009117514285188) (lf 8412670172895966150788) (lf 16040706222)) (node (node (lf 14027202705) (lf 15033172035) (lf 14027202705) (lf 14027202705)) (lf 130303739076749) (lf 123709085524113) (lf 3326223)) (node (lf 84626873552489231146975240) (lf 1499191) (lf 14967070875) (lf 3539287)) (node (lf 53328528744465) (lf 4362592311) (lf 876643) (lf 12080701492))) (node (node (node (lf 79791760605864921497911300) (lf 100067638165556) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 819750800968704134) (lf 7969930299079227113608) (lf 2056403)) (node (node (lf 29139004497941) (lf 15301640271) (lf 29139004497941) (lf 29139004497941)) (lf 1450033) (lf 12544200349672429731908) (lf 3522857)) (node (lf 972865490711134356) (lf 135801968320663) (lf 121510733455517) (lf 3424615)) (node (lf 123708011454621) (lf 864796144030826654) (lf 1062977070778040516) (lf 14228185172))) (node (node (node (lf 918820095555379332) (lf 109963377180726) (lf 918820095555379332) (lf 918820095555379332)) (lf 97318121824393) (lf 1925315) (lf 140754200363224)) (node (lf 99516071190661) (lf 797232803100295312) (lf 1540279456575832086) (lf 3277119)) (node (lf 86322065875085) (lf 35737953443865) (lf 778271) (lf 3391859)) (node (lf 12013854883) (lf 1153027620231053472) (lf 7047028777) (lf 109961363914776)))) (node (node (node (node (lf 4630585349) (lf 125354795368476) (lf 4630585349) (lf 4630585349)) (lf 125906229436579) (lf 97926681079912863791333380) (lf 893029)) (node (node (lf 3288604689) (lf 12885549120) (lf 3288604689) (lf 3288604689)) (lf 1053937981860438178) (lf 1712335) (lf 3416479)) (node (lf 100615985488019) (lf 1482805) (lf 136904298930377) (lf 3342673)) (node (lf 12819095707) (lf 483357) (lf 141302345441441) (lf 3473791))) (node (node (node (lf 581639) (lf 98967589650476) (lf 581639) (lf 581639)) (lf 30239321546787) (lf 1646665) (lf 202317387923504)) (node (node (lf 82814444134824463330082835) (lf 2031683) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1062944631225090188) (lf 1728595) (lf 3408153)) (node (lf 84628054252200188107210760) (lf 31339772698647) (lf 6510321755) (lf 3440993)) (node (lf 87046200935750735069642768) (lf 4228341807) (lf 15772442787) (lf 12483354682))) (node (node (node (lf 92919001391241) (lf 13087703092) (lf 92919001391241) (lf 92919001391241)) (lf 31338833174565) (lf 8560262142083443753096) (lf 1728691)) (node (node (lf 46732801155093) (lf 123159530176596) (lf 46732801155093) (lf 46732801155093)) (lf 4362477613) (lf 121510330785989) (lf 3375413)) (node (lf 87421711769747) (lf 1107986125593821334) (lf 121510330736797) (lf 3359083)) (node (lf 123708011454609) (lf 4362592305) (lf 1062977070777794724) (lf 15301927012))) (node (node (node (lf 647215) (lf 123157516910646) (lf 647215) (lf 647215)) (lf 792726454291169416) (lf 6241755205) (lf 893021)) (node (lf 117108525670533) (lf 3691421747) (lf 6510288981) (lf 3473729)) (node (lf 720662262378037388) (lf 138001260044443) (lf 53332690051161) (lf 3539315)) (node (lf 29139809902627) (lf 581699) (lf 7047028777) (lf 123155503644696))))) (node (node (node (node (node (lf 1204357) (lf 98966515908636) (lf 1204357) (lf 1204357)) (lf 55528357437477) (lf 1728707) (lf 136355080077512)) (node (node (lf 1695889) (lf 13087752250) (lf 1695889) (lf 1695889)) (lf 1044931881915941000) (lf 15906513101) (lf 25636356158)) (node (lf 7822230220957683957892) (lf 3691405347) (lf 5973286937) (lf 3195205)) (node (lf 990879889489035404) (lf 1126002723126591642) (lf 53332555735073) (lf 3375485))) (node (node (node (lf 13221568645) (lf 102265856147496) (lf 13221568645) (lf 13221568645)) (lf 125906229469349) (lf 125907571875973) (lf 130307900350637)) (node (node (lf 11879456909) (lf 16644571200) (lf 11879456909) (lf 11879456909)) (lf 97318390292645) (lf 5436448841) (lf 3383707)) (node (lf 1253401) (lf 11363446580124630417428) (lf 1008925627771322520) (lf 3490133)) (node (lf 8191210140627843104918) (lf 532525) (lf 9445746397716005126304) (lf 10469212167))) (node (node (node (lf 1122313) (lf 13087637548) (lf 1122313) (lf 1122313)) (lf 3691307043) (lf 99135754527527676485877768) (lf 679987)) (node (node (lf 7748434236364146507923) (lf 123158724870216) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11879702695) (lf 14698586323) (lf 3178785)) (node (lf 119307817394327) (lf 11437260579666835849238) (lf 6510321741) (lf 3391845)) (node (lf 106113677910169) (lf 106115691405487) (lf 59930162274341) (lf 1597575))) (node (node (node (lf 7379382255801213173892) (lf 123157382692916) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 89464347826477860678582308) (lf 1695949) (lf 141303956299993)) (node (node (lf 117108257235091) (lf 16644866148) (lf 117108257235091) (lf 117108257235091)) (lf 97318524526761) (lf 990910679573217428) (lf 3522869)) (node (lf 120409073868947) (lf 31339772813337) (lf 1008927826794610844) (lf 3408241)) (node (lf 2617548835) (lf 141300197744817) (lf 196819158614054) (lf 94568200896536)))) (node (node (node (node (lf 1335431) (lf 10469531676) (lf 1335431) (lf 1335431)) (lf 55528894341157) (lf 55530505183301) (lf 15906726059)) (node (node (lf 1695903) (lf 116560715481146) (lf 1695903) (lf 1695903)) (lf 10994736881380318609451) (lf 13758931085) (lf 17248813248)) (node (lf 30238650343447) (lf 12148170915) (lf 53332287234073) (lf 3424585)) (node (lf 6375612447) (lf 4362559517) (lf 12986944727638820388896) (lf 3473789))) (node (node (node (lf 13221666949) (lf 109962437656616) (lf 13221666949) (lf 13221666949)) (lf 125905692565637) (lf 8412670172896167502018) (lf 130307833036972)) (node (node (lf 14026940553) (lf 1695939) (lf 14026940553) (lf 14026940553)) (lf 130303739125901) (lf 6510223377) (lf 3211535)) (node (lf 31338296188951) (lf 99517749035156) (lf 14967087323) (lf 3424599)) (node (lf 53328528777241) (lf 368669) (lf 827491) (lf 11543085063))) (node (node (node (lf 40133852274697) (lf 123156845821996) (lf 40133852274697) (lf 40133852274697)) (lf 100617059377319) (lf 128106595131529) (lf 2023635)) (node (node (lf 46730922074131) (lf 14228774996) (lf 46730922074131) (lf 46730922074131)) (lf 12819226791) (lf 51132995625029) (lf 3424553)) (node (lf 119307817394313) (lf 105015642742935) (lf 105180088500219139439820828) (lf 3539301)) (node (lf 123705863938201) (lf 105015911309487) (lf 13134568226422339960868) (lf 1105999))) (node (node (node (lf 95118293082253) (lf 105565330604086) (lf 95118293082253) (lf 95118293082253)) (lf 97318121824421) (lf 1794255) (lf 140754200477928)) (node (lf 86321931657349) (lf 97318390276241) (lf 5973270551) (lf 3473719)) (node (lf 88521223397525) (lf 35737953542185) (lf 794719) (lf 3506545)) (node (lf 11476967587) (lf 140750441922736) (lf 7047258153) (lf 105563317338136)))) (node (node (node (node (lf 873787397950718084) (lf 13892812828) (lf 873787397950718084) (lf 873787397950718084)) (lf 125905424130211) (lf 55531042086981) (lf 893035)) (node (node (lf 2214731785) (lf 12885450816) (lf 2214731785) (lf 2214731785)) (lf 129205167038635) (lf 663631) (lf 3252619)) (node (lf 84022336846697872777953286) (lf 12282388627) (lf 136903762026697) (lf 3244363)) (node (lf 10805829783) (lf 483381) (lf 123709890961569) (lf 3383707))) (node (node (node (lf 73735) (lf 123156577386536) (lf 73735) (lf 73735)) (lf 8412526037914533249156) (lf 1630279) (lf 7315529777)) (node (node (lf 7674638256168252833928) (lf 15033983072) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 792728653582860428) (lf 1008921229322191048) (lf 3490067)) (node (lf 84628054144109948558278664) (lf 31339772796967) (lf 9224371956933029675162) (lf 3277149)) (node (lf 53330676293657) (lf 4362592303) (lf 811043) (lf 12214255623))) (node (node (node (lf 92919001325701) (lf 102266661453876) (lf 92919001325701) (lf 92919001325701)) (lf 819750800901554310) (lf 8560226109437932765320) (lf 2056371)) (node (node (lf 46731190542357) (lf 15302516836) (lf 46731190542357) (lf 46731190542357)) (lf 35737416622121) (lf 12544200349672429731860) (lf 3195179)) (node (lf 972861642219094152) (lf 855784546461073558) (lf 123709890928845) (lf 3457383)) (node (lf 106113677861009) (lf 860289795624386718) (lf 1062977070778040484) (lf 15033171975))) (node (node (node (lf 918828891648401540) (lf 12214460470) (lf 918828891648401540) (lf 918828891648401540)) (lf 128104984289447) (lf 1053962173398220994) (lf 16846250171)) (node (lf 117108257235077) (lf 864788446912544912) (lf 1540282755513368598) (lf 3375425)) (node (lf 121506572230805) (lf 1531963) (lf 123710025195679) (lf 3424627)) (node (lf 8338730055520019054755) (lf 140750441808032) (lf 7047258185) (lf 10201194520)))) (node (node (node (node (lf 4630683653) (lf 16644276252) (lf 4630683653) (lf 4630683653)) (lf 99517413531813) (lf 117111747322053) (lf 7315693613)) (node (node (lf 5436088337) (lf 13893107776) (lf 5436088337) (lf 5436088337)) (lf 1053944579064422562) (lf 1695943) (lf 3449251)) (node (lf 711652314142883974) (lf 3557187605) (lf 123709622395033) (lf 3375445)) (node (lf 14966579355) (lf 4362510381) (lf 141302345375905) (lf 3506559))) (node (node (node (lf 1122439) (lf 100067101294636) (lf 1122439) (lf 1122439)) (lf 2751782947) (lf 44535120453701) (lf 202317119488048)) (node (node (lf 10134659219) (lf 2031811) (lf 10134659219) (lf 10134659219)) (lf 1062946280693858444) (lf 696403) (lf 3424537)) (node (lf 84628054252200188107194376) (lf 34638307581975) (lf 6241869909) (lf 3490145)) (node (lf 87046201075363972919820304) (lf 4228309039) (lf 1876069) (lf 12885426183))) (node (node (node (lf 110511187435657) (lf 109963242962996) (lf 110511187435657) (lf 110511187435657)) (lf 22542605918217) (lf 647245) (lf 1126035161941164210)) (node (node (lf 46732801187861) (lf 125358553464916) (lf 46732801187861) (lf 46732801187861)) (lf 35737416572945) (lf 117112149942421) (lf 3391797)) (node (lf 102815008792731) (lf 1107989974220062870) (lf 1008927827197329612) (lf 3391851)) (node (lf 8264866511433774596240) (lf 4362592289) (lf 196819561496646) (lf 2031623))) (node (node (node (lf 9961593105864873607174) (lf 125356540198966) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1044931881915957412) (lf 7315497029) (lf 25502253148)) (node (lf 117110136348821) (lf 3959857203) (lf 5973385289) (lf 3506497)) (node (lf 8117288054694580748428) (lf 855786745484361882) (lf 53332690051153) (lf 3252619)) (node (lf 55528088969251) (lf 680003) (lf 136904835899593) (lf 125354526933016))))) (node (node (node (node (node (lf 1335429) (lf 100066027552796) (lf 1335429) (lf 1335429)) (lf 29139809902597) (lf 1859779) (lf 128108407095464)) (node (node (lf 1302663) (lf 109963645616186) (lf 1302663) (lf 1302663)) (lf 58827831877675) (lf 14027432077) (lf 141303956119745)) (node (lf 1237015) (lf 3691405331) (lf 53332287332425) (lf 3227973)) (node (lf 1302559) (lf 9224227823600260169882) (lf 12986944728738600517712) (lf 3391869))) (node (node (node (lf 10000375941) (lf 105564391079976) (lf 10000375941) (lf 10000375941)) (lf 125905424130181) (lf 125908377247941) (lf 130307497500845)) (node (node (lf 14026940557) (lf 13422362691) (lf 14026940557) (lf 14026940557)) (lf 97318390292621) (lf 6510223437) (lf 3178761)) (node (lf 18143619768341) (lf 99517816152213) (lf 1117015867454554264) (lf 3539285)) (node (lf 1318945) (lf 532509) (lf 9445746397715736690848) (lf 10470088732))) (node (node (node (lf 22541129293829) (lf 109962706092076) (lf 22541129293829) (lf 22541129293829)) (lf 3691372583) (lf 128107132035269) (lf 203416228479026)) (node (node (lf 1220629) (lf 125357748158536) (lf 1220629) (lf 1220629)) (lf 12819243183) (lf 14295916691) (lf 3457315)) (node (lf 119307280507017) (lf 105015642841255) (lf 6510321693) (lf 3424613)) (node (lf 123708011454623) (lf 106115691405471) (lf 13134568226422340206660) (lf 13422362631))) (node (node (node (lf 7379454313395251101828) (lf 125356405981236) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 89464347826474012186542088) (lf 1679555) (lf 136905775456473)) (node (lf 99516339626131) (lf 106114751783085) (lf 972894631594852500) (lf 3359031)) (node (lf 981871590655615122) (lf 35737953558569) (lf 1826911) (lf 3441009)) (node (lf 6644097059) (lf 141300197744801) (lf 1908841) (lf 98966247473176)))) (node (node (node (node (lf 1335443) (lf 13087506460) (lf 1335443) (lf 1335443)) (lf 55528894275589) (lf 55531042054213) (lf 9224444023324234498218)) (node (node (lf 1695919) (lf 123157785346106) (lf 1695919) (lf 1695919)) (lf 102816082665643) (lf 15906611405) (lf 3162371)) (node (lf 2080579607) (lf 12148170899) (lf 123709622493385) (lf 3490121)) (node (lf 4228112407) (lf 532539) (lf 141302345490649) (lf 3506557))) (node (node (node (lf 13221798021) (lf 11274936360) (lf 13221798021) (lf 13221798021)) (lf 125906229436549) (lf 7822338331541218279556) (lf 130307430383788)) (node (node (lf 11879587985) (lf 14227767363) (lf 11879587985) (lf 11879587985)) (lf 97318390243469) (lf 101553310987325458780586000) (lf 3244303)) (node (lf 18143619751945) (lf 99517749035156) (lf 16846135515) (lf 3473751)) (node (lf 53330676293661) (lf 1564735) (lf 7181475939) (lf 11543830572))) (node (node (node (lf 40134926016521) (lf 125355869110316) (lf 40134926016521) (lf 40134926016521)) (lf 783718705347707014) (lf 128107132035209) (lf 2023603)) (node (node (lf 46732801122323) (lf 15033172047) (lf 46732801122323) (lf 46732801122323)) (lf 16040583343) (lf 51133264076869) (lf 3457321)) (node (lf 720660063086346376) (lf 135802505322663) (lf 123709890978005) (lf 3359079)) (node (lf 106113677893777) (lf 105015911309471) (lf 130307766132901) (lf 1695879))) (node (node (node (lf 95118293049477) (lf 12214362166) (lf 95118293049477) (lf 95118293049477)) (lf 92919941079177) (lf 1925327) (lf 140754200477912)) (node (lf 99516339658901) (lf 106114751766673) (lf 1540282755513466950) (lf 3506487)) (node (lf 88521223397517) (lf 35737953542169) (lf 6510338079) (lf 3539313)) (node (lf 15235063971) (lf 140750441922720) (lf 860233) (lf 10201096216)))) (node (node (node (node (lf 1089541) (lf 116558702215196) (lf 1089541) (lf 1089541)) (lf 99517413499043) (lf 55531042021381) (lf 7315742765)) (node (node (lf 3288473609) (lf 13087801408) (lf 3288473609) (lf 3288473609)) (lf 102816082649251) (lf 647239) (lf 3285391)) (node (lf 100615582834835) (lf 12550824099) (lf 119311307448473) (lf 3260747)) (node (lf 12819112095) (lf 3959791645) (lf 141302345474257) (lf 3408255))) (node (node (node (lf 188423) (lf 125355600674856) (lf 188423) (lf 188423)) (lf 8412526040113757855876) (lf 598087) (lf 202317388120144)) (node (node (lf 1204243) (lf 15301640259) (lf 1204243) (lf 1204243)) (lf 1062946280693907620) (lf 941365585509941392) (lf 3211543)) (node (lf 84628054252200188107210772) (lf 34638441930791) (lf 1810525) (lf 3375457)) (node (lf 53330676293649) (lf 4362592287) (lf 15772459235) (lf 12214919222))) (node (node (node (lf 110511187370117) (lf 105565196386356) (lf 110511187370117) (lf 110511187370117)) (lf 1384489) (lf 8560262138234951729288) (lf 1859795)) (node (node (lf 29138736029701) (lf 2031695) (lf 29138736029701) (lf 29138736029701)) (lf 3288719401) (lf 12544182333624451366932) (lf 3178801)) (node (lf 972865490711134344) (lf 1107989974220161190) (lf 123709890928797) (lf 3506535)) (node (lf 123705863905425) (lf 1581121) (lf 1044961022799544484) (lf 15033491552))) (node (node (node (lf 647185) (lf 13893025846) (lf 647185) (lf 647185)) (lf 128104447402121) (lf 5436448837) (lf 16846119099)) (node (lf 117110136316053) (lf 864788446912512144) (lf 1540282755110715414) (lf 3408193)) (node (lf 121506572230797) (lf 105015911211163) (lf 122610177917086) (lf 3473779)) (node (lf 1351717) (lf 1597507) (lf 7047258153) (lf 13892780056)))) (node (node (node (node (lf 9463472261) (lf 94569274638376) (lf 9463472261) (lf 9463472261)) (lf 95119098552453) (lf 125907840344261) (lf 893005)) (node (node (lf 5436219409) (lf 116561118134336) (lf 5436219409) (lf 5436219409)) (lf 1417261) (lf 1827023) (lf 3482023)) (node (lf 819738705199775878) (lf 3825639461) (lf 136904298930329) (lf 3391829)) (node (lf 12819095703) (lf 4362510365) (lf 9445746397716005191888) (lf 3539327))) (node (node (node (lf 1237127) (lf 102266124582956) (lf 1237127) (lf 1237127)) (lf 30239724216359) (lf 40136939708425) (lf 1657384043480219696)) (node (node (lf 10403094675) (lf 13422420040) (lf 10403094675) (lf 10403094675)) (lf 3288719399) (lf 6107603027) (lf 3473689)) (node (lf 84122774184073) (lf 11437260579666835947558) (lf 53332555767885) (lf 3514795)) (node (lf 88521357631641) (lf 4228309023) (lf 55531981545509) (lf 12886007872))) (node (node (node (lf 110512261177481) (lf 12080242740) (lf 110512261177481) (lf 110512261177481)) (lf 31339370061863) (lf 745551) (lf 16712130743)) (node (node (lf 46732801122309) (lf 16644735060) (lf 46732801122309) (lf 46732801122309)) (lf 4362477609) (lf 121510599237781) (lf 3424565)) (node (lf 102814874558611) (lf 9076653868811560468630) (lf 1008927827197329564) (lf 3441003)) (node (lf 8265006124671624773776) (lf 4362543153) (lf 196819561496614) (lf 2031751))) (node (node (node (lf 1187975) (lf 16644489270) (lf 1187975) (lf 1187975)) (lf 8560081976655523119240) (lf 7315628109) (lf 3129438)) (node (lf 117110136283269) (lf 3557187619) (lf 5973385241) (lf 3522881)) (node (lf 990879889489084564) (lf 1126004372998078634) (lf 53332690051105) (lf 3449251)) (node (lf 55528894275619) (lf 811075) (lf 136904835899561) (lf 16644243480))))))
set_option maxRecDepth 524288 in
private def p2478513 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2a4010814900c52a46054802102920192547c90b0f092a3648586c895170c2c1974a2b8d1a19ba4c8c5ad0bda28ac4c885c895130bec1a14a878c9a138a4dac35b06b20b344da4a8586aa09bc1964a838cea08da540c32d0cb6139a53fc5210c06018422b4a7d8b6616d447f4a7b8a82135253cc51b0ce529de08681090d2929d61048a7385f60c92517c40f145d29c619289b18c8a1352367c9b10d9d29be11c826894db092c4b44a6b82220d02534c5ff0bad299e0e789be94cb10dc2f04a6387d6298617782e701211b5e17186d700f9297e3a485c6939f19f43a4c9cf0e911af635e877f0e761c5628687148d871dfc35e46a38d461b0a356c6ad00f9297621b8a5b8b5a177252cc0fd065523f60ce81688d4b1a9408888fc94af01c415d469f8d3e1b3a52ac3af07dd294e05e832a8d9b1dfc3664a5184560cba360c107075e0d62350c2390d8209a435086d08e2b12a42c644638e2a118a498c2df06e60144135813d0d9e1dac35f471f92621c7a527c5cd13231d1436547718b5a12f426b89910e3a1e543b84a4d8a4219c251dc0c11475292e2d6861d0b912926207899e948f102426c4a458a16014409e4a438a3e19ba520c0db09ad28fe20f85d28287050c13d473584960d5a38bc4270bb1080e101826a8d2f1cd423186970e2d28f603882bc947706640b44a398e7e1b0251ac4250bad241e48386bc944b28941138a34946f0c241ad4a35850217542eb848b004a10ba519c5fb09521112518c243067d28be2d685c6945b020c17783d507e528ae2f6824304c91d861bf837d0cee06640b34729848617cc13346f38f2a1ca211bc31107860e02118c231000e08da358c6b10ec21bca514c5ff144f089c1404a25844e10ac2eb4a2381ea139a510c5ad0b91287e3c1869091e70ecc2f888f2943b025c04a83e2943712f42784a198472285e2d685de942b21a410488e49427072c0e688a09423192433847218efe1c82507c3b906812836503809102ba0f3c1c04a07851e281a505c2e907d60b341414a098842174a389c71308c5281e1e6837e940b239c501c9e70fd1280628a867093ff0e9442649fd86120caa34dc69b0e3e135a4fdc291070927e6188815d079e274a4dfc3c5137d27de2b6868293cb0e041c2819713c927d6172809092871f7c45e894306551e4e2b686a50f261a0a4f9c24d079a0d524f8c6031325054628b80f102a10e761ce8389107d27be14181eb050925b62a0858c8e9f25b43a749ed87860d624f5c60313cd27a61268090925f24bc26b49e78cbe19c24f2c2cb0121278e0218438928b1a944a249e1842e0cba4efc225065127764d7845708b2107c25c49db921a17824ecc90d0b95271e4e389a093af193c19449d58c9617524e9c35913a319241c049cf8ed61e324e6c2eb043a0a124e5c4210bad092610882e5049209fa4e4c24b06260d6a4e3c45908ae107425c49c583b2147c0ab49c3802a2706200840308ad26fe1e38090937b1d243b58722936709344d983c91377193c1ae49b984960c4c1aa49b7858e26d60cb809093670f241aa49b18d3e1b824d7c49b093a11624d6c2e9012126ae3b287458f121d124d4c2130651269e1868328934b0c3410b83289347131427249a188b2115c24084328d3b1a7439d49898cae16e44c484e6933f12f426b499d8b5a172a4cdc4f90ce1257e4af871e93330c3c071832a932f0bac10e827a8dab1e0c36a499586160ca24c9c5210ce522c64588014932312f4323451d8a421474471498f90ba0894463498d8fa62334048498b8a42145c46f498981ca005247bc8a90f9223da3a3c77f0e8d221644287bb0029261e1128330930b228c0ec88e0930703dc28b81549303197c337497f8bfe19ca4bec67f12f7253c39b4979861e0caa4bbc6590bad25d62b684f092e70d0c4b8c9090d9125be327832a92db1e543b146e78dce1e5435c496b80fa118c35687830e2525a61ab835b033e04724b3c64f065925962ab84e492c71bf439ec73f0e79258628c86708f0f1e1c4afc7890e71257648a876492b718e433f8959929e1d8a4abc30f01d60caa499c68112661e4a3a9c77f0ea51bc635186f092ab17fc2ea49538a8606bc2c449518e86253e3ca8792929b0dcc1f1494b81fe0cc24a4c7530efe1e624a3c30906b125163a785de92870c3c1868014928315b42c4493f8f321bae3bf86ea927b13c449dc79912731dfc3964937833614d249ac2430bbd24ce3ca86f48dcb1a8c37249318f121aea497c9190dc524b607284c709c924ae3b886468d4f01f402986ab0f021a9a494c0fd065d249e2ef86430685249629b867c8d6701b415e469980fa1a64359492380da0242490c5470b11247e0f88254923b102426b491b818e0caa48cc6a10e49245e25e84d4922b1e243c349138a3219ba488c4c90cb9243e2ef890d8e86242e3ca874e92131e5437349078efe1be234ac00100fa1a443c186ac8d27000434a8692920b1b84481c76b0e911bfe35186fe92031e2438f48ff8002118c349877d0e291b7e34e86de91fb1b9c1a046dd8f121b7236bc6ab0f021b5a47dc377057123e60e881c3012123de1098223002923d64438891111a103c269447388e60052479c24306ce177c321833e91e3044428184f291df091c2ef48ed89e219141a048eb8842138a474c36110d1239e1b083690fcd) (q (ReplayFast.packedGroup 6 0x20f4525887c96b30ebc3404b57907a2d5632f866c962722745894af180122bc25a9c037006a04e2519ca330cfd0ede1da83b700f92d462d68b4f8bda17225a6c7231206172a388c437097a1c443998759088a110c27784f30bba129420885710216278a5a4c6d30d462d225a5c3b113ed2c5e4308b1696930c24135826903ee08e4196835b018e041c09c4b4784722d161ab835b033e2d0e05e811c968321dc009800900221e0a59fc6f30d712cf63a285c896770b3459cc1eb049d2ca630e8b288edb1cf43b64b3781ce1dfa59ac50901aa150c26a4b33859a093a598c30906512cbe1158328965b19fc49d84ee9657103c2e54b298b922c9e3a287650c711c363868766964b1e7c3788a3096370ee458d4a3394662c8e386879895db002457649d193a20c92590c56b0ade25aa58fc0510bf609aa58ec04904cd2c6e1b58af69633130426a4b1780260044004877a962b0c0c5884b1380260044004877e962329ac587c6eb0f3227da586c3b906060dac585cb0514d52c263cc8680960f08fc19f8b05927e1a02581c0f901ce1e22580c30f15ff039c1954afd894e25aa57dc1f706512be616f83e295ef0c0c5354af5929e1a024b8ca3112e20992579c7930de92bc600980110ef12bbe2a181af12812bae11f8aea95db004c008878895d708ec5164ae782222b9a574c6ef0e6213ca573c1390d7224244a34ae589f61fea571c36706d21f8a570c111026d2b7e2eb85d515bb122c2174adb81020bca56cc82f10521a5256bc1990182048a56ac06d05692b4e32984e495a322cc46787d50d292b3e18882910422092c0fa864b06b60d5c08c83cd0122016c176827a959b0f0c56583eb05ce298408c8ac695970bac1f54ac9885600bc31482bc958f0c441aa83590c920dfc148824e958b0a4455e801295230c64559801094fb0c64297855b02be004433a838094ef12cc05a49d18dba1ba24e3c6770a6927062db865c917b0c6418b847085ff0bfc1808692917322e455c82b9091a13a245cc48f091613a245ac15d079e0df2458c2e705de22a2456c64f13a122a64df809102ba0df20b2c5310cee059444bc317070921c632984e690b7196c274484585f60d02415c2fb067d059633b847102ca0c641c2416582ca11c2407c3af13ed1fc632d83170f9f100427447c5913a0a54004889d05220a54008877e8f8327744e04403893a100a00ac7d700291e563d187948f131f7c3c447838f6e1e0a3bfc7bf0efd1dee3d9877a8f4f1f4c45847798f4e1de23bbc7db0eed1dd63d587748ee71ebc3b9476b8f921daa23ac7cf08e91c4e019871287ef1f0c1fb4631808218c221cc49d08711d6e3e7875a88eb1f1423a4013802611d2004c00908e900460088474802b22d400a47958fe200523c4c8bd00291e0e43880148eff225c00a477b90b600523bcc80f00291dde45c80148eeb20ac00a4773908a00523b5c8a900291d6e45680148e271f0400a447188e200521fbc3f700291016202801488cf119c00a440188020052203c40700291c163c187128d231e0c34847018f061c12369c7010da51cfe3bf875a8e1b1dfc38646c78f121b1a357c7890d5d02ee39f80ba8e631cfc398470f8e7e1c3a0f4c76b03d11da63b587688eab1dac3aa46b58f2a1ad2323c7770c8d1d7e3bc86468ebb1dec323475b8eea191a363c7730c8d182e3af860a8d6b1d6c30546af8eba182a0f4c6c703d102ee35a80ba80fb1abc03e443d8a0210f24e0c9c1138d28b601b8a76926317ec4984a2580122892507c081145928361888a0c93c70ffc53e4989880e26224d0c9c113411a9e01a86a68d6f13fc35b44038806278a4e9c31113a5281e1888a0693e70c444f949e1861a27824a3c303141d045601b811488370fe420d441987f21062029c03500a512be24a84ae923f197c4a3442f880210ba033c03d00cd018e01e806280cb00f403244b7893612da25cc49b097112d624d84b4823b00fc08e4123807e048a090c03f024118c6164891e84a70104129424f8082093a12ac04104a910b6200842c8863100421844a1894218c2319c4a10c6515de24f85768873100c21c42518082094208fc03f023d01a601e8068943f00f454840a9807a02a235bc4bd022213c2000c001143e1ada1e0c6810c720b5c33f863903220b841c1c38307811a46348800085270a4c15b49b7815e26da561c5b903e92b06176809092571e544954abf85220dfa55ec67506fd2aee1bb82b49573123c24882b89527222c5494ab780c2056255ac311156719d414a837e95630eac1ca88088f030bac1fa46c58ae615c44b546ab8d5601f221ec587087a13ba0dcc07d03721aae35587810d892abe11085da955b020c04083d49557127c24d85a68d63090c2f14655820e054a1c1c6b100f90df61c1865506f92aa6308867c954f123c2ae4aa585f628c2297c52f0a620e02551c56d111d10ce20084328d9f0c94367826493d30d641ab811913d12a6621a8a989543072c0ec855e953f00ac0824a9d81da056254dc3cb0792024254cc40908a12a5e17889ac952b016c05a4565897a13ca2afc56508d2157a513c059144d2a4e3dd80908efb084414882b48ad3130c2b484ee8d1f1e0434780008e0f1df438342bf857e18e222dc5210c06018422d47258e4a1cfc396c78f0cf91a7637987088293162434e872c8153) (ReplayFast.packedGroup 6 0x19c264dc65f1889326620485c697830ccc2fe88910c3616b430188250bce1ee44448c6b0e861d1c4a7876707812c8e2f38b230c0617f42908825112226042d6861b0d0e2a8c33f87970f361d143aa8bc09647197c44587bb164607540e589b506122d7655888549647221c21b85e7164613e428f8519111e223425485410ad21114022814f018e2a8c6294569911a150425e8887086e179c3dc88890e121c2c379890b120215942b48a7b09a602e4205801d16b92c8e21b898102ae1a1c022888f0a0212a42228b2316d530e661c84f4992f29841f6458b8952162a64ac7990d09324e5c7832a927b0d5c1ad83af020e24f43424c9181ee27f2647c15702b202f40914c8d8a02221a645c6f507c532265b68762990f257c2694c85897a13ba641c0ef0655320602282d304f531fe32085dc98fb03d4273802502a931ee3cc867e98f3108c5114afd895a2bf25bfcb7f0cfd31de0888c758a0629ac32284f096a308245a84c73954613ba638c4370bb9258e4b183e298df12a42fd863c98db240426a4c6b8b9207dc1048c69966221524a6c1b51299319e44385ad095210dc632c6370e9e1772631c2d916c931862ee8c5f8ea62efe3cc8b6a935b31745df8a9b038226b41f64c5d839e0bc41fa4c5b81b631664fe885498af090c1b282fb111e2a8c281811106861bbc39884f10c823102373c3430dce04e262ac54318a712f426a84ef18a324043954c4f92321bba626c9bd09a524be06d892e989712f4265888709fa23d2624c0f301c62212623c0eb01fe2212622c5110cdd16362a184a90a0e06bc2c64c43886e2cb2620c5f104860d0c60785de987f0c345364c3d835a04da5f0c43717c130ee24485da8df717c416f86fa98731cc43ab4c37844a17fc196864f0cd930d65b08b6a9867088c10988848b1b16343b6863e98630dcc16f8b1e985b0864116847295030cb4540830f061a30b2617c65b09c930b6215840098570e841c7885497eb0e3c5fa4c298c0619c2613c32910c52f165e28840984b08942eb4c1f8592307a611c20f06492afe18b8abe98430c640af8380983f07c414d4bed881e16b421b899f17da1c7260ec21d1329306e10e8b308df7090c1d983e30bbe1d5437d49ed862227b25aec9e30bb924be1b8820916ba190c320892f06492d761048b5c982f06b428489410a86035460b4c198e4e1a8c5704c1386d6150c06a8c13178d305e39c8c1592022f1a609c5090e4e1a8c0d68ae09823090c51885e3181f1d543764c0d90e212245694c0b853207d2604c313062a1002603c10f02161a52380c305060e1a42354c4190e021aa25f0c5f3180e190c3208a3117c213ba603c24306ce17843ac87570de21cc4518864509dd301621085d70cae139a601c50902921ada600cb2f04560cc432c830f061a1764016888497ff1504254856d17bd2ff633f8bfb92b218da5fcc4a915462f7a5fbc5ad0cfa1e143c5878d12161d1c5e0c7691782172234ec5a30b52159c25184ef0d3a1112361c6c30e752fd61d083a5074e215441f8809171a08a410b8bf3910a2e3c4bc4bf186120cac598821717652fbe4ae863697db242c2ee4beb86d62c525f4c22b16612f9e3c7873d0f161c843c286f317cb1424093471f8e3e04e253cc5fd14f12f8e2fe851b13cd2f8639886ee97bf25f42c34bdd89fe150433e87850f161e3c37987210e7a049a5edc22b12ee2cba5ecc22b045e086c5ea4bd786560cc4187830d045608bc3b94bd590062c043b94bd3900e03e43c14bd1902203e43b5499f89fe267a5e7c0e7065d2ede2848541176e19f25e6c30906592f2e1b5837310d92f26187830d0f112f1e27f891692db142425681b312d9049e2a084bd0ada29ec27881270b112c561dc8b149787150433e878b0e421d1c5e14bc586122cc4195802b042e2cda5e1c30916620cac0fb80c70b92190453d4bc18c7209642ef4bbf95360fba5dec50914f52eee18183b9160a28c25dcc3a9107d2ede3c5872109b12ed639084d28d670bbc3594bb381f2039c3d34189831204e25d8c23906ad2ebe23185b10d252eb63828b910d012e361948331061e0c345c64bab861e1e525d4c38f072a215a5d3c3b90d011a5e25f84d28a9b1a5c2a64ba59032039c07c8014974715245d0c61f0cf92e7e04e863e973b0c244fe8329045e08ac10d877301ce200a5cdc30f0f0507f62d881fc948f184433d8a470bb1080e46988b70fb225aa0fcc1f90d26012410141f983f208ec1324aeb867e2bac1a04b998b72101a5cbc5b90bb12e56037803083cb09ac0f2826897270b6416f884097230efc1de86ac83fb07f42e44b8f81ce2e3607c88849717039c07c87949713213411588e0970f125431e4b85880a101c32e44a7894e14fc2c3418d8316063434141bd8d5606f25c1c4990cfd2e061fe83ff125506760ce857696ff1cfc3cc4b77903e26945bb830f0eea2df607c8b7b84520cc25bbc329065608a45bb4b798af214925bbc0e70ee92dd61d8868094a70c241ad8a5312d12dce34083af07d52dc625e86c696df001c0814b6d929e2dae2b6867e8c27184c2d785c896d3041c09b4539897e14e426a4b678c2618e25afc5f716be0c925b2c56d12b717c44ad4b638116020417b4b6192b218e25afc6e1120628825aec5cb0e9a1d2c3728919064a19145204b5b87ea0fbc1e58a609497))) (q (q (ReplayFast.packedGroup 6 0x14dc5ac888f0d0e07642d486730b46128c2f3856717f92d6629b8bf51102049c2a08547111a202407b8c4903962b5c0bf472990aa30ac44087290e3a253c1d48ab1107e072c5ac8aca946717fc65948f5847207dc13e472997f223d444687290ce619c4343864d111e32e451947298bfe2244394868718cd23d65fc83ab1012072c47a85370a82223c34385a90ce6168c25185e70bfe159c448861b17f923d627e8bf9097a23d25dcc5ff0ce123d6265843b09a623d420485ff0ce2192c2eb822117712fe621d812709f2147c28c888f111a150425e8c4b17f2134c2ff840917ea2204634885507522ac441f81cb05d608845658ccd0bae0b342dc82549897312c66e4c698a32223425e851f111e150427c8bf909aa031c4c34c59886e31644bf8a5b11213166343888f095217bc60086369897147c5514c49839603c40a94bf98a3e14644478c4b11191e0632684e68e530c6c61583a91562220441f81cb0f0110fe1218729087e178234ec69d0fd52fbe1d781a707d52d765f7867c8eaf0b5c17082d3024e21ac3dc88831112185430f8c011642215433f836315621e7c0e586f107d60ebc415469d8e1a10dc21d8c490d3a22343ab888f0a022a8c5ae8cb909762cb25aec43b18921a744468757111e28ce2808bf88eaf095c34381d9122619343ab85570a9e28cc0ac84e7004a019c04080ad0aee169a519c0f716b91d5e27280f701e22d7234ecc49086e17cc093886b048612f427e8a33111e1a1c0ec87570a6e152c34e85a3101201140ac89c501c20684091475789fa12f421b8b2d0bc6159c3a887570b4e240438784a309aa328c063804502b128ce27e84bd086e15e45194c4989f2147c28c888d097a10dc519ca330e5e31ca519c4370be6049c43582430ad31d542f144418eaa1c8a093c127191a21545aa85e70cbe19bc656882508821fac2b48a33110e146c28a85fd111e223444885410b5a27f40638bc70e46240c6354a33995a049c5aa843b0c0e323442a8a33043608ac41f8c8d10aa0c241d68b2399262022519cc8d18d116363c58721178d15a66468c0110a9110632f8c8d10aa049c33784f916aa179c48985210a3e2234443888f097a12a45198891086e15a422084090b1a1844310883f04562e5c624458d824e323442a865f0cde147c4478521110e244c4468cad104a2d542f38c59028203bc591880911020b7c2c64c59991a3162656c12716aa179c32f866f0c06310c44388910c3632b44468a2f0e96246466487eb0a3e223c625c541189533266468855024e2d5430188871886224430d85e7195a2234517874b1232103c184891b133d32b60938c4311222d5432f866f0a22319e633888e992f197c4894a218c3608245104c8d824e222c3dd8bf515620ea4440883f16b6316e0e781c11536325a621c65f178317fc3364a338876186c2de84cb0a821c9447a46b5881e24ba2b8c0c702b1130e2fb820904c90a2e14586b4824f049c65f888e853b130c2b88c42824f2f043f58127018e0a7462d888c853b2fd4440857915462f043f58c8d053a20946568a32824f049c4128ce1111a15e414e868c9983180c5004c478b12162c443851519910a76668824d049615e45e087eb191a311c55188550cfe1e5c3ce879b122a1cf43b4829d12421844310861b101220fc44885ff0442330421085da99c315e464684bd14f61c7466fc94f1951332629b85471012332427584e50846131c44241278ada2f043f58c8d0cfe1e5c3ce89010e621cf4093888d195a221c25485fb0b0e19ec5fe4cad8cbe32b45004cd9897a036c53d4cd199a2336444684bd1782197c2bc87eb191a1eec5298aa310aa036c53d8cdd8e3a336e4a7867e99a33344412857917821fac6468aa3146632b62f385fd195a224266cccd1104a2f043f58c8d0cbe19c428a8a33910e014421b8579154628ca66bc02100560a0266ac025005e0a02668c65f19a219c42bc8bc10fd632343dd8aa316d61e5c3ce879b12021cc439e8755024e248444688090a2a221c254858b0b0e069c29b8cd50cb20c541898885144a17bc52e889099ab25a41ad80e9018205fa669c65906ad33462ff8ccf9122319e30d85e70c06319a666c5ff044209f214ec67d0a6e2ac41d4883f05d6332414e8885098e139428a8887199712a42f78636853b087c03782bd056a183414e4cc981d203ec4424cc796da1e12490c1ad1241300630886210c3620fc6008890988f1a1c4478bc10fd632341258b6b0f2e1e7448087310e7a049c4468c4713f933162f485c899872bd43c24c6d98da1ce2660c5ff05d6088414286b30bb600940324bc1978232fe343870d97ea2202027c04f0956328c386863c997b0ed41208cbb8d0225242f14bc1991a223c5e085210a32221c446854117f1045605c8114994717bc21b8444887b1cf421e84d28f0f19f43c385869783197c338888f17ea22045e08ca3110d32e629b854709ca03c44044a5b8bd2296a65bc5e9142d32365fa8c8c996b03dc1158a80996315e43464c8d910232c46464cb38c362242646c687191a223a658c4f90cbe2f043384bb1875e2ec41344caf8c0614144434cad8b5a186c6358cab92a219fa653cca719532dac4474ca78d0e32965ac83ec994332843414ca38af22c8c0838aa3086e14045b58ca1927613d2624cc491799327e2fe8c9d8a36) (ReplayFast.packedGroup 6 0x180c1b783611405329e3018c8780c20a1263dc60318e7017c1424c618332047262bc0f10a2e13aa2bdc57b0b062ff22c0c78d0ed21e144a785e90c6e160433f4c4f80ce055a623c1530042055a619cc33104e0dbc3f14c3386da0dc43f64c0197e6209c1b0882297e70db41b1886c975f20cc27d8834971b20b41b6889896e7152c5e346b58a1617e435a4af184fa02ac1404ac1858e2b0240ac81515e12d6664385869377186c2fa875686ab26ec1aa4b238ea631ea551c4370a0215b46308641165928ce16582cd03e90f56046808f07a9273610d89a693632d641a1430184120c0406583248e07135c32085c68d1f08e413d45af8b5e2eba1aec2f105d22a6c048811906b91066347870308311ee608c81568e3f05640ca81548e1b07fc349469d8412173204cc1cf0131198e0938892813307040484097812e026431f463b9462090c32185de825f242448089b10681049e093886b0d3a04bc1b2885506d222043dc88250c7620fc175821d06520cc46498021004e09ec31882b48c77049c435869d025e0d9442a83ad16462e34404412f8e3e04bc33186690e1a1a1c627888e825f2fd4440871f0d0e337c093886b0c7601143dc882517ea22045198b23107e273442a82fb042207dc38f8687111e2dcc34e86db0e6e0c9409780db111a2a8c6234b238f7220941d683a910122154109822317e528ce3dc882517ea220414282eb107e0eb41d48809171a21523ddc23905011c7e3dc882517ea220438f885507522ac441f82eb07da3344639471f8f7220945fa888111161eec38f82d305d60ba4178883f012230041d68809194e070444883ef0bd20ebc3ab471f8f7220945fa88810c76011409383ed07ea065c1ea82cd132e09ec41f821304460eb46498b228c771c345198687111e3224093886b0d3a1ee44128a330d0e04444478b73195e0bac41f86210e3e32a43cf8797122a19f462b85850c752e3e661867c946732cc3dc8825195e1eec445812710d60bac41f862105e20ba4048871f0d3a0fbc1d7819b146619cc27c8111186619f41d683a90a6e202442a817f171a084c5c74c338d3a049c43587850f2224243518845027230cc42a4cb38f72209465787bb11160bac41f82f105d202440e083ad101132be093869d197e21ac088888f195e32ca66ec5e90ead31ce1d78c7294671ee45198824997f32bc38f869d0d0e33441f683f510120ebc0d38cbf111a03542a5813d182a1aea65fc7b9104a144434a8a338bce28cc3ab4caf8f72209434e84f916e6223c657869496e7140c34e471f8d3a0b4c65f8bf511021c7c42a8ab119a2223c2848cbf05a62fd4440871f10aa1a7406d8cdd0e3a1c9c4a786a3027a069c5b94cdd85a62fd4440871f10aa2ac4668888f197e336434e471f997e2fd44408c3305a61a74093886b022213fc38f8c33097a1a745e38bbd0a96223c4048cd18d0e074c1fa4c338f722094063833106560c3c6194cbf997e2234447851105a61ee44128bf511021a1c34a83ed0bce17fc30183af1122221c667c6811993252452e4b0b85f62c2a65fcbf511021a74281812710d604442bc82d3196731cc1d783eb034e04ec5b686b898af1a8c09d4c4f8f7220945dc8ccf0ce11a563438672847f08fc11d869496b3097409c47b98d3a049c435836b048632cc3dc84f90a361454447888d097a15040888b5910aa315c1a182f9197e1c743798c4e997f246c26a4c57824e21ac34e87b909f232cc28d8515111a044425e86ef0e62313e55184f096b3044417d8cd9189e0d0a3dcc5f118ae21545ac8cb30bfa22442d6812710d6090c5fa888118021ee25accbf5110219c45ac867298af049c43582fb1966090c5fa88810d3a0dac3dd843902220d0c37486eb12021d143cc8a21112217f46548c57111a12f406d84ff09ae1b9c65cc409008a115a654c6871951315e093886b05f61a741b58cb30cd6315c3268c410b5a2ac4448855711d532ce093886b04861a741b58887195b17cc3224ca7971a086c1178bf28c8b04442828437194e13cc32286410686303c2f04ca78e661cbc37887550686190c2f04c93861a0c3c4424c8d836a14242a0858898eb044449fc243127e1a02639c12710d61a74088888f154627dc3cf879d0de21cc463a4c6b836a27dc09d8c698d461e7a633c64509e525ee341897b0b1124fe49f834498b3044421b856497f303f44b24b618f2e1d142e34a0b819a036434848838e020d0a3abcb610d011a763868a0b104a1a74443812710d61d5c2f385fd1122186c12185ad0f73177c48587530ec61e6431c82d3194d1d5e3f5869d110e148433887eb0d3a221c4c98687111e049c4358a0b104a1ee444188890c962a8c12185f116d61e7c3cb879b0de21b4c48a87550bbe16b42d9889116b221541b1882b077a0efc5fc86110baa07dc3ab826497f319f45fe853b15f92d66093886b048617c4343888f16d61e6c3aa85df0b5a2244551864f18022cbc4ad82d9107d282e5ac888f17f2282c6008c4b998e19f2505c8550d3a221c3f580610c0614840938bf507522ac4440883f03962b2c0ab8a0b033e0f525fccb59111e1a7444386030fd614842a0888d197219343384b598d3a221c3f58cbf13e11ca637985648d3b1fac34e882517f21ca45fa8881189630045ac867c98971e143c6890b0ed231625accbf51102)) (q (ReplayFast.packedGroup 6 0x273c2a0854b174a27f2311caff0c4633fc0f98cf319ed273e30d89cf1a0533de32f8cf699e7341c34383951a420b4c694865f1982180c687812706220d5c1ac826f049a041c1d58d2b1a4a26bc27c8cf29a57347c40b4d298cbe180c68788d11a420e54093831106ae09346928d2787562062692c09907d534861e18cee9a3f14242b68cd91a1b314450d4d078cbe180c68383d719bd341e32f8cc110c6215c3438d0d10c92bfe3118cff03e607dc57f8caf0d0e345c6908d07044e347c0f98d211a0e087c6928cfe9a4333fc0f982111a4234961b283a91079348e3a38d029a4307cc10a8cff15fe188c65786871a2e07dc68fc8670c36331468dc95116d5341e67f8aff0c4632bc3438d171a0e13e428a8d1a9a0f33fc57f8623195e1a1c68b8d071a3234362848cfc9a0f33fc57f8623195e1a1c68b860305a6343c660864d0a0618d429b854709ca138c20080e9100e0d944024ce387d60b4404c4ca9922a19f259bc60308422824475845708a2123c02f8ce295ff33fc0f9821d19522cdc0f9821d0446084c311860305a6343c67f8aff0d0e1dfc4ab889e95ff341c28a87a7061e2bfa683c6710c9e19346838d0d1a3b1e9c57fcaff17cd343668485370a0618d2684c4e509c603ac2004d0791b6255c00a4b3783e608741128cff03ee180c2658d071952339c59b83358d2a21b445184bd0b5a340c3a1890b12560cd465b4d0783e633fc27c851b166f08741118213166d32a61b48ca8966f2cdc4268015061e0cac67dc3ad174933d618783ad0656039c4054b37897a132c59b812706160cac0638bbd1a1233d259bc39b1a0d188e30182d31a1e33fc0f9867309f2145428d862302d6343459b812719f6084c111821d1a0d33ee27c8cfa9a3733f468cc87906ca218a68bc86506ca21ea683c39917a92cde68b8caf166e084c111830b06560da46834d179a2e31741f688cd137d2cde657821304460c2c59b4d1798ba0fb41d789bf19f22342687c03d00820a0a686c60316a9188e3018b550c452cd61b7889e8c4707cc3118807166a08741d6883c966b0eac42946238c0619cc28d851519fe07cc1b2862310c6219440284bd166a1c74379856d0d6d188e30186730a361454112821d0c46342e40c83ad1099188e33984f917ce12f43114be7902e0eb442546238a82342c40d88030c462f9a685cb351a13280c38e4d0781ce1e0a59bcb37065533fe0f986031a0e1fa467f87f90a2a34243cb8b6b0ff61a546854d0999fe1fe4660864b0a2a180c3d1843903e607dc3a283df0fda340c3fe84211412114422b8485015a338a681c61b198933fe3018d0303e6341c3f48cff1a121fb434387fb0a82343c3f282210ffa186c33e8785129e3432687c1f31a06341c3f48d090fda1a1c3fd854119fe188433e8785129e343c68ac3a90fcd344e5c886ad1a2315bc3414cc58b5a3312687c603044a343667683370d01342e3f68d0991ce0b6c10e87e49a0f197c66087f90c0619c467fc4f919fd340e301867309f2340a67fc51b19fd31b663685889a0b27bc12a4a038ada1bcc4a78a1b067227da190c32114f507ce169860304fa0a1411c81f3140619cc225851b0ff619b432585d719d61ff265fc8e70fd118d62b68634940707cc65f8a031a07145428d87f919ff1fec67ec56d0a8218d65b587970f3a245439e867d0c6a161a67bc60319bd280e0f98cbf05a6180c13e823919ee1fb450187e713ae30a267bc3d70d0e1fec3018ced0ce22dac32587971396175c48087f9081233da674c61b19d133e62b6854113ee25ec3cb81311829338646d88170ada151c4bd4c278a8625ea0f9c603184e07cc66fc67119be19b20f9cc27197e180c169828500b209f4670866d0ce21a1c22581f3065133d667a8621107907ce11c865903e60c3c2eb801519d61dda670c60319c219b2679c8d119e62332659c315196533863438cc10c060b4c142805904fa31ec67f8ce10cb219c422585d71a0633e418a8cfc9a07218c43288671a03186c5ee4cff9982092c67d4a8f951e19f2670c68719820164670877b19fb1e9c679801499c31a1c6608ce119f733e443188650a8215b45ee863517bd33e61b2887919e621ea674cce90cf933ce66c8cf196da1c72670c6870082180c1268cb311a233844304cef872a049a670cb6b0f2e19c4480851519b22332659ca9b1965337e28d868c995f32bc672886c995f0dbc6574cb399be0242613c65f0c9e309c1b78cb2984f197c3278c2719e621b2613c65f0c9e192c65f860305a60a1413e8239184e112c28d85d7065233c41b28cef19d6219a613c65f0c9e192c301869519c2175c2ea89cb0812184467a836519de2db438e8c2719ef12f42a084d2984f193c6134cf590f62f7443c4be797ce19f2670c65f19c233c643d8ceb10f93386327836519c233ac6774ce98f0a242c65b4ce18652219a65fc2d30c0609f411c84f9197e33846618ce90ce2192c4e58ced09f219c41b2864f19e61a546784cf386523392678c50319df0ca44324ced8fda1ff434a87fb19d72dac4a48cb699d3180c673c4f915ca1a5444f84ff0fd92b9657284ff0a06236a572cae50ff1339642b83650fd9338e34a84b899c313e44f54cdf82360d62661c4f90fd221b434a850310f532fe30184f9140619c4327865f19670ca4657c8e710a532a616d883c9407) (ReplayFast.packedGroup 6 0x1cd6676812502561cd469d885c9a7b083430e8cc49a77049409585030ada2dac3e488c10cbe1e7439e8921072a2044673812699db04946948d39025625dc6764d3990d20d9443f4d3587da0fbc17480989a5334a4429836b104134a61b283711045339641b886706c621f2667c61b0cf92b762f7861b0b8d25de2f78aa28ebf17fc4bf8bc1044a30dc3258cc90bae17542708adc8e9f32bc3af874f12ee3452664c0070042335c5bac285058a09524bbc5ff04460cc4194802d12ed1d3e657875f16ea1d3c0934b75844626523a7c12b0e9e17d4667886d19922dd2667c12b0e9e17d41dc8cce8ebf32bc095874f1a5221b469a8d150bea186c6728127077226a43bf830f0d021e5c3cc87450ebe34ce0fb8d0299cb32bc69c8c1d19ea21023afc32d14da03ac6998ce50a161d7a69accaf025617fc1128d3b1a6a34ca69dca6d0efe0c342dc832d0bae175407e8adc9a7326a43bf4d3781d61492694c13106d2084c10e8783107a0c3c6944d3587360ca418581269a67201c1b4880a8643003c1904b2b8bd616b45954d3182be060a532c5eb0b5a2992694c3a319f93486206841311fd34662d685eb081e316466e85ca997f0d6c0cf8356995f32bc65f87ec9a2b228c1b4887c99f324342ee4cf3903603e46874ced90e60d9442e475f8e8e1c8420780d50e05182e27987310ebd0a1e143860a99cb21e41b4889e99bb1cc43a54c39886e044461c85dc979f084c1118404966f139c272848908612ca601f804106b529b61878bce8e9f22641b488728e6b22641b7885c86430c4c536429b86261cd20f9c74f0c7104ae190812b03e62ca414d8caf19ba0d9459b8a831a312cde3db8515198210e4325864d166e30d443e4cdd864204ac14d8caf165207cc3d98cdd10c6145466084390c96193459b8c3510cd33764298b358ada1adc49c8bbe933701642128454853704ac1908b290536197c6608a8316690a6e594832102560a6c541899a993b0e5463dc39910752a0e2848a529337197c660839510c50a6e301865f1336049c594865f06220f0c1ac8c6106ae092c126823919820c841be8a8305360bac1f5819514a632744c6822118f531860608c60966b2cd44314c9d99d62372594cb290cbe3272594c3210256180c68b8b29195d3276190812b03e63274432836f1142337467288e099cf0c441e1835906ae09341258d2505d60bc404888a903322a0c14d4ce591a21f5c1d583a91032348442682eb199a09346924cdd940a0c446774c9d8c063272502c61b0bd22eac31c83af0ec60d5c4858239196d0c86095860306421fec28d8695140a1fb2661c61b0a82257631c895d0cf90c8619087fd03e630d630d8a038bd230d2473c79716d50ed61da86808643239c3f4812b0fce197c66087f9097a15e45728b6b0f2e240419048e7940604ac4738ce505d61f940958d14940704ac3f387a31986192c326865f08721fa44738ce514061fe428a8b36940712f427d8a0319b9337e0d383f4998704ac3f3857919821fe457284bd1986337638e8320998715e46608ae50ff2180c636856d0de6253c6618a1b0fd2041c34183af06b226e418a8794998715e466087f915ca280a636c059044e0a125f3c48509711f4e0d7854318d904ae09581f30c061f4c3fd851b0d2a279c61487ed0fd2193c1d98bab13be1ff25d5c61b19b91f4e09587a303e6180c2bc87d30ff21454660867313ce10e4325864d0d1a1fa459b83d70ffa17a4676861b066e1d5a3e9c4bd09f62efc3908a7b066b031c198832b0426088c5d54131932a2fd2095c6030256197c4f3851b09f233041848b3113fa277c0fb8213044608740988101017a247c5f383af19f233cc47041319662084c4fe865f02d61f4c5298ba4825704ac301813110da34bc661887b14a621e4660864f1a5104c60958603066a337c0988995024e0ee46978ce713ae3302673cce719c20cc4194830d176534be3018b2899c3205c46d81ad19c104c610982231a5e33043d3830f026134be10e82230426193c1958d2f12ae03f43bc83ad0ee534be4258bb31a570eb440b4be78a2a2f9a66fc603113e337c32783290426088c4ab877e866b04ac30184cb19ce34ac66f8a530c9e228428d832903ee089419a4d2b8c0604ac2658ce71652294c69588191a5b2c0467f89a9002934ae1cd83ad024e307442649a9861a26a267fc0f919fd2ca628d8694825707cc1b4812b1652193c32f88791a530ca4109822312ae1e0a594ccc110f20c24194821d109607dc11288dd0b5a17a45944d0797e2212a095c3690256341c327865f0652087468ec3a51079341e614851b10f60c24598832b042608745d283a3109904ae0da8d070612197c27f8b310656084c11182250256188c687c77701ce206a095c56d09fe04aa686c3af12f5341e2b681b509fe0da40958807160233f4186878317a633fe111833099fb201c58083290656084c5e94cf78c9e277a529c56d025904c61098223043a3472096c4bd14a604c40968d0d14f504ae2a1812a95ff151c3f04a538a06150409547d38fa6039c61f8bb28257162439b87390de6240450d812b178d24f624584328c4712f42b68ceb047224f20f9c2d315fe188c30189e70a3613e432f81f3044a084c6608d0f03ee294c11c8cf711c233f446e4cf78c06279c28d865f198233cc67588da99e7)))) (q (q (q (ReplayFast.packedGroup 6 0x357c29b84e5018e03c46c18d9119ca21f463a87fc9b2317343a1874d129e1b946c88a7513ee21926c8c9f710f5360e6c58d829b1f20846c6c3a1104d05de43383a1114505ce0bb817309c9293e1638a4e9abf0ae43088d5f1b1717c42f488369abf357c6c1c835106e17344a889f69abf19f43c2878b12121d1c2e68ce510ce2a9443e4c0d85f6357c5184a5785220c5c0068a33056a293e45883d282eb138c0ba84e69247108452b41ef8522003400389fb062e293c0f782190b7228cc52b84270026189444b82bb0336248a52bc5b90432138c2ec855b0c4a004a0f7ca4f0522003400389fb166e07bc271855b02ea225c00941ef85220c5c00680070862122c244848d14ae0ae40f789b7058e22c40c083790336197432f83d2949f0a44006800713f62afc513837d181a156c038815d01e203f427184090916109c52b82b903ee08441698a61149e360c6c4c3a11041360e6c18d878bee17ec4634d839b0636161d087e69b07360c3658c31074221726c1c745133a2c7e1d08866949f1fb444c88571146209c61985f90c36293c58f4d81883a156c2714d7f884603ec2734d7d87720cfa6bdc30b065527ee0b08677117a27ea6bcc51511d535de06d84d49aeb033458c4d6785c20b5c5904a4b82d6292c43c895701fa35d4195830b173621ac1148399107933f61e2837c949705ac5808d7706562f4c4e6887d19fa208c2fb8d7501f2359c41e861d05b207dc5938a4a9aef05ac5808d75173608a41118823045e21f42fb82f903ee292c2d68903097a191a6bac33106520c345e94d738ada25ea6b8c42b10b535be10d832e97370c345cd4d6d8366012c09d4d6b8a3e19ca6b4c90114e1225e33a88969683156c2a98b409acf039c10b87829acb0a3c15a4d638cee05841c04abd8c1a2af26b0c3a5074220f4429830b01fa24a410b82290f06057c69882ab06f9326e1d9887c8cf32e1423984710cf11aae3438c9a8d27081c0fd869283771aac0dd443f86c608242d682fb04860d0c37486ed0e8a1a7c3aa843f0b95357e378874c870f19d430683869a43016c0a74c0b8c9e320a311c4fb0c451c462f78710809f0b840274be186ce2f82564c42915911bee1b386fa97db00345f64acf801a2b3a317c5bb181518ae315846b0c5d30661b58c1887832e0c1e04bad97062eb2388c4fd0e2126c61b589b083f30dac0fc4aeb86d62baa21fc5f3087d013e2fd804e959300a45644d1987f2348261cc50518712bf624a8afc847f00e411f4c07806e301a362c4990d892c8624c8b208f8326bc3e049d186ca274267ac5051a3130fe1d28cf4944317c4510441987f210625f6c00f187d2b662f78bec958b1ea456c4a27862e2b124dacb29136928965138a2486030dc41804321801a0c823afcc430ebd29762f48a5c98b313f462c4cd98a12336253ac36314e91fc618c87f0852718941494cad86d632b2517c5eb145d266e300899a98db1804636474f824a1d3a605c3171815294e5298838976703f45d94b8b81de2e2a576c8d915d9324e1858c92852708641494a7780da29da0f8c1f1049d274617d80db13a20d0a3aec6f10eb9357629685769ab7041c063870e9ab302f40ab474b8b5a12f421b84fd081e178426bc44109ad1c3e0d3815289e713f421b84bd0b5a17ac20785cb0e861d2c379870f123213cc22184d7020e011406381549aaf192c56f4a2980aa2dd45144d5592561d0a6a9c9a11a9f03cc111832c98fb146463e4d4d91261d0a63ec0050cbe193407a805518fa1c7c0914d4b8c9617f44e54d41852a0e1269fc42109cd30f608885031879241e4838136993332642714cad848632b269dc08100b6048c0ab4ced92ee2172659c977118d31fe2d685eb0b91224e2f7843708731bcc4858c7f09e502c6676812d1a7e353c449836f114a294c41c8d4111ca1f7c2bc8d470ada10e405887970cfd02c630083c3024a24046a68d4b042a089c3c480b11966192c6a98d3b0a4e2f9c2284d53844e08543c48cb30c9618041e18a0917ce11541378d5186aa318445640b185e2017c22a80b107d5353e0968d3f19da294c41c8d4111ca1f7c1b788a50af215b46a384390cfe1e5c4808d4d04420e461c888509a9710242108d4b11bd353630087df024a31cc6a68d4f064232cc3c44d4f8c96272c2eb88df0812352e06d899e99671f7c46c8a9b1a9609346594d4d8c0210944cd8be70bb5352e51383571a930c543c44d4792ee2322639c2f118e5351606d840f09ad350e1e1831106ad35064bb836f114a23242b68d4119b61d0c69e885105d6350c2bc868907d9350e66d87431a7a214417588d90fbe2a6c02f8d3304f5350611c8cea9a7f04b44344a278c02289a69dc6010ba52c2607d80e90ef5294e1b8886884c712a4286861b04c528063a98b08923b16ac320891d0bad25a659489688e6b2bc40328280863f0c4412683cd06ad098e2b68786825b25dc096425b98c20d62096cced0e6a34ec096825b09f21454529886284b71cd46768d3b025a208432f831f10c628042f385fd10ce186c12d8cb70ea2242c3a287631a06098c31c425b8c36097c12d89ab8c7226ac681431f8e6a33b469d812d10420c7c2f385fd10ce1504674825f19850c7e4f38cec825b0dc432f831f106e17f433884f90a2a15b40968832863f2db43a1831f1a0534ee416837110b9) (ReplayFast.packedGroup 6 0x4c0b98291112e05740348a27075e16ec6cc831705be27d40fa8a3304a62cc4506c3a11756219a4fac1730522003400389fb0026225c0ae80691b32362c1eb8611144e0ebc0fb80b48da3246436849518bee082c20b899c85ef0ad40fa82c505ed24161b1887e91732ae42ae46f981b61504284867d0f221e2c372872114e11a2e527837e8b9f2fcc42b836710a51376370890316a1136e32f8d4285db17dc5938b508567123c0c0411581b61ffa000c0df019e000408a4249874221b20b9c00d000e27ec0388249144d05464588d8c80d300343be82ed13e901761488069157e003400389fb144e194c02e8317124621a40a888b9116205ca0a8c05d001a0c5c491829106fa05740b6815082e70e84452415190d20e8453188a480d3092403482b302e6003400389fb0522366402e83171246136c15c82b50c2207dc0a883c30d12155c0c280c710722394434887f1a06241453a44db82e60034148805d11621a2a159c249001a1df417689b7058e31d42e741738492003403485cf033605cc560877c82e70c5c4918249001a001c4fd82911b3201740b98a15107105ce18b8923049201a42e7819b001a001c4fd82911b3201740b981ef8c3623920b9c15114c20fd2034c00d000e27ec14882491b320c5c49189b700d20ae415a861103ee299c0a8c3af025b363c6c580b58d021d5c3cb82df0e8a340c451405d825a019428a866f025a0194006831712460a4428a81730ca60dfc1248cc100ba0f9c00389fb1b320ebc6c081770742365c5d5405d801a001c4fd83171246019428a81730ca60a441bf8385033609246cc812d198213740fb84db057207bc05a82b3075e15dc366805d106a20dc4fb89511a0501760328515001a001c4fd8317124605cc329829106fe0e140cd82491b3204b466084db057207bc05a82b30aee1b340a8866f0d1a0f0c4df8d2900ba1f9c1b187e882a3019428a800d000e27ec18b892302e6194c148837f070a066c1248d99025a330426e81f709b60ae40f780b5056615dc36680450c220ebc0a883c30df126ee1218ce88df3362c0fb86810f3e1e5c369874504ce340c121887c8d9b155c2d042b39b1602b450641519b160ebc0a889bb05be09ac36686f9056629de1d088649377228442b88a3137627da0a8c3af15e636445fd40b580ca14540b983170522194c1bf824903de00341c2819b09b60ae4308812d1982001c4fd8d991246366c251840308ae179c5068a7702a22bcc05a4151875e2b5c0a88be697f7215c451886d181a28825f3cbe717f623843fd886510f616b468b811105f631025fdcbfb13ed2f9e41a856d17f928362518611075e26fc5f38a0d0aae315c6c08caf1b42365c16f8d929b4318fc6cfcaf50ec536765d5883689b714544db82c709b5366e201845289bb019428a81730cae0c5c148865306fe09241c2819b001a0ad451989b709b7024405580b30806114c0f7c4dd09b60612032c291062e0034032851103de195c329837f070a09240cd8d9b04221df41768a330121366e006800713f60a4418b80650a2207bc329837f049236640968d949b33086421f82ba9b2b14446b04d8190ae228c4138681137725445104065825a0c5c148800d000e27ec03280f10a3207bc329837f070a09240cd89bb159e0ae421f8d809b2336446ca4d9785be20826cac3a110ce214c4c888209b0314646b0c6070ce12bce64b83c30d192b3e0cd89b7058e0244055815893770924148800d0efa2b3c5274065801a001c4fd8065144e2afc3288717062e248c096829106fa3184329815d1b02365c2ad84b51b2a0d644dd47178432189c38b49bb93762bcc1d98d6095e72bcc15949bb90f60ecc4dd4d9786b232ba6cac3171246019455f829106fa194c006800713f6289c0ae8d81096a01c4169877d1b230b7c6c44d8194c222e40b683ea80cb09241488d81057607ac032800d136e173c0cd82c7116204b418b800f12d20f4a6c0c065001a09244db85cf03360b1c04882ed052222c4096800713f610fc34686070cd926ee46289bb11c10ace15983e29abf361c2fa88368b9f0a44006800713f6060444b855b002510fe312843e859f0bec53542b3836a3612032c2490522019403482b9056a173c30342498522003400389fb062e01c40368013137e16ec44b8675033628341e98a33059e0acc30740698522003400389fb062e08443be8ad500e2004c2dd8897146631d2032c291001a001c4fd806904221df456a807100ca004c124889718eb066c04844b591420a4e4bb8898816b0a4418b800d001e22d44b483cd03d62b540484069825a19b400380690522003434683e7137e01b405a82b9090a12d2096c31712460a44006800713f61934324865f02e60dfc1c285110a32145433383af0336293c1498c750259328641a882d10461f8c2b6843702223282096c12d0cb931d600389ef0efa02840324923842e24a2149c2190526275421fc627002504b66c3865f025a231447087fb10ca21ec088843e825b197c4bb87f310e604b463a465d906a05d64bb882c82e70a44006800713f60c5c0f78d810026289c2dd88970cea0ebc0cd865d0cbe15dc4918a4f02e6295c0fb82170efa05cc15c861102ea102432f8d8b1abe155c4b2816d0b461a1c6c84d9390462c2c3f14d9182ee17346c1caf50e85357e6c582b90c22)) (q (ReplayFast.packedGroup 6 0x197c37742f785da21845aa8981026a234427c85e70cbe124c460805105ee15b4424858b05b22d243a046ab8612197c58089fd166203e43ad81eb12d104d617688611302095c28d88c100a204d2249c2ed10c21db446889910fee0dcc44e836b10ee1bec460805104ae04d635588cd06122d5446085050f96124c04780850c0e1c4459786a305e60fd40d386ab119a0c2432f846d011e11bc23281d3102a035409a810706b6273412749918eda23441a78a43113a197c1b388768df71db4468849b093e146c53c866f0b4e235432f81a70b5a21dc37d836b132222723b6c76d10ee0dac3fb89771182264c2fe88d51467090c67549fb881e186c39284d293eb03bc198476d85da218432f866f06122d544bb88c10ddf14542fe8a4f1199130e31f876d0b150bde59889fd0b76266469b42ed87422274176837106c61fdc43b834f14ae2342176c3a1113a0bb43fb834f11a2295c1d0889d05da1fdc1a788d10dde0ebc43b89771182264c2f385fd11aa16b412185df0eb20fb436982d309850bb64fd89f510ee0bdc468851b05d90bde43b82f700a2230428a88cd0dcf044468f42f790ee044417d84f905ee090c46680db0dcd27d609286ef075e095c047808d13ea0c4c18a811d049e0d524fac257024a197c047808d06b227d41ab49fb9302049412b849d010a126c43b82fb195a04444608c410b5a23542fe89af88a226bc21280628ddf1bbc46889fb0fee28cc43b8a57944e14844c04a4f8c462352519cb0f03e9289e4bb88c0941b0b4c66f49fb8dde234409283a1113a095c4fd8877144e197c047808d09b627d44f649fb85f62c42377c3a1113a11b4237849b093e11941a787f713f6283443b8a6b02221ba437786dd147228cc460851b0b4e069c0e9881501a629d409988d5008a17f44d74a33874222741a787f70a0a014409d8139034e036c5558511119928361d0889d141a289e1ca888a941b11b4237846507860eac40a81d307dd27ee12b808f011a0be417e82fb0cc621dc26d83c30cbe0d644fac11d001e093a4edc6c50cfd26463fb834f8a3e0d3a4aac46d08de11941d38131102a2c042dd493d88a20094031490f94161ab245ac30b1905225e1158a8a8d1708741984633860635f2307c0fd13f916ee10b82290eb511ae2b689f717de16221a7c1d915550c1e236846f08ca0ea41d68861102a27f459889cd060d063e236846f08ca0eb40c7832b06522054183c02b16021d6a17bc5190a2a1fdc176ccad11810b16104836304cd0ace2d6843713b628ba129c49d010a126c28a8451135e108c03141f586c62a920c7c3a9139a2182084c30702120d0a096c5b9025902d60c78865016a21320c7cced031e05cc0bb418f85b605de4bb884682e7187469e85e9164d054662e89bf1a6904b610a8954816b34f43a387670bd2187416d863880d305dc1298068815f063c09b4069852205dc0068173016a22d423584a103ea0acc00389fb1b3201a4162800d0522001c4fd81731b3205dc45a8069016a0acc0a8805d08d612840fa812d075e2afc3288317001e07dc15d82f7127a123c2428083015602bc0c2810305da28520a8c15110410bb656381411422366c30342c59b16363c16982c50742219c30d89aa858b228c176885685670a440b98177025a0ebc55f8649062e0ad40f58356825b05cc1488177116a01a405a846b001a001c4fd8d99094207d40968253842e2cc2096c253025a184415c82d305662eac45142b38c362c7a129c1f7056a0b4c5198a0d158107d61e181f482ef02d4235800d000e27ec14881731b3205dc458877d05720ad455c861103ee085c25081f5075e26fc0e78185018e094c579887c84a7299c4338ce505f60c9457a86da83eb0a440b9800d11620ad40f58ce282ef02d4006800713f60a440b98d9902ee07d412989b7058a084403482bb02ba0aca162c00d03ea05cc00389fb052236640bb8a4e84a71df452741f582ee003400389fb052205cc6cc837d02ba01a44138823076628cc53182b482ef095c006829102e60c5c0bb8217056a2d8c12981f50ca21a2a129c2c504a505de006800713f60a440b98d99069e2b0416f81770412214c1d98baa869f173c006800713f60a440b98d99069e0ae4308860f05be16ea307c2571b16228c4368cc50b5a090c487434f8b9e003400389fb052205cc6cc82d3069e183c45182ed8c360bb2307c00d02e6001c4fd82911b32173c16985bb87420d3a05ac00d000e27ec14881730026289c2dd8675016a0ae430782c70c650d3e43388530c36264205ac1730522003400389fb0026225c0ae8069144e0ebc6cc89f5016a20dc41388b1056a07dc57940b582e60a4400680b5042e0ad445883170522003400389fb002616ec05a821703ea289c0b982b505a6225c0ae89f51b32228c52b8317069e281205ac1730522003400389fb0026225c0ae806913ea2f9c6cc8ac101692f9e006800713f60a440b98d991b152b060fb82b51162228c1048856816b1844006800713f6289c1d7829102e6366405a800d000e27ec009861102e60a4444b815d00d2289c1d78d9907862b046728af39b06340a560ca6710ce21f45828aa494cf360c66249f5801a001c4fd801302e60a4444b815d00d2289c6cc89f507ae293e5278a63842e363a527c3af05220ad4519c2d31b3927d6006800713f6) (ReplayFast.packedGroup 6 0x230a52bc0e10efd293e0fb82d304f9290e18d8ba907422202513c395111922161d0889e87130e2444248d591aa01046a149e9849a02424f2c17f0306065405181e093bb004400480130029109e2158427137f11d4008801308011bbe2ad86ee937b0c4c6a4456b8a8215aa4dbc03f00820d524dac8cd118126be51789bd12b526b6063840912a926460838239075e0d524adc50b1a89255629b84ea82a30c6400a404d809a0542034c04d00d124f60268a96887f013421f4931809a2b3a032c04d00c923e60268d9880bb013402e48d9809a34921aec04d06b923560268ce691a301344d648cd809a316a04cc04d013123060268b5a801301340044011809a0042458c04d14f922ae0268a9091530134530489d809a22c2445c04d1151004e026801290ef01345664861809a2a6a424c04d136d20c602689e88fef01344da47cb809a27923b6c04d137d024602680908eb7013447c471182f6061429881688df70e8437ac3a910811bbe07d842909d51b461d583a110151aae271802d09c916ee26d86628ad71c945de449f815a02cc141449b84c204ea237c31106b5116e18489de869f1d1469e433783962b2a042c223011d013646c846f113a021424d849f08b623443438d2f069e23043fb85050ad6197c43b811111261e1402688cd0a221a542cf85ff0a6e333c46a404d88de2274042845b11a234bc4608687069e1fdc282856b0cbe21dc08888930f0a1ae421b85ef11561f2c25e8c5917462cb439789390eaa1e6452e85dd0bc61a0446a85b3048e0cdc3af86c510c2013406d81388ad70214237889d08b6234469788c10d0e31145e088cd11aa186c24eca5d121a28ba22dc085093a126c4bb8b6b11821e5c301874508b6233428a84510812108446a861b0b5a17a42e3445b96d61e7439e87310f2e24044bb88c1010a126c25e84fb0a822f9426987f70812116a249c4a90bde15045ae446f810a2fd41d083a510c230744244085810a20c2236c43709dd119632f84638d1a2f02042c08511b10bde1218cb685e731841aa413583960faa046c56d143502160428877026a21840468253960a07d2046c2530ec61b24046813510c2021443b8363048617c423688d105f622ac3e583bd077e0bcc1a18c410dd616cc3cc867f0ad62bf431b863d0c3e359a179c3af113a021443b810705e604443fb42f388da234409a8861010a21dc1b182f303960fac169826918de0114460852102ad094e2368b6d11a1023609a83a110c1021617b846f08ca14dc179813510c2095c042849b011a094c460846311aa17dc10484930b76366c27580fb00c516ee2d6856d081232ac2e544638af21274042849b08c624f44ee425392ee11ba046c46f05ee023412b866904a6124e23784650a822332129c253144d11be09a886108de0232232c13510c2023423782f70fee15b428184650c6a256a232c4650c362352232c2f704ae1274042849b08ca11b4468897708c626bc460446d826a2184236808c88cb04d4430808d08ca11be468846d8d0e0e8444e446589f20bdc3fb813510c225dc4608515119a12f46788d7685ef1194290851f05ed119632f82f3026a218404683a1072a2274331868703960f0c18888d107d60b4c2328a0511a9119633884638bfa289a183c69308c50bce09a886108ca11b423783ab102908ce2638404826b04d444e8233074a2122119c13512aa227209ac13510ee095c59889fd00560bcc4248307073208cc33181eb09b50bce09a887713fa2cc4184808d0d0e234459785bb11aa266407585f70c3623345728bc2831f0c2c52c41358be2090c09a884905b218841cc86390cc61d8c185890b031e32dc46a41358486023434388d108da11bc232813506520cac59785bb11aa03ac0738ce9119a150c40a413588da11bc232830b061a0c3c44585bb07362eec198881506d62e2a047c0f306610236046889d011e04d2176cb3906b504d6232846d08de0e9c40a408f826a260409a808f11a2023444e82df09260bb443088770ada0ecc1ea87f701de25bc3374135811e2344046889d05be124c09a88770ada0ecc17987f707ab253437a89090de631da179c521144d04d61768861026a077607789fc826b0bb4430830916aa023c46886ef011e2344046889d0fee06d41768861061213e40ee88c0811f023444e82ed10c2126c24f8135039a1fdc04788c10a3619bc2cf864f02f20caa047c505011e069c0eec329065607dc0638930826b0bb4430808d113a126c24f8aab0b4a146c288851f118223343fb808f0a6e0ca419581f7018e30c43688bc6811f0c246568876811b0bb4430825708da023c042846f08ca04d404681dd102a074c6688b0107de0bcc2dd899507a9077635587f7026a21dc65686ab0fee077446680d5011a13fc09a88770936127c460851b0b4e167c0d3853718322f1a0eec08d0d561fdc09a88770936127c288859f0a6e32b41218ce9118229e446a408d8d561fdc09a887705da218412b808f011a02144688b3517d6233433189950616255c52c85bb03ba0bcc1fa46ab826a21dc176886109260d3c46889771182264c2f385fd11aa090c5dd8cb70cc61d644ca86d3133207dc13285bb05b2212209ac981026a1fdc1a7852105ef289c468413585da21844c0830916aa11b42378465024a04d446886ab102a1bbc0d682f68ddf))) (q (q (ReplayFast.packedGroup 6 0x2afc1d9852117c203bc19582f90616049c5928b4a96c72d8c4614be1876615b460884f917c22172608c3b317932c3c5524b9587662d8e2b68be096bb0e845a4c85315fb22d45fa4abf8a4229de4bb887294af20e451bc8a506ce21fa4edc9db114927e62c48c570b0d27ce0768a5693b7338c077833106560c2c5e4866304520e2c42849d985f60ecc21b85f3182127261178014936f090c21b85f317f6254e2b4872e923315b42a0880f887a27da3fbc15f1842194c062470787660ec4435469b876621fa32ac22f04361e220f8c28f03e1191e063865489af10941168abe8467018402a803d01ee0cb4109822504662cda253c0f702aa0cb46a7803f04262f3c20084e688cb13ec46f441b80c210843008456816b03d43c4406b816a197c0358a2a87a317741dbc5b30d890ed631188a2853713ec4a941f392ee20420dfc9190f39052e16f8a04820b197c51540b5914a0e84668886880d729dc648865f0a42146403588a1118a236c14d89c9016a28dc11c81051a4a2f32082c1f7044a23842d685eb081e276453240b594ee324432f806b11420a6c4e4851911b61484462843709f2219405a80c70296345c0df85ef071223840f983b5020907ce66b802b005a08e414285db0bc60b4c30881f2816b324428c806b11b629dc450829b0a42231427c80b5103203741c4846511c10ed618a835b06b208e41d78cba871312f420784d714b906fe25e85ff037e23843a8840f0d350a6e29088c5086e146446d87d5116613e40838117028e159439789390eaa1da43cc81bf05360b4c2f785dd0c7a16cc25584a5076a276a14dc9ef05060a1400a8239044e299447041bf8bfe297447040b59922146403588db097a148446287d70cbe29dc0e481bf000a0c545ae835b06b2053c11c824d04ee09bc04883cf02b6223c06282fd0cae2b7c47085ad016a29920dfca771922197c4e4851900d6236c25e8521118a00544f98055111e06fc17e85ff11c216b40a0ca5d016b1d54323406b9922148453b806b096a15b4184832b0cbe146427c80e301de03cc0a0891f13920ebc3d38c270ef101ae64885190a42197c53b84f900d605044e480b510ae226444f856d053610dc0ef880a816b146429084f9016a0a6e07680e1073901ae6488521096a324403583d0816b0e243fb406b816a324428c852114ee31742b681450232045c01f81070a42197c27c84bd14361cac379893912021cdc3cc8b4b0cc60c4418f80910126203c14d89f712ee1f1c45f876b076e005c0358707030a14dc31184a70836134a407c4f9020e15b450d89390f32203a05acc910a4202d425a41df81ba31520dfc14f03922d240df8cab136d02d66488a77016a077c1e8c5190a4213e41e887f790ba218c40281498ada05221e8c5190a4213e41c4cb9518b9077e32f831506b20d6c126800b000a146429081c9195e02440a783cf02b609bc13b80c50cae12ec56f81270a42077c17e8cec83bf13e42b68b4b0f2e1e7436387310b5a13bc21b88c6816b29dc648865f1392146427c838903be015405a41df8ef61e9c57e8778816b0e2453b8c910cbe053c05a81df06b20be4093851909f2118c4fc85ad16961e5c36384bd10c60e7c40b41df832e077c1e840b594ee053c1c48c910cbe272428c84f906222ca41ac87f7075e212405180b50f4e1de4216c56d184d02d628c852109f22d8c01882850bfe10b44fc848b057a02d25b1c5190a4213e4113821f016a27e64338b6311b90e2653b8c910cbe27244f98388873b25dc3b5438987120e74001805519be0b9410f824d04f527ce0e4831113e627e41e78b290121324664888e29a6b084c11180149a4b038c07980149a2f03b468b4caf839232ba68bc0e10029324664888a499cf084c111877e99cb084c11187a699c727a44524cdf80aa03b40e4814f195f06fc04849f9839227e44db47cf880a1f3a0e4c05b0392053a4f4c3a110d126de4db89e906a932ae188834707a20b1c1414a77995629dc6578cdf19c52cee48f8b3b146d31362d6840f189a172a66fc65f166227f407180f30282337c00a4ce391c632be53b8caf1921052621b81af0a8605245fd4caf8cbe0c241c7832b0652198c0a08cdf1665309e0d78c26992329dc6578c9111bd337e0f58a3699a30e9c0ee881c995f29dc18484f903ba1f4c40e4a7794ee32ae4528521096929de53b83a110d214846764b33862211bc5998358990b207428c8816972b25dc5ca4c7586220dfc1ab82c9859207c262ec9771185316e2f98aa298af02740dc4c41886e2042388c711033605ea60cc2290029245e2a180dd122d3036076877a97f715b46424bf3806e00ec2b24bef80de1e9a5adc0f116b52f9e1d083a510750e761ce8855071620ea1c4c3890ef5246e07180f30f111f4e2b684bd12361f4a5cacafd10212d8e40d8afd8ada2bf221ec4bd0f2e1e74480873108792d760a28b4896b7038407687a695fb12f457e4b4983921fda59cc21304461e22593c32d04462cda588c5530ab62c5a567c9a906562b3c1944afd81ba1f4a579c02d0bad2a5e0048013152d288e2158a22959f00ac3c44acd88562b1e11685d8958307540e28090957f03b45ca4aab844e08543c44a9b8c4e18945764a9780221e52548c0090022004c3bb4a7d8aa6109a533c0ed14c703843c441df8106077a530c4fb0a02) (ReplayFast.packedGroup 6 0xf8a23dc47b08fe173224fc5fd0bb617542128b98810b194c33b867513b101ae079822f06610076035801d093e0212253c65906590e36003838c893f01ac1d088a0810b21944d48085133200521c6c5ff145101ae253838d003a01ac2b88403093e12d22b8c8a5094f0e3400e84a701ee172c4b7868d1225129e1c689e9003a100c03583a7093e146434681f3122619cc078864d18fa17fc59b423381ee08cc25384c7065a0894593449f8a320e7e030860314fe116420e849e871b0e3400e839f011e218a21ec68d0ebd0e7e442838d89f600741cf838d0a8210f434689f0887b15b421e8898871b13ec1d3801d073e0e842a0806b071a1c7c1d989310ada12f448c89f712f62fd44768797034e3074480885d14f601842b84931900a26a404289990ef123b65fa88b517cd1c7e00e806b0e3e0e84429471f935202144cc8782871b0e9c29084f9071a2d741d9871f074224645fa8c1d10b91c7e1d9852109f224641d28846873f0074452839f11e60e84476439f873e1c7a479c3a510a123b6434821d066203bc40e449f8972020c0598d05093d1d2606f8c22811f26a44cc87a719ca023a38fc8690b9726a448d833106560c3c59c45c18472293a0aac71f02460552297c2e51ac9007600e88a1106a01ac244c87b03570d9c1d985c082932e945808c19066101960bd817f00e20aac0b2855c80bb186c2fb867d0e921a7200ec05d003a23cc413806b10da0524032885701ee23b427284e7091210240d588a30bda16b429789f70f2e1d142e58a2b03ee259a297c3af0772220445a830b0a5e15820d5c0f711da1efc5118cb51502086c4208c3f0efd019602e882700d621b400e88f3029230044988bc9075e0ee4440895509ce10240d588a31446228c27284e708421bec368806511621dfa4aac0f10da124c6035886d17920ee444083af0f7e1bec34283ab101506ae10485ed0b5a172c3a185ed121606aa488c9c106321dfa479c05d114923b63268a2a8fa70e9c400405d803a0e8402e83a7100a0a6e07b8b2480bb052414d83a100d600745a483b3074a0174377c38f024d017645a883b13ee1e5c48a805d0f6603c437784e509ce14dc2ad8553162219f433a82950c22135c200806f005e0aea377c05d01e2196c32984c5098e1a1420286ef00de002414a8385126223ec15a8611005e255433e468580ba196c32984c5098e10141bf86ef052a00220b3c37f02ce0e1214dc3a110d22bf41d3881c836f0e3c41f401d836e01ac436801d0772220444f81250536215c45a87d310150a6e2a0886d077a0efc41387bd112a226c600856d09f6336c14d442d884a176a14dc7370e3a1b6c2c389f9095a10b403e401d803a06dc44f882702920a6c2b6806b10da13ec2a184b513ee1e743cd873d0eaa0bdc45185fd0d090a6e00e81b7104e0524405829b10ae03bc1988b011906193c18686710efe179c114822f10822e4c45186eb8c3a1d5a14dc56d00d630040db8827053621b20dbc06b036e208c375856d10660ecc5d78c26901f07dc66246eb836e20041d08afd10411a1625e858709461a143cb879d12021cc42698a9917f5033e0678b18836f0e9c0db41678336059a31dc0f316f5171610b87788b8317c43408b05129218ea2c5c319122106de2b681b707661a143cf879b0de21d5447944d78632057c6a0801085372a943758c94836f0074035880700d609241c78853116a049a00ec01d114906ae1218a168173090c319401d907200740358a3713b60ecc14d88de803b207441c89e901de276c0358a3711be0ecc26b88d7117623942b684fb097a15044fb897b0f3e1e5c3ce81ab036e0f8437886d3120224543988a7b09a619f447680b9003a17142e0823f04c9135e1c783a50cc6225c42843a3871e0e943318851151601a41148788871735ec33141df934200bc22b41af80ae135a0a4c1490a32238c0a48519114a052428c883900d6052428c85170716132c642887f146e232427c81af076615b416f89630b1505261c5806b0292228440c81df10f6236c1cf8865106a148446283670766090c2f983a311c21d2c53280c70eb20cac37882f914610e8e1b38bbb111e0e8c55f884c83bf238c0a4c38b09f201ac0a4886d113e202c4528521113215b40ef885715de15b42a1880e95df0ee444087d386160eb4194832b10821bf611480e30d27085c3bf41df9132227c21b81de885b037453884d509821a4a0a4c38b09f201ac0a48823106620041d9842c82930e2c035814916950a6e0d7856d15f20a6a1c6c4f9100e321440883b31231052629084f9071a0d9c43c8807029221ca1c6c52109f22e541c683b314ed0e365f08b63071a1bf439e8aee871b06bc1c683e3024e0e7c6cb830b0fa52f860d788790a8615b42c48af98e821bfc57c4b958a4213e44038b9510212d2e1c584f913b60ecc46f842d10392afe1858b2e93b701ac43f438b87161464452838b13b60e3c0c7866293b714644f449d9884e13a24dbc02908610e2e03589b71142276c29089d9071621924ecc8c510f620d41b389d893b726dc471438b81de0cc4580832b06160c344478015071608a442649b789f2276c29089b7113e2ffc44c49b780d626dc4ed85210cba0d9c53b49b793b614844db865c887b10f433f49b793b614840358abf10da226444f84f9136d2c966bd8bf4957f)) (q (ReplayFast.packedGroup 6 0xdcc41c836f10d20da443f8c1b10a20c244ef82db11ca18742f489ab085e1272062c11b02b6031219dc33b051a0dcc1eb836913b6172c1888c2a8b970f5c146833b06de04941b9882102562174285836913b6197c21b81e904720d5c1ad83af020e1a0449d856483d3217421b85ef03d21b0465d43d9886e32ea1b3ccd70e6907860f0835686770a341eb837306d21bbc4ed43078866114a146c28d060e0d9c19d85cb11d221fa1b0cb7519a90cee1ec828d060e0d9c30c80650a3e0f5c3a585ff177219cc508864d08060cec1b0806114fe116421284b30b3a165c2c8815702b200fc56b80bd0246270c29a808b025a27bc21f82f486770f6414683d70bde13f421b833b04930924429474b8e9627921b0c87306c221724f2c86706c221f230cc06512a618624b1c6031852018432784031aa5254e28f86f799ee2ee2252c4a50d8918663a583a7074a1bda1b3c307051a0f643f487ff02561fcc2f784fd086e0cee3408cbb0f3a0cec3988564860f0a341ec83d712a60d9c1838a5686cf30042e78820860f019428f830706ce186432783a71906258a30cc6710bfa1d2c30c436790e60d9c4164963900e0d9c400461990fa0d9c41b43078bde13f425e84370d022bd465d879d0f362cb43b180390e621d5424c85650c320cec183882292a72b8c3f445b180b60562146c5b1051a27a2483ca6310390a362d8806509360a343eb83d90e962c7a1efc0e118190a362d8828d0cbe019424d851f07b20f5c1ef89070ce217f45c6885c920f241c1b6874b106d241e3a5886687bf16c414680650936147c32f86710bce0f646c4836d0f62216425e84fd086e0f7c0278cbd165a187c30a86c48fef08a410b87888fa703bc3e947d78cbe147c5dc4793932a266432a412f8bda04ba2d8c5b119a2126a3a5c5e90c360f7a37bc81b109e08744fa43df87be1d5a377c3090d5d1bae3ce873108d90c1e16f84fd086e11b42b98cbd060d16c61ec849b0b62019428f89e70bce0f7c3ab8621074e04c40ee8bd9103518661fd83ff0bb911b625e84fd08d916c632f830907be281224ec2db0dd5126e45c8d848913187424e4307886e17bc14e863d0c72177423c84ab0b6625aa155c5eb0e950a3641c836d10d107a60b2885c83c3041c11c85ef02cb13f421b89530ac904be1028306821b2ce441c40b79002088c3bc408d811a087410982230ee5023640f8229042e1dd2032c08d00ca20d41eb84cb037e21946968962810706c43564065811a238c046806507ae132c0df886503ee2cc424440658dde0e941eb84cb037e0234432830b003a1fec50b896302d61f5c4268069174a27f4197887b045200540af8065034e044408681210a6e020c05b412182be279469880c500e2194c26484d6821b0f5c00e84cb15c902de1b98907026e126c09786b88107132c04687d707ae00744b1884d037e21940b58069174a0c2c1978229002a057c03281a715ca0f5c00e808d0ff603641b98a170996258c4268069037e2194185816b174a0cbc114889711c227f4090808307c61bdc48a8cce81072134034801502be02dc43d837507ae00743fd837311661f543eb88cf05a60b5416e810d122a19f430c81e9030e0f4c04182cb03c205940bf41e98faa233c35681e90daa0a32086c6e909361e4c08686ac82430f5c00e808d0996258c03481bf10ca0c2c0b58ba5065e08a400a815f13fa1fdc1be82ab02f60654090449b8dd21aec24d834483d322cc3ea88cf0d5a08fc56887930e0216c40f486ec942f0f5c26581bf011a21941d8888f06160ecc43d83af11c62cc432f891f13fa0d5c01580bd03d600524a6c9950cc510be1d8866306162bea014c029085d118e32f83d708c524ce581881c91e72144499881c8d5f0e941d38b250d5e2fd2046c3d7099625341eb84cb11e606fc0468a1d0a821ce44808b25018e2f1a4a6c8f3037e023400e88b9874e1f841d28bf5164a285c3f2416582ca22e2046c94d003a1f9c1d881270766214c188865f075e14241ac8107143a1cdc379808c943b15b4646494d8a8200743f381b50a1235ca499c069160523ce0df88691266253450e829f11e528761d88851183a198a50bc069171525361d283a7071e2144331881d00d22c0c44b88e50a82186c5c74933837e21a449983a510720e9c42883b310fe0c241d88663103a01a45818a5111ca0f6c2fb8cc2926700743ff883905be24cc4a649f98aca2cfc09c4907920e0f8a4edc74f10451abe4b789a9183a1abc194496f9002207c03480e701f21dd2357c02b17a90a2614486ae91cf26a4198832b0446087418787728f271c04575468d86122b3a328ca1d027514962fb83078c3a26aa0dfc3a1003a1fb4450889f11ce06fc1d781f714861b4434688a5060e209c2928d011145149644f87bf11421fb42ff8bdd0c2217544ea86510cd6308429243078a821ef444a889b17ba185430f8cf10a12036c18341bf83ee150428480db114a163430886150c3e1e4c30d8827114617fc2ed84090d0206fc26c47938a12036c3de889511361e4c183c5391aea0c1a2c6c5410b1a19f2473c01d114215043f680db0a1225bc2b888e693b30b0c2ef47938f261c724b7c7ed063602c2292c49f0a49258e1d3881892ab242416749318dca29ca48cc41509b123b64bb87f28e3f16dc2ea45718dba35a223fc13d1902) (ReplayFast.packedGroup 6 0xe9c40b4205840a0f860418863074a212c60e8bf4840b00741f0808303ee218c46e8833040a212c1c783a7111a205c545806917650f862bc808310c6232c45788c311ba20cc1f0861b18621b24365894f0e8a2454309899d074a19f420683a71096153440b852917e21a0c1d98878816b039405a49c38bde17724c7c02f080118f60ad88de8937194c33a8677084e138a0a5c90b0ea61d8c3cc86390c7a19fc30a861f09561b1200ec14b0936263c1d0801c936f0ec40be401d87ae00741d2883b18560e9c40281cd01e2155c26b41ab8356214a4c7c3a1131d26ae0d58832931f052c4b7c15b10c5259e28f801c83e30c441ac8c6103e1258e07480fb0f29254e09088b98ab6154c0d8429b977208944b3414b91720a6c0ad88b90296254c047883292a706ac43c494981fe03ac3ca4947807600e42f0449d893a1fda1bbc15f06ee040c0158ad492470dcc1b78820922f043419847d796022b3a39ac00900262e1238bcaf315bd185e1b28b0a825f0b6409745eb8bd631321c6c22707190a1e30b82868d4313ec48b469b89f62fea345c50318d50f561b483d48ca317a44d5438989fa0e22317c3bd160d171629089628b5f0ffc2d742b38bd60aca2dec2271991166e0018cde818b0c5406244d19796276a253c51718f111fe0ea8d2088f316e438b43e18876357a1eec30d12450f663438d6a876312344db430586122e6a172c6390c7a11e4257424985ca02420adc3a117ea0e94041885110d20e9c124815a84bb1a042d68b60849323cc345415b8742056a0eec3a703b9078611586a083bb21a4428866311e6225a0adc15b0106077441c8083035621fa0eec083074a21a45f4885082b707746c5808311ca020c41c861b0b5a056c16f8bab0c7226ac1ee87630ede1d9448586a30e8a245412e8cb683bb078404188e503ba1a6c5d541e18106052c43441dd85be20e20a5c309074e0e9445c89fd03ba266419480f30b8a200a041c3a100ca052c12481e1076217fc0ad840307b213fc1f0894910b21ec442f885310ba044428d86810f3e1e7437f86a30de21cc453583450d6e0c14123857301061e7c351811109fe11fc65c813882630894098447f8f2e24044cf43e187620ecc4298873044a275c64f43d988060ec42ff83d907660f843f3885d0a3e27c464f806114fe1a04508864d08b2107c212879f0b22165c2ce86f102ae05641d2810715ae02f441d8947068a14d43bd8221024e08e43178b1687c3254c45c43d98fd2254c42943b18b7a06a442e898f026107a62ea8adf0c4e189400441e183c2049421d8249029607a41d883e106ce08e41ec43e190a6316449d868086cf17fc112873506ce129c51243d98bde0f621d8c3b30e0e214c60e8d1c83d3052c12481e100ca310c2ff89e70b26166c32f812508760e3c093831108b62f9c1d381e9100a08e45a284d683c3052c21d82490bfe019426581e1086e0ec428f89531772214c32585ef076632ec1d28239107628941108ade876322e43f341e182960924032865f0fae1f9c11283090bde078421b8cbb168e2f320f0c65f075e0ec4093831103c20d62041ca0b010619443564249929230ac4a48249163d06a628d89ea810706a404142498492186c0a5815b0bd216b44ac8bab0d020f843cf87970f361bfc3518745122a1d5468185c70cfa32dc0fb84d1099e08e423f495987420ecc1ed88530cbe0c4450242498296092403243df89fa2922124c3a1074e2f9c3f388050a3e01a40e683df02b2135c02a82490ef525260a58bf50616095c357490f874a213a474c681129229723e9c4bd12551d2e48481270222251a377c4bd092e126459646c19002207c350896f011a092435fcd3100e206c20f8c31106ae31d41be867503e2307a350c96f15150a36185881b109e01a46798a8b04520a343bb469f87f20ffc2e34619966227f411482171a1d172e18586ae89af01a40c2817f00de057c3bd449d82be09240bf442f80a209a2146c00b051909762e3867d04ba133c268813c85b72e0c4ac8b86851b057c1248d3102fe01c403687cb0cee06c2124c5510ab206c626b86750021052e0a583a5074e20045bb8d888297052c0d881bb87ae06ac12441b185be06ac2f883a5107a06c443e822b026106c630d89ab03ee04c20a5c14b0dde36220a5c14b071e049c18882df0cbe056c0328a05074e0e940dd828d05b6327c1d085f1074a0c4416f87b110b2217c41d80691666041c42e850b00a210bc09d86810f3e1bfc36983e304d207940d481b10482243a09dc3af07ba0d5c350813a885f142c02881390d721afc4a7869f17621a0216dc3a707422012146c2df051906ee5ce881b109e01a467989fc8297052c6c482db0296197c0ad80650af20b7c2f8838f024e0c442178d850a3e19c42fe83a1074e1ec442f885d100a12f40f484fd086e013c0e6823904822cb40a983570ae6041c1d781bb0872322a217c38f024e052c5f383a1074e1f9c402806907bd0b6e0a58d890296197c16f838f024e0a361888a05163d015e02b8a9c829727f4032828d02962f8c3f980ef074e20420a5c2db0612197c0a580ef01e6038c2178357075e0b7c5d583a7103510be1d38131067707ac3bc42db8fa61f8a146c06508760a3445c80ef01e6038c4e683a70ef10a36184865f1ac2147c3f1814b82961ff20adc33b051a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x228a26bc78f0e7a019224ec0eb19cd107648589090be2090c493440d81d21dfa1f1c1ad00c90d86012836087c308bc10d8404836f06dc4208399110104760ca811c806301bc0188ac9052a0ad21eec4e714fa13921e7c6250e3d0f3630d88dc84932bc4124827c87671ccc39786f10eaa0d0c32185e4874b156c2a989dc841b083463f43a186162c044f28a5919c90e3e2d68c3886d3083c386434181f22f52051c183014605fa19fc709088507960f282690482301a06ac0d516e50c864348839103a0c243eb42d591c2231435a883484c314fc48c418b88ea062a0f3c4bf09a9062e0088734815f062c05741dd94161c040ee86c683c32a6c42841dd83ce0d0a0dfc6751a8106de1d281b68053123401441bb80d220f20dac53d0d2d06a600580030f29041619f8341048e091451640658a06250200ec01d13d200741d2885100ca2fd4041c30b12ae1fdc19440658c7a00760328083035200740928105025606ec0da81bf0742135a0dfc4e110c906ee04181b5020a0e840f08bf4836b019428a810504ae255c614864f06520e9404640838352020c43c83b3003a049408281b5037e2b944d48ce117662c920dac1a9010621e4082825700ca007428d861707c230a432786ae8353020c03281050cbe330400e8125064206a40df840d13f9008628a85fd0041048635584e3083a26fa082c3d7003a019409081b5037e145449183a110ca041426b40638a2a17f420180218842115c22880ad00c6008c0108c04836b04840da81bb1b1106d60da80650a3604841d08bf5074e2f9c3d9880504c201a41e783cd12ca02443ad84c5096615dc36641b582420e844b7412187ae019432e851505aa041400e849d003a04941c783a5074e198c09083b308de0f8c40c4121861604941eb887b107a201c0da85030ada03f40ee83dd04521e0c09085371a1a22c216ac01d024a019430c83690cba145400e838f074a0e9c33182d50766044449f87ab103e2004360855707ba13141b9465d8cba020c4d588788cbb007409286198cbe2cc418489fd0bf32d140f585cb8b96093a206cbb30819172e32f8309168a022c1668b43123d06fe1eb81bf07c1138630b887a89a317f44f3449d87ae04141b4425d8bd20972231cc29044a352a1edc65f17da0f6a21eccad100d0e8e32585d283bb0c2c4944131995a20e2032c13103ba019216fc0ff01d61e220eec38f07420e940ee413b8cea2702032c13102760b7c1d283a700ca214440e88df074221a410e80fd14da0e8a16fc131107204c400e88e50276238c16f88c883570c244ab8ace82772fd4098801d027621fc30b83a510d20c2c1d388f3065504ee098815b11be27a41d2885106221f7c1d3813b103a23cc1e689290eb6127209dc311074a0e9c428881d11e62ad46b18aed151615640388d310fed04c609d801d026206ac5fa83d708c61d3c26883a1087a135e42983b308df15b423789f689a321ec30b8865098708944ca43db8bfe279c1128bcd09c203fc07584070bad0f5607f80eb002906ae09883d5027600745fa81ab098604941ed8ca109360da42b689f70f3e1e74378873118ee29da0d5c65d074206aa261c5050a0623120d5c4c3074e06ac62d885c835706ac0f944c3874e130a24dc8c5195a21ea1edc3b3104621cc62d887a85bb16cc2ee41ab86222962098c3a107aa144409d801d07ae06ac2ff89e70e9e04c4331870705ba214c5828af685bb144437b4131826207861d38be707b620120d5cbf507aa04ec00e849b074a0e9c0f081ab1b11078628882d505ba32b40f0881e86d30f5c1b484d089370f54288813b074a0e9c5ce87b317ce126c4028a070aae1d6c0348b0909ad126e33a86770936155458b44c390ca20645808b31139a27221eac13b17ea0e840ad8863074a2afc4254373943a1392146c0fb0309098634283d4840b03a407d801482770e8409d8867003a08141308837118e141409283d7086e0a3443e8c9b1a2a0444340879f0f3a1bc43988c6714d50a363ed865f06122fb44878c1d065603fc075867884c3231c00e837300a20e3c1d283a70cc6213c146861911c2276c43e413b871e198c09d826088df2c3c49d8c7687b701a43d985110aae259426386850ef603ec10f806f09ae060c4248aba84c3172c42e895911d104ee1c78663040a007409d826087ab01a44b2433b8d563422130c26110ba32b4429426186e60e9c092833b07b60f8c2b682df10e60ecc08889db161e0f54130834485bf15b40da850505bd0f8e185892901fa0f5c4ff80690452254c00a43db86e6201c408881900a2276a19dc3a7074a144416a8cad05bb0c2c3e48847102201a44948a1717f10b561858a59100d04ee1c786630622197c00e83a7040a049444289d70676216442f885d00a217e4281856d036a0c441b9813b13ee25ec345879f0f2e19ec08386ff0da61d1423783e303fa08e416a82dd04ce082c603413b86e60ebc1ed8359020e04ea16fc5f90c360b7c25484c28677197c1d38b25166229644ab896901fe0cea4b2c55712ca287627186ab01d2100250bc4c7045210124ebc8650c1e2062442c65f04ae3652102c3d7040a020c44246178766185a1f0c08310c508161f0801d040a020c43188c310660e9442589d710f2236c028837313b527961988329061a2eca4edc3b302221a2a4ebcbf1081b) (ReplayFast.packedGroup 6 0xe0068003001601043ef80330c060e8a019c00d0006002c01f8015073a00cc0d4803f00fe12e43ef8043007a148422c4033801a000c005803f002a010401e87df035201fc25c835f0112021c02187c30f9a00cc3ca89770ed604ac22c851503ba2632020c00d0016000c01f8015060e15b43ef80410ed614541af877500fe010c01e82430f8219fc2fe879b0eee10c63aa8cb6860f000c006800b0eea0e8c03f8089010e26340068003001600fc00a87df06be1f0c3e68033060e14843ca836b03b90c1e0d4803f00fe12e43ef8043007a000c3e085fd060d0e8e3b58041801a000c0058759007f1f7c0068003001600fc28d851f0ed61e5402089c90ee901063ef800d0016000c01f851f0f2a01fc04480870a22263400e877f0d0e146c3b584bd09f20d7c3e680410ef60d9406d801912b61ddc5e085ff18b2355c39981f7126100fe00680030016276c01f87df03520034001800b1a5e1a1c34a876b0bfe1ddc21887a3188a2a1c52e861b0a6e2a3a01fc00d0016000c3ef803f007a275c4e287950eea0e8c4e4876a88a7181c33943a393ae000c006800b0eea114c1d1877688a71f7c4eb868714f10e8e1af800d0016000c3ef803f007a27143ca836b0c6506a622987c909020e8c3ef835f0f9a0034001800b0a0e13e428f851103521e9c00e87bf0d0e265c3d580410f660d9406d801907be1f6c31383a90f5d265e00684810fbe147c0d4845313921f22283c00d0006002c4ed808708d212041d18485091e1f7c34385770b3d114e24083a3090a122c3ef8043007a146c22944818746121424587df06be010c01e800d0006002c00a84810f92115430185fd0f5628cc3ed44b18a0e15044fd43a3801a000c00583a3002a12c43d587df06be01fc021803d0f861f3401989970f92180c3e085150a421e9c0d4812b03b9265e1d18481801a000c0058758874712c43d5800d0006002c1d189db0fbe14442aa8469010e1a1c3378577150e12042cf43a38fbe0d7c3e6800d0006002c3d384bd0f4613e428d851f0f9206a400e87bf0d0e01043d9836501b600641ef8a410fb610245e085ff0745010600e87bf06be04443e487df008200f43af89970fb61ebc30e89839a9a28ba3d1c00d0016000c3d387df06be00f401f801d0f7e2714697869503521f242ff87db15b233d406380db03ee0cc43d944b1801a000c00589db09620d7c3ef803d001a000c01f800b048627a43d189c5130600543e485fd19d61f6a4f4c7df06be0dac31987db0bfa32b43e449c9995a0d7a258c35f001a12c43e489c913071f7c01e800d000600fc00589c50eb325dc00a44b180861f7c1af803d000600fc25887db0c660d8c1b587b30f46260c29089a08c670d7c1218cb70ea21d143ac86f1000618cc6818a2103ee1ecc649832889630d7c02182430be200f400680030016107c2e984550b5612c42ef8c5f0029272665681a88a7b14f40f34487890e12da3dbc0d718450d7e3db89c906bd275e006800b0006276a1afc35f13ae0e543d949d78f6e000c1828b2886bf1edc044808700fe01040068003007e002c549831113ae0d7c1e189db803a1dfa4ebc7b71393197c3ef49c191620fbc178876c873f100c1cf49bf812a11124d8c3c306220dfa31fc4ad05c218fa4d5c4db13da0f0c18888770592045c0e5876092f7087c297436980fa0da44b54145958205144d9441b8a2e106a1b4c3690c2525be1fa83ef05de1db24b4cbbf0e4233624b2c3c313a5255619289550db5256645c817e92a70f0c09a494181321a2c147816f057124fe28c86729277194c1bf49278a7619f2491c02f0ba2113459b471786620ca432c8716923f0dac237491987ea0fbc1e5893c8e771c8439d428d80de0a32487c68b030123f621f8b968e4f0c341098928885b290c37d806913e610b2353c677162510b6034818502fe01bc0af877e859f180421642c38a6623f200cc11101b60bec38e872712121bcc37286a3059e0d0c2b28325027204dc05782c31362006404a84370d4d0bf617e892a8bc3090c2f885e091630fd41f681d50ed922166238c4e8dfb2cdc27380050df90e7e28c89eb073d047e05e811e88eb196c0c5401395620e6c402401188ea004c00480110802101427148498482178a3f8c2e104d11f5e313862516250806100826481a7034c61e442f8be610ba3adc5ad0bda33e45a8473b8e7601923a7cb4d07bd1036206880a8e6b0ebc23746ad832e1c420eec5410ada12f4237811118061adc1df83bd03661ccc39586ad0de224045de80d903b91c7e3a78bcb104d08c6195823106511c364368b1517d61d3c413470794be19f237fccad10d91bf601281548d271bfc4cc86fd11020e6c40589f504521a4a37fc841075a06dc45a880a8dfb0c2c19586fd06511bde03487e48deb15b427a46cd80d201c4036806f0eda1f3c3f886c19ac622aa357c2cd04f51a5e14a889d05711a2e04c828f19f919ee2ff8aae8cbb17f452645cb8612197c2e58b4485330a641bf463d8d02064433f4617962a21b22f2c60d0c5912d628a8511096908c6118849d10ae1bd424e8857005608443bf80e90da114fe088841c846308c424e885700561b4437d80e904321dfa118c49d10ae00ac11882350a4a01a452145258da2215a270c643169d12760fb849d005603ac3bf821b042e21044138b930a4a)) (q (ReplayFast.packedGroup 6 0x17fc45f85e7071e234a0c3c7f50222126424b882f04860ecc1a184f70dda19043aa85e082b7007444d415192ee005208ec499092e125402885f3088a1c24379890b09de190424b85dc815f01a4342837281471d0c3a3894f0ece0f0204cc65f0e1902160578d1080871a0433f83bd0d8900fe2108517007d005600a81f8806314dc5544015803a2284051868b0d4a0c6c1d583951032223c03482050086021424d83770062054411a801506da04743ef403189360a340e080990f4600c4147885b127613a2042c6a5072a223c1d588190146007445083a5052a19d44d8887b0a6e1a2c41a804313762382021c0a30d4a010c1d288b9052a189423381a9056d010e05186a500d208143668085030a010c116811c82931414651411d838202642008d6481471f6c44788db0d4a056c450811d1056206436085d1014605243d183ea82930a940d440a38fb6223c46d815b114220ac40c811d05ca20ac40c86a50fb6223c03488db02b6228436083e903520a9c200815d02f6345c3fd80c7030e0b4c2e888e302922194051868b106a233c45987d50be20b2426d887b05f618bc12186cf040e07ec134411d91c605244328d2711b6056c45087db111e1a9408e82a9035104763ed888f023a0c4443d86a502a201bc46d815b114205ac36085d111c60524432868b106a0fac2838a13051e1fec15a81f70f8504763ed888f11b6056c450816b0d4a1b042e8806911c60524432868b06da2acc6b18aa713ba126c3b68627091612141f5850702be2384509828f002a1fec15a837f00460b54324811d0cd2366a08ec8e30292219446d87fb01b6056c45087db111e1a2c41a867108aa13e421a811d13da21ec53a81110e521b6a2e8c6a507ca17421b6c6a500e20db2172c6a5057a28f4037815106d909a6172804b04d21b2420e8cdb020e159c0d242e58be2056c34c81bd145a1c6c20e86b90ec6291417246c18f5e070404c8401078a0fb21b6c6a500d201bc036801500821b02051c8e302922194345883506e21fec1b680a31426349a051c8e30d1620d40a4886506c621ec1b688a106e21fec35280890145050e33c824d028626ca415c3ab03f11a2e34581f8832b06540c989d28d17349c352801d11420bac0b587db111e1a2c2e883ea8d171a9403480990d16057c0b7897b00291f7e0af89588fb70e540fc40a3872a223a021c6a500d2054400a815f1172028c021817e8f9f0a5431282ba8d4b1a940fcc8650292238a03ec1f904d2012c03e4357849e0d5a3b8c601146916c60ea85b08e4b0c244d9847f0cf2021c542814e8e4716b46aa8c7e8d67100c20d46a5875221321cec5b90739174640c8041039e0ebc03683770a6e17440bd88fb0c222e3a2e8c3770a6e20640348041078621ec1d78ba51a2e21943fd82fb06ca174435986110cfa1a943c245d186ca0bec06381f712a90dde40c804100da01a40e781850eda2e9468b820506ed126e0d48401054e05743b6442b881e1dc20a4c1490ff610ac194833101e61f6a215c1490ff6266421587db002a320c4d28d0a885705243fd80f304520cac426830b0732049a1eac99901ee146419583310cb60c343ac84e6853717c431082d90ead05261ea814911c2273414d887b06d62eec331830b132a0cac67d8b888537052447089cd07aa095c32f89fd16622cec01580bd0029052614d88db07aa10ac42681491032152c24d8b31137621ea24dc29b11b610ac42681491032152c0fb89ce829326940b58148885704bc1ea43db8c360d9a1eac83507aa23842ff89df130e116c2de87da87ab20d42d6829b11b634b440c84bd01aa1c74391892b12060be4699832886cf152c39280d485370a6c47083d5025e0d9a1eac83513521f3a1b3c84d06ce0c343ed83d516f50d9e4d283d506550a6e14d8515118a10dc092842b044a0f6c1b3887b047226542f78127077232ea215c29b0a2a126a14dc12508060a6c231802085370a6c21585ff093720d424d83090c1e2cbc685442b93ce19c424d864b184a20d214dc9cd07aa0a6c21588350ba2279c24d47db861a0c3c00a47cf92ae005469a894a857f0ef415f882a854701041c0420185b20802150c2a3054218e23e6c3e50c6604641aa4151862e05423e5c11900791f2617e87431a790d3e1a787508e970dac3a547c3848604444e847338f5e1ccc0e284008f830bc454a4167801e0a4403481668007000c48c47bf800627023d9c0031355051600181448f5f000c4b747ab800626d23d1c00312811db6001890e8d2f000c34b43e180060f82345c0030d151b3600186cc8eb3000c4c74733800622c2124c00304910f6e00183da86e7000c1b9433b80060cea342c0030d09127e001849e8e0f000c3e7467980062b02026c003009918ce001893c8c57000c33c4507800623621aec00306b912c60018bce8903000c46844738006233204cc003013111c60018c0888cf000c616442b80062a02203c0031181101600188bc8803000c45443a3800610021cec003080d0d7e0018470860f000c23941bb800610120d4c0031139063600184668123000c4454089800621da043c00310c101fe00188308087000c3e5404180061db201fc003131100f600180908063000c07d842b005e009431588a9006100ce43581bb100d00362b7818d0b11002e2a085f5081e186c25886410e0d) (ReplayFast.packedGroup 6 0x26f234ac8670d170e5444841bb898e06ea0ebc1d7073e0052344c51d156d161e2d880408373161c0dc85888ad301a42b446878fd61f8437b89628d0b2094400818f10650ba617486788bc3145c475402782fe009c0c04227844e1dc22c3c5870b11177638785888837218c3f3882110ba106c43345d180c2145c0ac4587813a161a2d7c0eb01fe06322bac9a50ae9025609b8095027115d64ab87790452252a2b1c8530a7f292c4034207840e035c53942a384d215d20b1c3190546058c01e444789ee071c0ed8401008200f41478ab906fa14c42b1442f86e2082430d86f88417082c58e404b80961fc21e3c60113950bc631982f102ba0a8a0e4c0e3022e1c92062c11701c20724062803c84d7242c21c8af51322178a023c2e1008e09aa1d0c4470915074633f86370327159c251848e8173074401e406b8742174405c87f9133201ac3d340b9878e20cc2f885af10f2090c0c9884b05b20dac05c888d132a07dc132853f0d9102e62d78879078e20cc1b582430326212c16c85dd118610bc3648909017117761e3883311be16bc43c83a10bfa19cc5f581a8878f237c2d78879074208942ff875f132a16844c983c7111917464e683a08b5f237c1d08b55130217f446181870742310c2d4c9fd139a172a2d3c04106fd16961e5811b06a9168e6cf86368b43180c2cfc1a90ce516761d7858e8743064c42583a1073222321d0c8dd0326212c2ce819310960e84695459d825e20ca2c7c3ed07de071c3194197832e163a2ccc3b91ae50f1e3fc812b1629064e4d283c70f4e08a44f2881703260e6c44643c783262234580839b102d065631d89990f4d064e00e889f0e661fe400e889f03260ebc1e38401003a227c0ca8879183a20cc48f85748327007444f89950f5e0fb4152840103260df20cac3c30f5e0fb40ca84008b2f071c0ed803c8b2b007444f459385f625cc162459186aa0c4c127458f859600f22bcc05f04fd15d63d783ed03b601022b4cb5b00d205fc0c2815f17dd15860f687588abf131422288ea80a71aa40294095812a06f22aec4bd09fa135203ec01d114901de03b807c86d301dc1b441dd80ee077200cc0770031079603b81e48ab301dc47f410580ee04122abc0770b5d0e0e03b8382837301dc0dc455580ee1b5a2a8c0771a31153603b8d12847f01dc11f44f580ee301a0dec077037912ce03b8aea893301dc5c8449780ee25aa24ac0770a99118e03b870488c301dc4f1445f80ee28b208ac11511bd11762bb84b284070c0c1dc824306d625c20fdc08b15b507e64bb82c8830f25dc154415b81de1f94284816b173a213c30d85f71785054607380f900f200744d2877e823b1b4c351804b027204f4083809b14de0d6a03dcbbb10d901e600e884080ef235c03c88bf00ee232c27e80770dde232a03cc0771196126424a807902b6150427d8bde80f301e42f385fd03f6234a03cc077119612f424c84970aa213e4596407783f2054446b811d10be01dc1ea87f480ef235c08e885f08c2117c22e807b00f201dc09281870406118c031418783f2140c24c84970aaa21d4088818709e9155646b85150aaa279a0fcc1f902b7235c134815a83f307e446988d704be15442aac5e703f5154633988d683f3235c2a8849704be26044bf81f910e915462a885e911a515462f888d7105e097c4bf41fb892e12540fd41dd9506077200cc3650031153e30d872c81a70d9406945278be221220cac1970329148e0ea87c088c71454231401386ea004a28fc5790d11146e2bc85228a2715e429345118af21582287c5790ab912e62bc84b889ef15e42af40158b4e0052277c5a1002912ce2d280148937168c00a448f8b3e0052245c5a90029075e0eb801483b7076c00a41c3838600520e3c1c7002911562a88014888b153c00a44358b2a00520ecc1d900290f662cb80148767166400a43a58b3a00521cfc4b300290e3e2c8801486ef15d400a436f8aaa00521b6c55900290b962ab8014839b073400a41d183a2005216dc58f00290b562c980148593144c00a42a98a3e0052134c6870029097e288801483a7074c00a42358a1e0052048c08b01020242102c48f187506a628d8014830f24e40d4411d823a061c469411d823a235c18d82050fea0dc41b78365105e226c43a8c430d0e02c400a420582b6047424b8205105e17c45c182db0f36097c2b4420591ae17fc102415192ee22fa08ec8d7023a0544417818711a617fc00e889b040b126424b83d9002a19fc4bb879d117e1cc41cf869b1195061e24b84950b5a186c2f48c6482a3235c00e889b02a222fc2f9849717061e6c3aa85e30472090c43a84db072a22220a8c11d11ae126424b867f0f2e1e6c3a287550be228842f188d30486197432f8874823b047400a87f50932125c24a8151105e061c45f850d0be601442228cdb0e11061e3fa811d02a2005446b8205030e232a102c499092e100c01088d31646296a0a8c01511ae126424b8151117e061c465851513d621d433f850302221e7439886f4830f126424a8509030d07ee30d85ad18c9061e2a08bde823b1fd40fd818703f6235c24c849709f2144428d88cb117e007406d811d1136314c417854b10260e54026866283f7235c343815a830f235c0ad898110ea0bec0c341f9905e090c2f1875303531e645c141878fea12640c38d2f0d2a))) (q (q (ReplayFast.packedGroup 6 0x4363f2810d10a202fc00e884102820f5441d414184d2146440f8b6d0e862884427814112c21e042108176828309a408cc5fd02ed0436078880301ee0eac41d40bf90a202fc2ff884f0c06211c00e884102ee0764134810d1096000c41e85ad0f7e20fc18184bd0281043613482a90006244c327864d04661bf441d80f1018b0eac40140bf90a202fc062810d1096146420181770ada018430d85e917fa128c22c410d8a82002c30d8ce9108e19f411c80610f160a043a3880e818b213c42880bf018a04344f88176821b15b420181770cca1acc0308a7f109611642048541097a13ec2518b58818b214405f865d02ed02fe42882a90ce60246134807880ff20e44ab89a9021a0b7c198407d828620e4062821d10a201f405f824d00fe165c18d809102320512062cb31028501fe0a18839017e01fc201823908b62cc4472826f04e2088c0d589fd11be144c06389a10189050e41c809100fa02fc434824d0286165c1ca814587d60f0c331414390d2147c1d58481103902fe05f886900fa01fc0a183c30269050e43480dd026b0e54331411b8a0a045e2f7843704d60cfa06ecd511a8502fe41c807d1662043410e88510636045c32489fd017e08dc06e4117907201f4598821d10a20c6c6a180dd8232198a048c07d01ba232403f88390c660f2c175885105a61ffc08d835504da09d408b809111c9045e0b98b3110d102461e588510c42045c1ac864b13aa0f1c2eb88df083e0d9c316881d0c1a024409f411b85d6214431983cb05a6046c0cc8403026a092c136834b06a61e2450288e513360b3c242862d070e04fe1cc8662826b046c428813f11ca2aac09a413f82e61a3443441358c02045c1408cbf00b2192c4ea87890bae2b0c20f85e481bb20e403e80dd10d20bac1d4885081bb20e403e863305d6214421d8309027e09cc136813511be277c06e413f90720c242d28ace826b092c13682df179904661cb8320822f196411389bc81bb232447286050c3a1eec159407f9072000c03e402383b20b240ac40038006008c03f865f01ba046442e8135022e230c4b0827109b60e544434135800609e40a1814713cd045e03f80dd0046046442e8003022e231c1108134822f01fc06e8023097a046442e80030b5a04fc08b876b03d6084426d88470f92221a08bc5ad097a01fc06e80230232217432f8117136627b40c38679110e03840ab82fd10220aa438e86a0827f000c10f807f01ba008c08c885d026b0ea4423411980fe03740118003039223da07ac541139d037632f800300c2180c660865d0a42100c0ef407f8046232406e81cb00fe03c42e8407f81ba095c001807f021a21a455588e50b5a237c25e811914ce08444288d3d0e8603d41e182fd0cc503d612b800300fe04344348aab11ca037446f811914ce08444288d3d0e861bcc25e89b901ea041c2328974823303740e5800300fe2aac4728023119201840c38689023218cc09a834906a2188a06ec257000601fc0868869103a03741c9866281bb01fc01188c9000604fc3ac8789028a00ac28b80dd0f020c7a0a2c00300fe0f0c40e8257021a008c4648061153e05140c3c9b30cf2053a0a2c8df097a095c001807f021a21a408380f508ca15b43508c5109e103d60ec80f4827f0c441e1800300fe07b43b089b880ff008c46480610392045c43489b30cf2053c07080bf103a0e4c4b28662804704fc001802303ee051408384f9022e2aac472807f03f2237a09fc187004501fe21b856519ba2caa011c02304ee25dc0ec4023828a045c21d800303ee008c02d8279027e021c4f389bd0f1201fc10a864d11ca2cdc27988de84ef25dc13b4011860e0d7c0c68511002109de0ac8145023218cc07a834d06a20a0c001802b028a045c21d827704f709a433742778f1208543024145936619e40a18157000626cc33c814506aa09b41f54145830e25dc16488df000626cc33c8143029e031c1e18663071223941128221072221a20a1c00304de016c0438354818b0aac46440b580c214740ab4003818a02d400140c585d2050a05ac0b5018a092c12680dd028a09a448d8a6710d20eac40e4145816a031411c824d0cf215b44bb867f0a3e1e6c32f8bb90eaa0d1c0308ca70f7218ca06ec6790b621f2c0a940c58f9a09ec02d808702860faa05ac0b500c203143e6827a818b02d44c585210a3a01840a282390496031408b81190f1218cc6368ceb11c90316125814f1236299c434881d19e21a8205ac0c501ba021c1f2805b04f60a14125834d0cd211fc05a851a81bb051406e80f5823218cc1f540dd81ea03141ac865f1a8d03160a284f901ea0aa416488c911be10dc2f7826b0e3a0d3c1ae8239049a092c0b2810706b2193413b80c70e4a053c434805501ba1e24062881c84ef237c25e88c907be1354472854b103a299c0a7859b04ee355a1aec7cd06aa051c13d434f875e021c1f28cbb00b61a3a1a3ccb7118d03d634c80f504f6050c1a383ea81eb18cc0e286990232053c327835d04ea19641a780f5005a175c18482eb062211c463d885488e3193c1ae823905d611c418883090d2911c617c8cb70b5a1d443a28d3d16e2212a1a7c64f06ba09d411c82eb06260c54184865908e21dec3b985d70eee0d3c65b46998c9e1a64139835c8d33016c043814307e60c54030831300aa1dac2f78aa304d2) (ReplayFast.packedGroup 6 0x426380849880ef17c4121862105b20a6c31c83bd077e1d8c3b789090da6042403b4279850209a413c885310ba15b45b582b308061e7c3cb879d0f36215437889010e621d541dc82970ce2192c32682991042004c15587e7025631da159c28104d209e4429885d16d6100c3cf87970f3a1e6c37889010e8a1cc439e8755052e19c4325864f0c9a0a6441082b30c36340c65b85c114050ace41082690ada217443382ab0fce04ac2818c770d6e24841d78863100a35e45048abd16210aae410885d024a29fc20d8409097a150427d84d285332dac3cd8755052e1e7439e87310f2e245448084030ada095c17b85f1126a219c32082990062218c2a084fb14f6286c6ad8588806317840188a0885331f9c01086b710c50a5e30185fd10420bdc433428184f2214c42e86730c0617f4410828110cd0a0e31c868105a60ebc1f6428185ee1d4c3cc8b6b028d09e642e89e70c0617f441088671302186c1348a0316d61e5c3cd87450eaa340c12c8cb683870fbc1fa8aad033e0b1c01e40138386004a0e4c2690281070e0b583950732070c03c82eb039217a42d6861b04f21d0c3b187850b8e332c33e840910ba14dc2a0886319821454543427996da072613481c8804f066c0134277821a33fc58089a90eee09dc30d839900f2239c60d8bb317a615045d38ca90f2d09de13481d30b1e0fd41d782d31755043640d881d0386186c13b82690b42204421b80b7021a205a13bc1c3103a09dc05bc257135202da13bc81b0c36205c2a0800b0cfa20443c2878b0f1e171437987210e7a2f943f041198a1604620e1c395100902de4ab80b712961de205cc1c3017109d628a812084e334e43ff41e783ce09c2139c07d10fd09c607e84e910b6131c258892884df19d418b829884db193419d424b8afa18da119c51d03b20562113c4c70245086e21180ff09cd07b611a855e83cf03f4393833116021d620ebc3e1065d056e31c815b0c6d026e04d8b9e8393074c1fa418783ee291a0bbc1d90a3a0fbc1fa83cb010e02cc0eb8d5d091505ce1e086390c6e0b040adc09f0aa903161ca83c0817f186c0e4409189ca2b4c27584c70ac20dfa03cc079017e056c41e8091018a200c58081770a82212c4f2818f02e602320bbc079017e03140bb884f0c36200c0ad883d0122210c3d6867d0f0a1e2c3c7894f0e421d1c39e818717aa0c344d48a5906520cac40f884b03ee031c2fb850904c2079c4b686131759061e03c80c502ee213c30d867d0f0a242c401815b107a33fc17b881e82ef200c03c8bd7139a0d02062c0c5012202fc0d6854709ad031605f854700f2056c41e809110861eb41cd867d0cc6186c1858995109e0cac10d818703ba212a03cc83b00f205dc06241ab8be21ac20bbc83b017e06ac40f817702b620f40488365017e07b4373884a83db21440ad883d017e024466085150c9e19343248d7f08de2c541d7866318420dfc1788773052e141a0d5c851012220ec092825703da212c1138403004206aa113c83b02b620f442781f9848628844868cb683db056c41e81ed0121056e05f809110a2197c0fc884b00f2056c41d8c9d0cc608564f681071a3d056e0fc884b017e0c2419489fd042a056c580808c842b0c244288091024a07e403c832913fa00ac32f8803020208461cd80bd13da198a0fcc85103f20c2419489fd14b2061c40181eb074e0e6c2dd884083930c042fb874503922d3c2e681fd0832190c3db41f990761bec64e86630786214432f83ab10062354048812503e107b637380be83bf18d450141d1847a177a0e4c61b0bf61b743a28915060207f434e8613124e15420d5c177017d06661218a88830f255c07f877282e72fac41f414b8096117a0a0c25f0cdd0436517890d14b502fe428807904d202fc339810d108e180c2fe881f109e09a40a0410d90a201e413480bf0ce6179c048810d103e17fc427861b0b5a260441e8a5d086e319461c87510946159c48a8925091d043605f885100f209a40488981195a20f205fc85100f2024409284f90352097c423884b021a10dc0a5881f00a202fc6568667107a05cc2d4883a82e70c6c1b880db13f2041c4f68c9d107d052e42881a9108e01e4134810d0bde10dc12f884b097a13e41eb80910f5a17fc3af8b5710760444596889302ca036c1b285730d72091c1d58094821b214412f884b0352211c27c8091109e186c086883d023304444c1410d90a2097c42584bd0352211c0488ad9135e031c4fe883a817f214403c826901222d5c3398cad0352211a048c85102320244086884b0fca214405f884f0a82312c30881770a8219742fe864b0ba612f427d8bbf08122ed205fc7e5021a212c2a080bf103e186c2fb8bf6828b17f44c94119828a213c3f280bf103e214408c82a9028305040a3c2430c3617dc17b8ce912161d4c29b87630f3207420a2c7e510a2046415480bf103e210c3d685f1003a21044c081d90ce620f42fe82430286211a08cc851028a213c08c88510fca264c0bb414590a21f94086884b0016211c2908541017e207c4288981137620f20a0c981107904363f2810d0282214464b883d017e207c00e8841048605140bb8b6b0bfa1e6c218884e828b244c64b85e7107a146442187ad03b2050c42385fd109e33a429b83a1150d050e21b85e319760ebc1de83f305a6052a0a0c93f10a1)) (q (ReplayFast.packedGroup 6 0xa9c03c42b385ce01e214ac29500f10aae312807880df01bc03c4291852201e2147c2eb00f101d614f8074850f0a7c17a4283857601e2140c2b900f101c6038807884ef189c03c422d856e01e2115c2bd00f1087e10f8078842f085c03c4229845201e2110c22d00f1087610e807884370bbc03c41099ada042210cc2a9002a126c24184b68417307403c4203940232da0fdc28f00f1079e15a8078815f02bc03c40bd82ae02f40ac40af85ca02ba01fc657094e00fa0efc06b10c5076e47e807883ab0c346b741d1810e0fb20e3c22b00f107164d28078836b18041108c8683631d6442d84e90ca6169a09cc11109fe04e20d1c01d1145066e0e68a43085a01a422a836d03621dfa0cbc4bd022229ac27f8ae8831f07743ff416b962a198a0a7c21900f1029632a8330809b13fc4fc40278c06148453f8061083e116425c81d51a7635642d8401f8b5a2dfa002c04d04ae007444c86690bce007c03c83990cc6009c1fa83ef0a6e07ec02080a5016606040b0800508b9007e00e88990cd21ebc1fa83ef003e049a013c01d11321b0403c82d90c42257200fc3950732005c03c8b010022269420080270ed500160268257003a226433484f90ada065c0c788c316f212f40e583f507de0ebc4fb87970f3a240439884d51436031c083814f0156019c0208005003e1c42026c01d113205ac334882d0bfe0134463812704ee004a0cbc01d113219a429b85411186063c41685ff009a079c4638013024d063e28c87f30cd2007444c81970cc6063c3608017075201e20cbc01d11322fac1cc88730f5601e20bcc22100f1059630d81de81530f5c27d84bd177e1c840548a7b066a1f9a054c5410fda02a427d84bd075201e41108bbf0e421354269831d08121cfc2d58a6881531ff42a0861b0cfa1e143c7894f0e7a0ea403c82eb09f611aa039c6930fd9004614f8537134a01cc13480a907aa255c0088229045602340c683070eee0d7c3ca861b0a2219f4307818f16821d2c3c2401192ae132c19889e5002102a64d284f716022df40e240738a6e066c0cb806b154205e427b844702ca071c0ed8597076610d409384010cde0fb432782cb06522cbc1958ab903ee087411480c7015210cc0398d9b057218440d187e90ffa1fcc25e83030e45068e18d81b50346070a0dac82d106e12f427f85ea83472c6c60a86e882f326940e98b0102f20cc411481c4832f066c4d2829f09960f544ab819703a611cc0c78a4b13ca049c046822917d61e520cbc19b03460fb44ab89a5036a03fc26f85af00220c1c33781db0c9e065c0398b2f0c520ae20dac957134a0cc419582290c9e06341af85110281068e4ab83d5134a10040e381c100220cc419582290416324a0cdc9a5053e101c1fa87af07de283c1698401024e068c0cd81b507aa255c0e8820b06de097c0a080150ce6193c32684b70bce0ca4195821b03ee02344a482030f05082e4ab89a5053e0044198832b011a08a43ca8beb0609004607f84df0021074607e81d0838b06341af850e836b101c0da83f505d61ebc093831b053e070c0e28b0d16ed074619882af02f5071609381c5161a20020e1c39b0ac506d61f783f50f5e070c27b81b4838710044d28b0117161ab41578330836b0fbc1fa840103460bac3d78a0f038626940da81d108aa0db45808b8b0d5a2a5c037830683a31ebc0e18a0f07ea0bac1f78401034606d43f087af038b0e6c09341b58552055c4428015089e19ca0b2c269130210d4203409d813a26fa08bc01710d103662a28ba0819b16d40e840938a8232a200bc28301b21ec40e287e7002e219c14084f904be218c52e80cd0ea1005e0e287e701b2007442b828304d2005c431825f1302214c4bf820a802f07143f380d9003a215c1418269002e2084621885318b224e43cc8ba70369005e143857301b207143f3850b053a10dc2f7801d10ae21643d88051195a05940278853020e197c08b89ed002e1024205841110aa32ec2f187510ea6024a143c0d90dd619fa049c1c50fce042c3d88461020e197c42c83af07760d6424b80930cb20c5418982870c221dec144cac700f108f620380788127125c14484f4802f041c42c8239047a09041ad8355062a0c4c043877b0126005c27a416580a210dc28585ef087215940b287090e5e09040a484430eaa11dc25583d0838b03642f7801d10ae0a0c13488590f62071415481d90ce626042ff885310420a66121814285070a6406c42798a8219f211fc3bf093208fc4414109847e0d140848342836b198c06c8c59003a215c0da826901b21cac48080d5100a0134105ccad104106d642c87b103b9036642e82790a2a218c0d4856d01b21f9c5df8721127225f45f240d990ba148413c40cd881e12f4480874507be134c0da8add01b203342a48556838b0aa40e2404b867a012c105845e83271e2c3b387990cfa18dc33f853703250a0613c88670bea0a0400e88571302214c0e287e70a0a044452e88930ea6186c3b18799050507160e2865f0cde0a061558280852f12f44fd41c5852e0714140c2690501071613c8867052e002c43184a90c3610ec65885010ada1e1c29b8547100a072c62480f115ae26dc27541a1810207140d08884852f0a5c13c843b003a215c67681d907dd0a5e1d7829710cd0aae13c8299887633b214bc8e904f309e4140c01d10ad) (ReplayFast.packedGroup 6 0x2ac20a3c25703f2201c32f834a817f0dc410480be8283053c0ed40eb861e03ac18941378772198a082c7a5028104062a08c1681ff0e541cc80f9800a005a07ac5f318e103ce37387e281c7003c18a835680cb00143c44011998a19443a182d3129e3292002c0ff018e004400280f9003a038c03280f30b2a2f144058543035a1cec5e3406581c6004407c800501ea21e46838309102e0bac0d6854700ca237207ac0e301f20c6c07a8563020226540e186628203071c1d340f5838a038c07f800506122cc417582290cbe031c0828777042233ca071c0e30022007407c80050fd21fe403983090a820bac05487fd0fc6186c2fb867d0b022f0a079c01d10d9038e07c80ff01e60c140718011000a0ca417581c503ee03d207cc0ff0022001408080f90cc6082c19a8995038a07dc1148b8b026e266407ac19501ea1dda09bc7e30ffa2bfc4dd40f981f2040407f81c5171604dc4cc839b0ef104de07f81c5171604da07cc10101fe03e4079813787361f82080c101000a04dc07f80c7020b12f430d856a82030414080813702a2051c002415184520ca407f802d0452001406386590bb218442c64137802203fc082810101f2205c1148995072d041607f80c70022001418780e7026e205c194821d0a8e04144194137800a04dc18782eb028f22dc3ec81dc826f001428480ff01ce150430d8ca90e561ce45f98137028320340ee41378a820f8a082c36b01a9040609280ff0022001408081c517660fdc38981dc81ff0ad4198822917ae0cac187877703ee004400280f50f4d02662fe8a3480f7216c1bf84e88023001404c81c70452085c07f801107aa255c03d877706be0634183879514b220540d6854700cb019439e854e81ff026404f82170452071c00e800500e612740d1877f01fe14dc2a384e509d2202c28a83b1178a34c41c3816b10d903fe28181648133265404c40d5835a01943618c3c8133132c0028663134e0264008832913ca0f54198835d0cb603fc4a481ad06760c1427c85470b3102664d3801d000a01cc331809906120e1c30b409980e6198c04c832d01fe03ac315409f8452085c0dd408d902210f43f0407b861e08a4193870680d70b2c16381e6800b00141c4814100f500160e2838900f6097c0d482a900d600143278329065600ac04687f30ed62c041ed8810811b0014327832b04be0aa40d480d4800b0e24336810503520aa400281c506620cac114830f011a1e54656876a800b0e2412f806b055206a404f807b01aa1fcc1ed881103a60012082c09f038a0e2403d831b002204dc0358141055204143f483db0ac5050630d86730cde179c327832903ee348c0c941378282097c136410593fa0d041c8409f80f60e2400e8073013e21b44c08bc504be202c1ed806a813f0e2400e807b0c3622540398333070e04dc44c85f5028e209c1058663174e0ee4181879f175609742d186f1013e104c08241478712007403d8137113232b403941378b4206a40a3882680f70e2400e813703460cd4331807b070e21b45dd88270b421d7a03dc389003a04dc0d181c7066a198c03d869316aa26042fe825f01aa226203dcc37179a209c1c3807a826f071409b832b17ae0cc418782290eed04de0e28389018e05442d081a90ce619bc4c085e70bfa193c43e88370652090c0fb802b0eee03ac071806b0ffa13fc1b58111083a1ae43648137141a09920a8c3890742054441b88c7052e0e443fe8cad10f90a5e154845282a30e241d081c705d60cd4598864f0cc6050433782a901aa1fcc4398b0d1059035627c838900d6007425e80d502a2202c2a5839b13f6198c19a81a281ab13e41c4806b018e0a5c1c983a107222ddc400882318b2314406a43a1843a163c14783f50b2e287c357439387121f8c10e875f06521ff417c842a852f071427c838900d60e4c5c587e10a960a5c3fe8335072f0e6c3314297852e01aa1c9c257072213e41c4806b018e0c6c02883930cb20c2c1938663072e158c182802d07420e9e1ed887c87431764308836687270e2403580c705d60ca40fb85f3195a21f42d68392872f0dac5734393881e1d3a1c8c1c50b950e2613483890cc60c2c00e8391046308c444f439184d200741c4866300e60cd46bd81a302a2186c1b3880a871300741348389073605444054389803a0cc4114821704d225e43bf43878e3e01ca1bfc37f037608a4196437f8cb6085c196430d861a17520dac2170eb101e60da80788337066c03c4011802201e21b7c56900f10a8e151807886bb15d403c4359959a01e20cac19500f10d5635f807886a71f3c03c43518e6601e21a7c63b00f1059e0b38078869b1f7c03c434b8f6601e2146c28d00f10d263d78078868f1a5c03c43458cf601e219bc7d700f10a7e19b8078836f0a7c0db43438a5e01e21a0cc1b00f109261248078867f0f3c03c4083810601e20dfc1bf00f107a60f48078867b1fdc03c4335957e01e20d7c1af00f10cbe14f86fa80d301a403c4321912e01e2189ca5100f10c3621f807885fb11e403c42f791f201e217acccd00f10bc6233807885df2f6c03c42eb965e01e2174c7c500f10b9e4558078859f2b2c03c42bd880201e2044c08900f10aee3be807885732ad403c42b7941e01e215ac9e100f101b60368078855b0ab403c42b1856201e2157c2af00f10a961528078854f)))) (q (q (q (ReplayFast.packedGroup 6 0xeac4408007035e01a4021877f0cea19dc0708b1306da0d52021c1cd00d21dfc070815f063205fc1c2845500cd0056000801504d2264c2fe85a1106e07640218017014205dc43e4043800a016c04640158012000400a8017000a010c32e805b981601d2021c0050996171441b802785b218845b24015801212f427d856d177e0eac3908939000e29ec50d81cb0c8d000601380090002007445182690ce6181c0018985118e12f427e8437165a159c10c805b017a34ea000c009002a13f40004015803a226413480150cdd000600485ef000214dc2a58007039a010c134897f1302122c24d84a30ace06842bb8bfd08d2188425b8351056d010e00480010a96001c0e68537003a1a4c216885680030024265801d0002197c00a88950f7a1a4c43688570086209c2ff838d0296355a021c437009e010a00ac1d904d225fc00a81a10aee11a4296848b096e02cc1fa401584d2076432f8219002a02040568c8e81432954129400184f62ee4004801d0d26215c41387bd112a17bc09284bd086e0a740278b2d0ae6010c436826b0e3a1e14067855d1746037c18e84610c160004521810703c62cca021c4bd05f606ac3a88753122a1b1c3cc8ba30b66010a033c36d05d1009e0138008805f22d40034027899629842a08bbf097a15b45b58721127229ec3ce8a1b018e1cf408385dc80270a3c1fa40098012148428c8c5d0551002600e800900261a4c44f8857004e0b940e6842c804f00743498524804b06440ad4023948600bc3684013801209a401280131226008c3268c7d13e225fc0138b368027019c0048025063609a4419897f11ba004c33183a90359019e004802504d219cc0ec82570046019c46188af0fa219cc2f38981053221e2033c5fd11ba0f341048010804709a433981d90046019c227848b05ca0542033c233004f03c40a8402384d2244c3268c970ce607643038a23004603940138157024602040d08218804f019c04080ad0916005422285768047076401184e500ce111404080ad0aee0052012c2690ce6005c0ef891301ee193c3268023065a248c3c04009804a009c0898673014200240d140a1822617f4004806b803a0a4a013c02503be289c00e889f03be0ea41a840259962009407f866300d6000c0508403004e3172050c01d0142000c43c82570fa223741e680ab0f0a1e2c3c6890b129e1d1c3b485e90b5a19fc69e88ef0ade056a035ccb1004a03fc33180a1106601ac66380b9079a02aa05cc0a10756001c0e585f10bfa1974508864f0cbe21e45b5825306c6090c3cf83af0da60fac1c0820102ba0af2055c3ab0cfa0ea4003853703960dba050c017000a22d403ac3ad000d01ae62e8025822632c4004c075004a002462540258a6e02e40128547000d009607881cb1892056427289a3004a19344b0844d00ce020405580a1044e05f44a98a3a8013188400280170756001c310861101e2072c624806b0ab6154c08d806f001205ec1a38a3a8237046c034834d03760c1c1ee87768237001409a801680d70a3461789a315a605fc0358167147501d603a8c4b0c42001400b83ab072a001c331829f01e2161a03ac0030a6e151c05c892d000e03c40e58c490b6205540918ad700aa067c0be829f091a01d2089c61b0b5a17a408985c70e861d1c4a7878b0ece19fc125867c8227186c20480b90cfa16040b240b98a6e151c27580af81e2001a035c1bb06e500be1728069015e0dcc0dd80fb00de0a3427580b9005e01aa087c1b3012e04f2086c2e5000d04160e98007800e207203cc28f00f100c60ec8088800f044c00388010be2043440d8031002e001431082d9101a1e9400e880b0c721d8c08787e1020a03342fe856310223104282826a822700c400b80050c42001c6318800821b00c400b8005000e04bc40040318062206c3688007100207e40a38ab1100e018e32f818c806300740318125000e20043d2810d0c96193432f880706c60bec317810f03e615b45b58b6d0bfa1e7c3cd87370f0a1bc43aa8031033206ac40b84ed022615040dc410f800e2004086865f100e090c00e880b0be220343d282a904d2076433981430bfa2042086c01d101619740f9808d855209ea031c19507ae1f84003880100c609a408285fd021a2604046410d800e2004408805106e217c440687a509f2097c40b843d01b63104027826b13f2046c35c86c9021e104452281e505ae06f2082c269000e20045aa867303520232031c007020a205c03181f2820b001c3f0839510120434082818d878607c2086c65f020b041440340b78dba1d1448a83250d3a26b433e4007832a001c40d810d101206340d6861d04d216844088a5d0ea21d141068a2f002e02dc40b41ad851e0a8a0c6c1f3000e206c30d8603186a2dac16987970f361d143aa8cc511ea32da003c18d032a06b42ff82690b422f045aa897f0c96097c5348adf000e0d820d6c195031a03fc4048995002e0ea414782f503862ee40f985ff032a06340d6881701fe20244ca801707520a3c142807908961f841a2861117b9070e0ca85ff031a193c324865f0c6207cc63985a6835b06340f98d4b1981065600e880a831b089400b814b875205e2066c5f104860dac31c875700ee1d8c3b783bd000a242c20e86e50da6005c0668207029505ae28686bd0279051e1d583a9028e2ac20a8c3a906a2) (ReplayFast.packedGroup 6 0x2f7c30f86151ace2c846378241128a1d8a026c073175200a4413885701b6019c2d588950f7a03f428580510be210dc656811901ea013c02680690822052204ec0011865019e0398029104e019c04e886d0b9e04e448a807310ae0bec44c8029104e22543de84bd086e13f4317804f165a2e8c1db86c6827300a441388990ea2042e21b81aa813b019c44c811d1146057c00087ed0a1600a4413805100e6215c06d8c33066617c444a87bd013a24041d583950a7a04e42a48437133e0134208804f01fa042c23080691386052654681e4813b00043f68029104e019c44c80510a1601cc42b80db18661aec522870b0e561d442f888950f7a10dc0a4846d05ba149c04e84a482bf019c1494139920232a40c3857081fb03f435c894f0c7903f6285805103122912034c2d705c20e0c0de868118d22912033c07310ae0cbc03380731486215a033c07310ae0eac08e88a3013217f403380690cee050c202838505221dfa033c11d114617f4014882700e6215c18c811b037e04e407e86770992197c456838510da0ebc16581f5161e019a09cc337147e2c4a04cc221013101a619b810900d21dfa095c11b037d04760ad861b0052209c0398857085e0dc435a80db041217dc44a87bd09fe24bc20b841509ba29d4192886d05f2190c17f865f169e1c643a68747023a1d9c2578636812b117c4228045877e0252014c15b0052228c022889900e6215c06d8ad8808b011401488a300e6215c44a87bd0a82186c658867d13e21e143c8878b0f1a1e3c3f6812b1212253c37287210e8e1da439e80db0a120e54538800d0a7225b45db82611aea0cbc2e18369057e05cc340406782aa019c1e9404580e6215c0d489eb10da0bec00087ed01b604ac3018029114612f427f8019148210242d68403008900a603988570bfe057c00087ed005a00a40d4812b13d621b417d80db097a13fc00c84031482247420480459256115c35c8045027100a60398857005a0cbc52183ab00021fb40af85ff113217bc28580291886279c16d82d5097a10dc135871d148210242eb85db0cae0cdc0a189c6805322640398857065e1fb443680290b560bec28584bd022210dc3054119886e267c22089c2805b00040b040298996175c56f81e9081200a4016811882c31fb4039896910ad057e0bc8073065e215a0adc0010fd9046644c807310ae0eac28580db1486050c0ad80070a6e05540d384d912be1c52039c69300e627f459881190612197c2fc411980e60c2432f811908b60ed2039c11900e62cd44364119823201cc00281a902be209c614864f0c420d9c1cc838b01ce339c194415f823206a40398005112a1ef40978077114613444364119913201cc002816110da057c451861d0231057e0af84cb0bfe089438b416182be2264002848908b6228a0afc82702be197c0028693104e0a6c0db83af03e1057e44c86ff00e5001e0bd800682bb0604003415b8306001a0abc36d000d055622a800682a30704003406d80da001a037c06f000d03b6076800681f703ec003414d82da001a0a5c1cf000d051e0e5800681d303a400340e781ce001a077c0ef000d01c60388006828b156c003414382c2001a096c171000d04960ae8006824705bc003411b82be001a05bc209016d012e19c804a817f10bc05f407786d601da04acb53012902862a280a0812330bc0484023865e008a089c3630b25006627f80188213053c18640dd87860372083c65b03ad014e1b882068037006c02940fd8cee162a078c3630331039618b81668107001404140e1800a23ca045c5b70115037e002833c814f029c24340d5806e00e454487b481a300d401c8266819f000447240c987320e5405a8116817b1394617837e8173358c00340b5838a246c1a789428167061400340ad875a01961a78999038a0192055c17f000d028623e84770f0d027e30780068127151c2b6850306d6044406a846f1242034406483bf0e6e1d0448486a3021102361d5811681170aac1ac4081836a027c27340758aa6001a034c4250511019e1bb893680c3087c1a1405b81fa001a02bc8390023002402b80010fc6016c41980050c4235ec4ca802b00221dd45808367000d004602d8833132a07dc0f589cd106e136c4118061000a1884008406180021f8c3d4882903ba09a202dc0050996015c1ba83ad0d09015e3318399000900be21081ed0281002600e882680070b0431c40018002002400e8003002e00bc30d82790f0a1e2c3c6890b129e1d1c3b485ad0bd234f451089470cfe1a0431b86390ade010e4ec84ad0aa900be017804304d20d4402ac0ff0cc5010e0048001005e0aa40018017003a1b440e6819b085a03b402b853702b2226402a840f00ba209a017c003002b0ea400b4003800a0e641d6802f0cc5000600480010552000c0028b6b0c42024c3cb40038006002400b800112ce0ea415485210a8213e400e812516d61e74398873d17e603fc1d58663000e072c0448a7704a60ef41df856d0371000e00b80010552148465982a90012259c290817509960ea42908003071a17fc147817905ea2b7c14285b9029a095416683ea800300740008015034617f40a28cb10cba2844326865f0806010c413838d00c211641ec83a5071e0e7c05a80bd02462b5c3bf808b0a6a04b44f78287066d010e00e886d0d26215c1d482530772)) (q (ReplayFast.packedGroup 6 0x2c147811707560e5408681050cc606b408cc0dd021e02ac059811b0231043e074816c81bb059c15d86770cea01c457640a980fa197c0e4408581d203ec3c1405183f60b42001c06900a2000c02b88290f5220cc3f1861b022e09e428480b101b61e143c8878d0df22edc2b5894f0d461da410781ff0b86105425f84c1010a043c2ac8ac50d020b045b3400380a20074011800b025e001408b8003015221e400180690bd22dac3cd87551432037451340a9825e002c0028051003a008c08b80030ff202c43e8817b015105fe30d86370eca0c8c59e417b8a1a12a403485f50c36002c2d68ccb004a2ff43b787650cfa1a8c3a2857f1a060c8c57040a9825e002c0028051003a008c08b80030ff2002c00280b1115e1f44034861b003a16b42f4804d804a3224026400380d2186c0058005015209e428480b101b61e143c8878b0f1a1be45db856b129e1a8c3a387690b860fe420a84bf09822d4c042810f06d2000c340412f80a222ec3ee88df031e09ca048c03d011f07ec1be405180a2000400e80230016019408b851f075601aa028c0011071002e0bd812f003a008c0be8057001609a40bf894f0b3a1a02005c17d00a201a4048800b02fa015c04787f904c6151c1cc8182811f05f402b80690122002c04740918122230c034861d198e09e2097c069025e06041d4807f022d060603480911192122446f4091875a0074011806903020614048812f00ae05f20c2c069025e05dc0be417f80d217a43a1876302fd060e331838b132a039c672418180d217a45b587970f361d143b4817f8542340a0bec3a9022d05ee097806882ef015c4d4893312f2245a0bac3f507da052c020411d823a04e203dc05b028a10a403d41738662255c06f417182460df20b6c0fb0f11057e30d83710ec61dbc3b289090dca32a406a8545017d054e2f48068829b086c15e82b3024a058c08c800680d70a3c035413982a204e2096c11704e609c408a8a72801f003c5b740ed81da241a08cc06f0f1103f607789fc8033045c43f801911bd033e0a487e8819b001403287fe818b0074011c0231149024613485a080d301a406683ab10cd01a60668867075200740344073800e0e04248806f080a143a034c16d019a01a4472800101621ff2034c0cd10ce1a2c067815f114605b403483e707d2052c0a8803d03f60df40968123029a079c04880fd0a3d01a6067816d0a3e057c4518069023201d40a28a910cea0a544d8887d018a054a034c15f11460c5c03986770cea2a44038814502ba01a40b8415382be228c0b08153023201a4055826f02862a420a9c8a302be058403a8a91052a054c1be8171824a05be15e83ea82a700040b787fc819f054c44888a3019e051c3fe816d029205c20a9c8a302b2033e0a98891019e1ff4451816d047a05c658a887c82df1cd40b6415f9146033443388e5072a198c06787fd11ba05b4066886702be197c10a415f82da237406787fd019a219c373887c82b3052c0a88041057a0fb20a9c349114504660af80c581d203ec3bb40c1821a0b2405780c5023205640a980ab0892030416184ee80d301040b7837900d1013e092804e82bf02ac059811b02bd046608682c9015e04620b7c06d00d202cc0a1811b01f603943bb416d91ca05b413481a282db05b444880cd072a219a0b6c01d114605ae082834882cf0c5c0394165828601a40ae8041055a0df207ec5151965006606d8019178d033606688e4817b016c05e810d00f608d407e4161828a01c4059415f80de1dda0a4c23d02a2052c15e81d08273052c01e40cd8292228c0028621027220dc16c815f04d200043fe80cd0cde19b40d48606819b22dc3ec865f019a21f20afc00500ce057c02d83990715057e46e80050c4209e43c2878b0f1e1bcc390873d00022f943fe4139800a057c09c8995073222420afc005061e0cac1d680e682b72b5c003414987ae068a09cc22304261dda08ec24d1aa20c7a08cc0fd018902f602d810d017903f61d880b281b3050c11b406b828e0fd2034c06d02b9013e0ae82a706f900a607d81ba8047008c451806910ae00a42ca83ab14860cbc02780e901f61dfc17e80d8809f01a442b832f14860eac01188a3009e00a42ca806b01ea03f45898427028a13aa07ec08b0cea03940dd891081eb01d44d1406b8c9a34fc272806b0219036618b80730cea1a9a062c0af021a13aa02fc45708a2017c25c409d89763262026c61b0cfa036449383950bd20ea42d68637095a160c2c2804d0d721d0c00dcd030b8e0c8c00d813c809b17a431c85ad1212242c15f8cb705c6091436c86d50516118a011c5e900d2215c04e80c50752013c4f5886d04ae186c2d687bd004a0e540118880804b1e143c6890b129e1da4477867f004a1a02011c0290b2a01a442b804f0cfa008c1d5853719620134327864d0c9201cc355840d09c9031630d85e900d2215c3de882716a21d0c3a3894f0ece07e4062409d913201a442b804f005216544bb802280e70a440728143070901a60028069061606da034c0290461019e1d6800480a30e641d6805b0715013e01484b50b29013628a86030cd500b666d86b8805300a444c802d00ce192c08e88a30bfa06a43384029805201cc42b809d02b6142c014882700a201cc42b80db00ce16ac44a87bd075601342a0816b036612a42a085f10926) (ReplayFast.packedGroup 6 0x4c005817b009900d603a8aec803f0064012800b003e045c02d8172803f0064012801f0095008e0a8814b057a010401e81fb02e20a0200fc0190012002c1ca8663003e1ed401980850a0615b40118537008e05440a582bd007a01040fd837d0246046c0d881e6804701a42fb861b04120dc400480130182017433e82630196035c050878b08321d1c0fe401f801201a430d85f702be18fc104837105f618bc00f853b0a8a008c0298037006a00e4089405380d20c040298009003e15141b882fb017e1ba42598111047d008e36d802312120352023c00b014e02ac0598515023601bc1d88707008e13a200fc0690bee186c1048371003e32a436580d08097002400583950cc6012628f8159069100960098009001601a43e8887911be000c1b58005002e186c10485f705f6057c317863f003e14ec2a28023017e014c53a83010dd21b2c3cb8049096608fc11d81290589008e00480690db61b844a789030a9a184c231401f86d60bec31780690bee082430d80c10cfa32a406580d70f161ba43658747096608fc0fe804a8033006400f800900261fe43ff865f00461f8c66088ec8047002c0668117001201a468d8a20803f019400cc3d700d600643f4800900d21e842d6800b019a045c3ff82fb03f2186c2f480250cfa0e5429b86870ada25dc00f87f30976145427240198002002c00480cd0032008c08b81f900d101ae00988790012002c03480cd022e07e40014065801600240a480010a3d008e41c851f00d500760368040803321fc00087e8802701a400c800b0026001400b80090c3609e43c587471441004e06280130ffe0024080800b0046052400e40238a3e002200ec8bb0fba004c3ff887f03ba0022009c01d0026229200cc4cb00060022009c0090016019408b83ab072a051c28f83490cc50026004801311be002c0028017003a008c13483950cc60eac0b540138106002c0408005002e00740118019012a0eac1348005020a05240098d290fc50256041800b0102001400b801d004609a400c836306e20eac0674083800202060408083012a0e5a041c0810106006403e817704e1020604187ff03de0d9c00c80830ffe0dac43f825714a6020405440838016019408b83ab0016020c00e802301120324331408983b220e4167828f00fa037402080ed00da056c23f40838016019408b801d0046076400c890500ab022409a401980aa000400c4055801600640328117003a008c0348055006221fc0fc800b0032019408b801d004601540ec883906920a3c1678041075601b406e852301da0f6404e40558cc6002c00c80650105006600e8019004609a4005809b02d6015400cc01d0046026c00587ff003209cc05d80bd016e045c50a80db018301a430d867d0f221e2c372874709c20c9205ec01904e6002c05d809b003a008c0828537013a038450a83750fba07bc05e80690bee028c2e440bd80d2002c05d809b003a008c0828537013a038408b801904e6285406381ef0c862d7a027c04f057902ee00c8273013602ec054c01d004604140f7867d19521e2c3b28747015102ee331801910fe09cc04d808301030074011810503de02043a18763015301a42fb8d030c720b4c12c83eb075e080a040c01d004614dc082894f1216002c0348681196e0ebc11c83eb05e605741578b30803322ec3ff809b00d20074011800b03de02a405b811701b600642fb8a750db61b8c37086df121228e448187690f16254434e81fd0cfa133c04040198012002c00e8023013602a405b83330ffe00643ff84ff0016026c004801d004602a405b811705f61ffc06d81ef066622ec03480bb0d721b6c38e87430ec604b43a480bd0b86267a05ec1ff05f6036c3818081099a16fc3ae40bb8016026c00e8023015202dc08b82fb00d216b43e940b7820a0c2c070809d02ae0554576812b01be0cc2054c6630106198c5dd809b02ed027605980ab00e201bc08d814315da02a43c4409b8016025c3ff81ef06cd025e00283ab002d025600588390756082c08b4083872a045a040c2bf012a025c04d813c809301a42ac86910d022d9c170849880130314005800905920764024810d015e029c060404980120b24005808d01ee26640408330808f194c26280e48013020c04e8117020a002c08680bd046a10ec1eb83950cc6029c06380fb0d0e03a400483c3057204840b380d9021e06ec13a400980120dc4034861b0bee0824265800b02a60bec53a80b70c5e1b6c37186e10dbe1ba435d86cb0f2e2e04481878b01aa184c4ce8b4f03fa19f4320847b092a14ac2948683077e012c05d8419008e01240de813281070e5c00583ab010502f605e8117013a0e5c00580bd0107020c08b412f800a27f40e282de817b00246c383d700d2186c1ca80bd0666288401dc7430e8e1d6c4a7876700760f0205ec3950cc60eac005812f01f603a405e815380661e0a097c105021a02cc055806d024a01040b740bd80d207e400440a98cea039204ec00b020a02f2004c12f013a0022053cad302ce060204ec069025e002c30d80a7046a20e4054816d04d2005c41181530b5a0bec1d58193021a1d1c04e873e8243194c33b8120814f04bc005883902da09a412f801707560434082848b0936029c0ae85330339060605984eb015601bc08d83a2825f00740058023025e05b6002807e825f))) (q (q (ReplayFast.packedGroup 6 0x1c00f83ad01f1007e1d580068033006400ec007015a023200cc009000e007400c87ff11be20e4609887f06120eb40504019803a002400387ff1072006443f83ad025d006645d8018803b00240038011818e0e5a004c08d000f00240008009001a001c005c2690b3d001e00480070016003e03f86188017001401980270021001e00380150011001e0048017000e052c0058049010e197c0f88cee8017002409c800b072a198c011809103f6012c0a18123014e128412880348017054415e800d017e092431881e70246024467740078012002c006801f04ae007432f80210786021c1e483cb00da001c0078b43049e0d6c32c8315007a040a003c007016614c4630816901860bb403240218cbe0fac15980e3004200a4003800f0206093c669809880530fac159825b18c21642010c2af056201ba00ec01f0012002c00b801d075e094c34087e910f21e5c4808cd8803b002400b8009001600341f58cef057a024c092801d06fa047c15281a50a5a019200fc009002e007c1ca866300c6002400b800b003e20cc0798822803b001c00e80710a1d007e00680bf059e31cc0208cee8017003400f851508060084016805e801300a400580090052045c1d4810500f220e402a802f820a21fc4828bbb04a6198c1d7802f02ae055457680b705ce19d41378295017a03b4067402f81aa034c05b402980521f7445d804f0ffe05dc29f807702ee013c29f836b00d62eec33140298012045c1d48117005204540178039005704d41e1802a8073045c3ff887f04860bec2f88371020a094c58683af0cc60fac16982bd01261b3c092815702aa07dc1be8aed054e0252017c83900fa00e409a4029803e08d4086802f09d600a427140098012002c08b83a9022e002403c803b007e20e443f8905028e2eec28f82530cc60ebc1f882bd024a0df414882a501da01ca01fc51f029100ee0a3801f0a2e02bc01f809b10e21e040b080f50cb6131c0c580bd01a10026004803b0ffe013c29f88bb0fba0772019c013006600dc0268659008d0126009828f017e09f4639824d010e04e4167403b807604d408b403b82fa012201cc013051e02fc01680dd01062bb433b814300720f140474039802609542bc827f02c601643c440358296054409c8041057a0142004c00911bd00b605f8013007600b2004c01f006a016c01c84e9028a01d45768009027e016c01c809f061619840404039898e025a01ac11701160ea401a801f0146021401c807501a604d2045c01f021e0ea40458075016e032a045c4e90c9a13a442d86570ca613140dd80ab011600ec0c5407b861e039c195404f966227f4073807a8057041405c82b9016e2bb40ab807102ba013c015809c807b00f40608046805708ac015811b020502e618883c30171002e077800a81ab027404980ed0522028c116409384360104027406b81c201aa039c09d003a02dc2878071050608ac003837b0522053200ec677028601cc00e800680cb024c2874037809a014c034830f00ca0e8a016c02d006d034e0a181650123052c0a880410121034601c84e710e2012c23a40cf829a08b2065c51f072a198c011834880070e7400140998132000a045c08b000503263c98002818f130c001402f805e000a060c221000502fe0bc800280f301e4001403f807e000a05ec2f1000502ee0e38002816f078400140ab86b2000a054c3350005029e17b8002814b042400140a3829e000a050c2eb0005026e69f8002812f041c001409586a6000a049c205000502160a0800281070cfc00140818276000a010c021000501fe22d800280f71954001406f893e000a035c321000501a64e6800280cb16f400140618ebe000a02ec2ef0005014e4c38002809b277c001404b8556000a023c5d70005010e1178002807b1094001403b84ee000a01cc5d9000500de2ed8002806b16e40014033844a000a016c41f0005007e210800280271804001400d8bfa000a005c00313320292004c00300b6075407583130f12022c6b8807b0069000e0018013115e22ec00080090019000e00580130006237c002801f002d000e0018009801604bc016400380260024001800b012e237a004c009005b045c00fc3ab0005006e2b6802d01a50026005800510fe002c066800500fe002400180198fba024a001c0c500d2000c1fd861b0bd2296c486869e801b002c002801710de0bec3f7800907fe0ff41fd86c70e5623c2001c01f06660f5c001800d00d217b4009800b0fa2237c00280170c3628841ca80a2801b01a400185ed003e0ccc1eb800b025e045c30d8a21072a00ea001c00900d20f5c005861b000619f43c2878d0f1e242c4a787690e7a16b42f485810d0218dc4a38639001a010a001c069003e186c00480190bd215ec03e80690bd216b400485450016000c0b680b10c36005c00980330cfe2ff43cf8797095a161425486a30e8a006a019c00b0012000c0b6807d016201a430d865f002e15f42bf863702fe1dbc07f86630d462da44f6402587860474167401f80160064012801f02da045c01b887f104600cc1ca886a8067002c147837502ea00cc042803902a2052c1f3803d03f60df4091811b00c21e0a01cc0690c36011c1f58537075e2e3a01bc00b0032009400f816d022e0f5c03485ad06ca17a401b80d5181e251a01bc0690bd2186c2d683650012) (ReplayFast.packedGroup 4 0xc003817700ae09a4030400992ee000c0038873001202b4003887300161f1c4538003000b00143f9400b8012001c001882d018e0e6c44340098006001c00487f301de2664034833100861daa004c007001220b43e388a700060016464807700090026001800700a626a403d8bd08007002400080028013002c00180170756000c00b800904d20e540b581268013002c00180170012197c1d5800d01fe0634093400d8006005c0128cee80130024005c01500050026003800314ee005c004897700361fca004c00714ee25dc0018017000e1fcc058846f02222c545b583af024e1e7c37880f1105a00241674003822e002c001800d075200c409a400d8016000c08b83ab075200bc04481348007045c006800b0752000c1d5802a80070eac082800700fa095c304801301d2043c07d8003014a02e409a4013821a027409a400d90fe1ffc00388c90262045c005800d07560412006c0071192002c2f7811710fe0bec13887ff07ae10dc32281110a0a091c44986b907560ea4147800d11be04540228196801b043408c81348017001c6a34009817e04e404881230685001e00c8007001a002a003c01d0012001c3ff83ad0176004c0108b3110720dac43f402181762cc443f801310722eec00fc0a90cc5004e05d8b31002600dc02e40198032)) (q (ReplayFast.packedGroup 2 0xc2405083ad0002013c0014005800203f40014001800600240028001016a032443f813705350016001800510fe019c29f4005801217c40018005000e02ec31082d90c721d8c485810a800f00240018007019a2c3400f400780060a6c1dc894c800b000c00388a70f8e0012004c0090006004402b40098012) (ReplayFast.packedGroup 0 0xc50002000c003830901420eb400240078006000400780030002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478513 : (runProg 6 (evenMask 217) (s2478513,get4 s2478513 0) p2478513).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H4 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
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
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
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
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  intro h30 h43 h51 h56 h58 h60 h62 h63 h64 h92 h94 h122
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u107 := (R u43 Z2170 43)
  have u115 := (R u51 Z2594 51)
  have u55 := (R u63 (R u56 (R u51 Z2811 51) 56) 63)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u63 (R u57 (R u51 Z3010 51) 57) 63)
  have u61 := (R u63 (R u62 (R u57 Z3106 57) 62) 63)
  have u126 := (R u62 Z3158 62)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478513 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3960,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z875,(R u101 (R u65 Z1692 65) 101),Z2689⟩,⟨⟨(R u71 Z320 71),Z4050,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1020 u92 92),(R u101 Z1932 101),(R (R u63 (R (R (R Z3233 u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨Z488,(R u57 Z1245 57),(R u43 Z2228 43),Z3620⟩,⟨(R Z702 u94 94),(R Z1496 u94 94),Z2440,Z3866⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3981,(R u65 Z63 65),(R u65 Z63 65)⟩,Z903,Z1752,(R u62 (R u56 Z2768 56) 62)⟩,⟨⟨(R u71 Z361 71),Z4072,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u30 Z1087 30),(R u101 (R u71 Z2000 71) 101),Z3337⟩,⟨(R Z544 u107 107),(R u30 Z1300 30),Z2269,Z3710⟩,⟨(R u71 Z749 71),(R u62 (R u30 Z1513 30) 62),Z2483,Z3895⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4002,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u51 Z924 51),Z1839,(R u57 Z2926 57)⟩,⟨⟨(R u65 Z424 65),Z4104,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u7 Z1137 7),(R u57 Z2074 57),Z3437⟩,⟨Z576,(R Z1364 u59 59),(R u62 Z2341 62),Z3764⟩,⟨Z787,Z1574,Z2553,Z3912⟩⟩,⟨⟨⟨Z187,Z4024,Z187,Z187⟩,Z976,(R u37 Z1880 37),(R (R (R Z3050 u107 107) u115 115) u127 127)⟩,⟨⟨Z467,Z4147,Z467,Z467⟩,(R u56 Z1201 56),Z2158,Z3568⟩,⟨Z635,Z1395,(R Z2379 u126 126),Z3823⟩,⟨Z809,(R u30 Z1620 30),(R (R u51 Z2618 51) u59 59),Z3939⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3964,(R u65 Z23 65),(R u65 Z23 65)⟩,Z879,Z1712,(R (R Z2698 u115 115) u120 120)⟩,⟨⟨(R u71 Z328 71),Z4054,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1041,(R u101 Z1936 101),(R (R (R Z3311 u120 120) u126 126) u127 127)⟩,⟨Z496,(R u121 Z1265 121),Z2236,Z3652⟩,⟨(R u7 Z710 7),(R u30 Z1501 30),(R Z2458 u64 64),Z3875⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3985,(R u65 Z68 65),(R u65 Z68 65)⟩,Z907,Z1756,(R (R Z2800 u120 120) u126 126)⟩,⟨⟨(R u71 Z365 71),Z4080,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1106,(R u56 Z2028 56),Z3352⟩,⟨Z548,(R (R (R Z1336 u92 92) u94 94) u122 122),(R u37 Z2278 37),Z3716⟩,⟨Z764,(R u62 (R u30 Z1518 30) 62),Z2487,Z3899⟩⟩,⟨⟨⟨Z155,Z4007,Z155,Z155⟩,Z944,Z1857,(R u121 Z2935 121)⟩,⟨⟨Z441,(R Z4111 u60 60),Z441,Z441⟩,(R u71 Z1167 71),(R u121 Z2109 121),Z3508⟩,⟨Z583,Z1379,(R u62 Z2346 62),Z3780⟩,⟨Z795,Z1584,(R Z2563 u58 58),Z3916⟩⟩,⟨⟨⟨Z191,(R Z4031 u60 60),Z191,Z191⟩,Z995,(R u101 Z1891 101),Z3095⟩,⟨Z473,Z1213,(R Z2168 u122 122),Z3574⟩,⟨(R Z651 u69 69),Z1400,(R u43 Z2383 43),Z3829⟩,⟨Z833,Z1652,(R u56 (R u51 Z2648 51) 56),Z3943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3968,(R u65 Z32 65),(R u65 Z32 65)⟩,Z891,Z1727,Z2753⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4059,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1054,(R u101 Z1940 101),Z3319⟩,⟨(R u43 Z503 43),(R u121 Z1274 121),Z2261,Z3660⟩,⟨(R u7 Z725 7),(R u30 Z1505 30),Z2469,Z3879⟩⟩,⟨⟨⟨Z87,Z3989,Z87,Z87⟩,Z912,Z1761,(R (R (R Z2853 u115 115) u120 120) u127 127)⟩,⟨⟨(R u71 Z369 71),Z4086,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1118,Z2048,Z3386⟩,⟨Z558,(R (R (R Z1340 u92 92) u94 94) u122 122),(R u101 Z2311 101),Z3722⟩,⟨Z775,(R u63 Z1557 63),(R u57 Z2497 57),Z3903⟩⟩,⟨⟨⟨Z161,(R Z4014 u60 60),Z161,Z161⟩,(R Z967 u115 115),Z1865,(R u121 Z2939 121)⟩,⟨⟨Z451,Z4119,Z451,Z451⟩,Z1177,Z2135,Z3514⟩,⟨Z594,Z1386,Z2359,Z3786⟩,⟨Z799,(R Z1603 u127 127),Z2583,Z3921⟩⟩,⟨⟨⟨Z293,Z4037,Z293,Z293⟩,Z1000,(R u101 Z1898 101),(R (R Z3102 u92 92) u122 122)⟩,⟨Z479,Z1225,(R (R u43 Z2193 43) u59 59),Z3579⟩,⟨Z682,Z1408,(R u63 (R u43 Z2394 43) 63),Z3833⟩,⟨(R u65 Z849 65),(R Z1656 u94 94),(R u56 (R u51 Z2654 51) 56),Z3947⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3973,(R u1 Z38 1),(R u1 Z38 1)⟩,Z897,Z1734,(R u62 Z2758 62)⟩,⟨⟨(R u7 Z341 7),Z4067,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1067,(R u37 (R u7 Z1973 7) 37),Z3328⟩,⟨Z525,(R u121 Z1280 121),Z2265,Z3691⟩,⟨(R u71 Z742 71),(R u62 (R u30 Z1509 30) 62),Z2476,Z3883⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3996 u60 60),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z917,(R (R Z1817 u107 107) u115 115),(R (R u56 (R Z2881 u55 55) 56) u64 64)⟩,⟨⟨(R u1 Z389 1),Z4092,(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1126 u94 94),(R Z2061 u120 120),Z3432⟩,⟨Z570,Z1347,Z2330,Z3759⟩,⟨Z779,(R u63 Z1566 63),(R u121 Z2523 121),Z3907⟩⟩,⟨⟨⟨Z183,Z4020,Z183,Z183⟩,Z971,Z1869,(R u121 Z2943 121)⟩,⟨⟨Z455,(R Z4127 u60 60),Z455,Z455⟩,(R u56 Z1195 56),(R Z2143 u58 58),Z3546⟩,⟨(R Z598 u92 92),(R Z1390 u92 92),Z2370,Z3792⟩,⟨Z803,(R u30 Z1607 30),(R Z2592 u122 122),Z3927⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4041,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1012,(R u37 Z1908 37),(R (R Z3155 u126 126) u127 127)⟩,⟨Z483,Z1235,Z2223,Z3616⟩,⟨Z691,Z1489,Z2435,Z3840⟩,⟨Z865,(R u37 (R u1 Z1666 1) 37),Z2663,Z3951⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3961,(R u65 Z19 65),(R u65 Z19 65)⟩,Z876,(R u101 (R u65 Z1698 65) 101),Z2693⟩,⟨⟨(R u71 Z321 71),Z4051,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1021 u92 92),(R u101 Z1933 101),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩,⟨Z490,(R u57 Z1248 57),(R u43 Z2230 43),Z3632⟩,⟨(R Z703 u94 94),(R Z1497 u94 94),Z2446,Z3868⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3982,(R u65 Z64 65),(R u65 Z64 65)⟩,Z904,Z1753,(R u62 Z2771 62)⟩,⟨⟨(R u71 Z362 71),Z4073,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u30 Z1094 30),Z2011,Z3339⟩,⟨(R Z545 u107 107),(R u30 Z1305 30),(R Z2270 u107 107),Z3712⟩,⟨(R u71 Z751 71),(R u30 Z1514 30),Z2484,Z3896⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4003,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u51 Z926 51),Z1842,(R u57 Z2927 57)⟩,⟨⟨(R u65 Z430 65),Z4105,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u7 Z1146 7),(R u57 (R u43 Z2076 43) 57),Z3439⟩,⟨Z577,(R Z1365 u59 59),Z2342,Z3775⟩,⟨Z788,Z1580,Z2557,Z3913⟩⟩,⟨⟨⟨Z188,Z4025,Z188,Z188⟩,Z981,(R u37 (R Z1888 u5 5) 37),Z3083⟩,⟨⟨Z469,(R Z4150 u60 60),Z469,Z469⟩,Z1203,(R Z2164 u122 122),Z3569⟩,⟨Z637,Z1396,(R Z2380 u126 126),Z3826⟩,⟨Z811,(R Z1631 u64 64),(R (R (R u51 Z2619 51) u55 55) u59 59),Z3940⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3965,(R u65 Z25 65),(R u65 Z25 65)⟩,Z880,Z1723,(R (R Z2722 u55 55) u61 61)⟩,⟨⟨(R u71 Z330 71),Z4055,(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1044 u5 5),(R u101 Z1937 101),(R (R (R Z3312 u120 120) u126 126) u127 127)⟩,⟨(R u43 Z497 43),(R u121 Z1268 121),Z2238,Z3653⟩,⟨(R u7 Z713 7),(R u30 Z1502 30),(R Z2460 u64 64),Z3876⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3986,(R u65 Z69 65),(R u65 Z69 65)⟩,Z908,Z1758,(R (R Z2801 u120 120) u126 126)⟩,⟨⟨(R u71 Z366 71),Z4082,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1108,(R u56 Z2030 56),Z3382⟩,⟨Z549,(R (R (R Z1337 u92 92) u94 94) u122 122),(R u37 Z2285 37),Z3718⟩,⟨Z768,(R u62 (R u30 Z1519 30) 62),Z2488,Z3900⟩⟩,⟨⟨⟨Z158,Z4008,Z158,Z158⟩,Z945,Z1859,(R u121 Z2936 121)⟩,⟨⟨Z443,Z4114,Z443,Z443⟩,(R u71 Z1169 71),Z2117,Z3509⟩,⟨Z587,Z1381,(R u62 Z2348 62),Z3782⟩,⟨Z796,Z1585,(R Z2565 u58 58),Z3918⟩⟩,⟨⟨⟨Z284,Z4034,Z284,Z284⟩,Z996,(R u101 Z1892 101),(R Z3099 u122 122)⟩,⟨Z476,Z1219,(R Z2169 u122 122),Z3575⟩,⟨Z652,Z1402,(R u63 Z2385 63),Z3830⟩,⟨(R u65 Z840 65),(R (R Z1653 u92 92) u94 94),(R u51 Z2650 51),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3969,(R u65 Z33 65),(R u65 Z33 65)⟩,Z892,Z1728,(R u56 Z2754 56)⟩,⟨⟨Z334,(R Z4062 u60 60),Z334,Z334⟩,Z1056,Z1958,Z3321⟩,⟨(R u43 Z512 43),(R u121 Z1276 121),Z2262,Z3663⟩,⟨(R u71 Z733 71),(R u30 Z1506 30),Z2473,Z3880⟩⟩,⟨⟨⟨Z88,Z3990,Z88,Z88⟩,Z913,Z1763,(R (R (R Z2857 u115 115) u120 120) u127 127)⟩,⟨⟨(R u71 Z370 71),Z4089,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1121,Z2055,Z3390⟩,⟨Z567,Z1341,(R u101 Z2317 101),Z3724⟩,⟨Z776,(R u63 Z1560 63),(R u57 (R u51 Z2499 51) 57),Z3904⟩⟩,⟨⟨⟨Z164,Z4017,Z164,Z164⟩,(R Z968 u115 115),Z1866,(R u121 Z2940 121)⟩,⟨⟨Z452,Z4120,Z452,Z452⟩,Z1182,(R Z2138 u58 58),Z3515⟩,⟨(R Z595 u92 92),Z1387,Z2362,Z3787⟩,⟨Z800,(R Z1604 u127 127),(R Z2588 u122 122),Z3922⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4038,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1002,(R u101 Z1899 101),(R (R Z3104 u92 92) u122 122)⟩,⟨Z480,(R Z1231 u120 120),(R (R u43 Z2194 43) u59 59),Z3610⟩,⟨Z683,Z1411,(R u63 (R u43 Z2401 43) 63),Z3835⟩,⟨(R u65 Z851 65),(R Z1657 u92 92),(R u51 Z2657 51),Z3948⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3974,(R u1 Z39 1),(R u1 Z39 1)⟩,Z899,Z1735,(R u62 (R u56 Z2764 56) 62)⟩,⟨⟨(R u7 Z342 7),Z4068,(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z1072 u69 69),(R u101 (R u71 Z1988 71) 101),Z3331⟩,⟨Z531,Z1288,Z2266,Z3696⟩,⟨(R u71 Z745 71),(R u62 (R u30 Z1510 30) 62),Z2480,Z3884⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3999,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z919,Z1818,(R (R u56 (R Z2883 u55 55) 56) u64 64)⟩,⟨⟨Z410,(R Z4097 u60 60),Z410,Z410⟩,(R Z1127 u94 94),Z2064,Z3433⟩,⟨Z571,Z1349,(R u62 Z2332 62),Z3760⟩,⟨Z780,(R u63 Z1568 63),(R u121 Z2532 121),Z3908⟩⟩,⟨⟨⟨Z184,Z4021,Z184,Z184⟩,Z972,Z1870,(R u121 Z2944 121)⟩,⟨⟨Z456,Z4133,Z456,Z456⟩,(R u56 Z1197 56),Z2148,Z3563⟩,⟨Z626,(R Z1391 u92 92),Z2373,Z3801⟩,⟨Z804,(R u30 Z1608 30),(R Z2593 u122 122),Z3928⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4043,(R u7 Z316 7),(R u7 Z316 7)⟩,(R Z1017 u92 92),(R u37 Z1910 37),(R u62 (R u30 Z3178 30) 62)⟩,⟨Z484,(R u57 Z1239 57),(R u43 Z2224 43),Z3617⟩,⟨(R Z699 u94 94),Z1493,Z2436,Z3841⟩,⟨Z866,(R u37 (R u1 Z1672 1) 37),(R u56 Z2666 56),Z3953⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3962,(R u65 Z21 65),(R u65 Z21 65)⟩,Z877,(R u101 (R u65 Z1703 65) 101),(R (R Z2694 u115 115) u120 120)⟩,⟨⟨(R u71 Z322 71),Z4052,(R u71 Z322 71),(R u71 Z322 71)⟩,(R Z1022 u92 92),(R u101 Z1934 101),(R (R u63 (R (R Z3236 u55 55) u59 59) 63) u64 64)⟩,⟨Z491,(R u57 Z1250 57),(R u43 Z2232 43),Z3633⟩,⟨(R Z704 u94 94),(R Z1498 u94 94),Z2450,Z3873⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3983,(R u65 Z65 65),(R u65 Z65 65)⟩,Z905,Z1754,Z2786⟩,⟨⟨(R u71 Z363 71),(R Z4076 u60 60),(R u71 Z363 71),(R u71 Z363 71)⟩,Z1103,(R u56 Z2023 56),Z3341⟩,⟨Z546,(R Z1312 u58 58),(R Z2271 u107 107),Z3713⟩,⟨Z754,(R u62 (R u30 Z1515 30) 62),Z2485,Z3897⟩⟩,⟨⟨⟨Z141,Z4004,Z141,Z141⟩,(R u51 Z932 51),Z1843,(R u57 Z2928 57)⟩,⟨⟨Z436,Z4107,Z436,Z436⟩,(R u71 Z1161 71),(R u121 Z2096 121),Z3469⟩,⟨Z579,(R Z1366 u59 59),(R u62 Z2343 62),Z3776⟩,⟨Z790,Z1581,Z2560,Z3914⟩⟩,⟨⟨⟨Z189,Z4027,Z189,Z189⟩,Z992,(R u101 Z1889 101),Z3084⟩,⟨⟨Z470,(R Z4155 u60 60),Z470,Z470⟩,Z1209,(R Z2166 u122 122),Z3570⟩,⟨Z644,Z1397,(R Z2381 u126 126),Z3827⟩,⟨(R u1 Z814 1),Z1641,(R (R (R u51 Z2620 51) u55 55) u59 59),Z3941⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3966,(R u65 Z26 65),(R u65 Z26 65)⟩,Z882,Z1724,(R u101 Z2736 101)⟩,⟨⟨(R u71 Z331 71),Z4056,(R u71 Z331 71),(R u71 Z331 71)⟩,(R Z1047 u5 5),(R u101 Z1938 101),(R (R (R Z3314 u120 120) u126 126) u127 127)⟩,⟨Z499,(R u121 Z1270 121),Z2241,Z3654⟩,⟨(R u7 Z714 7),(R u30 Z1503 30),(R Z2461 u64 64),Z3877⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3987,(R u65 Z70 65),(R u65 Z70 65)⟩,Z909,Z1759,(R (R Z2803 u120 120) u126 126)⟩,⟨⟨(R u71 Z367 71),Z4084,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1112,(R u56 Z2031 56),Z3384⟩,⟨Z552,(R (R Z1338 u92 92) u122 122),(R u101 Z2304 101),Z3719⟩,⟨Z771,(R u62 (R u30 Z1520 30) 62),(R u57 (R u51 Z2490 51) 57),Z3901⟩⟩,⟨⟨⟨Z159,Z4010,Z159,Z159⟩,Z948,Z1860,(R u121 Z2937 121)⟩,⟨⟨Z444,Z4115,Z444,Z444⟩,(R u71 Z1172 71),Z2122,Z3510⟩,⟨Z590,Z1384,Z2351,Z3783⟩,⟨Z797,Z1590,(R Z2567 u58 58),Z3919⟩⟩,⟨⟨⟨Z287,Z4035,Z287,Z287⟩,Z997,(R u101 Z1895 101),(R (R Z3100 u92 92) u122 122)⟩,⟨Z477,Z1220,(R u43 Z2179 43),Z3577⟩,⟨Z679,Z1405,(R u63 (R u43 Z2388 43) 63),Z3831⟩,⟨(R u65 Z843 65),(R (R Z1654 u92 92) u94 94),(R u51 Z2651 51),Z3945⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3970,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z894,Z1729,(R u62 (R u56 Z2755 56) 62)⟩,⟨⟨(R u7 Z339 7),Z4065,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1058,(R u37 (R u7 Z1962 7) 37),Z3322⟩,⟨Z514,(R u121 Z1277 121),Z2263,Z3665⟩,⟨(R u71 Z736 71),(R u62 (R u30 Z1507 30) 62),Z2474,Z3881⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3992,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z914,Z1765,(R u56 Z2875 56)⟩,⟨⟨Z386,Z4090,Z386,Z386⟩,(R Z1123 u94 94),(R Z2058 u120 120),Z3408⟩,⟨Z568,Z1343,Z2325,Z3746⟩,⟨Z777,(R u63 Z1562 63),(R u57 (R u51 Z2503 51) 57),Z3905⟩⟩,⟨⟨⟨Z181,Z4018,Z181,Z181⟩,(R Z969 u115 115),Z1867,(R u121 Z2941 121)⟩,⟨⟨Z453,Z4121,Z453,Z453⟩,Z1187,(R Z2140 u58 58),Z3519⟩,⟨(R Z596 u92 92),(R Z1388 u92 92),Z2366,Z3789⟩,⟨Z801,(R Z1605 u127 127),(R Z2589 u122 122),Z3925⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4039,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1003,(R u101 (R Z1904 u69 69) 101),(R u121 Z3149 121)⟩,⟨Z481,(R Z1232 u120 120),(R (R u43 Z2195 43) u59 59),Z3614⟩,⟨Z685,Z1447,Z2412,Z3837⟩,⟨Z859,(R (R Z1658 u92 92) u94 94),(R u56 Z2659 56),Z3949⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R Z3977 u60 60),(R u1 Z44 1),(R u1 Z44 1)⟩,Z901,Z1749,(R u56 Z2766 56)⟩,⟨⟨(R u7 Z343 7),Z4069,(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z1075 u69 69),(R u101 (R u71 Z1997 71) 101),Z3333⟩,⟨(R Z541 u107 107),(R u30 Z1294 30),Z2267,Z3707⟩,⟨(R u71 Z746 71),(R u30 Z1511 30),Z2481,Z3885⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4000,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u51 Z921 51),Z1819,(R (R u56 (R Z2884 u55 55) 56) u64 64)⟩,⟨⟨(R u65 Z415 65),(R Z4098 u60 60),(R u65 Z415 65),(R u65 Z415 65)⟩,(R Z1128 u94 94),(R u57 (R u43 Z2067 43) 57),Z3434⟩,⟨Z572,Z1358,(R u62 Z2335 62),Z3762⟩,⟨Z782,(R u63 Z1571 63),Z2541,Z3909⟩⟩,⟨⟨⟨Z185,Z4022,Z185,Z185⟩,Z973,(R u37 Z1873 37),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z459,Z4134,Z459,Z459⟩,Z1199,Z2152,Z3564⟩,⟨Z628,(R Z1392 u92 92),(R Z2376 u126 126),Z3803⟩,⟨Z806,(R u30 Z1609 30),(R (R (R u51 Z2615 51) u55 55) u59 59),(R Z3933 u60 60)⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4044,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z1018 u92 92),(R u37 Z1911 37),(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64)⟩,⟨Z485,(R u57 Z1242 57),(R u43 Z2225 43),Z3618⟩,⟨Z700,(R Z1494 u94 94),Z2437,Z3854⟩,⟨Z868,(R u37 (R u1 Z1677 1) 37),Z2687,Z3954⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3963,(R u65 Z22 65),(R u65 Z22 65)⟩,Z878,(R u101 (R u65 Z1704 65) 101),(R (R Z2696 u115 115) u120 120)⟩,⟨⟨(R u71 Z327 71),Z4053,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1032,(R u101 Z1935 101),Z3309⟩,⟨Z493,(R u57 Z1251 57),Z2234,Z3635⟩,⟨Z705,Z1499,(R Z2456 u64 64),Z3874⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3984,(R u65 Z66 65),(R u65 Z66 65)⟩,Z906,Z1755,Z2798⟩,⟨⟨(R u71 Z364 71),Z4079,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1105,(R u56 Z2025 56),Z3351⟩,⟨Z547,Z1322,(R Z2272 u107 107),Z3715⟩,⟨Z758,(R u62 (R u30 Z1516 30) 62),Z2486,Z3898⟩⟩,⟨⟨⟨Z153,Z4005,Z153,Z153⟩,(R u51 Z935 51),Z1856,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z440,Z4108,Z440,Z440⟩,(R u71 Z1163 71),(R u121 Z2100 121),Z3483⟩,⟨Z581,Z1378,(R u62 Z2345 62),Z3778⟩,⟨Z794,Z1582,(R Z2562 u58 58),Z3915⟩⟩,⟨⟨⟨Z190,Z4028,Z190,Z190⟩,Z994,(R u101 Z1890 101),Z3086⟩,⟨Z472,Z1210,(R Z2167 u122 122),Z3572⟩,⟨(R Z647 u69 69),Z1399,Z2382,Z3828⟩,⟨(R u1 Z827 1),Z1642,Z2647,Z3942⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3967,(R u65 Z31 65),(R u65 Z31 65)⟩,Z884,Z1726,Z2748⟩,⟨⟨(R u71 Z332 71),Z4058,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1051,(R u101 Z1939 101),Z3317⟩,⟨(R u43 Z500 43),(R u121 Z1271 121),Z2260,Z3658⟩,⟨(R u7 Z722 7),(R u62 (R u30 Z1504 30) 62),Z2467,Z3878⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3988,(R u65 Z71 65),(R u65 Z71 65)⟩,Z910,Z1760,(R (R Z2805 u120 120) u126 126)⟩,⟨⟨(R u71 Z368 71),Z4085,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1114,Z2033,Z3385⟩,⟨Z557,(R (R Z1339 u94 94) u122 122),(R u101 Z2310 101),Z3721⟩,⟨Z774,Z1553,(R u57 Z2493 57),Z3902⟩⟩,⟨⟨⟨Z160,Z4011,Z160,Z160⟩,(R Z966 u115 115),Z1863,(R u121 Z2938 121)⟩,⟨⟨Z450,Z4118,Z450,Z450⟩,(R u71 Z1175 71),Z2128,Z3512⟩,⟨(R Z593 u92 92),Z1385,Z2356,Z3784⟩,⟨Z798,Z1591,Z2580,Z3920⟩⟩,⟨⟨⟨Z290,Z4036,Z290,Z290⟩,Z999,(R u101 Z1896 101),(R (R Z3101 u92 92) u122 122)⟩,⟨Z478,Z1222,(R (R u43 Z2191 43) u59 59),Z3578⟩,⟨Z680,Z1406,(R u63 Z2392 63),Z3832⟩,⟨(R u65 Z847 65),(R (R Z1655 u92 92) u94 94),(R u56 (R u51 Z2653 51) 56),Z3946⟩⟩⟩,⟨⟨⟨⟨Z35,Z3971,Z35,Z35⟩,Z895,Z1732,(R u56 Z2757 56)⟩,⟨⟨(R u7 Z340 7),Z4066,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1060,(R u37 (R u7 Z1971 7) 37),Z3324⟩,⟨Z522,(R u121 Z1279 121),Z2264,Z3666⟩,⟨(R u71 Z739 71),(R u30 Z1508 30),Z2475,Z3882⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3993,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z916,(R u51 (R u43 Z1773 43) 51),(R (R u56 (R Z2880 u55 55) 56) u64 64)⟩,⟨⟨Z387,Z4091,Z387,Z387⟩,(R Z1124 u94 94),(R Z2060 u120 120),Z3424⟩,⟨Z569,Z1346,Z2329,Z3758⟩,⟨Z778,(R u63 Z1563 63),(R u121 Z2519 121),Z3906⟩⟩,⟨⟨⟨Z182,Z4019,Z182,Z182⟩,Z970,Z1868,(R u121 Z2942 121)⟩,⟨⟨Z454,(R Z4126 u60 60),Z454,Z454⟩,(R u56 Z1189 56),(R Z2141 u58 58),Z3545⟩,⟨(R Z597 u92 92),(R Z1389 u92 92),Z2368,Z3791⟩,⟨Z802,Z1606,(R Z2591 u122 122),Z3926⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4040,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1006,(R u37 Z1906 37),(R u121 Z3150 121)⟩,⟨Z482,(R Z1233 u120 120),(R (R u43 Z2196 43) u59 59),Z3615⟩,⟨Z687,Z1487,(R (R Z2434 u107 107) u127 127),Z3839⟩,⟨Z864,Z1659,(R u56 Z2660 56),Z3950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3980,(R u65 Z62 65),(R u65 Z62 65)⟩,Z902,Z1750,(R u62 (R u56 Z2767 56) 62)⟩,⟨⟨(R u7 Z344 7),Z4070,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1076,(R u101 (R u71 Z1999 71) 101),Z3335⟩,⟨(R Z543 u107 107),(R u30 Z1299 30),Z2268,Z3708⟩,⟨(R u71 Z748 71),(R u30 Z1512 30),Z2482,Z3886⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4001,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z922,Z1822,(R (R u56 Z2885 56) u64 64)⟩,⟨⟨(R u65 Z418 65),Z4103,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u7 Z1135 7),(R u57 Z2070 57),Z3436⟩,⟨Z574,(R Z1363 u59 59),Z2340,Z3763⟩,⟨Z785,(R u63 Z1572 63),Z2551,Z3910⟩⟩,⟨⟨⟨Z186,Z4023,Z186,Z186⟩,Z975,(R u37 Z1879 37),(R u121 Z3029 121)⟩,⟨⟨Z460,(R Z4137 u60 60),Z460,Z460⟩,(R u56 Z1200 56),Z2156,Z3566⟩,⟨Z631,Z1393,(R Z2378 u126 126),Z3805⟩,⟨Z808,(R u30 Z1617 30),(R (R (R u51 Z2616 51) u55 55) u59 59),(R Z3934 u60 60)⟩⟩,⟨⟨⟨(R u71 Z319 71),(R Z4047 u60 60),(R u71 Z319 71),(R u71 Z319 71)⟩,Z1019,(R u37 Z1913 37),(R (R u63 (R (R (R Z3232 u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨Z486,(R u57 Z1244 57),(R u43 Z2227 43),Z3619⟩,⟨(R Z701 u94 94),(R Z1495 u94 94),Z2439,Z3861⟩,⟨Z873,(R u37 (R u1 Z1678 1) 37),Z2688,(R Z3957 u60 60)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478513 ok2478513)
