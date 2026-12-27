import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s2482507 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 15301640271) (lf 286739) (lf 286739)) (lf 130303739125901) (lf 6510272597) (lf 141304224653533)) (node (lf 14026940553) (lf 99517749035156) (lf 141302345490653) (lf 3359035)) (node (lf 981871590655615122) (lf 106115691405495) (lf 16040960235) (lf 14362402902)) (node (lf 55528894341157) (lf 1925327) (lf 132507192074417) (lf 116560447045686))) (node (node (node (lf 10000375941) (lf 139652204838996) (lf 10000375941) (lf 10000375941)) (lf 12819243183) (lf 16846119067) (lf 9445881518900173848766)) (node (lf 10537312403) (lf 1107986125593821334) (lf 15772459235) (lf 3342687)) (node (lf 4228128799) (lf 7084410014100092207262) (lf 132507057873069) (lf 10469629980)) (node (lf 125906229436549) (lf 663631) (lf 811059) (lf 123157785346106))) (node (node (node (lf 1187977) (lf 138554572243056) (lf 1187977) (lf 1187977)) (lf 16174686383) (lf 123709890863261) (lf 3195139)) (node (lf 7822230220957683957892) (lf 1126004372998078618) (lf 8707908163813707907236) (lf 3408249)) (node (lf 35736342749213) (lf 811075) (lf 8855504637150434525356) (lf 11543371820)) (node (lf 15637733541) (lf 1008921229322190992) (lf 974935) (lf 138551351017536))) (node (node (lf 1302673) (lf 3691405331) (lf 69825364418591) (lf 3211553)) (node (lf 10805747849) (lf 8389140533) (lf 1908841) (lf 10470088732)) (node (lf 15100813457) (lf 1630279) (lf 140203773452463) (lf 12080242740)) (node (lf 102816082649251) (lf 121510330671253) (lf 8523833435) (lf 17047249022)))) (node (node (node (node (lf 1335429) (lf 16107044943) (lf 1335429) (lf 1335429)) (lf 1062946280693907620) (lf 794711) (lf 139105000063196)) (node (lf 7674638256168252833928) (lf 93694038668630720082395158) (lf 141302345474209) (lf 3522881)) (node (lf 6241394717) (lf 106115691372719) (lf 9224444023324234498218) (lf 15436144742)) (node (lf 99517413499043) (lf 1053962173398220994) (lf 9445818464107210014928) (lf 126456051843126))) (node (node (node (lf 13221666949) (lf 131955757547606) (lf 13221666949) (lf 13221666949)) (lf 16040452267) (lf 68725987057693) (lf 141304359002305)) (node (lf 117108525670547) (lf 3825655861) (lf 15772442787) (lf 3408231)) (node (lf 6375858207) (lf 1581121) (lf 139104396091621) (lf 123155772080156)) (node (lf 10847144907794593103878) (lf 1712335) (lf 2023635) (lf 138550948364346))) (node (node (lf 112711552966797) (lf 16174686381) (lf 139103053717661) (lf 3416479)) (node (lf 10671546515) (lf 4362559541) (lf 1892455) (lf 3539321)) (node (lf 106113677910173) (lf 1859779) (lf 69826572574827) (lf 123156845821996)) (node (lf 15637717129) (lf 14698586323) (lf 8523800631) (lf 647235))) (node (node (lf 1433735) (lf 12148170899) (lf 140202833862871) (lf 3227943)) (node (lf 10067542152) (lf 3557138461) (lf 7584161895) (lf 12214255623)) (node (lf 2617548835) (lf 1035941177349128326) (lf 9372022478413690945710) (lf 123157382692916)) (node (lf 837765199746654370) (lf 990909030104334484) (lf 16980599003) (lf 14362001480)))) (node (node (node (node (lf 1335443) (lf 17046683727) (lf 1335443) (lf 1335443)) (lf 1062946280693858444) (lf 696393) (lf 14093884496544902529086)) (node (lf 12013707411) (lf 93696104730989123407757334) (lf 9445746397716005126304) (lf 3195211)) (node (lf 121506572230805) (lf 140200686117023) (lf 68727060930661) (lf 94568469331996)) (node (lf 11611185285) (lf 15906513101) (lf 9445818464106941382832) (lf 105565599039546))) (node (node (node (lf 319495) (lf 126458870415456) (lf 319495) (lf 319495)) (lf 1450033) (lf 123709890977949) (lf 141304224686305)) (node (lf 14295474325) (lf 94905178124557991190806554) (lf 13134568226422340206628) (lf 3375473)) (node (lf 14966595743) (lf 106115624206496) (lf 139104396091565) (lf 138548935098396)) (node (lf 12282355879) (lf 1712209) (lf 2056371) (lf 12885549120))) (node (node (lf 918828892453707908) (lf 12953460881) (lf 9298167940976811278492) (lf 3211535)) (node (lf 14429708439) (lf 3959857197) (lf 108203214782563847118569510) (lf 3391869)) (node (lf 123708011454623) (lf 55531042021381) (lf 132507192090855) (lf 138550008840236)) (node (lf 127554490237064) (lf 14698569875) (lf 17114783927) (lf 14362001475))) (node (node (lf 927837191354318982) (lf 12550824099) (lf 140202699612319) (lf 3178801)) (node (lf 102815008792731) (lf 1564735) (lf 62129454227529) (lf 12886007872)) (node (lf 12013838499) (lf 876623) (lf 13577312605488510992432) (lf 138550545711156)) (node (lf 1417261) (lf 52232641372183) (lf 17114816699) (lf 16107044936)))) (node (node (node (node (lf 4630683653) (lf 125358553464916) (lf 4630683653) (lf 4630683653)) (lf 7449468967) (lf 16846135515) (lf 9445881521099734106334)) (node (lf 14161240211) (lf 105015642742935) (lf 6913040483) (lf 3342673)) (node (lf 990879889489084556) (lf 140200551866543) (lf 62129722466349) (lf 105563585773596)) (node (lf 15369281669) (lf 15906611405) (lf 1007715) (lf 12482895930))) (node (node (node (lf 1368199) (lf 131956697071716) (lf 1368199) (lf 1368199)) (lf 11215908654132681342992) (lf 123709890928845) (lf 1157564759124345056)) (node (lf 99516339626117) (lf 102816351084699) (lf 130307766132901) (lf 3482023)) (node (lf 12819095703) (lf 1153027620231053472) (lf 130307497500845) (lf 102266124582956)) (node (lf 127005875364007) (lf 101553310987325458780586000) (lf 1126035161941164210) (lf 123158187999296))) (node (node (lf 647199) (lf 1466419) (lf 69825498701915) (lf 3211543)) (node (lf 7896026205551422750854) (lf 8389091373) (lf 8781695141208057757862) (lf 3383707)) (node (lf 106113677893777) (lf 125908377182341) (lf 132507192058031) (lf 105565196386356)) (node (lf 102816082665643) (lf 51132995510293) (lf 206716105719864) (lf 15302418532))) (node (node (lf 10805715085) (lf 3557072917) (lf 9371954918370892693662) (lf 3359031)) (node (lf 102815008776339) (lf 69823216705591) (lf 15638257893) (lf 1105999)) (node (lf 15235113123) (lf 1679555) (lf 141303419363565) (lf 13087719478)) (node (lf 97318390292645) (lf 1108007568553951382) (lf 1711436586065690716) (lf 14228774996))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 15302516836) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 130304007577741) (lf 5839167561) (lf 1153060609606910172)) (node (lf 11879587985) (lf 99517749035156) (lf 123710025212065) (lf 3350935)) (node (lf 981886983952621714) (lf 106115691405487) (lf 15906726059) (lf 15033491552)) (node (lf 11611185315) (lf 1794243) (lf 141303419347177) (lf 117659958689846))) (node (node (node (lf 11074117765) (lf 123159664394326) (lf 11074117765) (lf 11074117765)) (lf 16040468655) (lf 9224371956933029675162) (lf 9408965512754617893054)) (node (lf 12147925139) (lf 1107989974220062870) (lf 15369789603) (lf 3391845)) (node (lf 6375612447) (lf 9371810785588751483038) (lf 139104127639781) (lf 13892812828)) (node (lf 1368103) (lf 647239) (lf 13651140118577370775602) (lf 125356808634426))) (node (node (node (lf 95117487743109) (lf 139654889193596) (lf 95117487743109) (lf 95117487743109)) (lf 132504104607919) (lf 139103322218653) (lf 3260675)) (node (lf 1237015) (lf 1126004372998013082) (lf 1044961022799544484) (lf 3424633)) (node (lf 35736342732817) (lf 1614019) (lf 9298226494919463764140) (lf 13892943916)) (node (lf 11879637129) (lf 1080978823360118928) (lf 974903) (lf 139650862661696))) (node (node (lf 1433745) (lf 12282405043) (lf 105784551419033653416149022) (lf 3277089)) (node (lf 87970997764232) (lf 4362444829) (lf 62129454243941) (lf 11543830572)) (node (lf 15101075617) (lf 56630687899719) (lf 8855513644349823500462) (lf 13893009460)) (node (lf 129204361715875) (lf 120960574963908) (lf 8523833403) (lf 647240)))) (node (node (node (node (lf 1597573) (lf 16107823216) (lf 1597573) (lf 1597573)) (lf 8707655931444491223180) (lf 712777) (lf 140754468831452)) (node (lf 1812127763) (lf 93696104730989123407855654) (lf 1153045214564942032) (lf 3227975)) (node (lf 88521223397525) (lf 106115691372703) (lf 1941613) (lf 16107233392)) (node (lf 125905692565667) (lf 7315529805) (lf 9445818464107210014896) (lf 131953610063926))) (node (node (node (lf 13221798021) (lf 138552827412566) (lf 13221798021) (lf 13221798021)) (lf 12819226791) (lf 68725718556749) (lf 141304358904033)) (node (lf 117110136283283) (lf 4362543159) (lf 1876069) (lf 3424615)) (node (lf 10805829787) (lf 11806208975238511067168) (lf 132507057823949) (lf 125354795368476)) (node (lf 11745419427) (lf 1695943) (lf 2023603) (lf 139650460008506))) (node (node (lf 918820095555379332) (lf 106114751766673) (lf 139103053652125) (lf 3547567)) (node (lf 12282159251) (lf 4362559533) (lf 108203214782563847118798918) (lf 3187075)) (node (lf 123705863954589) (lf 1613893) (lf 69826572574823) (lf 125355869110316)) (node (lf 96768164659336) (lf 14295916691) (lf 7986798647) (lf 1597519))) (node (node (lf 1433759) (lf 12550856883) (lf 123710025162911) (lf 3309863)) (node (lf 10738647176) (lf 8389042221) (lf 62129454243913) (lf 12214919222)) (node (lf 2886000675) (lf 4899528773) (lf 1974385) (lf 125356405981236)) (node (lf 1053937981860438178) (lf 120960574849172) (lf 16980598971) (lf 15033172040)))) (node (node (node (node (lf 1597587) (lf 17047347326) (lf 1597587) (lf 1597587)) (lf 1433647) (lf 794697) (lf 14093884496544902398014)) (node (lf 10403111059) (lf 105015642841255) (lf 1153045214564843680) (lf 3244363)) (node (lf 121506572230797) (lf 105015911309487) (lf 62129722662989) (lf 98966515908636)) (node (lf 15369347237) (lf 14832738501) (lf 9445818463007429755056) (lf 12482797626))) (node (node (node (lf 581639) (lf 131956428636256) (lf 581639) (lf 581639)) (lf 62126769446959) (lf 139103053766869) (lf 141304224686273)) (node (lf 12147925125) (lf 105015911276715) (lf 13134550210374361710628) (lf 3408241)) (node (lf 10671579287) (lf 140750441922736) (lf 132507057627309) (lf 139648446742556)) (node (lf 15503581351) (lf 62128917192781) (lf 1859795) (lf 13893107776))) (node (node (lf 385041) (lf 16174817457) (lf 9298154428528259072156) (lf 3260687)) (node (lf 14429905047) (lf 3959857181) (lf 128108608413863) (lf 3416479)) (node (lf 10805813393) (lf 125908377247941) (lf 140203907735787) (lf 139649520484396)) (node (lf 127555161342088) (lf 8043744303020015894674) (lf 16577781975) (lf 14362894422))) (node (node (lf 5436088337) (lf 12550824083) (lf 140202699579551) (lf 3326257)) (node (lf 120407194837147) (lf 69823350956091) (lf 7047258185) (lf 1597575)) (node (lf 11476983971) (lf 745539) (lf 13577312605488242360368) (lf 139650057355316)) (node (lf 3288703013) (lf 122609976533143) (lf 16846250171) (lf 16912449608)))) (node (node (node (node (lf 10000343173) (lf 126458065109076) (lf 10000343173) (lf 10000343173)) (lf 7449600047) (lf 14832853147) (lf 9445881521099734106302)) (node (lf 7748434236364146507923) (lf 855784546461073558) (lf 6778806307) (lf 3391829)) (node (lf 990878240020267148) (lf 140200551866527) (lf 68726792429613) (lf 10469531676)) (node (lf 99517413499013) (lf 14832738445) (lf 1007699) (lf 13893058618))) (node (node (node (lf 1630343) (lf 138553766936676) (lf 1630343) (lf 1630343)) (lf 11879702701) (lf 139103322218709) (lf 1157564759124213952)) (node (lf 117108525670533) (lf 138001260044443) (lf 130307497435301) (lf 3391859)) (node (lf 14966579351) (lf 140750441808032) (lf 139104127393965) (lf 105564659515436)) (node (lf 8486322024707295297670) (lf 132506252353741) (lf 2023543) (lf 125357211287616))) (node (node (lf 647215) (lf 3691421747) (lf 69825498701911) (lf 3277079)) (node (lf 10805764245) (lf 8389091357) (lf 9076843046387410583718) (lf 3441023)) (node (lf 123705863938193) (lf 1026937276964839618) (lf 140203907735727) (lf 12080144436)) (node (lf 102815948431523) (lf 12544200348022960848916) (lf 2056315) (lf 15436636262))) (node (node (lf 11879456909) (lf 11363446580124630417428) (lf 9371950412022486253726) (lf 3408183)) (node (lf 120407194820755) (lf 69823216705583) (lf 16175145191) (lf 1695879)) (node (lf 8338730055520019054755) (lf 1794253) (lf 132507192107217) (lf 12214403126)) (node (lf 97318390292621) (lf 1108003719927611542) (lf 141304224768237) (lf 14362001487))))) (node (node (node (node (node (lf 1106053) (lf 15435874383) (lf 1106053) (lf 1106053)) (lf 130303739076749) (lf 712789) (lf 140754468946156)) (node (lf 14027071633) (lf 12148048020) (lf 141302345490641) (lf 3375425)) (node (lf 1286173) (lf 106115691405471) (lf 16846282987) (lf 15301640199)) (node (lf 12148056227) (lf 1925315) (lf 132507057856689) (lf 123157516910646))) (node (node (node (lf 13221601413) (lf 125358687682646) (lf 13221601413) (lf 13221601413)) (lf 11745452199) (lf 1810525) (lf 141304359002353)) (node (lf 14295408787) (lf 9076653868811560468630) (lf 15772475619) (lf 3424613)) (node (lf 4228112407) (lf 9371810785588483047582) (lf 130307900350637) (lf 116558702215196)) (node (lf 56628540203047) (lf 778319) (lf 2056439) (lf 126456320278586))) (node (node (lf 95118293082253) (lf 12953460909) (lf 139103053717709) (lf 3293443)) (node (lf 47832447049751) (lf 1126002723126591642) (lf 1062975421309026468) (lf 3449251)) (node (lf 10625756950164884652048) (lf 1630403) (lf 9298240007367613317292) (lf 116559775957036)) (node (lf 15637815463) (lf 6107603027) (lf 8523800679) (lf 589891))) (node (node (lf 1695889) (lf 12550840499) (lf 123710025195735) (lf 3326241)) (node (lf 87970997764232) (lf 8389140525) (lf 7047274597) (lf 12080021511)) (node (lf 123708011454609) (lf 98530627489893313900199942) (lf 9372026984762365821102) (lf 116560312827956)) (node (lf 129205167055019) (lf 120960574963860) (lf 17114833147) (lf 1695816)))) (node (node (node (node (lf 1204359) (lf 16912449615) (lf 1204359) (lf 1204359)) (lf 1062946280693907596) (lf 6510256201) (lf 2089087)) (node (lf 10134659219) (lf 93696104730989123407855638) (lf 1013431976714698912) (lf 3293511)) (node (lf 88521223397517) (lf 140200686117047) (lf 62129722712165) (lf 16912539772)) (node (lf 125906229436579) (lf 14027432133) (lf 8892402629997261095088) (lf 138550679928886))) (node (node (node (lf 7231862348606289805445) (lf 139652339056726) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 16040452263) (lf 123709890978005) (lf 141304358904001)) (node (lf 10537312389) (lf 4362543157) (lf 59930162520133) (lf 3457383)) (node (lf 10805829783) (lf 141300197744817) (lf 132507057823917) (lf 126454307012636)) (node (lf 12282290339) (lf 1827023) (lf 2056419) (lf 13087801408))) (node (node (lf 918828891648401540) (lf 132504104607917) (lf 8265136760400524181660) (lf 3383707)) (node (lf 14429642899) (lf 4362559517) (lf 108203214782563847118798886) (lf 3219847)) (node (lf 12953329823) (lf 55531042054213) (lf 62129856897071) (lf 126455380754476)) (node (lf 127555161342116) (lf 14698602707) (lf 17114783975) (lf 1695939))) (node (node (lf 1695903) (lf 12282388643) (lf 140202833862815) (lf 3326247)) (node (lf 10738630792) (lf 8389042205) (lf 7047274569) (lf 12482723847)) (node (lf 11208532131) (lf 647245) (lf 62129856946225) (lf 126455917625396)) (node (lf 1053944579064430763) (lf 1761367) (lf 17114816747) (lf 15301640264)))) (node (node (node (node (lf 1597603) (lf 117661971955796) (lf 1597603) (lf 1597603)) (lf 3288719399) (lf 14967087323) (lf 14093884496544365527102)) (node (lf 12013723795) (lf 105015642841239) (lf 1153045214430625952) (lf 3342667)) (node (lf 720662262378037388) (lf 105015911309471) (lf 62129722662957) (lf 100066027552796)) (node (lf 12148056197) (lf 15906480325) (lf 1007735) (lf 13087752250))) (node (node (node (lf 1122439) (lf 138553498501216) (lf 1122439) (lf 1122439)) (lf 62126769446957) (lf 121510733455517) (lf 141304224555201)) (node (lf 14295408773) (lf 105015911211163) (lf 13134568226422339960868) (lf 3441009)) (node (lf 12819095707) (lf 140750441922720) (lf 139104127590605) (lf 98967589650476)) (node (lf 15503646887) (lf 62128917192777) (lf 1859763) (lf 116561118134336))) (node (node (lf 647185) (lf 16174686353) (lf 9298167940976408625308) (lf 3293455)) (node (lf 118209782145171) (lf 8389091381) (lf 9076870068535266394310) (lf 3441021)) (node (lf 12953329821) (lf 117111747289221) (lf 132507192090799) (lf 100067638165556)) (node (lf 127555161325704) (lf 1744981) (lf 16577781943) (lf 15033983072))) (node (node (lf 5436219409) (lf 6863008549520194945170) (lf 8265145767599913156766) (lf 3391797)) (node (lf 102814874558611) (lf 69823350956087) (lf 7584161865) (lf 1105992)) (node (lf 12013854883) (lf 12175328519692063703106) (lf 13577312604388730732592) (lf 102266795671606)) (node (lf 7315267629) (lf 1108007568553951430) (lf 16846119099) (lf 17046683720)))) (node (node (node (node (lf 11074084997) (lf 131955623329876) (lf 11074084997) (lf 11074084997)) (lf 11879702699) (lf 14967070875) (lf 9445881521099733975230)) (node (lf 1220629) (lf 1107989974220161190) (lf 6913024035) (lf 3211615)) (node (lf 990879889489035404) (lf 140200551833775) (lf 132507057873125) (lf 13087506460)) (node (lf 125906229502117) (lf 15906480269) (lf 1007667) (lf 116560715481146))) (node (node (node (lf 9731907717) (lf 138553901154406) (lf 9731907717) (lf 9731907717)) (lf 106114751783085) (lf 123709890928797) (lf 1157564758318907584)) (node (lf 117110136348821) (lf 855786745484361882) (lf 1062977070778040516) (lf 3252619)) (node (lf 14966841503) (lf 565315) (lf 9298240007368016167116) (lf 13087637548)) (node (lf 11879637157) (lf 132506252353681) (lf 1040503) (lf 126456722931776))) (node (node (lf 9961593105864873607174) (lf 3959873587) (lf 69825498701855) (lf 3195163)) (node (lf 10134659209) (lf 4362510381) (lf 9076870068535266164902) (lf 3473791)) (node (lf 123708011454621) (lf 954875284410613892) (lf 140203773485287) (lf 13087703092)) (node (lf 129204227498147) (lf 121510330785941) (lf 8523849851) (lf 16107724912))) (node (node (lf 14026940557) (lf 12148162724) (lf 1843297) (lf 3424567)) (node (lf 120409073868947) (lf 69823216705567) (lf 16175145189) (lf 14228185172)) (node (lf 1351717) (lf 1925325) (lf 132507192107185) (lf 12214460470)) (node (lf 130304007577771) (lf 1108007568553853078) (lf 141304224768221) (lf 14362992726))))) (node (node (node (node (node (lf 1204357) (lf 15436734566) (lf 1204357) (lf 1204357)) (lf 792728653582860428) (lf 6510272585) (lf 140754468946140)) (node (lf 14027202705) (lf 1499191) (lf 141302345474257) (lf 3440961)) (node (lf 2214830101) (lf 140200686117051) (lf 16040943787) (lf 15301927012)) (node (lf 15369281699) (lf 1925339) (lf 141303419347153) (lf 125356540198966))) (node (node (node (lf 11074183301) (lf 126458199326806) (lf 11074183301) (lf 11074183301)) (lf 12819226795) (lf 68725718605909) (lf 141304359002337)) (node (lf 99516339626131) (lf 35737953558581) (lf 15504007331) (lf 3359079)) (node (lf 6375596055) (lf 9371806279240076607646) (lf 139104127639725) (lf 117658213859356)) (node (lf 10846928735012479320070) (lf 909391) (lf 2023651) (lf 131953878499386))) (node (node (lf 95118293049477) (lf 11879686289) (lf 121510330736797) (lf 3350935)) (node (lf 10256777031044682629126) (lf 9224227823600260169882) (lf 1062977070777794724) (lf 3473785)) (node (lf 10805829789) (lf 1728707) (lf 1957999) (lf 117659287601196)) (node (lf 15637815461) (lf 14430150867) (lf 8523800663) (lf 1597512))) (node (node (lf 1302663) (lf 12148170915) (lf 140202833862875) (lf 3162407)) (node (lf 10738647188) (lf 8389140509) (lf 57731273498697) (lf 12080701492)) (node (lf 8265006124671624773776) (lf 963883583311200390) (lf 9372026984762097385646) (lf 117659824472116)) (node (lf 129205167022243) (lf 117112082825364) (lf 16980599019) (lf 14227767368)))) (node (node (node (node (lf 1335431) (lf 16913129596) (lf 1335431) (lf 1335431)) (lf 1062944631225090188) (lf 794709) (lf 14093884496544902529118)) (node (lf 10403094675) (lf 93696104703966975552176150) (lf 1153045214564941984) (lf 3342663)) (node (lf 121506840682651) (lf 140200686117039) (lf 62129722712109) (lf 17046757502)) (node (lf 12148121765) (lf 14832771277) (lf 9445818464107209818288) (lf 139650191573046))) (node (node (node (lf 188423) (lf 125359358771296) (lf 188423) (lf 188423)) (lf 16040583343) (lf 139103322218715) (lf 141304358772929)) (node (lf 12147990677) (lf 1531963) (lf 13134568226422340206660) (lf 3285391)) (node (lf 12819112095) (lf 141300197744801) (lf 139104396091597) (lf 131951865233436)) (node (lf 15503515811) (lf 1958095) (lf 2056403) (lf 12885491776))) (node (node (lf 918828892453732493) (lf 132503030833297) (lf 9298167940976811344028) (lf 3162383)) (node (lf 12282224791) (lf 8389140539) (lf 108203214755541699262988326) (lf 3375485)) (node (lf 15100813471) (lf 55531042086981) (lf 69826572574767) (lf 131952938975276)) (node (lf 1044931881714614408) (lf 14430134419) (lf 17114783959) (lf 14228676692))) (node (node (lf 1695919) (lf 12282388627) (lf 140202699612375) (lf 3244331)) (node (lf 10404368998033204142098) (lf 8388976669) (lf 7584161893) (lf 12483354682)) (node (lf 11476967587) (lf 745551) (lf 13577312605488510992464) (lf 131953475846196)) (node (lf 1053944579064422562) (lf 6376054855) (lf 17114816731) (lf 15435874376)))) (node (node (node (node (lf 873787397950718084) (lf 123159530176596) (lf 873787397950718084) (lf 873787397950718084)) (lf 4228259887) (lf 14832853203) (lf 14093884494345342271550)) (node (lf 12013756563) (lf 100617327796375) (lf 1859683) (lf 3260753)) (node (lf 990879889489084564) (lf 140200551866551) (lf 68727060930605) (lf 102265050841116)) (node (lf 15369412773) (lf 13758931085) (lf 974899) (lf 12482838586))) (node (node (node (lf 1237127) (lf 139653010145376) (lf 1237127) (lf 1237127)) (lf 62126769446929) (lf 139103053766813) (lf 141303419248833)) (node (lf 14295670933) (lf 138001528610971) (lf 130307766132933) (lf 3457393)) (node (lf 14966579355) (lf 1153027620231053472) (lf 139104127590573) (lf 100067101294636)) (node (lf 127005875298467) (lf 62128917192721) (lf 1728691) (lf 117660629778496))) (node (node (lf 385055) (lf 132504104607889) (lf 1826911) (lf 3326223)) (node (lf 118209782210711) (lf 3959791645) (lf 9076870068535266394278) (lf 3359103)) (node (lf 15100813469) (lf 125907840311429) (lf 140203907735783) (lf 102266661453876)) (node (lf 10994736874783114616866) (lf 5704818709) (lf 16577650871) (lf 15301640259))) (node (node (lf 9731940489) (lf 1482805) (lf 9371954918371161129118) (lf 3522869)) (node (lf 120409073885339) (lf 69823350956079) (lf 132506789404901) (lf 647175)) (node (lf 12013887651) (lf 1695949) (lf 132507192107241) (lf 105565330604086)) (node (lf 7315234853) (lf 999917328870719638) (lf 2072701) (lf 14227767375)))) (node (node (node (node (lf 13221568645) (lf 138552693194836) (lf 13221568645) (lf 13221568645)) (lf 11879702695) (lf 14698569883) (lf 9445881521099197104318)) (node (lf 46732801122323) (lf 1107989974220161174) (lf 15504023779) (lf 3318163)) (node (lf 2214846487) (lf 140200551833759) (lf 139104396091627) (lf 10469572636)) (node (lf 125905692565637) (lf 8707854109071898083468) (lf 811091) (lf 117660227125306))) (node (node (node (lf 1122437) (lf 139653412798566) (lf 1122437) (lf 1122437)) (lf 12953460911) (lf 139103322218701) (lf 1157563658807279808)) (node (lf 117110136283269) (lf 1126004372998078634) (lf 1062977070778040484) (lf 3375481)) (node (lf 1318945) (lf 581699) (lf 9298240007368016167084) (lf 11543314476)) (node (lf 11208532105) (lf 1080987069898670284) (lf 974951) (lf 131954281152576))) (node (node (lf 1187975) (lf 3691405347) (lf 69825364451415) (lf 3178785)) (node (lf 10805764233) (lf 4362510365) (lf 9076870067985174806694) (lf 10469212167)) (node (lf 12953329809) (lf 1026932878448541828) (lf 140203773485231) (lf 12080185396)) (node (lf 129205167038635) (lf 117112149942421) (lf 8523833451) (lf 16913031292))) (node (node (lf 10805715081) (lf 12148162708) (lf 6510338141) (lf 3473719)) (node (lf 837756402579759250) (lf 69823216672799) (lf 131957033582820) (lf 14362001415)) (node (lf 55528894275619) (lf 1794255) (lf 141303419363561) (lf 13893025846)) (node (lf 130303739125925) (lf 9076798001593970114710) (lf 139105067180253) (lf 15034081376))))))
set_option maxRecDepth 524288 in
private def p2482507 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc6418d8070926f11a42e7861c90c309b443049358306072a499c1db058924c60588449125f0f1c1f2492d82ae039234ac5eb0be2210a323c6470d2923a618188e89257103c3ff491185820b140978910925308ec0384927862e0a7a492c1b106260a6a491c0a704fd24862f3891f8bd20e2248ec2dd05921ce248dc30f062201c2456c1d302da0752353c8ad0d4d24660d88070922f0b741708750922b09240c981d4922709cc13880169223089c038485f8b86217a487c49f0979217e2ec885f11e924360c48282921714dc25f4909831209f2483c529097d24161ca83930c05240e0da81d09203179430148ff880a1d9a47ec5a7097d23ee2d282c091f318d419d48f7835a09b415046758b86096c154867504f523d612d82a904f523ce24c84e5096523c618685d10c3523be2df88ed855222fa475c20704120e7402548e9860a01c2473c1b111bf237c18488e58b560a8a471c22111c304bc03848df86120a6a46ec23f0362074a46dc23f00e1236635988d78da61a8a46ac40f0ec9234e0c2827c91a314c430248cf87920f92443c5cf07f11a2634488870bb123362f288628cbb13bc2ec46598cb21b3432e48cb84d22326051827e9127224c35148c7848a063c0e548c58a6e1812461c0a501d12306132827c8f9f1f3c00b48bf89d21762428c3cb01351b163e386f510a11a9636286a48f2b1e543778016917b189c3dc48bb832e0a1245cc7bb02c620ba45bc16301d522d6129858a9137226c3f648b384a61642458c137020122be05b85ab04fd22b636c86b091570be430948a980ba0dd432888a78d9a1a42452c4490c0d228e21d83e491430f1c1fd489f912a1ac244ec269015609fa44dc4fd0fe11aae36286aa912b1b6436b488f84fa09fc055885090fb17ac2dc46c38d8a1b0a434c49f09f2135a430c26f002d215e1e383f88cfb112430446778d8a19f2127c52d049e084403e85928c9b110421883888c97192c33b4577878e0fd228dc51b10ae155c3f784e50fda1bd43f287c706d2154c2bb8199030e005c32687e9104610143f38881108f02941e583e48c9b173c06683fc8afb10143f445778a36215c2ab87ef09ca1fb437a87e50f8e0da42a985770b4e16cc251864d07ea1fa420287e711020f941f180a50052005a2bbc8570aa61bd43f287c70aae0da428d84e10fde13943f685770ab6130c25f83950af615f41c481d5008200fc038835d079216e42e78823029e124a2bbc7e50f8e16ac2da85b70c9a12fc1fa857b0fd2122c20285768da30584038464d8fd6208c20783f5078e1f9a28dc8690fe6215c37a87e50ab621f43bd851b05561ebc129884706220c1c03886d10f2d146e43088690fe6215c43e877b0a36193430e4847911e0ce2326c6f50f8e211a324c0bd050515de44087e68a37155c3f785cb0dea1f942ad82f10bb21afc360864d0c9219e435185770f5e0c4418380710f2e095c12e828b034601043f781cb031e146c39f46d185b60cec0ac871e8aef156c2ab87ef0b96176436086490da21afc32686a70cf20bc42a386f50fca1f1c2bb88950516068c16782e505ce1e5c39f871f0636063c1248071039e011403f803d040e0ad40ed8115014e005a28dc17d032e1fb424c851a912b172c37a87e50b3a168412e84cd0f2e068c18d807104aa0b94173873f0e3e063c02281cf040e084403f82b50a1604642c0c4250bf115de2ad85810aee225244cc0450421225e05b8284912b0b9444a465780ba191c32b48958dea1f9439f818f059e0b9c10887970e3e0c6c02280708ceb19d4449c6490d821762448c2d50f2d223e0a6815f00e1222e0d181ca90c31d7c43487f311161e5c44788610c39223e183888e90c31d7c43487f310ae154c2ad85cf10c2223e17087ae911b05cc0dd488b90d20b543f9488984a60732430c7e90dea1f943e388611046101403887e702a2124c24783bb085a0e22443c64b0d912216296819d097d21f643487f30ba221f430e451b8a3612c2441c211041a05bc0f74881885a10e41c4487f8da61b4243ec30d0f5e0c5c167879690f70f442dc48798db21a9a43bc6d90cf121d606987e890d3215c2a986070fca1f1c434886f10d61faa439c2c90f2d21c6325868890df10cc222838890db030c146486b881e1f9a34dc6d30d3521a6217843f0711215e30c85cf10ae208a433c06100c60c8242bc61910ae1fcc2e787e90b521f943e388670a52147c2978389085e10143f383e307ca02d41af48678c32215c3f985cf0fd2180c21d8865880a1f9a431c43b0c05215e30c861f0b9e1bd43f288570f5e0c44187807110c3208c1de81650925215e42b82e50e7d21661de82550b21215e30f861910b214c43f9852d0fda16ec2d585d10ef6215c28585cd0fde139424c86f50f8e176436086490d4612c40be88610f5e0c1c3cb82d5108e1d7a430c2e104fa1d7a42ec6d10da61b0242cc61f10b20c64187885c90b3186430f85cf0dea1f9442c807106360c4442ec79710ba1eba42fc6c10da619d242ec2cf0c0a1fca42dc64f0d9619c242cc24f0b1e0ef4411485785521d7c42ac18f04f9214e15a820c90a306140ca8016909f13ec0da81d2909b0e1400b454d886e112c1c441a5834a153426648239096208c20587ea90971024424c4130fd1211e2d5827d04fe028c0598185002d211637582ab0de1) (q (ReplayFast.packedGroup 6 0x3aa520c73b0e861b8c1288a411231290e3a186e304a2281a520c5d714390e6e020862101da0e6c01080508ddf1bbc1ea85f714220cc251fc0d314391bbe18082d50e710ff608986ef13f609141fe4a3d8bae035c14f497d8b621872227c39907360832152c03700721c3c2e882a487fb17dc1ea8453089e284451e8339090209dc1ea8a23082210143e387e90bae25f4069836907f928f613b83d50bee28445118453140e17dc1ea8a1100821044202887590ea03aa377c11313e627ec12286ee9477034c1fb4a1393de01c4135803700720a6a4f7c79b13dd1bbe0ae833102ba0cec24382d506021e6c3778a13140d28e62d985af0a1128de1358a358be6077c15f485d8bba254442e85f89467076c00b4a318a5a131a089c2eb0226104439f4a2f8082038a515c2ed11230b5438b4653860e187a326c4110f2d044e08983d788221dea089c9fb13e6104444884110bee0f54508811305da1c7a089c4110f8e1bd43f28113047a092c4748652822710443f287c70c9a17cc37a81df02260aa42e18a2b040e142c290852502fa1fc43f684ef0bb2217c36083d7145b1b4c35184b488bf118422f88a8945719340ef85f302260832332c3750c8e199232fc1a303a5193e02e864f0d96197a514c52d0326131a513c06300c20c9a512c3ad0752124a1fbc3f70b520ff2511c00d006e001401a80c101c9114e1bb837f08a5270606180e68ca701c407882bd03b607ec4e0811485871abc32942bd858616c415e49138a1617e23c7c5bd0f1d106620d8419022a011c48944198832106c1604a218b82170c3c14a1f808a045250ec4050e8d286e18383369433154c290858e942f03240734113808e044c48982c4942b03341fc4a13808a1882260c193093e130248cc29f053a033c48c4a1182aa058c2274a0f88221fc2506c4e909ea1fba4bec5d312f9282e20b841507e920fe2de883e941300dc01a88b6940f0c2c1848070863f094446d431d863a0c7c0384a0581a603aa4bec1b512f928065008a0384a20cea500c38f13ff0ea41e149fd84a6058c19d46218082022230fc6210b4a187a4fdc4110f5d27ce20789f293f3010407649f7875e0ea42c849f5803e072a22ac1b30ac2135a227c45506f6113a4f9c4110fd527c6129833893df1bbc03849ed893e12842b449eb8a0e07aa4f4c18303b6081a4f3c1db02f527962ee861293c701140a9811c93c30aa43bb49df8b9a155c26a49dd8b9a129c2dc49db8b4a14bc30149d987f60ff41e6847693af091419949d58736012a4e9c2e10f8527461328282939f142c30449cd84b60a3a4e5c5a907c5272622483e4938f10cc21148e185420a7c11588e0938b0a6c0df828093870a042db83e6938302b40508016937f096c13d49bd869a26724ddc50b0989223e125823d00e1216e11c885b00b921be2d8870f0fc22644437888f104121be2f287730bca264441085eb0f5602c416987328af3179440985e70fc22644410886f0af126e61ca83e28ca3194402e49b786c6248624c84ca8a9b17942f385eb0f561f844098921136e15343b949b78bca264441085af1026179c3f0886f136b02dc1f249b3816e09fa4d8c5af07c926be05883e4935b04dc08149ab843a07b24d4c5b1134f065c13e49a5833a0a0a4d1c3970989268627b84be933f0354150478f8b861e3a349c69306e9267624c84ae9337034c1fd4999869a13c425a49838126260a4cbc193097d20fe2df883e932b034c14f4993808203aa4c8c5e5131f10443fa498d81be072a2a6c8130fc20b4c16887330ea6153429d860a931706b414e4989848a08424c3c353098926160248210930704cc081498183be083a4adc49f09f2256a4bfc8810332074425f84c3072a007c1ae46d1829e1b424bec0d30542039c075801b10c125ee06982a092f313e40e64977805e00c414749758baa175c40d8405104d25ce1ef835c8c2b1854302839312412556219895492e309ac18082c092df023c4b6c41b020125ae0af8251067125a6041807092cf067c0c580168af316bc2bc496386a60f8a4aac3c907d115e61f185e70bd20d4c1c445598e3a1b844aa84e1123e1ca438f84f509e613b4397872b0e5a127c2ac841108161c9439385d31102258c00b8187035e12fc2bc84d692c70f1c05280cd07ca12041fc488183320d64261455992aa1c7c276872d09e61cac24f84f50e5e247c39484e10e461c74370896307760ef4208840b0e4a1c9c1e385d30ab2135c0d989668ab315442ac8389110201c4232814f091d258e4aa871f09da1cb4279872b09ea1cbc48f872909c21c8c38e86e10822102c3928727078e174c4b182550482259e038846b12cb03441fc49638b22164c2a8852b11020e24232848a92c3033c038495f816e1c4a4aec3c907c5256e0c384be92b309040384957816a0f9a4aac955123e1ca24aac9550bb1090e12b824300e125564a887330b7617042e187270e2a11a406983f9078e1c944a9c4110e3d25462de85d8929f020c1118070923f104c38f4617893212c230ac60b0c0e147c297891e8b2b185c2ca8614929b05540ab87b8926b091449a494b8b920be414648f982c623e2468c63111a1252649f8071128f03c418a82c0927f076449f4945811e09fa4a1c54b0add25062d686088d231a441ba493f86260afa49ec8b70e0524ee2e8829e9273) (ReplayFast.packedGroup 6 0x266232cc6591481292e3b286470dc2248e13489228cb3181c30585e70bd214ec00540ef80260054357408b811603bc32c80c69483181c30585e70bd214ec519c01500261e52516c01500261aea3d6c0150f59284e11a857493d727ac38882cb0e2d27b626184bf072a0d724f5c2cd05c61ce24e3c5c9051504ce099809301b1215e2dd885714412606022820692ff1574252850892e7091c11d8a1292df09ac0ed8183035a05ec2d382a1053a033c18980710082091c0e54967814a032c06480e30db2253e020807092970c044a4c245066124fe0ed8a41002924d61398a350025245648a87fe92571f9420987fe924b17d4211491588121ff247dc3f707f2174c1b44883894216e2437c27304e20e0a3f0c0f70bea25c23efc399072a0fa23eec5f50f8e0b023edc5f1057d1f5611e824b0fa91f662d588fa819309cc1e580c901f2026a3eac8e900e203c415e47d384e20b123e7c5af07cd1f362db83e88f97096c14644dd84b60a2a26cc4d90b4e13723e3c0fd07051eb600986e08ef30d0c1f4475d83b2076c34f80708e7b009402540178e16005a38ec7030eb91bf6386873c8dc71bac38e46d38de21b4a366c6e70d991b8637e87ce8d971c0436546bd8e121af235dc6e10d751ae638386b88d6f1c3c35b46af8dc61aba356c6f50d591be62f488828de700a443743898df60e22341c6f90d050d1601d83448c8300e4320436787560d9a1b4c3ab06d11a7e37d869e86cb0e8c19f836487131bcc1c44015802a0e22005c00b0711004e0098388802f1f7400b475d8faa005a39ec7df002d1c763bc80168da71eb400b46cd8eba005a365c7d3002d1af63ed80168d771c7400b46b98fb2005a35bc7e1002d1abe39e80168d5b1f1c00b469f8f9a005a341c7cb002d0e0e1c18016868b0d1400b4347868e005a1bcc379002d0d0e1a1801686930d2400b46738d0619ca02ec69f00b9000e34f80028d1b1a7c34646438d5e190a34bc6af0d2d19a635e86688d171af434546918d9a1a421e1c6cd0785199e36586668b471b4c2d146558d721ada322c6b90d59168e35d85a280bb195402e40038c8a000a321c643000510661c18418921b002c4bf48a784d6252230ac3430c2922362df88be834b172c0d244558b9a1152260c4f90981220e1e489c690df0d0c4b9485f8a4e260230bc4e50c2d1bb6135893e8db309ac49246d784ce2432351c25d12951a7627e8914834f00c40d341a9806206a2231c3a508c50d96019836487730e841dc40c7805e031a33cc3af13d9109e18b84268cdb0ebc4a7464784ce24221aec34306b90f061d483c0877f0ea41df40d9806e0362320c2251119158e1d78562837700e40dd4477875a11da1e9c34707a50d6e1a1835a86bf0d0c1af4565875e15922b3c3af0acd11ee1d6847a88eb0eb423a4479875a11e21b3c34506cd15a61d7856886d30d141b44587845227aa215c5e510dd0446088896e864f0eb41d4842a82d305a41938a2a8a7b0c34316833887fb152c24c84cc87b30c34317833887af18bc234848e864f27ec19382a906620c041eb432782260f644fd83fd02d227ec29e84110ef60bb42ac86bf0db219e412d833105e223a4145828d0082068c06181d30396038c270832685870b0c02e453d8b860bb438a44278ba217c431143fd86020cc21bac375114e1a721e1c64100050e1601e81ca82d327ec089816907b20cc419d85f7070a0ff45038309061601144f18119014202b4081837b070e0e0c4418017084e011418683c287fb0aa41eb438586620aa418088e90ef201144f18a3307fa0284056838482d3044c1ec8168885712343ff43d9875a0ea4246892a82d327ec08985f702d20cec198830106120c2c503804513c6046405080ad02060dec1c383831106005c1ec84278c6e14f44b3820702e6010449a43d993f605a41988a07008a0c24180811302320c2c4f180a102060e1c441830d06760f0e2fb86390b0e18820b4c9fb02d20cc2193c09d02fa217a109c1dd041105a64fd8113149a246c3c78a4b067627cc31b81690426027408b8135064e089c104817d03260b543d587a70f46144427785d910ba1b041ec8a2c8427292c526891b067627cc31b81690bee293c0248213044e08240be819305aa1dd43d387a309de217a0b4c5f7149e01243c782f10a1608140b4809d022e04d4193822b039a13842ec86bf0d821b6436986d70d460b543d587a70f2e1774308854b04f21e944cc84f90f4505a60b4821380e204f41e1848c82d31e3c17882130456073427085d90d7e1b6433c86d705aa1dd43d587930dda1e643d3825b10be0a2c2ee861110ba05a42a4854b084e10ac0d483750c8e19b2527c119023a293c09a808f064e040c113837b070e0e0c10389670a79293e08c820d026a089c1934a4d9496018c030804513c60c9c08c80a102060dec1c38a4d11051a0636c8680949b188419d85870c5e0efa525c5f711d201144f183fd023202840568853070b18844f481930676161c1c88017070a14f2471c08311c524a612389289493128c0bd4a478b5a135a2d0c5a104f5290e0ed82be946701144f1820d014202b45194a418be60afa508c24700e1218644a86be8ddf02740be88f487fb046415a820682270f542fb82eb02260ff439d873d0dc61d0c3778a431422094411f8a4100e221840678a45807e))) (q (ReplayFast.packedGroup 6 0xc04135829c870b06441c24ac988b61164564494186b213144a084a1086611140054adb89f22b6a5b9c5230c090d9e01d836696e309ac0d8831305392dbe225860a96db16dc1fa4b358302145459a403d84a200f40ea4b6b925e2b0c1f14b6986660cd411f8b0e843f002400d8b0300520754261821f093e06ea267c4a7035e135a1ffc4e7099d03561e780d507fd2d9e07a811a96cb0a8409c829c8d4f1a9c2b74b638c36186409e847496c30f2c5af85b705012d7e0c28195068d2d76223843500152d6e1f383e507260d7a5acc03700720a82558c26915612d5e0e6801d03a52d56123803d16a706440ea498b84da262a5a8c19903a92d3e0c281950d6d2d3636588d384ce234a5a5c0b9168d2d262f5896895671c544918b4504ce1b8c5598b47832a0a125a2c715124609f413f818515652d0e3db82350e8d2d063dd82350e952cfe1f283e301560d0a59ec22703d52cee180833296730c3c59bc55b0c352cd624c84e309610ff62e283fc96670ebc1d686188c2b14a430a86050b5a1312598c4670bde1872597c4d306d12cb6136834496570bb416f87c0933f09bc4cf4a2d893e06640c3834509b525a613282c091cb1c8c516429b91ca0a6a459c633116504ae0958968965317ac2fa8a90964f1eac16d8732964b089c115817a953317bc2e78a9893470e744d14b0b802a2c2a591c3d1011e108a585c01300160e2413a8a788b3f167c257496192c22c2c3d042a384a208fc5038071019e0a8a590c5cd164125864b082ed0f51258616f879112c20ba439c4961848a23e22d0c5d512c112ce1f183e5069602742d084b296431584187861a963f0bc4202879f163b175c4ca4b1b819e03aa096c0ed025a03a258cc5cf07e92c5e0da85d50539221e0698469054216dc4434b1589ee243a587c159161d2c4e2a884a509ad25f63cd843712f92c4627a8796961f05240384997893e14b44cb4a8185d60bbc3ab8a810e2d2c360aa833a92fb112c519466d861a174419a833312fa19b2585c4130f2d2a0e234862b0c3103ce079842295032a040c681a115052c260aa80b101cd25f6096813112f92c1e1a68796960b153c2a488a89607006c01381d089d70ed427589429243138c2e2854b12410ff627183fc936f171c2a589b6960302dc4e14aff8556176257ec34b095d25f64be829e95f7128c26184bf0a6a0d72576ca590b32132a51ec739031e191c464828504d202cc3ca49d987ee0fec4ec85b7027a28f2537caed0979232613e819b0c8e23243ca49b5878e26d217bc2f704660caa286c50d14dd2be61e383e294ab152c52c85950bbe295257bc0af04fd2bd625285b895e702d41f3801f01d12bc621983e495df17843074aed80560d72575c6a70ae52ba628a8570955b17a421986068cb3196439c46a78d4e132a46dcae7155a281c0a488db06652b9e0ac8a0295cb04c423d4ae38a52181430a85ad09792b860ca81850f292b7e0c5819f10992b763cd85230a6a28ca56ac281138609a41338ad495b7127c26d4ad98186115c47d4ad78b6e0f92483c4fd120d2b561ac834295a70b84568c2cf0ead06261678188959b08945664a4384e2290a567c27301ea0b02566c17303d5256612a89589597063c4604ac986ca1a2c3494ac78b6e10f44d74ac587c60f94561c02906bd2b0604a80d88f9f1f3c1c989b092c3281c14e829f037225821e1c5d701a62282130c26d04de0d0a12fc25f04c20f0a55fc4690aed2af6307889f0add2aee2af861a83130b8417282e70eae1ce438b8a8103360624541c795150609a413f4ab9849a0cea442c4a311092ade0d086ae956b1c4449186ae95671c5405c86e29563029c1414aaf84c60a02556ca0706692aae125889892370cd419d824b12352aa605c80a70dc12a562a985ed0c3120161d383a3092e127c54a8804954f1b7c38d88a8954b09340b444618d261a2c454846106c92a0613e828504d2099c5404aa3833a09f2550c2cf05aa1d6254fc2f90c2124ee186893a953b1ca405380b90e392a6e13486e28faf0e841d3856e8e0b20043eb870511512a661e685b894d70cec5358334952f128c2624a958b7e132a348c5130d212a4e131830d05392a4640780150016004c37e4a8f88ae0ec424647ad8ff21eb2546c5290c0529465458a50951314c429d8a88951714a429a8a89901600540058013002d294641c88030a5e00540058a50950f179c2f48a4c950b1cd429d852714992a0e0538a8181721e5253fc26304fd20de3148635106d22f645e87c294fb189c312883294f70e841d3857294f30d1c1a485b894ef18d4319883294eb14dc30442fd8bc6049c17e41218242048c3094a73874e0e94307445d8bc6117417e42fb8bc60bec2a78610928325042624a7183360a12537c5130d2529b6179861294bf0bcc52f4a6b8616090a534c54b0b8a183a533c5490a1a15c217ec2fd0c2529962f385230c111eb600587ac94831ecc5204a2d801628b2531c5350a4629363b18a4c94c31dfc00a800b00261b8a46cc8d90ae1297e2f18a5894bb098c13e4a5b89aa136c116856494b317142a58610899f12642674a33801628ca52bc5310c15295622c845d1151294e3a1874f0a5e03be00580ee94a3004c35c4a4f8ec6182c303851f0a5e17a4526c0150026002c3664a41802a004c00586d28cb31e6c32c49998a2a) (q (ReplayFast.packedGroup 6 0x235c27387f904030b8449482650ec507be28581ff03fa14b42c184c90852109c3bf85cb0c821384100837f07020ddc32988130bba22243b185d90d8221fc2fc82ed03de23940ae892a8ca70eb41d78652884f0eb41d7826b084e204c33b875d96761eca33bc8030a8b171427087e50bb21b0446b84e7157110a62c181fd03fe076c2148b3b0f660ab43b18285014602cc34f442983fe1dfc32082ab0552231c3d94259901605cc1c08377100e10a42a181ff03fa096427d85450df601b403281b503aa1dfc1548763050a00fc051875c84b3202c40384291006096427d81b50a8910a61c0852d09ee2b342a242598efe170c4078807101605cc285838106ee12ac2a181db03fe07f410082590daa1b0c2ec84f30fc9096627d83af075216444ef88130bba15140d1837f07020ddc2fc842504b20bd43d986370ffe103c21487f911ca236408c811d01ea02ec34f42598bba17e4212837f07020ddc12c87ff0c6e1ecc17388e507520eb40ab848c88ff1fe420887e484b3170c1bf838106ee103c21487f911ca11fc26e828b0ec60964324447f8cee1b6c23f89e493bf0eac1d685cd0c56277c2d983f512292ae63fc892986fe0e041bb82e105ce1d8c32488e483df10941bf838107520eb41bb833709220ad43ff811903dd23661bf838106ee058c0aa87ff03df10a44724173901e01bc1c0879b03de07b40b7817311b224a43d949e9900e24ce27d8544925324a4463c7631113222414288c70b06038455c492985aa203a46cc2cf0f351f4e27485bf0552224c59a44e3846a145459a84e311b1165e57388e916d10a465b28b7100e10816148800f03b608142cb89e911c6060c494820f01e22eea2cbc1db040a2ecc15e4291801e002449981db040a00545d987d285130a442cb8288977b044c3da45c78b8e1d9a5dcc20513d2003c0ed8205177209c449480f1057a0b144718b2917770e6408c4bb983b608140c1820e976f144442e493f85c21dda102c00f001224cc0248205127d2ed60d789e69423076c00780091266284449f82bd00922ece0788929801e24a44f44bb18bd622925d6c43d0919261e0c58539130d284600782051762238c1108bad026a28425d6c1db001e002449981190fa6111c00a4b258a4a2eb2102c1db001e002449982710092011400a88e9127212a43e985f3026a229c1928b25045e08142844bb183b6003c004893304e2060c4f489810092005425487d3164a04d40384baf8a76149c00a4bad8a7200525d2c76f14b21db25a2c6050732181a58ac117023601e40264a9b85f2271a499c0f70bea21bc49947db860e1f6a4c1c3030579008e0aa802284af16c458a402384ae0934198898304ae093401186eb0efe23a4022811910a603dc299852114c1260e01182570eea2e2c3c6898305aa1d524c1c02304ae02bc08e8047153609fa12bc9830046095c08e807701d9095e4c1825716892e6607b81189307260c1298b45867618dc3c2840f1749260e01186eb0efe045c5a2837b1732260c0734b9991d203c41218330968b008c08e804d174e008c08e80250c6e1e1420783eb0f01253e129833080471bac3bf8b45129e1d545cc8637088205745d68243049a095c0118334975b2e640ae863706752eae023821097331e145cc840f0f012a6e1338a9a9753099413f4ba18606079415f4b99929e1d545a2828504fe227413381950dc5008e09a8285022a008c0264b0988261dea4a7cba117320ca4089878102aa2d14375877f04a60cc458480ed0272253a5d0cb990652044c3c08ba10aaa018c375877f05aa0bac3ba87370be623a40f282bf0a4216d42844b9997321e325a2cb450eaa0ca45cc878d02262e960588780973318cc21b844b17322e943024b45820a02e405386e304ce2d125d3c25306752e962f38a608fa717cc3e94ba38a3a12fa5d0c447086a29825ccc39917312e7e0ec8206973b17d45cdc0f705810d6e1ad802c973310dc28f8a60972f147c3024b9584ce09fa5c9c469142b0f3c50a445388a60c9a5c8c52b0a3a2a42327c64f0289279e13884a70306279a5aec3e516ba2d6a5c7c7cf16512e36299852115212ce607b8924960b1534219860288c30cfc2304967801a259a564c33f159125be007896e81fb003407e48a3878e228a2a2c3ab075e136229fc53f06fa1512230c3a508c12bfe1d38b0488bf0e9422f4ac9874a2b224cbc4f7132d2bee0048afa954f1c84553493f84e224fa470cb5911c128b627c8a2c936f138c4db4a8185b22a024dec5c315fd084e292821281fb17d407e4385848e0e12273c4e713792c563168b389507173c541499b8bae266a4d0c49f1341294e5448a52933f175c4cf40d58bae0352554c52916292a2e05e8aa89513149c54448bd8a462a2a41bc837117925fe2f6897e971718cc52b40ef8e8603ba519c79b1465032605280c8965f00e45974b298be62ca239ec3970e790da601d83688427062c1094b89823a045c02380f50d6d2dee409800b16f52e1e2d389ec970b02cc0ca828081b304b406c4b8383be0b125c0c5ab05012bf657e83e296ff018402080d901d52df6216843900292dee409801500261ada59ec38d13fd1f76293860a873f010c003802b003a07e40ff82c101120e7c087810081fb03f41398011000e0e1c3ee8b3d05892de60da85d515b52dde29b821096eb) (ReplayFast.packedGroup 6 0xc723a1c06512711c8e03289188df70194470424380ca090a368c0650da11b5603289108d9f019445346a580ca23a2038c06500e11a7e41e82e10f7919fe49f878c8cf7149c5bd46778be209c44ee46538ea60bac42145cb822a047420d8102889f0124103844f004e04722c8c9170f820bac39d43578a720d5a2c7c0bb06aa0faa1abc19f06ae131a2c2cb2b0e620b8438c458393a6210a2a2c449064e077c388447f945a25e2229c3e300520f921e6c3e307ca241456143ad893e299452d43ab879a2ce21d4c74514ea20621bbc81f0e62111c21a8a90864f1124219844511c907ae13582a080cb11fc3f28065101e24ac21d83a9075a102c24687fd03d6036c45141ef8bae09ac4ca41eb87560eb41fb416f82aa2522036c19504b1019603288130a8a1ecc0f5862f00d9019603285450f6617dc2b583a9075a18340b7863902c607bc3b1858303de1d8c2a287b300ca15ac30685f702de18e40b183a9075a2eb4176872283df0c9c37d819703de15143d98327032e07fc032856b0c1a17dc0b7863902c611f41ea8452864f0ddc3b180650ad618342fb816f0c7215143d983a9075a058c19385838ff2044c246436b848a05a2193c5450f6601942b5860d0bee05bc31c816306ee1d8c40184ef0a2211f4193842510ba0aa43bf836b0ffa102c3f243778df60ddc2c1847f016e03b401f835f16b6270c1e58185068d160e2a287b300ca15ac30685f702de058c31c416f8a8a1ecc0b7840f00da1ffa0b7c7f90b0605bc3b145838a8a1ecc17582ed0e861c8c1228b0c8a8b062417082e50ec62b2c3a1454389de26f2214c0b907ff011c08d43af869e12ba1c0c0af14fd07ae48a85cf03d50dfe02380ad02390a9e1e5834684b302cc14241ff815e0a12032c06503fe203a0f5c7ff07560eb448a840f0aee1fe2037c0cb05410196037880b075e0ea403284290b1101be032880b07520ebc0f581ff101e24ac318858f00de0aac156877f0ec6071c52e406f875201941d7880b0c62163c118806f09c20dfc1c08377054e096440985d90d9221c41ff8a3309cf17ac30244278886182a1ffc37f07020ea41d6837705e60cac09f82cd0922110c47242a7875201941d7880b0c62163c118806f06fe0e041d683770efe0a9c2ec86c910e20cac09f84910886239417182cd0e8628cc2f588d084b3174412c41ff83d607fc170876286d70eac1d6858483ff07ac17281ff0e850a9e1d683af05e20bd4409862b0c3d08060ce89d083ff0e041bf837703d60b3c519826505ce239413f80a70172242434f41eb80ca202c1d483af0f66094c0ff858e82eb06445d5416f82de227446985ca82df227414288d3032a1a7a088c25d153501be2dd85bd04b2204a036c16314490196405816f00da0dfc5448b8d00de01943bf811105520aac3b187b3031e2222088c80b02de01b41bf8a89171a01bc032877f0a5a200c49988070b7e0924285838106ee05dc0be811102ea1ecc444876305da2c344724175901609241d783a90b220dfc1c08377059e139c519411182fa202c036824900de160c0e6406580ca160c12481cd031e07ac3b14065849201940888763031e0a140e5801b015e23aa088c37f07020ddc16a82e10eba28ca037c80b00da14b4401837f15122e34124850b07520ebc0d18111054e164427084fb0382201c3f285430ec601bc1008175055a1ecc1b585f911b20cea1b5c4990d9e1b5443c86a506d508062ed85dd0402204a0bac3af075216441bf838106ee0b542138a3280df09241d783a90b221f9427d88070382138408881a300de0eb43bf81bb055205d41ff84dd05e2187c409854506661eca1ffc4990cf619fc46b864506d712bc1b583fe8b0b175c2bb42a780da0a9c3b1854388fe063c44b42a7901601b41bf8a89171a07ae495863703d504462df85c3022107ae17087b280db202c3a1806d03fe1ecc0f5880b00da0a9c214880e854f0e041bb85f70a861f940cb86fb082207be3fc8173816e2b52088c807036a1dfa036c80b07020ddc03687b304a607bc088854280db202c0b9874302de0dfc1c0806d100629441728b9080db1d0c1c083770956150c03681eb85ba1d8a0bbc4e502ed01b61bf838106ee01b44fb81bd059609f41328a3280db0ca427d880700da07aa0fec2a704b60bd44e341738e86202c1c0837702e607f44074173901624cc403816f06fe0e04528806d02e607aa214c631125509662f28625166508062e88b3283d71e6c16587b282e7094c088c8f9125501b6285806d0bd607ac3b18265058a05cc3198607022209fa0b9c1eb0ec6099413e818502e507ae27282dd0f66094c21441779126185a0b9c7b30bd612642df84e502e61d8c13282c504fa06544a2869e82e706041568893096105be405837f00de0e040b98a8914a629440f58acd02ee05bc4f4850b040213842c28259085316fc0c0861711ae1b042ec892b055a23e43d9420187520ebc45987b30a1616fc27282010bb21b0446b86170302096613e876284030ab4469876282e7202c1c08377101e05cc3a181fd8a8607f417287b283fb07fc0f7c4fd04a627da0b9c80b03fa07bc4fb817303ff18dc4954173901e07fc0b987b3040211fa0f7c80f101614b440181fd03fe05cc12c84c90a16160c21484270efe07bc27387b28b9702fc34f44e78b9613843f285d90d82)))) (q (q (ReplayFast.packedGroup 6 0x2f2e1938724979329d43d14a6d8bae16dc13583f90eae115c5364bc78b6e25064a0899a978b2ca436a4bc38306072c11d824700e12f0605680a10d792efe3b382df0e4d2eee3ee883f000a00fc57a823b03222ee60d881ca976706140ca871c972706140ca86d2967306140ca86e0964b06140ca86ca961b29fc46980a301661b2a57ac03f015a2bd232fc4e10cbd1de61a3877891bf010446f4af581c62b4e0a38b2492df24244b7829a94db178c5364ac783be1422523c1470229288621b8bb286c71cb41b1871e943f003407a8a1f00e128062978a4c93ef27743ab49e785c61c4a4e9c2df0e21172e2e58135022926860cd871c92cb028c0598a78923706d42ea82e3059a1cd43ab89e704d607ac5ac829101960e143664917836a175416f82dd13ba1c4413581eb13ce2d6414880cb070a1aea470c0ad0d9922ce0da85d504d607ac5ac8b6501961ffc516876f09de1daa346c68d0cd50ade1c982b690b321643034887808e1b8242cc6090a6218f233bc0b10ced215e48b877105ca1cd241fc91d0eae0b2c39a47dd93ee1b323c7cad3144a1dc215bcaa90a520d7401589a0837303c42ea826b16b21b3c03882b703720a723c4c0a1015a1bf233fc0a1015a1b2a33bc0a1015a1b822e3c3c916711156140819516b50f5e2f38af4854b02542e38772812b16fc2e1809513a620fc3c480d3054a20c4234836907ed0a9604a89d30b7e170c3c482a5081e206a152c369078502562e185bb0f1e0a943ee8a210dd611a422a80950c5e058c1eb8a0109251156234855709f618ac48d8a4710b2187c2d7822b12ca01c204ac5c30fba1dec22a87dd0b8602543c78a21054a0f1c33f85e50c4e238204ac5c30fba1e3c3bd82a5012a11562088780812b127c27c8455144216ec5c984690b860f1c42b809501a2061c33b84c306420d4c56388b28fbb0a943c785bb036a221c152878f0b761f74186862f16d225ac48480cf16191f763c782a50b821f743db497388222052152c5c312e6208c3c781b5054a0c34069829a92e71dec2098784854b16ec41180d3036a267c15085b704da25cc598878f0b8616f42dd82a49663103c579c4130fcd25ce06983c315e60d12486c5b5036a24344b940298052130a3eec5c105c20b7c16e82c90fba20aa563c5ed0bde0052459c6770b72188c563855d01fe005445984228fbb189c2e085bb14421c9c3a3879f08861f7418b8427166214ec49c4bb38896002a46fc15301c91e3e2e085bd0b761e3c387882d01a62ee446f87c3036a07ac16487aa91bf2d740dc88de95c706d45718bb2977316f42e0882d0f1e034c2dd81b5148a267c150826d0d6d2ece56d89410541255e1ac8956975f06d41514bad88e618725d5c1b50546074a5c8c3c716ae03b25c6c03f01d92df62f7846f0c452dc62f88ace833f0d640cf84c496d306d414d4b5d82be05340384b5787ce2cce00f8b5a965b17bc23786189217064c4854b2b81ce03b4068804100e12c960a9807092ff077c4bf441988322ce2587c7490a4e24d2586c1b515ce01c42da8b0b8ac22a0a581c589010f021c2c54a998be22a62332c66502892b9e5ac831d0e4510065738401081a1fa2573c815080e1f9a571c03f036a0a6c15089d116061d74071490d89f22432561c03f148a03a43ae802703952ae62f385e912652a6e05086d29533278c3674a478aae291a04ac3c711021b8c04a808d0b722a643e785ed14c1291e27d8a4695070d9c26f4a47948e2a0a512c277144a2a841708790944b28943e049dd93ba29ae16f889985921c5a336c6290bca19b234ac81f05aa1e72152c7850f721a5416f82e105ba0b2439488350e921e8418b826b159e2ed41608a37054a1c7407b86cf03222264005469584ee16b42d785e50be21a543e08aa10f21289616487a894231ed4503c2e1103d27de164879493d31ed44efc2c90f3927763c882d30e312266123853b1131276629184c493a716fc2e0882693a316d40da84db16ae2502441c5ed1105271e27c849f110225cc2dc4995888a24d24c8c991107213cc3f8499189ea13bc3f64973836a250456d437787aa0c9c1bb496f836201c24b3c933098525662b284de928b0f3c2dc494184de2cb249fc2d30e6124e60058013002a1b2a49ac0130016005438e493386b20d4c1c48013002a0d0a495c013002a002c35e49298c522292493c4a30b71131e1a98539098d163e223858e9237155c541491984d6249a488c5f11221245600a86ac8d2b0b84164867f0f521a54488c26b0b7123c601b803b07f519b633688f0921300dc01c829a91f3153445248eb902e110c39248e98c0e149c21b87ac91c7127c0c984c2812f025c21148e188760f3246dc3590d7517f6139871c8b2f1124304845307c614ec1af442b932210ac2fe89b110410196032859685230194148420580ca081246cc06516b90c7e032831e91a301945d748c780ca2c92459c06516f9229e0328bb891270194508412b80ca04aa447c06512810a8e03282a28c2b019430a488980ca2c2a409c06511b5203e03289d890170194587480780ca246a401c06515c5168603285a08fff01944ac47fd80ca29aa005c0650015004e03280128ff3019449a47e580ca259a3eac065111d1ece03289728f3701944b7477f80ca1f5200ac06500291d8e0328a068ebb0194471431d80ca) (q (ReplayFast.packedGroup 6 0xb7c3aa4bcf85be2f3a588cb110bb1209e2ec840509d2209a5e7c2f30c1a0ca46398757179e31d6202879e98e70bc462481ef11fe2e161358b17188a23045c288d31866232c35c817d0d7a14540bb40d7806e035c0384c71819603aa625c4f50fe517e62fc8a0f88221fca1f8c59515da16742f0828d07e2118a2fcca0f05c217e2602c4f9093e12fa2fccc4b05ce0b942fc8329059e30122fcc2e505ce17e427a875f156b2fec56587108bf330b462482e70bba176435f86c1112a21fc52c861105ca151c55a87130e6a1db40ab820511c2314c2128431088217e4526850b0be62b1a55ac2651569312e17882f305ea0b9c61682e518960ca46368c058f1e1c5c0ff8c0498db09ac61987130e6a055c5ce879b146e23846364c4b98961d52637c40507aa09ac4ba81ef053a06d44134c57840a315a636cc5308822932635c5d712f521ee2fa86e70d9a21bc43d4c698a7214945264c678a62139a632c0ad0d71318e29a80ee98bb17ac62d8c5c98c3004c005891498b3179c2f488e493cf316c4f38c5898bf10bc4724c5d8c0a181c5a28523085e239417180ee98b31cd415785eb09ce19645a2852718b1316e2218be098b310bc5264c57822e047407a8047002d31560b581a886830cf41a084ae98a7081408e8117008e03d43664c5181ea313408b4c4f8bea2b3a44fca73113e29ea626c43108822ff65fe85f30025100e069840298970b94173873703fe1c522cfc59f07b53126624841105561dea574c23515d1312662182ad188f10443af4403880620aa0dcc9e30372045a470c0a111c1310e2088c42988b065c4604c438c1a0ca45e7857c9883234c3564bcf84c6175c069807f188223dc5e74c4184c6175c069807f13362f4c47b80b301460d1a61fc0b30d7530f638f82e503fe1cfa61dc36914761fa20ffc18f03fd0cfe19f8341099530e61568756986f234c61ac1950d7528760f78a1c9867098c13e8c3191961abe0c78185032a1aba617c02506b92ad617282e709a62ad40c44c2d8c1a30ae1948082956b09f40138acb11a62ad22c9c52d0b2530562258c1498532d943ff81ca984f234c142827f032a063c13486ae8cb3181c2f5865890ab098c42a43ab886e0eaa612c52f0c15308e29d8a40982b14d43044be18bd6181a15bca8d056e2aa25ccc52703be08225a7c4371731275625084be9343112c42cc53b0c110c9646988cb169e096435b408381062f8442c83250ed121660418859106a0b843dc4859810621643b489d517ea1ee45f080b7134227aa576c54b10f22254576485981061ee442c8c0b85921e8242cc08317c217ac3dc82df05ba1ca43a4844910b12fd605788cb17672ecc1424be181062f6a578c26901460a02509c8cb0e39276625089d893ab099446988cb170a1c72478c3c915e1217e27c84c2901f149c0ef885f0412091c02540838106151620987ae81072cc40418325864a208a278c4d3050a227446981950df9134e5d48188864b02dc1e383e7050a09fc44e88d3032a16ac47883428107101c04182e101bf104c3f94083864a2cc441180b7078e24c41f383e5086613c42a2880f054e16ac1338b6d07f223c41a180df032a020c0e5836909a60752153c2a717c1203e0068c148a8b04c423b44558502065c22a44f1816e03b40738035007e0a9c0668c0a864b0c94203c4130ebd0c9e3c184070ef50c9613b8b31101e0b7c16e82c9064a24c420484f0864b1c444ee85eb10b210cc2228545064e149c273863d0492082410681830322275435d806300c20c943fc44f1977e1d1c3cf844917e9020e076812d0106059a1dac4f10a2a0ed45094c21807e03a260fc0f7086e0ffa60ec8d311961b8459c82589837234c465806d0da530662fb88a717e21b3260bc3a7074a1652607c199181d23f60c988fc982b0f3c06688fa982708ec5cf4c1184ca234c13f8b8501461b8a607c1870dc5268636b8285113a268256ccbe90509224e56c86128b1f224c2db85af07920f2c1a382bf0b1e077c0054c0d8bd616dc1e483cb180215140ef86090a762392600c2bf18020b12605c267068530262538c0784e221f2602c751059e1ce2601c43312652f7e2a58bde95ff165430985e115fd300609a810094e302cc5384bff84e621ea5f8c5eb014209cc07a8acf058a077c0ec8bf1022a045c024843700252ff613980f51706004a5fdc0af17512fe60cd828287ff02b41ff4b6d8b562db24cac4331329259613285eb12ca09fa144c02f00620a225fbc0b30c8e1aea5fac5eb10b12fce012835e953702b454d4bf1825e0c92327c0730c9d2fbe29b84e697db1d2c1a6873e97d70bd4179877491e70d344794be996b600ac1f34be788261fd25f2c1910d6d2f8e13182a717ba2f82153c03f006a02dc1408185032e0a9c5ad4be1816e03a41408b85006e06145af834307cd2f7e43c8895099a16645344bdd8146032c0744bdb93e6205a5ecc4090f6d2f5620787b4901f203c5ea4a2d836a175427c8a2d1205203e2ea8bd3104606d42ea80d3101e267c5b488f715860d12271c54b09c52f565ea85d710452f5e01a80e8939302c44e44bd586d2203c4114bd3806e00e40338069121207ac1914bd187922b12563c4a5158d203e069880e979f028c0598344948f03c452349f7859a27da03fc5d701a603a4073807f0df52f3622489b10c11) (ReplayFast.packedGroup 6 0x15ac2fc8033020e0ca438a81570886048c16e873717e208143ca417f93ba1c4a0a1cbf1040a29d41bf86b882431c4c39a8443183202b4629411f823e04842ce828c820f041c0a0c2cd05c628f44fb41079892041c34386c30bb2104408482df0ebd042627782650822269c3f6410785be15ac2fc8c4905c60c4c2b581ef189205fc195814305c600cc616847d0ad607bc2fc8c490656041c084814104f22544202825f0d821b1c2a7869b0caa0cf212fc951080a1b04363869b0caa0cf42a5825f05e61cd43b683610ed5097e4a886c70caa1b0446b869b0d7e21dc2028c17069e048c17982890eb6194432b8aff0d421a6412f433d982e165430885710ae6166c2ef85e107160f6c231833d06e9097e46b869b069e118c1b983c50bc210441ed83b906a215d412f84ad0b450d3e1a785130b3d0c4e36d86c30bb209e617981b983721cd20bfc235136d048e6088754813321dc2a583f114b100ce624817f013200cc34386c302460b245884123989215641c08c4680670264143856b0bf230b40f78c490652048c13b89dd123a0b242218b110d7e225419f8313046e08cc019827886c313e4485403394b200cc2ed8bc8867f138427484ef0f4a242c3d14313989215ac0f7832b0132048c1648b110d8e195435f889510f230b419489dd04ee05fc23e807304f31e9463a81b50baa034c4cf88f71775048e04c817f185a11f42b581ef0bf2312413c87570e2620fc2f184430372176435f86c1112a235c17d86130c222e942a385490baa06d409182370ada0c4c0698a6d05410c4e434876b0eb61b943b38a8308be125c1d7412382460caa0dcc4e109d213bc4ba41238bc61b942b585d90d7e1b1c44a865505f618445d281210a8e193c2ba850b0c1206d42ea85ad0b6225ec541409982fe15ac2fc8c2d1892183404c86870d862544274836305ba1b4204ccc49185a15ac2fc81ef02fe17ac306832906260b741b18123046e08cc04c83610f361bb41f781570886251c19f85d5036a06e45e980a1015a0d241a2884d12b10fbe19489170e590d8613583ee8133176435f8895050e15ac306854b15da16541b0803308ae28ec04c8b4282471834616856b0bf205fc62481ef06260b741b1832902460caa1b1c56b09de13d404c873e824704fc13b85eb04d611f42b5860d07aa176435f86c710f2225432a807306c6110c4a38123040a1bb419f85d5036a06e45e982a105220e1405080d3069221342b28a82867f1c240388bc113c5048e135874d0baa06d451f82a080e7305c2a58a590ae615c419f85950bbe17841c58073024619921f7c74d0baa06d415080d316850d8e2f5826b0e220d8c511872d176a1bb418a80710baa06d41c282a101961aea189cc49185a15ac2fc81ef02fe209c18a831307de08d4195868d0dce01c402088a709c213a43b681b5120622cc0e948a78ad617e46248c2d03de05fc346813f07de09ac2ec86bf0d8e225432a88a70eda17540da82a101a623fa453c713088608d4453468d87020ff646088cb186d0fbe2f582f30e6a1c4c37382050d9e110c47089e284f30e0450e89ea82ff15ac48d8105059a27ac4fb8263119100ce4a886c111ae1b2432586bf112a21e42a5849914b22bb41fe85950bbe17840bf8279096223cc289803282ff167413d817f07de10440d3868d06c90e7e1bd839e975717545d54ae38baa2b8a148c26b05212b9e2e88ae693ef0ca44fb49298bca24a2215c5e508552d661c783910c150e7e030839e88c32d64614403380661182327c3a10c9d2f0e5f78c5c975f17145ef480f86fa203a576c5c515d92b0e0028ac2938f17544e34ae389f22b8a148cb5905212e261028b88843f066410f4af5800a2bd25c2c00f17852df62ea8bae93a316ac4e841778b7e05da42fc49f10bd251e135894693ef04144fb4b2d8bd60b02486c5ab121924462e8891091c713e44714a2f82be28ba4c3c4a3130d1f2e04a87ca89bb025426e48e1815e23823c7c3290f1d265621d8994963f173c5be4b0d8b9e2cb2215c42b0a9924662e88918951f0e5c5f948a78a9615cc5478594813317ac2fb80990886229c53a8b0d0d9e278c0508c64961b003463d40998bd61bb41358c770e5610fc217853711ca077c25082c51802142404c85670baa16e250ec38114fe232c5fb491b943a0b7c17182f309d2246c3b649758ed61db4485c49f12151b461358c2d07aa10146378975062a0c4c5ac80710da2010407580d3161a1d9a50ec1ef18920b7c17182f3123617643b686bf0a962bb444a859506c2115c51d88fe941b01040e549b7988e0bce61888c083df17e461682f105e60bd45e781ef0eea1c542f5844302ae30443aa89b705ba1cda4dbcacf14861e561bf86e283df2f3c2fc81ef05e61c5c1c08757185a055c221891d0f2a2c7a0f7cbcf05e217e413581ef162e28320f7c2f1104e09ac2f58c49185a176435f887905ba31e40f78909162e0d8c56789b705e228721b1c26b162e07bc63c85eb0e5a1c9c63b8363124126de2f5879b14ea1b3c4f180ad0cfe1af435c89b70d592d0e2028b42904f09ac2f58c49185a07bc5c28b170e261db441384430a9613a43638c6d173a19545748c730ed51e56136826f06fe1e5263dc0050d7131e6221843f085e1c4451b88e498ef1cac53a871098e7298c3044bcf85ea0bcc5e787751822))) (q (ReplayFast.packedGroup 6 0x1fec2564595832a2aba2bac41d116115ce0c78ab08adb02e45fc454f831e0a0a289c4050d9512b63e886ff1151118e53985dd10190dfe31885eb0c0a181c5a28c5b06fd117e0d5817a884f17cc5c144038236045c024804517890ff65b3804917f90d6e173835a87e3215c27e852d032609241088a3107df0e5c61743db94de12fa1e2c2050d790e0635f889514e5050620284110fd1049e6168329024e05043928157078a110c60e876505ba27a41c08744878b049c0a087250652207c50882e50eca07fc3a24381840a19dc08e8c51110d050609382df05c605041798764869f0b9c40f4127985a0f141ed860d00020d3c1f783810822049a1c0c3ef06521cbc3a781570886047c3b782c90f4e2fc4102838087df07c416e82cb07de18c406289e7107d031646588d307e22fec05780c487e31c5c61a88c087df1cbc3b78bfb0f4d0f6e16f82e3136e05021e2c3c5141e0b842088c3d0ebd0f1617382e30ea20b343d48acb06b70b7c3b8434f86b630b41a783c505be104416e81278c621c7c093873e86ff147c62f435b86b6310c3c7435b87b630b41ad827705c21cc40ab8857040a1e2462886fd0fe600fc20180e286b70f6c6168c430e26215c1bf82050882313447086cd007e0644023835a87b70b7c1e2cc43188d0ee620887ec8703315c0568016869f10441a7405392120e045d48b491196234c05987c700a6033c08043af8fda104440c437f90ae07c43c7877105ce0dfa1c5c40b10290dfe39a871302ae08144708c5286eb20541b9c40b0fcd0d8e2a58ae8867b302419e43519696248c46986e0869f1f9c00087f0822316bc2f385e902210d3629187ac867f179c4ca433d90fa09cc1a243138a5612f217ec5f512650bde04089fe858708145458200846708cc1f242898176047213fc0a901761c7213cc89510ee178c44986a284bf2a3c1f5423788a62cfa119c3e308a602a41a141fd89422e8a0f7c5eb0c1106e62f58a74828b0d6405a83ea828700ac1a141278a62109a090c3c912660fac05a8347130e0052088c93307c5042605a8016820f2344304409981660684140407381461aea02bc0d31055014e2f58265057e2d24029827d04fe234c4848027011e2132029c855159a0a6a019c00b002a29e2014c02913d900062de8c49020e01cc00086870d861564208803310e61d7a019c7970596047a000c073020e15ac2fc80990212047c00081b905920cfc39c40018ad617e462481ef185a11f408380730132042408f80330886254435f86c7112a195460b883f0222048453a800100a6015c11982fb05ee153c0a287930f4618442b8866114ce0c4a000cc49185a15ac0f78073006617e423e810712a21afc08888770f960264084811f107e110c0908a7503fa225460b82890d82235c16487a3028608dc00081270c2616542cc856d160e12ba0a1cc49185a15ac0f78073006617e423e810712a21afc088887702422254144809908860cf419541218d7e21dc0fe81a30f96030c44a85db14b2184c30884570a8e0b2409087a4822331242b581ef00e617e4616847d020e02640848033023e254435f8895182e21dc14484430eae178c08886a305f6184c3088ba50346030c17e84570a8e000411b832b04f2142c30481218b5a16bc2d283f91505047e57b80af04d21abc14240338066041c039877505922acc3aa410983e20b2c41f80af11960316570828481330ca438b82cb0e2205fc0c788cb11a630fc1424073820e00cc2b581ef0bf230b4624860d065217ac12f80730d0a1a1c43b86c30ab217642a18443082204243af87cb01860b7439f8bf1040a29d416186b880e71834616856b0bf200cc2f5832900e6055c221809909de13d406281430e7d031616e8bfb0ebd02662b585f900e630b4221825f0c1a31240f78033020e17ac23e832912a21afc3608877112a235c1448c170132047c11b823302421f2c0fe80c3018a2fc41028a7505861ae400081270c2616542cc856d095e0d3435640c58346254435f88770f961b0446b8895069e049c06286130b2a1d1c2cc85470a9615b43a685d310d22fb42578b40869f254435f88770f96225460b8289000104860ab8bfb0241047e624856b03de30b423e810704be01cc4a886bf112a1b1c32a88770656047c1a780530a9e05142b885730cc60e2c34b841107710d3e2b581ef185a11f40838c490bf2254435f889504be21dc14484430bd60cf64e78278858700fc056892c8133254435f887705121b1c32a8895046a0cac4e782790a9e15c2039c56b0bf2041c04c871100e613a4277872d06c21caa039c25f189230b42b585f903de041c2ac86bf10ee0264179871303fa1f2c38885eb08fa01cc118823704660b0c63b872b087e10bc0c98b9911c90b0e2ac86c111ae1afc44a86df0e42000409386130b2a16642b684af069a1c7a000c895000101ce12f8c49185a15ac2fc81ef020e156435f887701321c443638655112a21e438d872108fa0cac08f80730e5a0d843958a67067a11f42ac86c70caa1afc43c889500e61cb443b811f0dbe17ac13c864f0a1615cc2a38609087e10bc56388e481330b741fe871280bb234c35d400180ba195c161866b0d42196c04c81a900021014063433d80a6153c0a286110ae21984189c5e10d2109e64a886bf0d8e21dc32a811f0c9e15d212fc60d185a) (q (ReplayFast.packedGroup 6 0xe0c426860d010620c42ef86cd0652183404186e10002005c16f837f0fb9177e00283290c1a020c1a4837906860e0c42688310dc2049c00084ab002e177c31884c50c162f0c0ce844313d520c623e86d1932a0e22264c4c91209141e2648506878b1b441e2481b91520f123f7cc0507890a3e14783c48b3f167c1e2433d867a0f12267c4cf07891ef658b83c48f4b2de41e2436186c20f123b6c4c918751d3642f83c4856f0adc1e2472d945a0f121ebc3d707891c3e5be83c48e1b21a41e2470b921a0f12384c97f07891c1e4e883c48e072da41e24701938e0f1237ac8e307891bc65d583c48dd72b8c1e246e795060f1223fc47f07890eb61d683c48dcb2ed41e2469f95b60f12320cb21078917564cb83c48ba7296c1e245cd921e0f122d0cb13078915a655483c48acf16841e244c189820f122b0c95b078915764bc83c4836706cc1e241af835e0f120dbc1b70789155e2b083c48aa315741e244ff8aa20f12253c4a7078906d60da83c489f717341e244f98ba60f1227bc4fb0789137e27c83c489b717541e244d9899219020ddc4c90375135e26f83c489ab13641e244a589ae0f1224fc4db07890fde26a83c486d3155c1e243238992159a0f5c4a5078901a624f83c480cf13242b4405f899213fa01dc4c906d100e642783c4806f13dc1e24035848a0cda007c6350c15003608782bc800b003c002800d0dd600dc1918035007228243864037801e001400686e50dc100d60f58287006a003c0028037001a0aa442286e701d60c8c0b186e1081e1c7201cc1eb0b8601a4033805f007600d40078005006e003401c86bf112a1bd43708405081e1c0438183f708ae11a438788ab13de1a7c45b86f08deb00ec0078005006e0034383843b0dea102c38088a1114624c405b85a50d761b9c16f86070c6a1bc2383c00f000a0034375c71d08261bd201cc1eb0b86176401d80390dea13b4279840b0e121c1c38085d315b51b9620886f4864702dc37241eb8dd601a40f582af0e161744033872d06462422396c6eb0e16175c3808035006e102449e470b8e1600143758039006e2f1c15041eb8dd601a4033805f13de1cb401b803903d51cb637585d70e171c0420586f48d3f003c002800d0dc20004093870b0c622f0a1e2c8f3106225d43b6869f107a245c1e2881a8d3f23cc418869f0f7a18d43f743c58d3e25d43b6811305d60bb416a874d0e5a0f143d247ef8d3e1ef4479883102c625d43b6870906760cd418f8245060a1d3416887a48d7b0a2c19a82510d490f1647988310d3e1ef40b183c50d7a047234fc9750eda1fbc194869e925717c430d861d1256161c15f82bd04e615d2495c01104e215d416047ef8fde25ac4ee874d12ea1db449582df0e5927764ba82dd0ed927561e483cc92d725d43b682c90f4924ae4798831087607bc29d8527125617dc384896b02491bb62f5894b0dda2d724e9c3e101d91af610287090d79273e48180f71629042e08587d0936f0cec19a824b0d490f1605080ad078925ae05d80a9078914f60788b2c84af094c316853d0ba225ac5ae825715cd26b601f8b508d2306b434849058c66094c29484fd0b16032c4738b5d0a7a0ce42b486790ec60df451780a507b51af6022804700921a9435e8905159d261e40587d103b20434106498384ca26ca4bdc62512010a9e05b82a69157178c4554937860e17c4317893680530a1413e85b5005125d646588d300da1af24acc23f0665251e2e7861a817f02fc142493f86760cd4185831e8cc72f8c09343df87920f7c331492d816e0a0248ec26d035a2834573491b819609bc46f8ae68fdf206c20887ee922f20f417582ed05aa1a7c3a6872d0f4a057421e820505121af40548c508513011c144490b8fa20462482c5f50be624aa481ca6506b22554005452b8a3a14ac00548ff918e2a5a331c5b30796198c1a348f388261fba474c267030a1922470ca250b22081454d8205023a045c02380f50da5234620e89ac807b066401e428f89f6274458b428b86760ccc0af86a4803f057c19d400796b60f9c003801e824b03dc08d8403008e21ba063c28f05160494063445584d202ac22a48c98bda2aea386c6f10dce0b8438648bd917a28ac49f48bd8ee20b6c38948b383461372458c0950b821d9a153c3e5079616dc15348a982da2a0a42ac8550e750e261c480150016004c1a1834707c5229e2d48032912716bc2f485e707d21f7c005835e910f0be413c486d8bc62a7a42ac5271845172e09785ca85fb17cc17e401f803e036241cc5f30b71209e1a5895c853b174414e47d1901607644c147958a2a05da048c40b0f6d023e0478091084d1e4e1bd83870a811d6e20587ae8dff06b45c2459389fa164a06cc0d901d11b9601b8bd68da306cc58546af834206341a342c782c22d740414179802205e42ba82c68d43139c303843315111a6e4d088e90c091a6629289d48d2f064c4ec431392660c4a348c1870399029e05c80a70d6d03ce23880f28d1b0b243d346878d0a274c39a468585c6199616e87128cc7231c262466190ee21b2328ca8914a6147c3a7464f80e21d0c59b45e1926a147c41945df917a294428f88388b4704bc190429d862e0a722cfc9050a6a243a2b1c62514ad141e28382290ac500ce1c4801300651676398844110690eae23783aa8b3717942f887a8895b) (ReplayFast.packedGroup 6 0x1da23bfc0950e921afc43c8769899613b43f14749812a1f8c27685d889970e8c1d384ca8e13149c384467b8cfa268433d458f840a163c11947298b6a0d643e684c5084a244a38ec77f040d05260a4880b0faa2e7a0fcc1f90efd0c2606580a111be246c038896f0612020a1aac247047601c2147c86f036226344734039851e00e213fc14d1635023e047827f0e520d5416d87a086ab0d5438e8acb0ed11c76047827f05da1ca2380c1930a5a13f410482290b1509fe1aa87010f720414122808f03fe05bc3b4827f05aa1e82380c3550e021da40c7889717b51c06170808e8bc3032c48c406f84de01ba107c1df0a4a083a2e3c4db16e906de27d81b71525154e0c2828089ab057c4fc447984a60a2a1aac3550ed211e45fa872888f31d24177808e872f098c4738a2f10de1d8c4e280e286ab1d24175808e84ff1ca43528159060a0c0c102804504fe045450f82b50e3a06444c0427f8e52081404786a502b20ca454e827f0ed205a440b427b80d216e20fdc77f0faa07ec07888f283ef0534121409984c60262047c08f0ed2234c46581f71765098627b84d483ef023c3b480b31425023e41a8bdb0aa61ee4047826106f60e1c2f48433079207dc154878504f60d542b585410c1109ee411870083ef10cc2f486090f721d241aa856b079210cc2f4838706f602542a087eb05d20b4430385d90e521e8441b86290d921b1c3f085c70c9619543c2825b072e027413f827b094609c460381f7173a152c18284f908f10e5e219837b139d0d5621985e914ee181a095c5eb16760c044b88335047e04aa130c08f0aa620d45ed87490f72209c1a5890b126a24cc1ca8355072e0e3441782610f0a23e453b8b6f09ce1782130c26110461c3c2b3815f0c41251e0a189f491f30aa40c084ef0a2a12d446b86c112a20ba441b88f90e51242e413874905d21ca422480b1129a04745328a8e904714c441148278e92209c22482e90e5120ce2db85a907ba20cc07680410e471d8c39148338b5216dc437815f06121c8a413c3e3078e208a2fec1ad13160a8c1848763115a21bc03b80810c410cfe43780ea811f154c3dc883517b6023c4ca833f0b5e17a449a853b07c609141cb82110306211c0a1433f8f72023c4ca86090a7624d41e485fd067e272439445fd8322060c423871c867f0cfc53a86090a76091416987a112ba0d7c01283bf1826242a049c4a709b609b42dc408f8f7209141be85e70a4e19f441381df173208340c881830bfa1c7402582c5011e024a413c5270bce19f42f0c72905a61e82298c03b07850cfe319853117160cfc302455397b620d441385e10aa620ca480c5eb0cf9154e2b583290aa617ac35086250105154e12485310ad60ca4615860d14fa17944bd8b05132a111450c855300760f04031806112022d8c23a85d10642187a480c9470786219a2f0c835104e2f6c19485e10ad624044ca85e7010629f427d8986920325ec04145e18ad60ca429785e1010615ac53e8369161a208a413cbdb106a209c16f8729181620cc41a85eb0cfa112437289a10a4e09fc0928934904f209c4db89970892240461549b7904e0ca431e85e50cfa265a413c9b70c02209c419c2dd0e91209e2858095055a20cc45f86c111ae13a40f885370a7620bc5878499104e12ba4dbc2c90f422ec44cbc2df0e51261e1b484f70c3618642c58b03027a1d0c110831d064125fe35282c08ffb1ff4199830910dd0a3e14780410ec5095e186825683ef07dc0f98570865b0cb418f8979819e0a6a4bac54b012a0aa4436896b90c222fa2fec2710bf922ce17888b28fd713d43f5496595ea2416067807088bf2414145814d0fa9078613881e108bd256e1288620927f00440ed8205180124f61cc89b88a7f07c429f491780be0732486c7bf10622432487c3c709f216e2049c093145d24364198a7708762f820bbc18102ed242e43786210d4a2522002c00515492426002893e8d7b001435e46ed800a1bb2085c0050215241600289b684af001412b44c9800a132247dc005130d0f7e00283de91e7001448542c7800a0b1a357c0050d5d049600281248fa300143e848e3800a2b4a443c005110d050e002814285170014145436b800a0daa327c0050c9d100e0028402846700141194279800a09e2090c005024108de00282368b1f00142c748b7800a2d823bcc0050ef122a600289648cdb0014336470f800a1c3a451c00515311066002841890df00145ae4869800a2caa378c0050de11bae00286ea80cb00140324173800a05ca095c00502550a8e00282a290bf00145af4813800a204a405c00510150986002826090a7001456f4807800a201a2b3c0050acd1ffe00287fe909f001456a47fd800a1ff23e3c0050f8d2136002886e8fab00143ea4343800a0d0a1a4c00506910e0e0028382908b00144264347800a0d1a3bfc0050efd0de60028378907b001447d4169800a05a23b1c0050ec51d76002875c863b001418e4743800a1d0a391c0050e45090e00282428dab001436a46cf800a1b3a352c0050d4901c60028070863f001418f483188261fc23eec82908161fc21cfcbc701a6291215dc1af09a9043e002838f0732011c078810f0faa113c108885303b20aec15c839f00e1008e3bb871500461e2a13ec5b104f9177e00283d5109a1aec1bb86770ef10dfe002832906f2))))) (q (q (q (ReplayFast.packedGroup 6 0x16b42f385e9126608dc2628301030e0bda180c5e70bd2004c222811085ef16b42f385e9126608dc26280270d5908de2ff8110838b011435241a7883e10842dc41038842040a0cec4fd110905ce2e7805b88d20fd202cc0db091d01560cb8af0801f07141848237101a0dc41b7836d00b6016402a83a5074e0e8400781730b9a18c440888090bba16f423184c90dee2af436e87610a16145c28886450e821c144028aa3033a09a413384c506b21a0a0b9c7b10e9208dc40680b709a5003e3a4800f100205cc27987e282e70bdc0b983691012069c23488110d6a0c021b4c2f702e608dc406800f100214441c0881108d2069a007c00f0fc50c0611b846310c225420b9c37106de0db402d805900aa16f42e086c31021003e0078761032e05ca17bc2f70fc6003c3b0837106de0db402d805900aa102c25683c7107a255c0b980cd031a1a0a17bc80105ee126411b837106de0db402d805900aa16fc27284cb0d561b6c23188110fc6102c01d84ad078e2c6217bc2f70e420dc41b7836d00b6016402a83010b7616f42e08811095a2a541b48b0d07b10c063f1880105ee003c3b084f3046e1c841b8836f06da016c02c8055081612b427c877d085a1da41ec86bf152a0c023bec3c716d51da617b8721085a0f6454a881112a21ad635a86ed0f611c861dd843909150bde0d387210f6213243b08163016e123c04780ed08720bda390c7210e9313243b04721846e20341b8836f06da016c02c8055016e24bc21e82e7154d1bde27a87e2810b123c042848a8af710fc30543cd8876122c294857b079a16a430c42a788760a9a361c46909591aa6209843a838b07143f142378fc61aa4007876104ce08da354c7e30d86003c3b0828308221aa2376c163174d1b0e3f1800f0ec2061411bc00f0ec20dc41b7836d00b6016402a841108161fdc20984ad078e10ec11b46b585562f8c3be46a9816e1fda353c43b0c0d09e62e48278800b0ca4002436b86520daa189c37b062519c60f88c0c8cdb057c4ad46678b9221b231fc5c911550b1e03182c68c7b0abc45e463b89fa28a22fcc5bd0bf118e621d88ea810718cc041447d88fa18e231bc47d0c75059e23e816688a311f4228444d88fa113231ac47d0c79124e23e863e878311f41e043bf88fa0efa23bc47d08ed11d623e8474811f124c047448d891a023a248c491011d123e247808e8917122c0474495892a023a0b0c161011d05960b2808e8297052c047414f829e023a0a8c151011d1196232808e886310c4047442f885e023a244c489011d10b6216808e82c7058c0474487890e023a1dec3bd011d120e241808e88d711ac0474485890a023a236c46d011d119e233808e88d311a404744818902023a1ddc3bb011d10e621c808e88831104047443f887e023a315c62b011d10f621e808e82af055c047415b82b6023a221c443011d18c631b808e887710ec047462f8c62023a313c627011d1736317808e82bb057404744d18c6a023a041c6250c62020a264c00f0fc511e631a89f287b30054009800b0d0504ae3198478801f0714007850b09921ec41ec84f50826023c09580950fae1ad436185d90552102c3be87fb02c606d41cf8c6a801f13243d883d909ea104c047812b012a003c268880d0702204416a8799081624dc3fd44d1874a0e9c1d08635119a218c40885db1579003e007880109be12742e687410a2e203431a8ab910c5003e288880d0876003a264c3d909ea104c047812b012a0ab42ec86c70caa1f5c53d850b046a1d0420887f7093a2004288880d087607bc1648798893b064c3f743d99012104c047840b08221fec3fb83d90c6e27f21ecc7b107b20b8440643d98f620f1c4e482df0e410e061d283a70742177455e430190222254231412b87b204ac408803b0fc6102c3fd85cf157e071620887f6834f1fec20587e28257071424c8801093a166404a812b14e61b74322838105520ab43be87b1060220240d3880d0c6a0f66047830988261f8a180c63309fa094c31b880d135a1a4434180cb11ce21bc198830106161e6418482db0e410e0604a81c50b320f64539412b838a166404a812b099220241c088be899304ac26481c50932200427e88028993025423183d98db61b0c3a4412b838a12742cc809505520ab43be87b10256203423186dd0c8a069c40483a384a61ff20d3c05b00aa0e941d383a3074213a455e889f09a2145c0d382390cce19c2095c2ad0f620aa43be881302561c841698798838b0e941d38095038a200427284cb10f21aac35f86db099220242ec82a9055a1df43d8825304ae2044231860f0c660a2c1ec44c9812a071440084e5099621e435f86a911ae2cd43a086ab0db60e941d383a3074222fc35382a9055a14443be87b1101a1bb43cc866d1022178c53441c5812a132440484e9099621e435f81c50f620ab445f41c58992202404a84e9099621e435f86ab0db60e9437b87e30826023c0b181c51022118c53486350d7a0f662f18798838b0714477877c838b058c2e883d9038a0a8a37bc0950992202427484cb10f21afc37b88ed0ef91bde27484cb0d561b6c1d383a307421bdc1188aea8def1f241b6805900aa1bdc1d28691135a1a0c065826f11ce24ec437881115fe0bc419844c9812a13f43bf82a9055a1df43d8825304ae1a4440889ad0d06132423186dd0c8a) (q (ReplayFast.packedGroup 6 0x1040e487070acd00e63878039036a136c1b7806300ae098c3de8397030a0654635830d0d41015e1b7815f00c61bc427085cb02fa1c3c01c81c5036a136c14a87bd18d60a84178830d01960a9435480090306129c40d85470aca0df41c385010a0a024c1e980ed0162014431083b10d1a0f5c2cc80570d57102c3f945998a2215bc35886b3112a235c25885990c222c9a1ebc76b10760b543d143d389b60f5c419860881270f4c04946a9836a0a5463587bd061a136c15080cb06de057c031870f00721aa4350c84506921594373429586de057c2db829501a6038c0138940852b09b413785b506de057c031870f007206d426d86e70d420c3414a856501c6009c42246a186de057c387833086df159c3b185b704de09b4381814301a60dbc35046a9804e03b2350c0ed0d37009c349c6ad08161b2a346c70f00721f721b7c0d302c6036c1f3840081af1e942e5836f0dd61c2c3de8367008208bc06b468387d6020659e808101d9049616e812482e70f1c0b9466f82c219a60a780708cbf0f2c1a346518b9e143430c80850ca2123a329c16100e1194618e8743045e168a245c9ff091504961b8874f05920b7c17087a70e5e21042f585f70cfa112432880b10249042605281088ca30b7432845ff8c6227c22e3c43b108d029e053844f8e26096646588d30d7630d412c417f82c602dc45b80ed172a115401f86ba80e702cc03940a7881205fc39885850552156435f8a2b10ee058c1758711048a252417886a509ba029c020865e82ff1024227872f01061bb413b87190d0e05fc397808317de17ac3978083024e0b743508710889f17dc15485590d82235c35f889504ee102430684050e4a18e4423844f0e320b74388817f033607bc338872b0a16114c1f184ef0bbe0d2c4ce86e4889f058c268848f0d7a115c31f8716847f08fc43742bb80d2137c44082bb0705106608b80210231105e2948608867318c419c40bf8c8e02fa1c8c08318cd066e334808317dd02fe44e86bb033602fa0fcc631116907160da85c682930eec1ae401b8bee0b5417686530f56006c399410d84d22512085c27312fe03e403840a78552170c02085d90d7e1b2443b864b0f96137406181a3145e1bbc0e5401b840a006c1be838703be2ff435b804703221c7200dc0a703f60434085801b16f617d407b88f3008a011c087c84d12fd006e1028049023203d407886b7004e113c00d821103b20e440448070821b029c1028b890fa2043407a8be50291029e08787d1014e0e645bd8417082a07e420c81c5022907e610285fe814f029c55586a5048a19ba053c329014e07e2087c0f7021e2dea0fcc1f911f60cc2087c20501ea043c35b466f840a26141088209008e077c35b8c4f16f5112e04a89cc860b13f41ed42b5810618d2053c7c3060a1f543528205014e0df41c381df17fa2f944c040a7840a1f0c35280450606202c18287d5014e0ad407a80f70d6e113c5bd40a7840a1f0c08a88f3014e1dcc3418b7b088e112c3374683969e10d4337c84302262082334cbef037218d421d4657931e2082326ca0501a60b1c37d4645916e2fa2120c197001200fc4d6809903a209040dd43978146032c1cb45ff815a028435b45fb8876180a161c2e705ca0b3c392874505861e722e5c6eb01961cb22e0cc1d05921d922ddcc1d0b5b277c3b2433982c60ce20adc15b00e115ee35282be8ae710bc21f87ac8adb10fc30144c98bd613222a7c311063d075e0eb866f0cd23152214c40b18d6205211ec80710de0c3c11e833287ff049c3da415182a2059403843218a9a2312159c111151902e619480b906421d941708a110bd6081433b842904e60acc34d86e1008e0ffc08a86010eba0832214c427080610dc22587ac864302e410282651516153a05cc3290f3a27a41678765103e0c8405c8a4a86430ca436b85730dc210a4023856d086e112c2e5811504c61eb4190875d0a4e089c10645798c4e1322299c3bd011d145e29985210f5914362e784690c390dbe26d836e89a71774265c96b14b1132631c8606897310bc21f8236895b034423b44638ec62c72210c0b717d203b459989c2883f107423b440d83fa259a1d0c11114ca3054009436980ee072a13ec439085a2982088c11106d209f42f581970741003e007850c87b3003c42d43ad801e29521d3c00f0cad0e9600786928743064c41f430987761252088c30902210e06623876486e31fc4208881c86df06d43864111822217a42f387ad00260054005836d88221ab2184c30906da04445798309081e0db206ac45701aa1d521b6c4d10af50c2613e85e90612065c531430984fa12e42f285ff0b4a14a42f485e70a6a004c0058015068a0eb42bc84ab14a204443d680010da617ec2f58add06da25d4607427d84fa0c243af811108221d92184c309022217ac2d683710a6a268c26283930c1613444c4836f05a21d14206873e86e317a42f385eb0b5a004c00a800b14660d0c16884c50a6e03ba1b6c36d02be24221b7c64d0f390db62d285b10e450c2613e81110af217ac2d6890706d20c0418482ad0ec90da608882f6861316b4483811104fa15e42de85e90bce17ac18087ad0f3a207429a87ef12d6297a180c0010d1a1dba17bc9fb0f6908de5208013002a002c1bf4111846e1aa408842378bce17a449985af046e0fa42228c60846f) (ReplayFast.packedGroup 6 0x2efc108867f1736228c1cc893881370b2416682cb0ece1c9c0ff8746809f015c00e87b704da06b414e804f0f3e0b2c3a34099855a05da027c0570ba201bc0278ae716ca0e1437f86ca80af007402b872701321d9c04d88250f6e0b7417082c90e8e20ac3cf8bef03720ad4221409b81321d9c02b8727105a00743db84ab024e02c416e82e105921d1c415879f0bd611244f186ce813300743db80991059015e00e87b7105a015c3b380998cc6098c4d34057803a0b7c3db404f807e010404c86ca8073013c02b873f003a1ebc03d875f0072029404d87f50bc2246c535409b84de02940658851003a1ebc30682c90f2e1f9416380f90db201c201cc01d0f5e1f9c04d87f5024e000425587f1113600e434e409b803a1ebc2f0887280f7063c5784057809e09bc00e87af00ae010457387f502e21d7c02a866280af013c00e87af05ba2f743af404f809e1f9c02b86ad04da06b4635857c80af00743d7816d0ebe015c00e87af01ba1fc403d809b0fea03ec096813584762ee2096c09b025a1fd2027c09b0fea03ec06e87f1003a1ebc03d804e81f700fc02086ad013309b4573407b82fa01ec3568185030e060c3af87ed0e7e0ab43ca407b832a064402b875e809f026c3fa804f036206b409686ac809f026c3fa85d101ba072c0e8805f009e1ab4136898b14922b9c14e875d048e26ac1be850311062a5c37980ec809f03740e8805f0396026c3fa85d1016a0d6404c802d0ebe01ec57382910b6a1f343cb84c51346080c16a804f08921fca04dc01d0f5e03743f8809b0c1a152c00087e70a621fa407d86ad007e02d42ca875f055a254435f86c7112a195452f879701da0b1c09a82910b4e06fc0cc81910fda138c39f41bf83960744118805f0ae20d644dd4135834606c414a866881f700743d780010fce09b407d875f016e154a07dc01d0f5e026c15689510d7e225452f87970f36015a06ec01d0f5e037427e81350ebe03ec0df86ad038209b448e825515cd06fe07d801d0f5e04d43af80dd09fa06fc0e0c7f5024e0b7c16e82e10e3e1cfc3f984490106295a0dfc03f02e21cfc12481cb036204b601f812d0fd21db4298886b08d104b620284090fce02d4096865301d905c600e82dd0f5d03ee09a875f01f61ab400e87af0322015a07dc01d01f61eba09ac6c501ba13f409a8263003a1ebc55780b70166049c3568325035a1744230413584c600743d7804103922b9c0b840dd803a1ebc06e875f04c604d401f804100721ab4573818502e31fd44968126826b04d4356816d8166165209ac1ad030a074207dc18300ad037600e87af01ba0b7439f80e30d5a06b40c181cc81c700fc5a940dd8492015a04dc01d09c213a427684e50fe21ebc3f6802700721a7439f80dd0d5a090404d40dd89da13a43f884e50fda138401c869d0e7e00743d7805501370b743af4039804e00743d7803f0d5a01543af80390326015e16e873e807300fc01386ad00aa00743d7803907e2020c30a4039819609bc02080a510a200e414f896f0b4e03ec2064039808200e409a81cd036201c201cc0cb04de00fc3ff81c316ca04d42d48b87014a026a013c26d035a061c5248691043a1ffc12480cf05360c540fe81ec803b009c0df80d301ba015c00e8171030e07242fe85a917d20dd420284110545007602b8027037e034c065801d0d25009e15080e3081e05b4152831f03a6015c01c8163004e061c02f8257072e0ce4318847b082a1d8c1de8494804f015c0b180ed004e0a3c065851301c505b602b81b102da034c0d680cb0d360a5a0b6c1b1067d038e0e088dd10de05b407181c718e21b820e3c1c111ba015c013829681c723744378057038e009c07180cf063e074c14c833082db015c0b688ad063e0a961858978838f0c3401c853111ba21bc58d831f115a1a4a0e0c05703820a940e3832d0736009c07180d307150e6e02b81c10dc205c4214432d933e0e2a0e3c32d061a00e401d83c3054a015c20586cb164a1d9c0c181870e8e017c175882b0c66204c20981c6872f058c19c86310a661d8a0e3c16300ae071c01c8183030e017c19c86310ec60ef41cd8494865b0a9402b802708260cb21b7c40b0ecd0cb60b180ec854b015c3f3830d065a1ab40ca819905490cb602b8187030a0a96152875e861b032c05280e2854b00e402b805f054a16a45f48027014a02c4356871f03061cfc17587f302560b4c3cb42a580ae07045ba879700de0a94356818305a21cfa152c0570072017c0c8873f05d61fcc31983a28543034c147c8e7067d038e473886f01c506fe02b81bf00821d8c14d405780ae0a3c484429588b62eba147c23f051d015e02b840b052a06c41508297019606b435680b510ca015a150c057052a06c414b886f035a291415086ad014a2192150c40b00af0a8414a81b110de015c43a82a38082118c3f442a1852a06c414b886f035a015c15080eb148a010423186cb014a25ca150c29503620a5c0d680cb01a61b2c05a8972852f21bc26a890501cd0a56196828f039601043b1833084ff104c26840938082222a02bc0570126072c147829701d5071640f80b50df9024e02b827f063d015e2d5805703860a8a02bc28f04de09b401f86ad08160e7c3654039836a1c3c01c81cb007e01042b3876304de09b438188450d5a0e0c1bc80d3081624e201cc70f0072))) (q (ReplayFast.packedGroup 6 0xa86035814d10d10a2e23b807100d60f1c41e80cd12da1f6415e857703ca002c1a241d983b2016210dc3c715f2211c229834282db05b4145416b8c5205aa10cc21904361372103c20700b10a7e2048413055200e43bd429d86860f9a11cc0390eed006e2fb801b0b0506c60d8805881d703ac04680ec836310f42c741a5983a1d9203ac8ff00b1003e24c854b0b921afc3638879112a195449081a503620d9403a868f0d1619cc007856f0ae20edc11c429b88ca123a14cc1e718010a5e28f852f046d0a563238058852729d402c4291887609ec42c850b0a4e08dc257834b02590a3e2de82ab05ea132a0c7c111031e105c31a427f8a5a0162127c24f00b109ee21d860884df11a432840578556015c3aa425d89fa23f2054c205087a0a2435c80a907f9095e0b183c7084108f6218823c843b15a41598c030439043e2fa815d086203dc08c8419008a043a0c5c18b00b1095600a800b00260d12126c1111189064e0c98058847f22b40dd423d847a10fc2ce423d9522110c472423185ca1d62112c5f10e86188a10ec111056d07fe126805883eb147c50041f386320afa0b5c16b10de0c3c4ac41e98b0e07a411284a48117022c12c863c83db26cc44e80b704ce30d414241eb8552007438a416b866a153c19d408b803a1c540b585590d7e225404587330c52096438982d1047a01620b5c2a9089d022e045801d0e2a18342b582af0c7e115c0b541d7878e221a0b5c4d102c6123c19a808f087e289c4ff408b803a1c5417c80a70bc609742e182590e260aa44ba85590d7e21dc34088950d46137431f845d05f6199c16884590a92022c158816b03ad07262fd85e70bd208dc2a641618b9e11a42bb83f5103a16bc0b041bd82461dd20d8c45915dd056e0fa81f30c2d052e088844314e904de0a5815a810f021c1e040ef832e213a05ec75b00710196077844900ca01643d78137017a04445328c15016206f209bc4d102ba06145d881b10b5e179c2f480bb015204dc48a40bd8fda11240e480bd0ebd07260e482a903a300743bd41c992521fd40e486330fe202c428a85bd0892197436088d703320d2c1f483c708121fa20e4c0b10361069e01c8782833313bc0d340ef80ca1f9a03ac54b06ca1a3c34580ef128615c403a83b3074e0bfc1d640ef8a1e14645648aef0749019602c80ef0f6a066413f8064838f179c5b9406580ca0b443ce41c38222063c60a8605086e0d320ccc3510ec903be077841303310706004894681df24c404840bd81de02f20dfc1b3039506f60de88f1126506f6224890314ca25541f483a1002a0d1a0d8c449031e182c44988a4834f060425a40bd817a0fa43e683cb10be19220ccc449020a13440ae8185099216bc2f385e9071204de224860b16b21f7c1ce84910152234408c40598e7e016409b417189a2058c35e416d847e1af209bc4110e89016602c873e819f110c0674131826e107a077c0bd11d20a144918142810b128c13885b880b3102c209874703320164077875115f202143be83950c15021657c82b302220d4c2fd813108ca021424540ef837e01660cc840b0e8e104c21d843d087210b43a8871101de01643a9816d09c213d427984ed0e9e1d2c27c806909fe1684206851d037a162a0b6c3c702e21cdc0d881a705520aac39a873b08aa058c0b641998826070421d8439085a1d44077805903321d4a0e0c40b0e8e0f1c20981bf0ea22724268892f0e7602dc34341bf88161d1c1e383e5036302dc058873505da1c420ccc40b0e8e0f1c209843b087a122424084870ea21c4441e80d1019a06640b681a709c213d4279874f0e961ffc28e858d09da13fa0b6c1710e6e0aa439a842102da213a0d3c3c702e21cdc2e189510d7e221c39c82ed13061cd20ccc413016e02c439a871105be1cec26882ed0ea10166208874508161d1c1e3841308d2173c2bb803b00b2173439d82e70e2210f44d7405988d201642ab85510cde123c21c842d01dd01661e385cf08d20fe458686190bda03bc21c80590f9d063e0888606831b044413d412989a6152c53481290ae215bc10b807507b1061626886a682ef10f449741718072102c39f416d831a2ada0b0c62b0a1904f60f588388263148c631412f886617a44ea412d8866257207dc331066611f40a840e183260da45bb40dd834e108a069c43d0465033e3138606813706d426d803907da2b9c18e85b505360f14482407f880a00e202bc039009f102c3af4039819e013c01c807f01c231ac0da85310136015c2eb80d30c9a246420785ba807300e402780d305262b0c5e340cf8072013c06980eb148a01045e38c6b0362033c0da409b8072013c069809b178e31ac0d881b50196033e038813d007628ea065c04102c203aa04dc04f0072175c0698a451586058414986fa8073013c2eb80d3163a16dc01c8bc707f22914235816112dd00e602780d30e06104c01c4057803a013c2eb80d311ee026c369803f140a015c00e80b50f6a175c06980cf163a0a6c2db81b107f204c406540cf958604bc0d880cb80e2103c0b0409b809e267c0da83cf0076266a02bc5d701a623dc00e80570da609bc03f405781a63082027c01d0f6e015c2e8804f01361e7c06582dd05ca1d9c454882a8197015c00e87b701361e7c48c80cf009e1784365826b15ce17c418b8747186628dc3d980430322) (q (ReplayFast.packedGroup 6 0xe72055c2ad015505ce046872b073a139438c89530e4a15644de82ad0e2a2f8c389413192a61c941ce845b123e05ca055c3e30e25017602e87190e260b8405541218a1a116a055c7130e621c64055841b0e5d02ae39889530e320b2438b82ad0ab215ac11085eb0156247c2bc40ab92a61c9436088d7011a1cac1ce849909ca1ccc31a825c811b0f6404682470156161438940ab87b2023412387310e320b3c1798716811b0f6409087170262048438b8719011a1c5415585590d92192c055809d07b2254c39288f502fa0b842c281b907c227641bb41218e3202ac21382c90e25023605589530e4a02344af83d90e32254c39282c90e2e066c2c2408d81560f6438c89530e4a04842d984a1094602dc38982c90e2e023435d845305c20dda046c08d123104864a98725033e02dc38982c90e2e24441e583df065a0f2c1ee812081570f6438c80ab0e260b84535819312a61c9439882470372223c1d0837681570f644a987250e32080438b82cf0e620bec1b4824701561aec2da819e87b30f6438988bb07b21c4c213c953016e1c921f1c2ab07c505ce01d817287c71c544a98be30e490f6616e87188777189c2fd439d8e32096434283bb073a1caa1ddc2590e261c64164871707b216121cec39d09e61c7a1cec2590e26161412c8713073a16dc1dd871912a61c94164871704e61aec1f18221056a18e4229422192a6139c1108be087c70b2438b85f712a61c94213837708a50e760a6871904b21c4c15685590d82235c4a9872505c216145358361073a1cac09e887d06ee0f8a20dc3911131053626d814c87c7125c0f7850b15f90f664a98725033606e42138bca87771c6412c871311320fb438c82590cc905360a6871486070c1c2f885cd02a218741818a1a861b0c1c2e683d8860711b418a414d89f613e439980a70e4d01766188af1083e0172098cab50e250406117866e800b04c417683290ad628ac1758101061a008c15485590d7e225443b83bb012a0bc4183828d0036030c05389e5000a1c9c22b8725078e20f2098c94f02030bb451582eb02c621bc0a681d906060af41f1810104e61f6c15f81310b4a102450a872687c728ac175886f03b20c0c15e816305da17d420d835108121c9c10d840f0e4901d60c58074815709a4055836887770ca412d802286f70f8c229835f06f60eec3908ae50929117e33c858c847f0d0c26141d3847e074a22ec82b0bba20b222dc71f08161c9a0eec4a903ba14220fec4fd03f90a461a3834308b60f9c148445b816e0a4620786e0844f0bec465841f0d7108861638bca80f7089c110820680b301ec02c425d852201620f8c25d00b102a60548058821f043c02c40e381c601620f4c1f103d10386070805888b331a402c445583e21e4a032c1f100c904d609a8058889f2ddc02c414b8296016221bc51700b110a642c805886430c8402c40bf817e01620cfc19f00b102e605c80588337066c02c439187220162107c20f00b1109e384805883f707ec02c442188be016220fca7100b106760ce8058883324fc02c44178cf601621aac35500b110563808058881b127402c44038dea01621fec4c100b10fc651a805887bf0f7c02c43ed8dca0162002c00500b100d601a805885130a2402c43d983e224aa1ebc6ff00b1041e083805882df05bc02c43d38b2601621e7cc1300b10f0e34b805887831a6402c43bd8c7601621dbc56300b10ece2018058875b109c02c417582ea0162090c12100b106e60dc8058874f2fbc02c436186c201621d2c9a100b10e8e5cc80588743203c02c439f983e01621cec67100b10e6e0f8883e872f07c442b4395970a01621c5cbfd00b10e260f88590870b131c02c43718baa01621b5c59700b1081610280588403080402c4369934a01621abc35700b10d9646380588427084c02c4351948601621a6c38500b103f60f880fc86932d5402c433f93ae0162196c85300b10c763fc8058862f252402c43158faa0162186c94b00b10c2e0f889ea82d305a402c42ff93c6016217dc6d700b1011602280588087010c02c42038406016211dc23b00b101460f8805083bf077c02c41dd83ba0162163c52700b10ade2928058854707c42a04047808e01620edc1db00b109161228058809b07c4026420b84160162106c20d00b101260248058853314e402c424b8a760162104c20900b1084610880588493148402c42478a6e01620c8c19100b1060e0c1805882ef091c02c412584920162077c24b00b1005e00b8177108204940778299103903be48680ee853304940bb884101de1efc23c816c82ef05dc14c876e82ef03bc179817705de1cba14cc17705da1cba077c83105320dc4151876f01de1fc42058257105103be151876f06e203bc151876f016e0dc2158c0b701de0a9645b842085471e9c0bb82d30e5d0a663df8125002f1dbc0368016851727fc047424d8ede04943df417782ee02c41b841e386d601620bbc7f108261044205881d02ee20a200bc8d31196005a0d5c4d5063e1a94198412b849a0162084c4a90356078c0bd4011889210cc222843b0bee17ac0b6812b0c020424008827105320052084c10909aa0a84352828a82130fb401c809d016e02d4052810907c21b8c2ef834506921b341518577095a2282151c3ed007216ac27c8c0109d2136433a82e902fa01642628245122d) (ReplayFast.packedGroup 6 0x146c20584110ae609bc40a41478bca18bc5cb40d3885e10fc49c405b868e0d14202805b0d9500361398271001a051c2db80d306da1b82089c329022607ec0b4414784e609c400683430b6e103c370867707cd04f63ac8bbd0f810486082823c801b0034090411b808e02b400681150572291c04cc3550322081a006c8e302ea09940aa800d00cb0e24074400d801a055c0a68099081e019204cc00d144216c4304814d015a09942db80990fbe04f204cc00d1442055c0aa80ad001603dc08d802512aa02640c783ab080102662d8800d144218240a68153028e026209ec2dd0701026604c813d054505362d8839f074a002a09ec5b10b56189432740e984621dc204cc00d015a16dc00d88d9024d0036471813d001a02642d585b5036613dc25240998132003447181e50b6216d409e85090b5606cc386817e8133238c0f285b10b6a04f42848523001a054c0ab8155015a16ac01f81b30dce135c498809902e6006a04cc22507e603a2006c8e303ca16c42da813d0a12142c1c3815302ae051c0aa80ad04ca09ac2d582af029a006c3a182251192003423a892f0132189429182c7002e05740cd82dd11a905763bb815d0379066e3ac87d30f75026647181e502a6053400d874302ae16ac09e88c90b6216d4284815504ca02620bfc53f02eb011c0adc191079d0266285838709260924295815b02ea20ec04c877082eb0bac118415b8eb20bac3e0414d91c607942d885b5027a14241c3815702aa0994135814d02b614ac0b9c12717a9056e0ad8bd50bf2049c40f82e5056d056e29182c70a3e049c3dd815b0eb21f4c3df414d870e051c0ab860d08ee238c0f285b10b6a04f4284815504ca09ac2d5803b0aee05345d8851f0c6905360a68249072e2f620aec0990f0d0536306832708121edc22e828f105104f647181e502ae05542aa8501045e088c2af800d003618d45f0813d04ca053400b876500021d620adc7770f0200043c5414d802e05343e082eb02e905360008a06827b16dc13882328273006c255813187aa04a609389fa824302b45c640fb82ae0012075c04101d62dfa05fc133058a0af409c8ac08177091419d402b944a00ac2c240ab8162001203dc2df000900ae21e8205036208cc32f80bb008e0a241f58137005601ea053c1110525022e217829a80fb0b74045401b864a1dcc03e801b108501f632b80a717ce10ac1928773030a1f0c16e82df00fa0012053c3250ee6029c12385230a6a2dec32b83c913920ba400240a7822218245f3843b0cad022e1748065000901f6215836b0792105a039c43d0009017633780ed01ce0104482405382560ad40a5401182ba00164a98725000a07b43894005800a1cbc02e85590d7e21dc029808b0e2e007438a80110e620bac1228421006a0c5c0b1886f08fa07642f887db057a0d442d582730aea1aec311803f032208b40e5403585e21a9419780730f950046029801d0e2a0014397803501161c5c39584ef00ba156436088d70d92192c4a987250bd605ac0c28733014e1c9c1e380110966182410d81810a160fb4002872f006a1cac277805d0ab21b1c32a805306521c6c36f80a709d6003a03ac2190ae2085410b84dc800b09643898053000a014c398863312a61c9403a86050c0e147c1bb407580a61cc431989530e4a179c62c8377184901ce0618992806b00d439889530e4a0444029891f030900d6029891f015600d4397863103fe09fc0c9841500f900d605585f712a61c9401a813d0e2d00d6055807302b6247c02e805300ea142c05f8193048a08240ec8151143600d439982f109a502fe03a850b00e615ac055815b123e17dc02e80530b9a1ccc26982f10326091410481d901f501d603984e90156056c48f805d0ab21b1c32a86bf112a014c19486df00ea173405f407580e613a4055815b00ba156436386550d7e225402983290dbe01d405fc7330bba04a203ac91f00ea014a055c2d90e2e0bac09840758be20c1c0904073817e1ccc2ee8069029a254c39280ab00ea01cc48785b90e4e0f2c35780a714ba1c52039c05d0ab21b0443f89530e4a099c13480730d76068439440758e26224417580ab12a61c940b985b707920f2c03a841911b505ce05f87330bba01a40a689530e4a01742ac86c110fe02142dc826b04e61c5435d80a7033e0d64393850b0b022be2055c0bf00d2053448f89530e4a16c42d789a90e2622442f985f505fa02ac472843915f20d9c26f85d2817f053448f89530e4a014c0b9871711221c4c16c80be82e7173418685f10c820c0a0adc053012a16f42df85c30e261ccc38a81b700e629fa03ec24504220ef427e873d049e12fc03e862d08bd04f605f863c81df2a5c0ed827105fa15ec077820880eb254c39285b307920f2c03a86bb033e0a6415b88e48263311438940ab92a61c940a68069006e04f418988e4811b099c493405d923e254c392805303d605fc38940538e3202ac38c808d0e5604c4399805d02e60b94398891f073a1394363865506c61cbc31780530d7e22542df89530e4a056c30985db0d4d056e1ce81310e66247c0ad813f0e320234395805d02e60b9439884e50d8e19541b1872f0c5e254c31c8457091d056e38c81730d9221c40ad832b00a704c4399871905ea1c54178805d05ca1cc418580530d09056e046872b00ba05cc36088d702b6)))) (q (q (ReplayFast.packedGroup 6 0x6a08dc5ef003504562f6801a8207173c00d40f98be2006a079c5c903ad00ae1c4802a81c3091407040ef91c21612067c111028103060c580ee817314540cc40b189fa090204dc5dd0c2102662fa8bfe811309c420c402789fa009a03dc12507a500c6217803080f309fc0f8406f80121ed2035c7c100b6005a031c13700090186233801a80a71114214400d80d60b7c00282c905ba09dc0068061008a014c03181df058e0d54106406385be0014006815305ba011403582770592014c5a785eb065201e4035827705ba0b2416f8005001a014c2f582e100de0ddc058806280df09dc16e82c905be0014035800d00a617ac02b80ce80a7054c022806100de25f417f8119014202c408188d100ae0a4c093801b0c4e123a006c06b05be001416482dd04ee0ca4006806f12fa01ec00d8053024e196405882b501a62f341258a3280f701ac16482df000a003413b82dd00de25f461c82e1012a166c1db82930f4e1e8c27785d90d82235c0678057126202c433e83a50a1628cc1e4895501e60d2c03884af092e126427d83c480df179c163867d0012015c02d84430602182c010c6270035003603582df000a0b74194800d00420fc416387431202006c029812680430b7c002800d00d617ac16e832900de03dc0788071004201e600d83a5046d01be16f8005001a01ac2f582dd040a0b841948b2d058a1b543a181d90036014c038812701920ddc14485de80d70b7c00282e105ba0ca451282050f120034035806f00f20ecc1bb8057024101e610280f501e21bf4038804703b20262037c2050f12011402082ff02a605dc08a808901ee0e3c548406b8652289416f8005001a0b8416e820506fa0e1c0ef83ad071603c437e8047013100c626885e90c0d00be017803108961ba2031c00d00420bfc031404380c20d5402181910421018e03887430a79015e207800880730ab402b402d89b2082a004caf30012281c0d24009834a052c00d85bb0012189c16e83a68013063c004402183b207ca004c81900de00b4194801709ca052c00d809b00721e044de86bf10f212642df802103061f9c03c85bb0be209c420588150b9e002403181e10632156c0bc82248013052c00d85f1030604942e780090a8e13340d181cb039a01042bf80710e862eb2004c1db0296006c004804100d501e608f82050b5900260c18009000a01e460e80c080f3052c00d85cf024a0b343ce85f100d601e430c8625069d01e6076846f00f210dc105406b8b9e01c423982248043005c09286e1007e064407181cb165e13640dd87e700c601ac116822b081620540b08b1f086e082c023802102cd00b6037809b0296006c2b5802d0f02046c37080f900f61d9413180b915cd046e2e8818304da06b448e8b6506a903e6370803f032204d44b280b980be0d22016c287013602e43b282c905be1e7400282050dc219dc01f8191008e056c523802d03760d540e040b9883e0a54370406f903201bc01f809b023501be05c81af00de1b8404dc09b00b21d92037c0b90366068c0a5801b00de1e04155841f0eca03e400b85430d7e21dc16f844b000a030c57a40f9824a13dc07140b9817203e408dc6e107da1e7416482950ec903e60a5801b0322072c1aa841f0eca0b2416f879d000a17c418d80f102360b0205cc14b0036066c05c823b01361d9408f80f9000a0b343ce40b98172072a0cdc06102ee0d341ca81cb0dc202e6618876501370b243ce82df01720012037c4fb036a026c037806100820d341eb86e08173052c00d8b7101ea02e20a5c12702960b84161876480730dcc01c414b8296063e60e82dd0ec9052e0a585c10f3a207c0cf85eb0652063c40c83a90326066c25c817707861cf4107414b903e067c0a58126833f067c40f83290c1a0ad40e18126833f001409383290c1a207c2e0879d05c60ad41d3419b8c1a0e9c0dc819307460ad425c418f8956049a0bfc62b003505d6234801a815302a4194810f91720ac41d740a9865222e43b5817510760bac16a82ed03c61e8c0028819021e02a20bac3291172134435e833b0f460b44122417384a618c40a3416f88261fb20b5c40f00b5021e043858881f317c43a1807101f225a2099c13301c9059e0b380ec823b0474002410b9742042a0abc05b0fe5053621a8004828317ec29a85230da1044e3af82eb05aa1e5c176800502aa05bc10281130d4a19dc4fc41398872258a097c2f904f1034e21688ce80b718bc02d80d3025e058c045814106e904be317812f00b5034e02d862f01a604be21782b3025d034e317805b085e0acc09c405b80b6006c0a682970c5e034c21d860a81a70534069813980b6006c09c83fe81b713e41b340d381a618bc159852900d200dc21f843b07b5034e02d801b029a18bc06d82b30876034c25c4139803604e40ab40db80b6006c0a6862f007605ac11b84b90a5e276c0b983ff0bf616bc1bd892f1142036c1844173829a016c098801a82d7016c00d862f06fa147c0e4812982520ffa0aec66f10d1055e09387ba829b18bc376414782c60cea069c51f06fa1284182405b82d6053402d843f12f5016e0a381570bca05341dd815d00b6173c06984050f59016e2f2814702ae05341dd87ad00160054009805a82bb05344bd4157829a10bc4bd414d8a5e051c0a6846908ce24e42058c60829b051c2f2862f079a) (q (ReplayFast.packedGroup 6 0xbac0ebcc1b0eb1072e05788b7015e2b620dbc1b310d1066e4aa87cd114e0fa207cc0f9002a003402b818f880e059e618889682cb09cc0eb415d881e01ba091c10100de005408ac1bb03da2f62080c40f002903e62a2801481472d1430280a30c0d020618f818f033d01fe0c58081049201fa047c93d1589005600a8163011e00540c58334811f00540ad818b0209022608d842d0792034c59180ff084502060c580f9036e067c2d5816480ff004419b4043823e04540bc819a802b010c113801500fd006e11d8016802b010c05b88b716ae0f9407680150cde1224241811502ce22bc00d407f80fe1dc4006808080ff020417380a9008702040ae804300fe040c08082e3038501fe021808100de0b7416584050ece1e7c46088cb1649010e037807f02ba016c00b80810012072c00680430a86048c1214043804205d4215822b0206067c117866f011e0ec42a3805b002e13bc36386550ade142c0108175085608ac081819f045e19bc0478101087e10bc50a805b048627fc179808900861b320e5c08100de00342028767083e232c5a6415d82ba01bc50782e501010576040806f141e01bc20882e7039204fe006875e81031ebc20581cb0f6e040c0ba8a15010204fc17b8b9302b904fe174875881030bdc0ba807301f602ac0f2813f01021232121c05b004210ac0818175020208ac0cf843f045e168c433828a8397072c3e0822705ed072e17b82431862057605b8af117c62e0445b828116ae0f942d880d901da00540ba815d0912072a121c75905da090c3ac413f82fe04fa121c2f700e617dc077c0fb01dd08ee02d86aa802b10e400a4101804210ac0ba822b091e04040cf42278856008435340a981f602a20ecc0f902dd032e07c816f01ea1b32061c0c3019506de00881410bfd06ae00880a980e602ac11d400980121dac054800d0f7506660aa811701e206aa0b7c27103b102a60b780a8821f10bc0b1829a803f090c00f400982de0024087416581f2066415f819f0a0e047a024c1b70092047209fc1750e421df2082c165140502ce128815a81471154082400981460b8c05980af027e0022059c0af04ce09a45a386b880130ee400440a3844e02cc05182950d71093e4e58576849702bc1424249831e0c7a120cad104e609c436640ad808e02b408e423d812a176436088d70d92192c00e878d137e02743f9823d02aa090418b8331066a253c168831f108206c43d480f11332045c039881e848302542ec86bf10ee1b24325801d0f1a26fc04e825b05e22704146423d812a176435f88770fe600743c682d305d21ea412284210826058c01a8330846701cc008813384be047204dc133013600343b8409b82660034119809b0ebd08ce0938329047a06ec12082490c1206d41194241801a09043ab823d06520b2c09381bb058e092c54382370c0e0f240da81f08483049c11e81bb065217ac12781b5015603ec11dc23b03c908f6194812705c608f40da843b13ee17ac120805317a208da11ec329047a27da127c1bb0c0d0926302860b155a179c2228236846716bc0f84133846604cc09342418bce0b1c13d423d8bd6014c2738aad058e08da09fc645050504ce469889d016e2d1c1bf404d865604fc171811d022e013403b813284772a3c08e4233824e02dc27840db89ee098406d85a0844b08943f9422b82ea040c00d42258822207a00ac42d016e002c00a801304430d1c14e41d3845e019c0e9804102b50876008833a843302dc45b8be91601056e0b0815b00e1085e05b82a4842302dc108421580722782108c8b716ad081e216827d05522932102c78d05521dc2100c40f0f5907d62048938835b18cc06a8aad00b607d4297851f035907d631980d500b6181430585e7088a06b2043ca4f088a10cc54381f50c0900de02d8111043a14a401b859f09fe021a0ffc25303e7055419d41ad8826318206ac05b10d6026e209805a80f3064c1c283c1149a01e421981b880f3064c1c283c1149a0f243b8807907da01a4440887b09f21d9c173840903e101e63b88193070a0f0452683c90bea00e419481f3002e0ef413f8079024a0d64042875f00760d0c3e3809b0a8e16342c581ad085a1214492409b807216f427685d90d7e22543b885dd0816026c307876705ea03520f9c5dd079217d42de854b09d2254435f88950c1e0b9c22b814d03e507ee205823883e703dc21141f1815601cc1f241ed815624ba0f5c14d119d079605581e180e60faa0ecc1db011203dc1624107820e197a0d2c8f1034904ee1fd813b0349075e07a83ac8397059c00d41c9815e309a082c10508990466082845080a30414028404b820a012a07fc10501fd001608c8004822f045c00241c3888600120e0c441000906f62188004808b01140024047808e0012056c0ad000905660ac800482ab055400241bb88920012050c0a1000902be05780048093012400241b7888e001207bc0f7000903c6078800481eb03d400241b58c1a18d20d8c60d08f906b63068636834b183423b41a38c1a0c8a033c60d00cd068630685648037186400d419f8c3a006a0cdc61b0035066630f801a831f11b400d418b8b9a006a0bcc551003505de238801a82cf157c00d41618622006a0adc30f0035054e237801a8297155c00d4141860e006a09bc62d003504d6312801a824318a400d411f89f6) (ReplayFast.packedGroup 6 0x16442482a9000605540558049000e002c1e384f9026610940a6806d04aa017c00b84ff036e036a02fc00b001213bc5db40599662001a008c1190ad606c2003c00700d601bc02c80030022072402f4011800e01ac02c806f0022000c004800b01b207240b980bb0eca20744c8881f0a22254442e86bf0d921a5421288770c96066437780868123011c366406b8016001c09389fb01220164008800300d6078c623409381760812048c0590022000c05d8a0e80d7016400181c880bf1d9415480d880b30164003805f103e01ac176876480d701640038c1c80bf01ac001808e80b3017c2088003083e0164620408f82c602ea02fc06b02c6017c623800303c5017e035800300bd021e122831705e21a9404984dc80bf024400e808f00be0aa4043405f801213bc279805e810f002c2de85d9010e01aa048c16301761dc2047c16301761e32043c6bf10ee000c169896102c60c5c17886a501861f2a035c00b000e04a202fc1570fe100d64d8816f010d001e0358003000e059c02f803501521d6202fc03504ee0b8404f4035801615ac4c8809b03ae1f0413b843b006a07bc3c8808f042a017a047c00b013602f202fc00b12a21afc3d7877701e6024201ac00310aa0f240474007800e06ac0b1806b0ad6264401a80af00be031e16d875680bf000c12283170d4a010426a804507da017c45640af80d615ac4c881ab000e0bb401ac00302c602ec00e80af040a00d205dc4d1017500d6005801d02c6000c12289510d7e21dc1698317028e258426880350f1902e6268843b17c102be3b884d108762ab4542860a810f047408b804701ea1de2035c06b010e02a617380a8810f01d40018017024a01ac04384f7013e30c410881d4813f1d6417680a8810f01d43d7803b012201d4035801700b6021c4d989b5043208445b6848313a5021e3ac82ed00e603ba03ac173002d01ae00b800b013605cc035406d9416019e09d83f4806308a4033400380da000c01880750826001e00e89b304ae02dc2db80068007000c036808700ea00c4208840b102a058c17780af0496039c0668b3880db01d4209806d0062000c17781aa80db01d4001841100d901d6001807505de0b640624087881e307203ac00305d61d7a036c2eb0ec900c600182eb019608c2001c09f00ea000c04381630062104410b881e8063027c0438003119600c403a88d300da0de442286d10822307204fc0750006002c04d87c1010e1044153806e810f104c03ac0030033232c469806d0d59000e00180190ee2002c04d8759082610443b2843b09a2058c24a808706dd006600c8075003a104c00c841100ea03640b1878d09a210ec24a80870816069a043caf9071a1df203ac00b013607ea00cc4130012021c00581810822026c2b589910cea0274174807d0f8208cc40f40038ebe04c4001800b013607443d7400380120604043800b0ad626442de8675055202742ec86c111ae0ba405c834b000601f40f0881e80070024043856b1322060428a800b0b7a0aa42ec86c111ae12c424d86750172006435f88770d8e195403a834104b625dc3e9809f080a000c321866b0cb606a406341318ebe1fcc207807c822b08a40d04087802e021c08a863104a608741778134810f021c098806f016e22dc56c41318262002a09ac017022a002c04d806b010e058c09a8217183904d608a805b141d0456043840f183a0406469806d113a02dc11040cb85ca306a043c0870202032c3b7805b02070bbc3b84101880e032e17480878202021c065876f05ca05cc3ac41018196101a043c0cb0016026c3ac876f0ee218cc02d808711a9032e17580170016026c065805b02e61f02065c0cb002e04040d6840904a613dc415840f103e02ac1e381348203002c04d85448197005c005809b0196007401181010c6207fa080c2a9001213940058181081e01f411e40cb8016026c3e0805b02d60454037401f829a107408b40158206046c0a9819e8017007c005816716620052051c11d022e011c0654045814a02d4366400b8016056400a82ed080d002e0ac801f0016005408080a3026e057c16a815502c2055402241618f3a050418b415f82aa1d94022c3170156056c02483bf008a19b20aec15b066905660ac80df0029056600f800b024202ec19f815f02b5046612281f281470914051401f8016007c0ae80150812103c57980b7116e2124076cbe916ae0a84076831f037e21ba06cc01d0f01028e199833b02b2056a00fc01508260054005801d003e057401d8119081e1f9c05b88b7014622745ab80d882330054057824b081e19143f340a3802a040c4da857702a608641c98118803f05740058121003e028c059401f803e0ccc0fb833482bb00540ae840708260bac3f9415d80160054059841305d21d7a09acb5717d2075200fc161003e056a051c00b002a048421586050c0e234c1cc806d0146227442282a2824700740af80ea81f31b3406688c2816705540908335016607ca005c0150a8a002c17180f88017002c091815c801705742fb8015001602bc5ca8285119606541c18379108a177c100400b802a057407c80090072015c0dd81ed1162002c00b82dd0cba1b1c32a83b50ebd002e0ae801500ae06ec055842b026a180c297851f03360d7c467800a8397102411c415d802a03e40f282dd01d2072c0ae41e58f82))) (q (q (ReplayFast.packedGroup 6 0xc0b4835501e200141f7820302e500ce0018023044a0bac09d800300d209140c680e301e5008e0018380802b103c00a401f823e052c03b401580062bca007c13b0176234c061802f04d203641a181288007035c001400b8222008a001c00b00d2000c08f800f0042033c0198061006e053c04480fa801f212c001811f0016044403483c701de003c05b810d011a0a72007c00b00d2000c08f800f078e03bc088890f010a005400f84451112027c0bc850900d204ec09981e8803f2be405e80ec802b09c413984130d59003e1e3843302a600dc0f68847003e1be2001c00f0016000c02883670876041c02d85c700d204ec0338015026a04cc0a1805480cf04ec1c3838302ae06bc03c809480a3002c2e3843b022201a427c83c7121e07b410d827104f600542328423003f0fe406880fe802b01b404f82368007002c00781110276000c0da812f155a056411b400f8016007c090800f02c600cc067400f803e00540058121023e06b4042811100d2003c09d80af02da02cc1b3812f093e01441fb83bf045a19b40bc815b00e222240bb819e802b007c1e380ef00160404090811f035a0214088813b02da02cc09783bf00a219b40ad80150086222200fc00b035a007c21d84d102c6033c24a829b025a03ac59e401f803e002c04d809f109604ec00781ad022201a427c890f00ce09d403c8098813704ec0348135026601540a1884b00cf029427c80668133133c0d780958342088c0e64067942a0a840d2401f801604440c28067035a0214034813b015e05b41b3809500da027c30083bf003e014433686a503ea01a409d80af010a002c08880fd109a055c08a82be803f044405581550336007c076409580d204ec05781110266182402a8433068603b409182730215019e03484f9078e00dc0778066810b060400540838376029a001c0830005019e03484f9067a019a03bc1b3026d01160b1818b020a057201bc3c901320214077838280670184216848e8017035c005402380da027c0194013808a005a005c00b0026008c00687c08047002c009802b0016004c1c4818d006e02ac011403785ce1512011c06903d6026a009c00b006e037c00982e900450166625895080271e340058277040a037c0b1809500d2001c008884118961764364864b016a05f40c1819111ea0b4c37e865f013a1ea413980c902720f9c0698b8f121e0c540098059063a077c35280bf041a01dc07240b58016037c0038841012a312c2ec86bf10ee004403483d501ee02d40528131038a04e416987a91652076c1388351116605ea07bc0df00d2034c04dc13b013500de07b800b006e0bac1768010806f00dc005409b8136049c07640f780160bac003401f879203dc00f8924810b17d4042403784ee02a2001c037000504e609c8002819f033c00140c18182000a0c7c1fd000502360468002831b064c0014187848e000a0c0c361000504ae095800282e70ff4001416f86ca000a0b3c1b90005029e053800281af035c00140e181c2000a042c0850005009e013800282c3113c001415f831a000a0acc1c7000504460888002816302c400141578576000a0a6c3210005051e1078002828b0674001413b89be000a09bc70d000504d63f7800280d301a400140298052000a099c561000504c61ef8002825f167c00141298e9a000a03dc07b000500f601e8002824f0f04001411d877a000a08dc3db0005041e0a2800281e727b400140ef92ae000a076c9330005039e1ab800281bb084c00140db911e000a06cc21f00050336540800281972bec00140c39176000a05eca65000502ee4d38002815f2204001409f8a46000a04dc4c3000501fe25b800280f3061c001406d8a6a000a02fc3530005016625d800280ab12f4001404984fe000a022c4fd000500be0cb80028017002c00787708017002c007c003016e01a426f8881032e01545ca823e8017003c074802f080e000c08f875900d2137c440840d08b20904005402f80061d6426f80790f1d003e007840705de008e001806909be22040f880230b52197c1b381af0d3d008e00184f90156055415080e710d20c7c06681b308fd00460b180ab00e6045c423803511a21a0c246400f800601a426f888103260914201855d03aa06cc0d7804110de01c40228a170685002e08d8061085a0f2406e4009828201fa003c3710007001c0118002800f002c04d82e70021000e02c800700060a1c0e5801d0007017c0248007053e001c5848049013e001c00585bd00120044001840900da13942ec86bf10ee00bc05789610722005c209800e80db0124036809e815f0b4c008406d801616f400381ad1322176435f884b000e002c0088003078e13e409780ed12c202d405283ed068a01b410d40a98826044a04fc00700d7104c13b81130fe5017e2a280068093001c001818e802300440038049001a1512024c007000607242034023800e104c3e24011803a012401180590016171400180070012055405584e503920044204805f0552096c2ec83170d7e0bc433080e680bf02ac0aa8b910ecd00460018329000e00440054023803a008c024c0590376000c0aa80ab023a02b4547895507d216bc08340238016000c19480070092004600880228093016405580030392001c204806b0092017c415406b80b202ac3b3805f878e03b2024c0070812) (ReplayFast.packedGroup 5 0xc1f7835d04160df401840198006063401f8025005a073a00ac40f0023002c007806e80170404008800b0156006417180150876059c4fb4011801602ac1ad8018801700440078003002a10ec06983eb01da016c12680cf00420f942d48ad70016017c2e381070ef213a44978111003200e42df8079021201740d18a3903ba079c11a8beb0d120132008c019001a00543b88011059e0b9c3ab807301f600d200cc00f0eb200541ea8019087601f40534019801e00540158758802b0404209813f001e1eba008c0e9001f003c0178897183a104400c400f801e01140078011002a006c00e804f081610143f9801f01721f9a00fc0030ef625d43cb4015801e004400a82eb009d006e00f801a802b000c0b1808f002a013c01b801f8816044a008c003001e00a401981630022069c1548975111a1e7c35f8877003e0bac0b8882a803f0634043401180220bac1748023003e0892008c00302c6023c0088037803a1e34049818d12ea01643d486bf10ee021a008c2ed011e15ac00882250ad600440b180030b7e007418b81e30f020bc415484d28067003c03a4029801e1d9c01480330206134408780cf070100ce001800f00521d9c03a875f0b7e023c3b881630066134c2088765018e000c0b1824506620f1c0778139003a063401d86a5008203e40ea80c101ba05bc03f820708ca093a019c2f1062d00a63b3875f08221d9400fc07303d90056001801704a6004c024818d03f2007419c818f03a5003e207801d001e101c579807d000604440c3808300a609140c6816101b6082402584d901c1003e03580a90ee1000e06b8002800b1dc417387588007003c00a8005005200dc010801f0276000c01e80690236027c037803d08223184202866f0065010e0e18be0806f00540028029006d00f6088806d0ad900de010811f0222000c034813b003e04bc0a880470086056c01b811b013e22242178061007a0e0c1e8809702bd010e010811f0222067c02180611111011e01081110282020419b4029802a0014014800300b601bc00b800113f500de03c80ca8053005400284d1030205b401182d7005100ce04587e880530ba43ab402389a204440e18606800b0014001813b005e00a2002c003044a008c17680048013076405180ad01421b32003c1bd03822932002c015000a001c00483890012289400183ed031a01bc00f806302761044001806f023e10143f48175142a1ab402380e7015a051c0de8c608013000c623806e800f005400280030316002408c80cd044900160018015006601bc07d800501d200344fd4005800601bc002878f13f50016001806f000e17e43e08759027a)) (q (ReplayFast.packedGroup 3 0xe4658145023a000c1a14005802a00341718015000a00340058001000e0084021839a801b001c00a800b000a0004010812a800f005400680068017002c02b40038162000a000c0010021003e0078c1a801310440084007801600440078771002a0014000805701d20d6c0c68aa101f61d5c00481d9000e051c0b28090800b001400c8016800b003c032800b002a015c009800f001a1e3c00280f502ca03ec0508007022d004e005801701aa004a00cc16b0021004e00780650025005600789fb0021004e00b80150026049408e802701c60d0a00ac00b002e0124009818d024a047400a8019029201ec2c6817f0016) (ReplayFast.packedGroup 1 0x400a82e3000a000400782cb0189000600288cb0006005c00a8001000e053414a841f05220082003c00505e600540c480090fe5))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2482507 : (runProg 6 (evenMask 217) (s2482507,get4 s2482507 0) p2482507).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1.H3 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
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
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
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
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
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
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h30 h44 h58 h60 h64 h76 h84 h92 h100 h122
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2482507 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4120,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1112,(R u44 Z2224 44),Z3198⟩,⟨(R u71 Z367 71),(R (R Z1338 u92 92) u122 122),Z2464,Z3589⟩,⟨(R Z647 u69 69),Z1580,(R u101 Z2729 101),Z3924⟩,⟨Z882,(R u101 Z1896 101),Z2892,Z4041⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4139,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u71 Z1163 71),(R u101 Z2322 101),Z3262⟩,⟨(R u76 Z467 76),(R Z1391 u92 92),(R u121 Z2519 121),Z3757⟩,⟨(R u7 Z713 7),Z1600,Z2783,Z3969⟩,⟨Z910,(R u37 (R u7 Z1962 7) 37),(R u57 Z2927 57),Z4058⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),Z4163,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,(R u84 Z1215 84),Z2370,Z3319⟩,⟨Z491,(R Z1496 u94 94),Z2590,Z3859⟩,⟨Z761,(R u37 (R u1 Z1678 1) 37),Z2802,Z4006⟩,⟨(R u84 Z1000 84),(R Z2059 u100 100),(R u60 (R u57 Z3002 57) 60),Z4077⟩⟩,⟨⟨(R u71 Z320 71),(R u57 Z1251 57),Z2401,Z3470⟩,⟨(R u76 Z583 76),(R u30 Z1513 30),Z2647,Z3898⟩,⟨(R u76 Z802 76),Z1765,Z2850,Z4023⟩,⟨Z1060,Z2161,(R u57 Z3117 57),Z4102⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4124,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1124 u94 94),(R u60 (R u44 Z2229 44) 60),(R (R Z3209 u94 94) u122 122)⟩,⟨Z386,Z1362,Z2477,Z3619⟩,⟨(R u30 Z668 30),Z1584,Z2748,Z3930⟩,⟨Z895,(R u101 (R Z1904 u69 69) 101),Z2906,Z4045⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4143,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u71 Z1171 71),Z2345,Z3294⟩,⟨Z473,(R u60 Z1398 60),(R u121 Z2532 121),Z3786⟩,⟨(R u7 Z725 7),Z1606,Z2790,Z3973⟩,⟨(R Z940 u20 20),(R u101 (R u71 Z1988 71) 101),(R u121 Z2937 121),Z4063⟩⟩,⟨⟨Z293,(R u84 Z1221 84),Z2374,Z3331⟩,⟨(R u76 Z520 76),(R u30 Z1501 30),Z2594,Z3864⟩,⟨Z787,(R u101 (R u65 Z1704 65) 101),Z2808,Z4010⟩,⟨(R u84 Z1012 84),(R u121 Z2096 121),(R u57 Z3012 57),Z4081⟩⟩,⟨⟨(R u71 Z328 71),(R u121 Z1271 121),Z2414,Z3501⟩,⟨(R (R (R u76 Z596 76) u92 92) u108 108),(R u30 Z1517 30),(R u60 Z2652 60),Z3905⟩,⟨(R u1 Z814 1),(R Z1814 u100 100),Z2858,Z4027⟩,⟨(R Z1070 u69 69),(R Z2168 u122 122),(R u121 Z3137 121),(R Z4106 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4130,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1128 u94 94),(R u60 (R u44 Z2237 44) 60),(R Z3233 u64 64)⟩,⟨(R u65 Z421 65),Z1366,Z2485,Z3663⟩,⟨Z685,Z1589,Z2764,Z3961⟩,⟨(R u84 Z902 84),(R u101 Z1934 101),Z2910,Z4050⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4148,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1182,Z2359,Z3304⟩,⟨(R u76 Z479 76),Z1473,(R Z2563 u58 58),Z3826⟩,⟨(R u71 Z740 71),(R (R Z1653 u92 92) u94 94),Z2794,Z3978⟩,⟨(R u84 Z948 84),Z2011,(R u121 Z2941 121),Z4068⟩⟩,⟨⟨(R Z298 u69 69),(R u84 Z1225 84),Z2379,Z3384⟩,⟨(R u76 Z526 76),(R u30 Z1505 30),Z2619,Z3874⟩,⟨Z794,Z1732,Z2833,Z4015⟩,⟨(R (R u84 Z1020 84) u92 92),(R u121 Z2109 121),(R u121 Z3038 121),Z4087⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u121 Z1279 121),Z2424,Z3545⟩,⟨Z628,Z1553,Z2659,Z3910⟩,⟨(R u65 Z845 65),(R u37 Z1880 37),(R Z2881 u64 64),Z4032⟩,⟨Z1076,Z2188,(R u121 Z3144 121),(R Z4110 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4134,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u7 Z1148 7),(R u101 Z2310 101),Z3258⟩,⟨(R u65 Z431 65),Z1384,(R u57 Z2490 57),Z3696⟩,⟨(R Z702 u94 94),Z1594,Z2769,Z3965⟩,⟨(R u84 Z906 84),(R u101 Z1939 101),(R u57 Z2923 57),Z4054⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4154,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1203 u20 20),Z2366,(R Z3311 u124 124)⟩,⟨Z483,Z1490,Z2580,Z3830⟩,⟨(R u71 Z748 71),(R Z1657 u92 92),Z2798,Z4001⟩,⟨Z961,Z2033,(R (R u121 Z2945 121) u122 122),Z4072⟩⟩,⟨⟨(R u7 Z315 7),Z1235,Z2385,Z3424⟩,⟨Z545,(R u30 Z1509 30),Z2643,Z3881⟩,⟨Z798,Z1758,Z2839,Z4019⟩,⟨Z1051,Z2135,(R (R u60 (R Z3074 u58 58) 60) u64 64),Z4092⟩⟩,⟨⟨(R u71 Z362 71),(R u30 Z1305 30),Z2433,Z3572⟩,⟨Z637,Z1566,(R u84 Z2677 84),Z3919⟩,⟨(R u65 Z856 65),(R u101 Z1890 101),Z2887,Z4037⟩,⟨Z1103,(R Z2219 u108 108),(R (R Z3179 u58 58) u64 64),Z4115⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4121,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1118,(R u44 Z2225 44),(R Z3205 u122 122)⟩,⟨(R u71 Z368 71),(R (R Z1339 u94 94) u122 122),Z2465,Z3613⟩,⟨(R Z651 u69 69),Z1581,(R u101 Z2736 101),Z3926⟩,⟨(R u84 Z891 84),(R u101 Z1898 101),Z2896,Z4042⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4140,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u71 Z1165 71),Z2325,Z3263⟩,⟨(R u76 Z469 76),(R Z1392 u92 92),(R u121 Z2523 121),Z3776⟩,⟨(R u7 Z714 7),Z1603,Z2784,Z3970⟩,⟨Z917,(R u37 (R u7 Z1971 7) 37),(R (R u57 Z2929 57) u58 58),Z4059⟩⟩,⟨⟨⟨Z285,Z4167,Z285,Z285⟩,Z1217,Z2371,Z3323⟩,⟨Z493,(R Z1497 u94 94),(R Z2591 u122 122),Z3860⟩,⟨Z772,(R u101 (R u65 Z1692 65) 101),Z2804,Z4007⟩,⟨(R u84 Z1002 84),(R Z2060 u100 100),(R u60 (R u57 Z3003 57) 60),Z4078⟩⟩,⟨⟨(R u71 Z321 71),(R u121 Z1265 121),Z2404,Z3472⟩,⟨(R (R u76 Z593 76) u92 92),(R u30 Z1514 30),Z2648,Z3902⟩,⟨(R u76 Z803 76),Z1773,Z2855,Z4024⟩,⟨Z1062,(R (R Z2164 u108 108) u122 122),(R u57 Z3118 57),(R Z4103 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4125,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1125,(R u60 (R u44 Z2231 44) 60),(R (R Z3210 u94 94) u122 122)⟩,⟨(R u1 Z398 1),Z1363,(R Z2482 u108 108),Z3645⟩,⟨Z679,Z1585,Z2753,Z3932⟩,⟨Z897,(R u37 Z1908 37),Z2907,Z4046⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4145,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u71 Z1172 71),Z2346,Z3298⟩,⟨Z476,(R u60 Z1401 60),Z2541,Z3787⟩,⟨(R u71 Z733 71),(R Z1631 u64 64),Z2791,Z3974⟩,⟨(R u84 Z944 84),(R u101 (R u71 Z1997 71) 101),(R u121 Z2938 121),Z4064⟩⟩,⟨⟨(R Z295 u69 69),Z1222,Z2375,Z3339⟩,⟨(R u76 Z522 76),(R u30 Z1502 30),Z2615,Z3866⟩,⟨Z788,Z1712,Z2811,Z4011⟩,⟨(R (R u84 Z1017 84) u92 92),(R u121 Z2100 121),(R u57 Z3014 57),Z4083⟩⟩,⟨⟨(R u71 Z330 71),(R u121 Z1274 121),Z2415,Z3505⟩,⟨(R (R (R u76 Z597 76) u92 92) u108 108),(R u30 Z1518 30),Z2653,Z3906⟩,⟨(R u1 Z823 1),(R u44 Z1820 44),Z2859,Z4028⟩,⟨(R Z1072 u69 69),(R (R Z2169 u108 108) u122 122),(R u121 Z3138 121),(R Z4107 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4131,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1129,(R u60 (R u44 Z2240 44) 60),(R Z3234 u64 64)⟩,⟨(R u65 Z424 65),Z1378,(R Z2486 u108 108),Z3665⟩,⟨Z687,Z1590,Z2765,Z3962⟩,⟨(R u84 Z903 84),(R u101 Z1936 101),Z2911,Z4051⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4149,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1191,Z2361,Z3305⟩,⟨(R u76 Z480 76),Z1484,(R Z2565 u58 58),Z3827⟩,⟨(R u71 Z742 71),(R (R Z1654 u92 92) u94 94),Z2795,Z3979⟩,⟨(R u84 Z950 84),Z2025,(R u121 Z2942 121),Z4069⟩⟩,⟨⟨(R u7 Z305 7),(R u84 Z1226 84),Z2380,Z3386⟩,⟨(R u76 Z529 76),(R u30 Z1506 30),Z2630,Z3875⟩,⟨(R u76 Z795 76),Z1755,Z2834,Z4016⟩,⟨(R (R u84 Z1021 84) u92 92),Z2112,(R u121 Z3039 121),Z4088⟩⟩,⟨⟨(R u7 Z343 7),(R u121 Z1280 121),Z2427,Z3551⟩,⟨Z629,Z1557,(R u60 Z2661 60),Z3914⟩,⟨(R u65 Z849 65),(R u37 Z1882 37),(R Z2884 u64 64),Z4033⟩,⟨(R u30 Z1087 30),Z2214,(R u121 Z3149 121),(R Z4112 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4135,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u7 Z1149 7),(R u101 Z2311 101),Z3259⟩,⟨Z436,(R Z1388 u92 92),(R u57 Z2497 57),Z3708⟩,⟨(R Z703 u94 94),Z1595,Z2771,Z3966⟩,⟨Z907,(R u101 Z1940 101),(R u57 Z2924 57),Z4055⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4156,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u84 Z1209 84),Z2367,(R Z3313 u124 124)⟩,⟨Z484,Z1493,Z2586,Z3835⟩,⟨(R u71 Z749 71),(R (R Z1658 u92 92) u94 94),Z2799,Z4002⟩,⟨Z969,Z2051,Z2999,Z4073⟩⟩,⟨⟨(R u7 Z316 7),(R u57 Z1239 57),Z2388,Z3427⟩,⟨(R u76 Z573 76),(R u30 Z1510 30),Z2644,Z3883⟩,⟨Z799,(R Z1759 u100 100),Z2841,Z4020⟩,⟨Z1054,(R Z2142 u58 58),Z3105,Z4094⟩⟩,⟨⟨(R u71 Z363 71),(R Z1312 u58 58),Z2434,Z3574⟩,⟨Z638,Z1568,(R u84 Z2680 84),Z3920⟩,⟨Z859,(R u101 Z1891 101),Z2888,(R Z4038 u100 100)⟩,⟨Z1105,(R Z2220 u108 108),Z3186,Z4116⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4122,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1121,(R u60 (R u44 Z2226 44) 60),(R (R Z3206 u94 94) u122 122)⟩,⟨(R u71 Z369 71),(R (R (R Z1340 u92 92) u94 94) u122 122),Z2469,Z3614⟩,⟨Z652,Z1582,(R u101 Z2740 101),Z3927⟩,⟨(R u84 Z892 84),(R u101 Z1899 101),Z2898,Z4043⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4141,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u71 Z1167 71),Z2329,Z3292⟩,⟨(R u76 Z470 76),Z1393,(R u121 Z2525 121),Z3778⟩,⟨(R u7 Z722 7),Z1604,Z2786,Z3971⟩,⟨Z935,(R u37 (R u7 Z1973 7) 37),(R u121 Z2935 121),Z4060⟩⟩,⟨⟨Z287,(R u84 Z1219 84),Z2372,Z3325⟩,⟨Z512,(R Z1498 u94 94),(R Z2592 u122 122),Z3861⟩,⟨(R Z780 u12 12),(R u101 (R u65 Z1698 65) 101),Z2805,Z4008⟩,⟨(R u84 Z1003 84),(R u57 Z2070 57),(R u57 Z3010 57),(R Z4079 u100 100)⟩⟩,⟨⟨(R u71 Z322 71),(R u121 Z1268 121),Z2409,Z3475⟩,⟨(R (R u76 Z594 76) u108 108),(R u30 Z1515 30),(R u60 Z2649 60),Z3903⟩,⟨Z804,Z1787,Z2856,Z4025⟩,⟨Z1064,(R (R Z2166 u108 108) u122 122),(R u121 Z3132 121),(R Z4104 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4128,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1126 u94 94),(R u44 Z2234 44),Z3211⟩,⟨(R u65 Z415 65),Z1364,(R Z2483 u108 108),Z3649⟩,⟨Z680,Z1586,Z2754,Z3936⟩,⟨Z899,(R u101 Z1932 101),Z2908,Z4048⟩⟩,⟨⟨⟨Z87,Z4146,Z87,Z87⟩,(R u71 Z1174 71),Z2356,Z3299⟩,⟨(R u76 Z477 76),(R u60 Z1407 60),Z2547,Z3789⟩,⟨(R u71 Z736 71),Z1641,Z2792,Z3975⟩,⟨(R u84 Z945 84),(R u101 (R u71 Z1999 71) 101),(R u121 Z2939 121),Z4066⟩⟩,⟨⟨(R Z296 u69 69),Z1223,Z2377,Z3341⟩,⟨(R u76 Z523 76),(R u30 Z1503 30),Z2616,Z3868⟩,⟨(R u76 Z790 76),Z1726,Z2813,Z4012⟩,⟨(R (R u84 Z1018 84) u92 92),(R u121 Z2102 121),(R u121 Z3036 121),Z4084⟩⟩,⟨⟨(R u71 Z331 71),(R u121 Z1276 121),Z2418,Z3506⟩,⟨(R (R (R u76 Z598 76) u92 92) u108 108),(R u30 Z1519 30),(R u60 Z2655 60),Z3907⟩,⟨(R u65 Z840 65),(R u37 Z1873 37),Z2863,Z4029⟩,⟨(R Z1073 u69 69),Z2170,(R u121 Z3142 121),(R Z4108 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4132,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u7 Z1135 7),(R u101 Z2304 101),(R Z3235 u64 64)⟩,⟨(R u65 Z427 65),Z1379,(R Z2487 u108 108),Z3670⟩,⟨(R Z699 u94 94),Z1591,Z2766,Z3963⟩,⟨(R u84 Z904 84),(R u101 Z1937 101),(R u57 Z2919 57),Z4052⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4151,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1197,Z2362,Z3306⟩,⟨(R u76 Z481 76),Z1487,(R Z2567 u58 58),Z3828⟩,⟨(R u71 Z745 71),(R (R Z1655 u92 92) u94 94),Z2796,Z3999⟩,⟨(R u84 Z952 84),Z2028,(R u121 Z2943 121),Z4070⟩⟩,⟨⟨(R u7 Z306 7),(R u84 Z1227 84),Z2381,Z3388⟩,⟨Z535,(R u30 Z1507 30),Z2641,Z3876⟩,⟨(R u76 Z796 76),Z1756,Z2836,Z4017⟩,⟨(R (R u84 Z1022 84) u92 92),Z2117,(R u121 Z3040 121),Z4090⟩⟩,⟨⟨(R u7 Z344 7),Z1282,Z2430,Z3564⟩,⟨Z631,Z1560,(R u60 Z2664 60),(R Z3916 u100 100)⟩,⟨(R u65 Z851 65),(R u37 (R Z1888 u5 5) 37),(R Z2885 u64 64),Z4034⟩,⟨(R u30 Z1091 30),(R Z2217 u108 108),(R u121 Z3150 121),(R Z4113 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4136,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u71 Z1158 71),(R u101 Z2317 101),Z3260⟩,⟨Z440,(R Z1389 u92 92),(R u57 Z2503 57),Z3752⟩,⟨(R Z704 u94 94),Z1597,Z2780,Z3967⟩,⟨Z908,(R u101 Z1941 101),(R u57 Z2925 57),Z4056⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4160,(R u84 Z179 84),(R u84 Z179 84)⟩,Z1210,Z2368,(R Z3315 u124 124)⟩,⟨Z485,(R Z1494 u94 94),(R Z2588 u122 122),Z3854⟩,⟨(R u71 Z751 71),(R u37 (R u1 Z1666 1) 37),Z2800,Z4004⟩,⟨(R u84 Z997 84),Z2057,(R u60 (R u57 Z3000 57) 60),Z4074⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u57 Z1248 57),Z2392,Z3443⟩,⟨(R u76 Z574 76),(R u30 Z1511 30),Z2645,Z3884⟩,⟨Z800,(R Z1760 u100 100),Z2843,Z4021⟩,⟨Z1056,Z2150,(R u57 Z3106 57),Z4096⟩⟩,⟨⟨(R u71 Z364 71),(R (R (R Z1336 u92 92) u94 94) u122 122),Z2435,Z3575⟩,⟨Z644,Z1569,(R u84 Z2686 84),Z3922⟩,⟨Z864,(R u101 Z1892 101),Z2889,Z4039⟩,⟨Z1106,(R Z2221 u108 108),Z3187,Z4117⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4123,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1123 u94 94),(R u44 Z2228 44),(R (R Z3207 u94 94) u122 122)⟩,⟨(R u71 Z370 71),Z1341,Z2475,Z3616⟩,⟨(R u30 Z664 30),Z1583,(R u101 Z2742 101),Z3928⟩,⟨(R u84 Z894 84),(R u101 Z1901 101),Z2899,Z4044⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4142,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u71 Z1169 71),Z2335,Z3293⟩,⟨Z472,Z1395,(R u121 Z2529 121),Z3784⟩,⟨(R u7 Z723 7),Z1605,Z2788,Z3972⟩,⟨(R Z938 u20 20),(R u37 (R u7 Z1974 7) 37),(R u121 Z2936 121),Z4061⟩⟩,⟨⟨Z290,(R u84 Z1220 84),Z2373,Z3328⟩,⟨(R Z515 u12 12),Z1499,(R Z2593 u122 122),Z3862⟩,⟨(R u76 Z785 76),(R u101 (R u65 Z1703 65) 101),Z2806,Z4009⟩,⟨(R u84 Z1009 84),(R u121 Z2093 121),(R u57 Z3011 57),(R Z4080 u100 100)⟩⟩,⟨⟨(R u71 Z327 71),(R u121 Z1270 121),Z2411,Z3498⟩,⟨(R (R (R u76 Z595 76) u92 92) u108 108),(R u30 Z1516 30),Z2650,Z3904⟩,⟨Z808,(R Z1813 u100 100),Z2857,Z4026⟩,⟨Z1067,(R (R Z2167 u108 108) u122 122),(R u121 Z3136 121),(R Z4105 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4129,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1127 u94 94),(R u60 (R u44 Z2235 44) 60),(R Z3232 u64 64)⟩,⟨(R u65 Z418 65),Z1365,(R Z2484 u108 108),Z3651⟩,⟨Z682,Z1588,Z2757,Z3938⟩,⟨(R u84 Z901 84),(R u101 Z1933 101),Z2909,Z4049⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4147,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1175 71),Z2358,Z3300⟩,⟨(R u76 Z478 76),Z1447,(R Z2562 u58 58),Z3823⟩,⟨(R u71 Z739 71),Z1642,Z2793,Z3976⟩,⟨(R u84 Z947 84),(R u101 (R u71 Z2000 71) 101),(R u121 Z2940 121),(R Z4067 u100 100)⟩⟩,⟨⟨(R Z297 u69 69),Z1224,Z2378,Z3382⟩,⟨(R u76 Z525 76),(R u30 Z1504 30),Z2618,Z3873⟩,⟨(R u76 Z791 76),Z1729,Z2815,Z4013⟩,⟨(R u84 Z1019 84),(R u121 Z2106 121),(R u121 Z3037 121),Z4086⟩⟩,⟨⟨(R u71 Z332 71),(R u121 Z1277 121),Z2420,Z3521⟩,⟨(R Z621 u5 5),(R u30 Z1520 30),(R u60 Z2658 60),Z3908⟩,⟨(R u65 Z843 65),(R u37 Z1879 37),(R Z2880 u64 64),Z4030⟩,⟨(R Z1075 u69 69),(R u44 Z2175 44),(R u121 Z3143 121),(R Z4109 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4133,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u7 Z1137 7),(R u101 Z2307 101),(R Z3236 u64 64)⟩,⟨(R u65 Z430 65),Z1381,Z2488,Z3692⟩,⟨(R Z701 u94 94),Z1592,Z2768,Z3964⟩,⟨(R u84 Z905 84),(R u101 Z1938 101),(R u57 Z2922 57),(R Z4053 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4152,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1202,Z2365,Z3310⟩,⟨(R u76 Z482 76),Z1489,Z2579,Z3829⟩,⟨(R u71 Z746 71),(R Z1656 u94 94),Z2797,Z4000⟩,⟨Z958,Z2031,(R u121 Z2944 121),Z4071⟩⟩,⟨⟨(R u7 Z314 7),Z1228,Z2382,Z3390⟩,⟨Z538,(R u30 Z1508 30),Z2642,Z3880⟩,⟨(R u76 Z797 76),Z1757,Z2837,Z4018⟩,⟨(R Z1046 u5 5),(R u44 Z2132 44),(R u121 Z3041 121),Z4091⟩⟩,⟨⟨(R u71 Z361 71),Z1288,Z2432,Z3570⟩,⟨Z635,Z1562,Z2674,Z3917⟩,⟨(R u65 Z854 65),(R u101 Z1889 101),Z2886,Z4035⟩,⟨(R u30 Z1094 30),(R Z2218 u108 108),Z3158,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4138,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u71 Z1161 71),(R u101 Z2320 101),Z3261⟩,⟨Z450,(R Z1390 u92 92),(R u121 Z2516 121),Z3756⟩,⟨(R u7 Z710 7),Z1598,Z2781,(R Z3968 u100 100)⟩,⟨Z909,Z1957,(R u57 Z2926 57),Z4057⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),Z4161,(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,(R u84 Z1213 84),Z2369,(R Z3316 u124 124)⟩,⟨Z486,(R Z1495 u94 94),(R Z2589 u122 122),Z3858⟩,⟨Z758,(R u37 (R u1 Z1672 1) 37),Z2801,(R Z4005 u100 100)⟩,⟨(R u84 Z999 84),(R Z2058 u100 100),(R u60 (R u57 Z3001 57) 60),Z4075⟩⟩,⟨⟨(R u71 Z319 71),(R u57 Z1250 57),Z2394,Z3469⟩,⟨(R u76 Z577 76),(R u30 Z1512 30),Z2646,Z3897⟩,⟨(R u76 Z801 76),(R Z1761 u100 100),Z2847,(R Z4022 u100 100)⟩,⟨Z1058,Z2152,(R u57 Z3116 57),Z4100⟩⟩,⟨⟨(R u71 Z365 71),(R (R (R Z1337 u92 92) u94 94) u122 122),(R u44 Z2436 44),Z3577⟩,⟨(R Z646 u69 69),Z1572,(R (R Z2694 u100 100) u124 124),Z3923⟩,⟨Z873,(R u101 Z1895 101),Z2890,Z4040⟩,⟨Z1109,Z2222,Z3192,Z4119⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2482507 ok2482507)
