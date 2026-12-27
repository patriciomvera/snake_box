import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2480233 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3318163) (lf 155653) (lf 155653)) (lf 123705863938201) (lf 141300197744817) (lf 61029808365639)) (node (node (lf 1433745) (lf 125356405981236) (lf 1433745) (lf 1433745)) (lf 100616656707747) (lf 1794253) (lf 131407344877742)) (node (lf 117110136348821) (lf 11879702699) (lf 531472590289027094) (lf 8389615677)) (node (lf 119857371898002) (lf 531458844581478422) (lf 12913153249393756520478) (lf 3326231))) (node (node (node (lf 9463472261) (lf 3187075) (lf 9463472261) (lf 9463472261)) (lf 11208532131) (lf 55530236715013) (lf 128108608430249)) (node (node (lf 11879456905) (lf 1736788) (lf 11879456905) (lf 11879456905)) (lf 26940786647049) (lf 1062963875027648652) (lf 1007667)) (node (lf 10256777031044749778962) (lf 4362477609) (lf 119311441666201) (lf 572024230804963390)) (node (lf 4228128799) (lf 106115288719513) (lf 53332689952801) (lf 3309863))) (node (node (node (lf 40133852274697) (lf 92369446043676) (lf 40133852274697) (lf 40133852274697)) (lf 10773348921001831055364) (lf 1026937276696404100) (lf 15772442795)) (node (node (lf 12013756563) (lf 117661166649416) (lf 12013756563) (lf 12013756563)) (lf 128104984289417) (lf 1728595) (lf 2023543)) (node (lf 13745439023113) (lf 3691405347) (lf 14967070875) (lf 141304358772929)) (node (lf 14966579351) (lf 1423205656064065564) (lf 6778806307) (lf 3326271))) (node (node (node (lf 900812294115631236) (lf 105564391079976) (lf 900812294115631236) (lf 900812294115631236)) (lf 15369281669) (lf 40136872591368) (lf 16980484325)) (node (node (lf 46732801122309) (lf 125359358771296) (lf 46732801122309) (lf 46732801122309)) (lf 15906250893) (lf 46734814781461) (lf 16577650871)) (node (lf 119309428007061) (lf 32988905898004) (lf 8389304397) (lf 3178761)) (node (lf 35736342700049) (lf 140200686117023) (lf 59380406698020) (lf 3178833)))) (node (node (node (node (lf 1204357) (lf 3342691) (lf 1204357) (lf 1204357)) (lf 106113677861009) (lf 869299194036617376) (lf 531481387455791142)) (node (node (lf 3288473613) (lf 1490998) (lf 3288473613) (lf 3288473613)) (lf 127005875314855) (lf 1679437) (lf 7449747505)) (node (lf 7822230220957683957892) (lf 11745452199) (lf 119311441649815) (lf 140754468946156)) (node (lf 4093911069) (lf 105015642742935) (lf 140202833862875) (lf 3178785))) (node (node (node (lf 10000375941) (lf 85772107743256) (lf 10000375941) (lf 10000375941)) (lf 12013887651) (lf 11953940561512800755716) (lf 128108541313192)) (node (node (lf 7674638256168252833928) (lf 1884262) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 26391030824968) (lf 6510223437) (lf 549504032302579762)) (node (lf 100615985504407) (lf 11879702697) (lf 123709622395033) (lf 141304358887615)) (node (lf 4228112407) (lf 101716973658265) (lf 123710025179297) (lf 3309867))) (node (node (node (lf 9740205143287027277828) (lf 105563585773596) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 125905424130211) (lf 179227241021511) (lf 7315742821)) (node (node (lf 29138736029715) (lf 138551887888456) (lf 29138736029715) (lf 29138736029715)) (lf 8560118005452542083208) (lf 6107619411) (lf 974903)) (node (lf 13745371906056) (lf 12148170899) (lf 6510305365) (lf 141304291655872)) (node (lf 18144022470681) (lf 69823350956087) (lf 13060772241828668530722) (lf 3227973))) (node (node (node (lf 86321394720901) (lf 123156577386536) (lf 86321394720901) (lf 86321394720901)) (lf 30239321546787) (lf 114912455614601) (lf 1957999)) (node (node (lf 117108257235091) (lf 126459138850916) (lf 117108257235091) (lf 117108257235091)) (lf 1062946280492531852) (lf 117112149942421) (lf 8389615707)) (node (lf 7969822190145161576596) (lf 101167217918100) (lf 12839366270349736509468) (lf 3244301)) (node (lf 87045020344130017658339344) (lf 1144019871287591070) (lf 130307766132963) (lf 3342673)))) (node (node (node (node (lf 1089541) (lf 3309933) (lf 1089541) (lf 1089541)) (lf 8265006124671624773776) (lf 9445602264933327044768) (lf 9076870068535266394310)) (node (node (lf 3288604689) (lf 117659958689846) (lf 3288604689) (lf 3288604689)) (lf 127005875364007) (lf 7315497029) (lf 7382630448)) (node (lf 47830433718291) (lf 16040452263) (lf 9076770979996205891734) (lf 17181941996)) (node (lf 88521223348365) (lf 9076653869361651925142) (lf 140202833862815) (lf 3178789))) (node (node (node (lf 13221666949) (lf 1245208) (lf 13221666949) (lf 13221666949)) (lf 29139809902627) (lf 112713432342661) (lf 8255283307)) (node (node (lf 3422740499) (lf 116561118134336) (lf 3422740499) (lf 3422740499)) (lf 101716705222823) (lf 6510223377) (lf 2023603)) (node (lf 118209782145171) (lf 11879653521) (lf 1008925627771322520) (lf 9445881521099734106334)) (node (lf 10805829787) (lf 864792845495894168) (lf 1153045214564909264) (lf 3244349))) (node (node (node (lf 110511187370117) (lf 123155772080156) (lf 110511187370117) (lf 110511187370117)) (lf 12148088997) (lf 15436677319) (lf 7315693645)) (node (node (lf 15944596496389) (lf 126458065109076) (lf 15944596496389) (lf 15944596496389)) (lf 163834346455083) (lf 14698586323) (lf 7986798679)) (node (lf 101715094462613) (lf 1482805) (lf 6107602973) (lf 3195139)) (node (lf 53328528793625) (lf 69823216672799) (lf 15772475619) (lf 3260743))) (node (node (node (lf 112710479093893) (lf 139649252048936) (lf 112710479093893) (lf 112710479093893)) (lf 56628540153895) (lf 7969930299079227113608) (lf 8523735143)) (node (node (lf 86321931657349) (lf 139653412798566) (lf 86321931657349) (lf 86321931657349)) (lf 1433647) (lf 972894631594852500) (lf 17114833147)) (node (lf 1269787) (lf 1499191) (lf 53332690034775) (lf 3260687)) (node (lf 88521357631641) (lf 35738356260897) (lf 130307766132901) (lf 3178845)))) (node (node (node (node (lf 2483200005) (lf 3244399) (lf 2483200005) (lf 2483200005)) (lf 2885984291) (lf 55530505183301) (lf 9076870068535266164902)) (node (node (lf 10805715085) (lf 138550679928886) (lf 10805715085) (lf 10805715085)) (lf 1384489) (lf 14027432077) (lf 974931)) (node (lf 30238650327059) (lf 35737416622121) (lf 119311441764553) (lf 69827243532351)) (node (lf 86321998758028) (lf 106115288719541) (lf 1144037465621479582) (lf 3326245))) (node (node (node (lf 22541666164741) (lf 117657945423896) (lf 22541666164741) (lf 22541666164741)) (lf 55528894308389) (lf 125908377247941) (lf 16040960235)) (node (node (lf 10403094675) (lf 126456722931776) (lf 10403094675) (lf 10403094675)) (lf 128105521160359) (lf 123709085524113) (lf 1859795)) (node (lf 963870386419859607) (lf 1466419) (lf 745499) (lf 9445881518900173848766)) (node (lf 10671579287) (lf 68723839311901) (lf 1153045214162190496) (lf 3211583))) (node (node (node (lf 110512261177481) (lf 139648446742556) (lf 110512261177481) (lf 110512261177481)) (lf 125906229469349) (lf 40136939708425) (lf 139104127639781)) (node (node (lf 46730922074117) (lf 125358687682646) (lf 46730922074117) (lf 46730922074117)) (lf 129204361715875) (lf 14698569875) (lf 17114783959)) (node (lf 119307280507017) (lf 32988906012708) (lf 6510256157) (lf 3285391)) (node (lf 53328528777241) (lf 106115691372719) (lf 59930162520101) (lf 3244363))) (node (node (node (lf 385041) (lf 109963242962996) (lf 385041) (lf 385041)) (lf 10846928735012546469922) (lf 8560262142083443753096) (lf 69826438291503)) (node (lf 117108257235077) (lf 4228243499) (lf 47834326425623) (lf 17114816731)) (node (lf 120407194837147) (lf 279253416822489110) (lf 69825498701855) (lf 3326229)) (node (lf 123705863954585) (lf 35738289143840) (lf 1044961022799544484) (lf 3162463))))) (node (node (node (node (node (lf 286725) (lf 3342687) (lf 286725) (lf 286725)) (lf 106113677893777) (lf 141300197744801) (lf 61029808136231)) (node (node (lf 1433759) (lf 126455917625396) (lf 1433759) (lf 1433759)) (lf 127004935774371) (lf 1925325) (lf 139654017663150)) (node (lf 117110136283269) (lf 11879702695) (lf 531476438915268630) (lf 8389500989)) (node (lf 1286173) (lf 101717107957911) (lf 12913288357932669026334) (lf 3195163))) (node (node (node (lf 10000343173) (lf 3219847) (lf 10000343173) (lf 10000343173)) (lf 11476967587) (lf 55531042086981) (lf 128108474212521)) (node (node (lf 14026940553) (lf 1753174) (lf 14026940553) (lf 14026940553)) (lf 26391030841380) (lf 1712209) (lf 811091)) (node (lf 10256777044239291965458) (lf 3288670225) (lf 123709622493385) (lf 572024230268092478)) (node (lf 6375612447) (lf 101717107875993) (lf 6510223393) (lf 3326247))) (node (node (node (lf 40134926016521) (lf 98966515908636) (lf 40134926016521) (lf 40134926016521)) (lf 10773348927598900822020) (lf 1630279) (lf 16846250155)) (node (node (lf 7748434236364146507923) (lf 123158724870216) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 6789194545579406164104) (lf 5839167571) (lf 1040503)) (node (lf 18143619751945) (lf 3691405331) (lf 14698569883) (lf 141304224555201)) (node (lf 14966841503) (lf 1564735) (lf 7181492323) (lf 3350935))) (node (node (node (lf 1155085) (lf 109962437656616) (lf 1155085) (lf 1155085)) (lf 125906229436549) (lf 43985364631560) (lf 15906676941)) (node (node (lf 83418980732527781374738436) (lf 126458870415456) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 15906152589) (lf 5704818709) (lf 2056315)) (node (lf 119309428072601) (lf 101716973740181) (lf 5704884253) (lf 3211529)) (node (lf 53328528744465) (lf 140200551833775) (lf 55531914428452) (lf 3211601)))) (node (node (node (node (lf 1335429) (lf 3178861) (lf 1335429) (lf 1335429)) (lf 123705863905425) (lf 1153027620231119024) (lf 531485236082032678)) (node (node (lf 2214731785) (lf 105565330604086) (lf 2214731785) (lf 2214731785)) (lf 100617059360931) (lf 663629) (lf 7315529777)) (node (lf 1237015) (lf 12819226795) (lf 9076798002144061571270) (lf 140754468946156)) (node (lf 4093878293) (lf 135802505322663) (lf 123710025195679) (lf 3211553))) (node (node (node (lf 11074117765) (lf 92369177608216) (lf 11074117765) (lf 11074117765)) (lf 15235113123) (lf 11953940565911115702276) (lf 128108407095464)) (node (node (lf 1204243) (lf 2064508) (lf 1204243) (lf 1204243)) (lf 97318121824421) (lf 6510223433) (lf 2056439)) (node (lf 118208171548823) (lf 12953460911) (lf 1008925627905638600) (lf 141304358756543)) (node (lf 6375596055) (lf 106115288604825) (lf 141302345490593) (lf 3178801))) (node (node (node (lf 9740205152083120300036) (lf 109961632350236) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 12148056227) (lf 179227241136199) (lf 8389501035)) (node (node (lf 46730922074131) (lf 139651399532616) (lf 46730922074131) (lf 46730922074131)) (lf 8560118009301034123400) (lf 5839151123) (lf 8523800679)) (node (lf 17593863946248) (lf 12282388643) (lf 8389402715) (lf 141304157438144)) (node (lf 35736342749213) (lf 69823350956079) (lf 15504023779) (lf 3342661))) (node (node (node (lf 10537279629) (lf 125355600674856) (lf 10537279629) (lf 10537279629)) (lf 56627600613411) (lf 114912455598217) (lf 7449960551)) (node (node (lf 99516339626131) (lf 138553766936676) (lf 99516339626131) (lf 99516339626131)) (lf 129754184630412) (lf 119311307415701) (lf 8523833451)) (node (lf 7969822186296669536392) (lf 828761849185206420) (lf 12839492374438240419868) (lf 3162383)) (node (lf 87046200935750735069642768) (lf 1144019320927797406) (lf 128108474425541) (lf 3227987)))) (node (node (node (node (lf 1409359877) (lf 3342701) (lf 1409359877) (lf 1409359877)) (lf 8265006124671624741008) (lf 1153027619828400288) (lf 9076870068535266394278)) (node (node (lf 5436088337) (lf 123157516910646) (lf 5436088337) (lf 5436088337)) (lf 819750800968704162) (lf 893005) (lf 7248412720)) (node (lf 30238650343447) (lf 16040583343) (lf 9076798002144061472918) (lf 2089087)) (node (lf 720662262378037388) (lf 9076626847213796245654) (lf 140202699612375) (lf 3195173))) (node (node (node (lf 13221798021) (lf 105563317338136) (lf 13221798021) (lf 13221798021)) (lf 55528088969251) (lf 125908377215173) (lf 7449960547)) (node (node (lf 5570224147) (lf 117660629778496) (lf 5570224147) (lf 5570224147)) (lf 97318121824393) (lf 12396644407632368042000) (lf 2056419)) (node (lf 118209782210711) (lf 12953460881) (lf 1794139) (lf 9445881521099734106302)) (node (lf 10805829783) (lf 864792845361676440) (lf 1013431976446263456) (lf 3277117))) (node (node (node (lf 110512261111941) (lf 125354795368476) (lf 110512261111941) (lf 110512261111941)) (lf 11342749829) (lf 15436792007) (lf 8389501005)) (node (node (lf 29139004497941) (lf 138552693194836) (lf 29139004497941) (lf 29139004497941)) (lf 11745452195) (lf 14295916691) (lf 7986798647)) (node (lf 119307280507029) (lf 33538661834789) (lf 8389353501) (lf 3227907)) (node (lf 53330676293663) (lf 11732417495893667069982) (lf 15504007331) (lf 3342663))) (node (node (node (lf 13758472325) (lf 100067638165556) (lf 13758472325) (lf 13758472325)) (lf 30239724199971) (lf 8560226109437932765320) (lf 7449927727)) (node (node (lf 99516339658901) (lf 139654889193596) (lf 99516339658901) (lf 99516339658901)) (lf 3288719399) (lf 117112082825364) (lf 16980599019)) (node (lf 1270064574955225115) (lf 34638307680279) (lf 69825498701915) (lf 3293455)) (node (lf 106113677910173) (lf 35738356162593) (lf 128108474179749) (lf 3195229)))) (node (node (node (node (lf 4630683653) (lf 3285391) (lf 4630683653) (lf 4630683653)) (lf 6644080675) (lf 42336097181701) (lf 9076870067985174806694)) (node (node (lf 11879456909) (lf 139650191573046) (lf 11879456909) (lf 11879456909)) (lf 26940786663461) (lf 15906480325) (lf 974899)) (node (lf 47832446984211) (lf 3288719401) (lf 119311441764505) (lf 69826438225983)) (node (lf 87971467526284) (lf 101717107974313) (lf 1843297) (lf 3162407))) (node (node (node (lf 40133852209157) (lf 123155503644696) (lf 40133852209157) (lf 40133852209157)) (lf 55528088969221) (lf 125908377182341) (lf 15906726115)) (node (node (lf 14161191059) (lf 138551351017536) (lf 14161191059) (lf 14161191059)) (lf 97318121808009) (lf 123159329734856) (lf 1859763)) (node (lf 963870386419851410) (lf 3691421747) (lf 8255168603) (lf 9408965512754617893054)) (node (lf 12819095707) (lf 68723570810909) (lf 1859683) (lf 3244351))) (node (node (node (lf 110512261243017) (lf 98967321215016) (lf 110512261243017) (lf 110512261243017)) (lf 125905424130181) (lf 44535120453641) (lf 15906726117)) (node (node (lf 46732801155093) (lf 126458199326806) (lf 46732801155093) (lf 46732801155093)) (lf 128654538793122) (lf 1744981) (lf 17114783927)) (node (lf 119309428007063) (lf 32988906012692) (lf 8389402701) (lf 3293443)) (node (lf 35736342732817) (lf 106115691372703) (lf 55531981545509) (lf 3260747))) (node (node (node (lf 385055) (lf 116560312827956) (lf 385055) (lf 385055)) (lf 10847144907794660253730) (lf 745549) (lf 13503584176538450182190)) (node (lf 117110136316053) (lf 4228243495) (lf 52232641372183) (lf 1144052860663447770)) (node (lf 120407060603027) (lf 531458844581576742) (lf 69825364451415) (lf 3211543)) (node (lf 123708011454623) (lf 35738289045536) (lf 1062975421309026468) (lf 3211615))))) (node (node (node (node (node (lf 286739) (lf 3228003) (lf 286739) (lf 286739)) (lf 123705863938193) (lf 141300197695665) (lf 531485236082262086)) (node (node (lf 11678236816) (lf 138550545711156) (lf 11678236816) (lf 11678236816)) (lf 100617059377319) (lf 1925339) (lf 7449976913)) (node (lf 6641530511650192507012) (lf 12819243183) (lf 119311441748167) (lf 68727664902204)) (node (lf 2214830107) (lf 105015642841255) (lf 12913288357382577635358) (lf 3244315))) (node (node (node (lf 11074084997) (lf 3244411) (lf 11074084997) (lf 11074084997)) (lf 11476983971) (lf 55531042021381) (lf 128108541542600)) (node (node (lf 11879587985) (lf 1835104) (lf 11879587985) (lf 11879587985)) (lf 22542538801160) (lf 53331750395977) (lf 811059)) (node (lf 100615582834835) (lf 4362477585) (lf 123709622493337) (lf 572022031244836926)) (node (lf 2080595991) (lf 106115288703145) (lf 53332622835744) (lf 3195179))) (node (node (node (lf 40134926082057) (lf 100066027552796) (lf 40134926082057) (lf 40134926082057)) (lf 11342749859) (lf 56630687899719) (lf 9224444023324234498218)) (node (node (lf 1220629) (lf 125357748158536) (lf 1220629) (lf 1220629)) (lf 8560118009301034123428) (lf 6107603027) (lf 974951)) (node (lf 144128933447761928) (lf 12282405043) (lf 16846119067) (lf 141304291885280)) (node (lf 8191210140627843104918) (lf 35738356211759) (lf 6913024035) (lf 3178821))) (node (node (node (lf 1207006482650996740) (lf 116559507521576) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 1368103) (lf 43985364615176) (lf 16980484301)) (node (node (lf 86321931657363) (lf 138553498501216) (lf 86321931657363) (lf 86321931657363)) (lf 96768433094796) (lf 46734747664404) (lf 8523849851)) (node (lf 6789122479188201341064) (lf 101716973625493) (lf 8389304349) (lf 3227913)) (node (lf 53330676293657) (lf 140200551833759) (lf 486444291670442020) (lf 3244369)))) (node (node (node (node (lf 1335443) (lf 3195245) (lf 1335443) (lf 1335443)) (lf 123708011454617) (lf 1153027620231119008) (lf 131407277777063)) (node (node (lf 3288473609) (lf 109963377180726) (lf 3288473609) (lf 3288473609)) (lf 127005338427555) (lf 7315529805) (lf 7382859856)) (node (lf 17044108140563) (lf 16040452267) (lf 8191327264458147414166) (lf 17181942010)) (node (lf 2213753419977885646860) (lf 7010591510958326464662) (lf 140202833862871) (lf 3244321))) (node (node (node (lf 13221601413) (lf 98966247473176) (lf 13221601413) (lf 13221601413)) (lf 8338730055520019054755) (lf 117111747322053) (lf 1925227)) (node (node (lf 1543675923) (lf 2080894) (lf 1543675923) (lf 1543675923)) (lf 101716168335525) (lf 53331750363153) (lf 2023651)) (node (lf 118209782161559) (lf 106114751783081) (lf 977398781112287384) (lf 140204578824383)) (node (lf 6375858207) (lf 864792845495992488) (lf 141302345441489) (lf 3178813))) (node (node (node (lf 92918464454789) (lf 116558702215196) (lf 92918464454789) (lf 92918464454789)) (lf 15369281699) (lf 127008023060679) (lf 68726792478821)) (node (node (lf 29139004465171) (lf 117661971955796) (lf 29139004465171) (lf 29139004465171)) (lf 8560118009301034107016) (lf 12470404365078758055954) (lf 8523800663)) (node (lf 17593863929864) (lf 12282388627) (lf 6510305309) (lf 3162371)) (node (lf 53328528793629) (lf 69823350956063) (lf 15772459235) (lf 3211591))) (node (node (node (lf 112710479126669) (lf 126455112319016) (lf 112710479126669) (lf 112710479126669)) (lf 30239724216359) (lf 128107668971721) (lf 8523735147)) (node (node (lf 117108525670547) (lf 139653278580836) (lf 117108525670547) (lf 117108525670547)) (lf 129753781928076) (lf 118761551708356) (lf 8523833435)) (node (lf 7969822190145161576584) (lf 99517749035156) (lf 12839492371139302883356) (lf 3211535)) (node (lf 87046201075363972919820312) (lf 1581121) (lf 130307497681093) (lf 3277139)))) (node (node (node (node (lf 2483101701) (lf 3162479) (lf 2483101701) (lf 2483101701)) (lf 1335331) (lf 1613893) (lf 8781695141208057757862)) (node (node (lf 5436219409) (lf 125356540198966) (lf 5436219409) (lf 5436219409)) (lf 1035923583082487970) (lf 14027432133) (lf 1007735)) (node (lf 47830836387863) (lf 8781505959783715651750) (lf 9076798001593970114710) (lf 69827243663455)) (node (lf 87971467575444) (lf 9076653869361651826838) (lf 140202699612319) (lf 3227941))) (node (node (node (lf 7231862348606289805445) (lf 109961363914776) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 55528894275619) (lf 117111478853765) (lf 8255299691)) (node (node (lf 3025491222364862709779) (lf 123158187999296) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 128104984289447) (lf 123709085556937) (lf 2056403)) (node (lf 819742003801809042) (lf 106114751733905) (lf 778331) (lf 9445881521099733975230)) (node (lf 12819112095) (lf 35738221977629) (lf 1153045214564909216) (lf 3309885))) (node (node (node (lf 92919001391241) (lf 126454307012636) (lf 92919001391241) (lf 92919001391241)) (lf 15369314469) (lf 1646665) (lf 68726792429645)) (node (node (lf 46731190542357) (lf 139652204838996) (lf 46731190542357) (lf 46731190542357)) (lf 15772016811) (lf 14698602707) (lf 7986667575)) (node (lf 88520954929289) (lf 29140480991253) (lf 6510256205) (lf 3252619)) (node (lf 18143888220177) (lf 11732696719620923834398) (lf 15772442787) (lf 3162443))) (node (node (node (lf 13758603405) (lf 1474612) (lf 13758603405) (lf 13758603405)) (lf 56628540137507) (lf 8560262138234951729288) (lf 8523735087)) (node (lf 117108525703317) (lf 4228259887) (lf 118761551593620) (lf 16980599003)) (node (lf 1270064574955216914) (lf 30239992635415) (lf 69825498701911) (lf 3326223)) (node (lf 123705863954589) (lf 35738221944865) (lf 1062977070778040516) (lf 3244381)))) (node (node (node (node (lf 4630814725) (lf 3309935) (lf 4630814725) (lf 4630814725)) (lf 6644097059) (lf 55531042054213) (lf 128108608659657)) (node (node (lf 14026940557) (lf 1572928) (lf 14026940557) (lf 14026940557)) (lf 22542605918217) (lf 13758931085) (lf 1007715)) (node (lf 47832447049751) (lf 4362477615) (lf 123709622509769) (lf 572024230805094494)) (node (lf 1302559) (lf 101717107974297) (lf 6510338129) (lf 3211559))) (node (node (node (lf 40134925950981) (lf 125354526933016) (lf 40134925950981) (lf 40134925950981)) (lf 55528894275589) (lf 954875284611965060) (lf 15906726059)) (node (node (lf 10403111059) (lf 139650862661696) (lf 10403111059) (lf 10403111059)) (lf 128104447385737) (lf 114912656949392) (lf 1728691)) (node (lf 1253401) (lf 3557187619) (lf 14967070931) (lf 141304359002337)) (node (lf 14966579355) (lf 1423172670715232284) (lf 6913040483) (lf 3277119))) (node (node (node (lf 756688309946753156) (lf 100066832859176) (lf 756688309946753156) (lf 756688309946753156)) (lf 12148056197) (lf 44535120437257) (lf 16980484331)) (node (node (lf 29139004465157) (lf 138552827412566) (lf 29139004465157) (lf 29139004465157)) (lf 15906201741) (lf 5704933445) (lf 16577781975)) (node (lf 101715094446217) (lf 29140413874196) (lf 6510190621) (lf 3326211)) (node (lf 53328528777233) (lf 140200686117047) (lf 59930162274341) (lf 3293515))) (node (node (node (lf 148437157003280) (lf 117659824472116) (lf 148437157003280) (lf 148437157003280)) (lf 10847144912193109418018) (lf 876635) (lf 140203773485287)) (node (lf 99516339626117) (lf 7449468967) (lf 531476438915366982) (lf 2072701)) (node (lf 86871888846994) (lf 531458844581576726) (lf 69825364451359) (lf 3227927)) (node (lf 88521223381137) (lf 35738154827808) (lf 1062977070777794724) (lf 3244383))))) (node (node (node (node (node (lf 141839281831940) (lf 3309923) (lf 141839281831940) (lf 141839281831940)) (lf 123708011454621) (lf 141300197695649) (lf 531485236082262054)) (node (node (lf 1187857) (lf 139650057355316) (lf 1187857) (lf 1187857)) (lf 127005338443943) (lf 15705260236) (lf 7449976881)) (node (lf 7822230218758660702340) (lf 16040468655) (lf 122610110881991) (lf 141304224768237)) (node (lf 2214830101) (lf 105015642841239) (lf 123710025195735) (lf 3277083))) (node (node (node (lf 13221568645) (lf 3277179) (lf 13221568645) (lf 13221568645)) (lf 15235080355) (lf 11953868503918762827780) (lf 128108541542568)) (node (node (lf 14027071633) (lf 1867876) (lf 14027071633) (lf 14027071633)) (lf 26391030841352) (lf 5436448841) (lf 679987)) (node (lf 118207768879251) (lf 11215908654132681310224) (lf 119311307448473) (lf 141304358985919)) (node (lf 6375596059) (lf 106115288703129) (lf 141302345490649) (lf 3260715))) (node (node (node (lf 9740061028098951421956) (lf 1277980) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 99517145063587) (lf 179226167279687) (lf 1941613)) (node (node (lf 15944596496403) (lf 126457259802696) (lf 15944596496403) (lf 15944596496403)) (lf 8560081976655523119240) (lf 5704933395) (lf 974935)) (node (lf 17593863946260) (lf 12148170915) (lf 1126021967331868826) (lf 141304291885248)) (node (lf 1318945) (lf 35738356211743) (lf 7181459491) (lf 3195205))) (node (node (node (lf 1207006483456303108) (lf 117659019165736) (lf 1207006483456303108) (lf 1207006483456303108)) (lf 25841275035683) (lf 110514274869385) (lf 1135037413930598604)) (node (node (lf 99516071190675) (lf 139653010145376) (lf 99516071190675) (lf 99516071190675)) (lf 129754184630436) (lf 119311307530437) (lf 8389615723)) (node (lf 7969714099905612644488) (lf 101167217918116) (lf 8389238813) (lf 3326217)) (node (lf 53330676293649) (lf 864796144030826654) (lf 59380406452260) (lf 3260753)))) (node (node (node (node (lf 10872832132) (lf 3244397) (lf 10872832132) (lf 10872832132)) (lf 123708011454609) (lf 1153027620231053472) (lf 131407143297191)) (node (node (lf 5435957257) (lf 116560447045686) (lf 5435957257) (lf 5435957257)) (lf 127005875298467) (lf 630853) (lf 7382859824)) (node (lf 30238247673875) (lf 12819226791) (lf 9076798002144061571222) (lf 16980590828)) (node (lf 86322065875085) (lf 9076653869361651925158) (lf 123710025162911) (lf 3326241))) (node (node (node (lf 11074183301) (lf 100065759117336) (lf 11074183301) (lf 11074183301)) (lf 1351717) (lf 125907840344261) (lf 7449976939)) (node (node (lf 5570207763) (lf 109964048269376) (lf 5570207763) (lf 5570207763)) (lf 92919941079177) (lf 5436416017) (lf 2023635)) (node (lf 100615985488019) (lf 12953460905) (lf 1008925627905540248) (lf 140204578693311)) (node (lf 3468267126628559306774) (lf 833265998702641304) (lf 141302345441441) (lf 3195197))) (node (node (node (lf 92919001325701) (lf 117658213859356) (lf 92919001325701) (lf 92919001325701)) (lf 125906229436579) (lf 14362935495) (lf 8389501029)) (node (node (lf 46732801122323) (lf 125358553464916) (lf 46732801122323) (lf 46732801122323)) (lf 163830319898658) (lf 14430150867) (lf 8523800631)) (node (lf 88520954929301) (lf 819754100241744018) (lf 8389353557) (lf 3187075)) (node (lf 35736342749209) (lf 69823216672815) (lf 15369789603) (lf 3227975))) (node (node (node (lf 10537246853) (lf 138549740404776) (lf 10537246853) (lf 10537246853)) (lf 56628003282983) (lf 8560262142083443769540) (lf 7449960495)) (node (node (lf 117110136283283) (lf 138553901154406) (lf 117110136283283) (lf 117110136283283)) (lf 129754184581260) (lf 118761551708308) (lf 13946306041455445885018)) (node (lf 7969822190145161560200) (lf 101167217803412) (lf 1826911) (lf 3244303)) (node (lf 87046201075363972919820304) (lf 35738356260913) (lf 130307766132933) (lf 3342675)))) (node (node (node (node (lf 4630585349) (lf 3211631) (lf 4630585349) (lf 4630585349)) (lf 2617548835) (lf 46734412161093) (lf 9076843046387410583718)) (node (node (lf 2951695242168969035784) (lf 126456051843126) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 1035927981531652258) (lf 15906513101) (lf 974947)) (node (lf 47832447000599) (lf 1450033) (lf 123709622509781) (lf 69827243663423)) (node (lf 87971467575436) (lf 9076653868811560468630) (lf 140202699579551) (lf 3309861))) (node (node (node (lf 1122313) (lf 116558433779736) (lf 1122313) (lf 1122313)) (lf 29139809902597) (lf 125907571875973) (lf 4501501009324950700074)) (node (node (lf 10134659219) (lf 125357211287616) (lf 10134659219) (lf 10134659219)) (lf 101716168335497) (lf 123709085556881) (lf 2056371)) (node (lf 963857191877664914) (lf 864788446912512144) (lf 745555) (lf 9445881521099197104318)) (node (lf 14966595743) (lf 68723839311925) (lf 1153045214564843680) (lf 3326269))) (node (node (node (lf 110511187435657) (lf 138548935098396) (lf 110511187435657) (lf 110511187435657)) (lf 99517145063557) (lf 44535120453701) (lf 13429788191944845590604)) (node (node (lf 29138736029701) (lf 123159664394326) (lf 29138736029701) (lf 29138736029701)) (lf 15771984035) (lf 14430134419) (lf 17114783975)) (node (lf 119307817394327) (lf 33538661720085) (lf 8389402709) (lf 3260675)) (node (lf 35736342732825) (lf 11732696719070564040734) (lf 1876069) (lf 3195211))) (node (node (node (lf 253969) (lf 105565196386356) (lf 253969) (lf 253969)) (lf 56628540203047) (lf 8560262142083443769480) (lf 69826438324327)) (node (lf 99516071190661) (lf 7449485359) (lf 1761367) (lf 17114816747)) (node (lf 87421711769747) (lf 34638307581975) (lf 53332690001951) (lf 3178773)) (node (lf 106113677910169) (lf 35738289143856) (lf 1062977070778040484) (lf 3277149)))) (node (node (node (node (lf 2508919334607006007301) (lf 3252619) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 3615787041520735256611) (lf 46734143692805) (lf 128108608659625)) (node (node (lf 10805715081) (lf 1638472) (lf 10805715081) (lf 10805715081)) (lf 26940786663433) (lf 15906480269) (lf 1007699)) (node (lf 10256632915856673923090) (lf 35737416572945) (lf 123709622509721) (lf 572024230805094462)) (node (lf 2214846487) (lf 106115288719529) (lf 6510338081) (lf 3227943))) (node (node (node (lf 22541666230281) (lf 138548666662936) (lf 22541666230281) (lf 22541666230281)) (lf 10773132748219717271556) (lf 1026932878649892996) (lf 16040943787)) (node (node (lf 12013723795) (lf 116561655005256) (lf 12013723795) (lf 12013723795)) (lf 128105521225897) (lf 123159329734800) (lf 1126035161941164210)) (node (lf 18143619768341) (lf 3557187603) (lf 16846151899) (lf 141304359002305)) (node (lf 12819095703) (lf 1423205656265465884) (lf 7181475939) (lf 3309887))) (node (node (node (lf 900803498022609028) (lf 1376296) (lf 900803498022609028) (lf 900803498022609028)) (lf 15369412773) (lf 43985364631620) (lf 139104127590605)) (node (node (lf 46732801187861) (lf 139652339056726) (lf 46732801187861) (lf 46732801187861)) (lf 11879620749) (lf 5704933397) (lf 16577781943)) (node (lf 119307280490633) (lf 270245118056103956) (lf 8389402653) (lf 3350935)) (node (lf 53330676293661) (lf 140200686117039) (lf 59380406698052) (lf 3342667))) (node (node (node (lf 1302673) (lf 123157382692916) (lf 1302673) (lf 1302673)) (lf 96218610196643) (lf 181426532859980) (lf 140203773452463)) (node (lf 117108525670533) (lf 7449600047) (lf 531476438915366934) (lf 8389615725)) (node (lf 119857371906203) (lf 531454995955236886) (lf 69825364418591) (lf 3277079)) (node (lf 106113677893785) (lf 141300197744825) (lf 1892455) (lf 3277151))))))
set_option maxRecDepth 524288 in
private def p2480233 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10745394b0b80b20b2a584c4c90ae213f2583c6e50e412c1603581fd03352c0e410874d000d1f2640f87c89603045c0a44aff821e05223b2c81f0ec92bf636b85d30d7d267e1cf899e95f7144428984d50b312be6197840a95ef13cc27a84cf0a5d2bd61d2836e95e70edc45e4af18fbe11fa577c0d306b52bb611c82a895d709941cb4ae98c8e1c3a573c33b06fd2b9635784ec95c7133c28c84ee95c325641b44adf895a118a4cbc39307220c3c4cb4add89e21af41b64adb8d72186a56cc3c3072d2b5e1b586bd09e12b56069814c95a703140a64ad181b60532567c22f05852b36355838e959703c4072800e9593130c563c41d09c92b1602d84749587170c2e2890a956b00dc55a4ac18226043c48a4abf8472244255ec41d14f52aee2558464957315bc28a4ab78c9e29da55ac265054d2ace11c88ec92cb0a044b24ab1822e1b541be4aaf888a18223d5c33306560212193c3270f5601f2556c117028d2aae3b6807c95531114553c5bd0c092a9628d84ec954703ec1b44aa182020da254fc4f3153b03141ad4a998d6a2a6254dc6b509da05842794a998b7212542764a97837a060254ac07505d92a4e03e87e110421daa548c289071d2a3e0ef83fc951b0e944834a8b8d461782544c25f06d92a1e24e85fa950b097c1b34a8381aa29b2540c131072529fe117836691371b2444d4a7d8fb211fa53dc5bd0bbd29e62cf814694ef10742f34a7583ca051a526c0bd149929ce2f186a309c929c6096839094df0f0c1c74a6d83b229ae022814c94d31bc44564a6783fe066a532c6c511e1298e117835c94c3187c2fb4a5f81b6139252ec0db06b9296e18b840894b305541614a578cca1c423eac9cd0d6a1f5252ac281071d294e21c85fa8fb71fdc3acc47f0eb21f6a528c07505dd293e184822505b529360dc8180949701140a44a498d661c22523c10b028d2916348845f148719a4221861a9483287c12d82c90bee17e424d8027087924ee0fc893a947f05a40b6802313c128f62558462947704b41c94a398b961b74226861d0c2d24a63698928946f1b3437289d2946b09c41514a3384e20a92518c0db06c128be03e83d70f7b1dc440d87bc945b193c3824a2b84b60b220dbc1b7145302940424777800e038c3a688210eed289e130824d001d289621c84ec944713442794a218b9610cc30e85f8943f096c21d85f8943b161c26a850a943704a40424a19838e0fe250bc4d109d9285607c84f08fab10b4276474f8e9e1f5423f4a138d5213742ef4a118ce215d43914a0f8b7a1782506c37d06f6046c13b82751229282e411875094130c942588692940f114c310844e940b1b9438248ff8d9e0f2433888fe9407023404583fa940318bc31985de93ff06f42a0859893fb130c27f49fb86b627e635384e48e4b16f436586068e471c9434a872293ef1a6c350872093bf0cbc4ef49f58cee1c724f9c4330be927c6338868c93df1acc38749ed8dc20e424f5c5cf0bed27a63eb847e93cf1b6c1c849e58e7a278e2c686d90e6927861a5894a93bf091416149dd81ea276e26784ee93b31e0423f875f8ebe1f7a4ebc55911412756488888893a715d439049d18d7213ba4e7c4b50b71273637986f5090d272e39e89aa93930f7c1f08084938f0a041c949c5850a02124e1c249059127061da8360937f092c1b649bd84be26ee33085f693731b14363886d089a219a4dbc24b06cd26d604683fc93670a2416449b18efe1f4640d87d0935f113436e8510935b003c07484d309e1183e307873a93571bc438649a9886617e24d3c245065209fc16349a585020d2c1c949a387ba1b6c39949a18b7a178a4cfc285132b26541ec899d8d620e524cdc00f13330a041a5838c860b0c144cbc1b5010926561ec838c93270cb404249918492003a4c7c24706cd26361a383669317134427749898d72173c4b984f0930f130c27249858db2143a4c1c44d0c2d1e0e411878293030d244bfc0e706d125f61978251074a0b0a4bdc6610e1525e629380e902d51e9641187a492ef1adc387497587520eac43b497381d2003a4b8c4d301851e9e40d87a692df14a4106816c92db0e9c1d4886092d719cc335896980fa11fc3b6896790461f5a4b2c38f072606fc09b4963882a13c2273c6b909ce17e24b0c4cf0a21257e1a480ef06d1257626986be92b7172c30f861292b30d244abc347001d25560dc80bd0269254e19089518ce21a3a4a7c1d707f925362b7871c92970d340074949899e143a4a3c2710c0d2516267850a9287191c382494181d224fe26984ee927b126c21e493b8416021249cc037029524de03e804b0ed620843b0493582020db2499c6d30c0e1a941bf49318fa624be03e875f0ee907de0fb8209010924b61128296925707ec1078084925309c41bd4927882a1392492c6d311fd248e11c83589243130c354422385de0bac11182da923f07941fc491d81e60da248dc06b05dd24660ef83f8922f0e942054915800e01f43a888230ed91d5600387550ea5244e19d835a92230cec1ae490f80fe02041f3490d818a0db2485c00708fe1d4c40f87d89213037c1ad47ab8ed620843d5490784a20d9a482c6f70df2121a481c20503ea0212480c24704ae003a47fc2710c0e1a941bd48fd84ee19cc30348fb823a15dc1e388f989fe1a9c1be48f7886613b247ac247001d) (ReplayFast.packedGroup 6 0x172c2fb43158b361b2419d84691062036c4888921079e01bc035822f0dca136c1a8864705ba153c2b0847f0fae208c3b6807d166a227c18a80850b16202650988a68b1718845c0858b10110c5614383149427284c35185db14bd2cd625780410d26024456849a785321c0c22b49678b0211fc4b387fa9013172c41889a7032a041c05d80b70a8e202435580850bf20a1c16384670c2d269e0bd8179001e02144d38283006e28e40a4896f822e228a490c6e506760dec1be871f160e2ac40878b848ea31d4400347df8532065c0cd82ef05ca02e4323863d020e002c01182db05e2020c1848181058e120433384570c3e2d5a3bac4db06a21dd44e483e107be01ac0cb819b0172060408384850016094c16a47758786166c2e3c8ad0dca1b2438f833b08d22c1c1bd837d1062036c558810f170a244222bc68f0d1a10f604a832685ab0b6c172428d809a0b0a0a8c56108fd007e44e86fd003e0e8420483c307ba0f641ed8b1d00d62c140cb80e501e2060424084850a8a150c111800f13c2199c2e7815114ca22b445486e502bb19c438f41518dbe1afa00fc89d003e103c20483ab172e1d04444815d11360cec42f8775115a11a40a88911173a031407080cf0336065403a806f087a02141ac82f10b8d0546117823905de294417388a700de0a340ca80e502a2003c16982d7010a2024243428d887a0b54042415d9136191c0ae88890676191c14680c501c2033c0ca885f115a28142348357173a171c5c082f102f20212146c33b0c8e244442f88ad046e08c411c86e5114e153c2b08b8108d21f7c0cb819500de0b740728151001e202404282f108ae15bc38e86690ce20c5414688a89013162c0e247df8a8205e422b82f1010911a61e8837d03562c1a22bc469094616cc294851f113e115c451415d80fe01ac582815d032e031407284a3030214cc444889b10be22b434689110ac21a4c33a829b08d20f445cd45c78dca153c2b0870309be11a42e386a88eeb01ac5828b4305dd171e2e3807d0646023c15445c78eea1dbc3e1881f0fbe1d4c23f85c7000d115e2618457130d11a634686930cda0c8c4b44457895e115c03e85010ede046c3aa443d82f205dc243800f144e0ffe16b82e685ab0b5416983eb890e05ec007415d80d62c140ae80a885d715bc39d401f913a2e5c5c989c907d6007c175806f00ea226c1e1813d09b62224456885f06761b941bd837d12522cd438f826504d2042c454856f035619a433683ff122203840678b9d000e175c3ae87510f86208c404877b0b92248409043ff845e08e417388a70616172c04281bb032a2e441ff843d0a5225bc30e84690b6510f62e5843d0bf5007e2cd83eb1726272444d83c30dfa191c44488ad10be0cec3728b9500c6153c2b0837b06fa24a459a871f04da09a40d5866d08fe1f643eb881f10461d4c402876d0ff601f42c083230986046c34986a9000e023c2e480e1084a08dc00f4b978aae22921f5cb9313920eac2ab88a5172e2e64062819503760fac18582e7045e09545cec8a70c9e138c2f34b99972627241d58557114a2e5c37e8b9500de01d444d83c3173a02140e181bb032a03945cc8b9b001e09944ef4b9d86160b9c11789d4972f1bf45ca807511360f0c32382e3172e03140ca81bb07d60c3c16282c300b622b444f86e50e3e28143388357115229dc30f88a6972f226c1e18b97010a070c0dd819517320b0c1328b9b967222225ccc05b02be12f42d94b978532226c1e182f1111222b419d891106f61b9438f82170cda19c42a7856104f61d7e23f875f0f452e560cb819b05d606ec05c83eb03020c2c240848505ca289c33342eb832e0bac0dd830b07d52e4e040807f00d62c141f5819701ca06042a08557114a1d045c8c41302c216d2182c0a506092e3e2e7822c971b1a942f04b8b82620e423a6c00704821d3441087908c1f183c1cb4b898bc22e1e352835c970b0bf410b854f0ac216043fe87fb103e208c3a9879f0fae001c23f82370cee09ea5c1c2d704592e06331865b090d2d0e0628b4296ff15bc2854b7d8dc204cc1c84b7b8d6e0e3a5bcc12502112dde28f850e96eb04b42864b7380b605ba5b8c3dd07292dbe06d835a96db036c0a34b6b81b6244a5b4c2e716cf0b540424b658986131c0904b638afe15ec4b4478f88fe1d7c3c74b618b9e17ea5accb5900f92d7e2e586dd0c352d76062816696b719a430d41e980fa07a45acc76b10421e225abc67111512d5625186690d21144e13886710c15143628686af0a251e4e3ce88230f252d4e36e844d0a2511a6234861496a31d3c3e24b4f8d9222225a6c31b06462d2e1ea87bd8f7a01f23b8c81b0ee12d2651c88a8968f13ec3044b4581b620c25a1c22f1221226e361889a96830cec4944b3f8d8e1b244484b3d914a22b459dc57511452ce619d837a966f0eec4234b3587862c1c4564b338472283a598c3bb06b12cbe06f8912965b0cec4914b2b93920214195840e965311342854b2787760d6a592c23906b924261dd890896470e441c7812913892c860968168963f0a141c74a658d8629924a6c66912992c761ed83d901092c6e1e1892893270cd44c943e587c60f940424b19825a05b239cc05501511cde39c86ab0e6d2c5e2618500962b12ac3494a2b80a628aa589c69b06b52c46085850e961f042c2b7850e961b)) (q (ReplayFast.packedGroup 6 0x222449783450fd23114323870f0d561bcc37a848709122f7c0eb814714d6042c25983970d22026c5ab4bdf8c8e1c3c37a86f3090e1b8c35586c3108e1fc438e86711152026c03a8bdf072d31161e583210d261a3c2458671188530a601f8c2898870f341e4832117c224bc3cf87e9096601145db82a7042e09f2620c831115a29a439e88a503ca0c845cf8c4310ea036c0a38bb90a9206a438786470cc21a3c45382ff04723102621c831064207941fe8b9f14d20fb41a8870f0c8e282434782ff1886031406a8c2b108e0b8c0cd4c43828e06a455587af0ab20f02620cbff155530fe4db840518792f263498bc909622aaa61ec24b14a2121a60ccc1b183130ee1518015054d30e60758c3781fa003a61ac7510eaa2aac3378a7c98670aa40a183fa986301141524c2f86920db2616c34507320da2615c36d06de0d141d84c2983c20532613cae90d25309601c814c98470c6c17d82ff054617743474c21800e1ed260fc31b008a12ac15382fd0d21307601c801d0551306e24784e498331d643fb856a8fe314d43b583150fe21ffc2c08987091e15aa60bc01d0ea21e7260ac5350b01304e1e1815c982323b4602c6610e1d105e2a48aab0eb630243a887cf008a292c255846508c6131c0888417089630143544c0f863e07841fd4c0d839e06ac0a34c0b8aea048a601c1e31805041e26184c7020e048a604c76b15561f143a884c709ca123c2144c078342068c39041ef96b207ba602c5c31009300e01f83230962025a5e4c6930d1e12a45e44c018cea1c7a5ffcbf50bce108c40249ef93de17ea5adc26516b52ff612e836e97f7194453e4bf98ce21b2c38e4bf78b4a1a243914bf58c9216fc2f04bf38cda19243474bf1885e18742fa409b84ca0a4414782a305b608bc17382ed01360cda5f7c08317db01fc19b46598de619643874beb878619a43994be9882610341ed87aa97cf0994085839697cb110c334861097c715e40914be187960f343ad4bdf949a065a5eec65f0cb2121a5edc6390d012f660f281d710a12f5e20a85e297ab033c070890a860f0c1c3404bd3883a178a5e8c5490aaa2bc25e7c7330c8e2f36334868e9797128c2db4bc98cda20125e3c44308bd274e36689d282bb1b2c0ae4bc5905203ac0074bc38eb61f3c2244bc18da609c45dfc5bd0c112ef62518692977715cc2bc8968977300fc0f1814c976f01141544bb5829a051c01f8ac09767131c08780b49763199432e8486975f1ebc5554bad8eea228a5d5c34901d60da25d4c4a912d12e9e2b784430a192e960cd819701d606025d1c6b90a152e8602284ab14d6138c2324b9f86420fea51ec04514792e7638687110de61bd45cdc665090d2e66136826915812e56498844a927b17e449e85f697271b5c33e8610972306e405e813a970b1ad42774b5d863a192c4b442b784ca0dfc0858167056e05a25aac92f10052d3619d880706b6042c5ae472b8b721cac2d94b4386620ca40424a13865e0eac20449e98a1a143c36e8450904f173435f4825867a0cfc3aa4823893613ca410c04d0151207e38285530ace1b9c53e481b8d6a13c240ac6bd09e52036420823910a5201e19d837c8c2b1854356861890032c0c3aa879114fa195412047758daa1dd23e1c6f514251d763e1875c8f831f0c3e047b78f861eda3d1c7c30f451e663e187988f031f0c3c047798f861de23b3c7c30ecd11fe400847e80fb200403e40079002001a3abc81b0ead1f9e40d87e68fbb207c3ee44cd903e13323cfc81f0f3d1e5640f87948efb207c3be47cf903e1f3a402c82313d11d4641187508ff3208c40647f390461fca3e3c8230f8d1ebe41187ae8ed720843b547ef904220523cdc8210f351fb641087f88ddf209c37747eb904a1bba2e4c8070b911f7640285c8899b1fac26647738fde13323b7c7ed099911fe3ee847e80fb1dcc03e476b8ed601f23adc76f00f9001e3ad80068eaf1d5c003475d8eba001a506c6d114192cd61908b4c96470e8c59148fb8daa23ea562c0db161923f636988fc942713442a349bf868e26fa4dbc347136d24b6184892c9417272450545c786b61b9438185c70d1d282e3a085910e6e2d542db401f803e1f624d3c4b90109248633888098b7a181a3efc7410b1a16d23ecc565108d1ef636e844d0c211dd6261811709fd1dc62268ac48b8f19b433887bd0ee90c563b8807c820f001c505877a803f0c5444e835109b6007c0838b97081e1d042e387538d8622b22e3c315113a0d4426d801f020e10241cf8b97081e1d041b888ad0dca20c442f80db0ea6171c0a8c64b0e0605441ad83610fb21f5e19f833d046e1d522e3c71f0d1e0c6c2e347538dca19b433a86710ea61ef640f87d902a3153c0a8475381b61d4c3cf87750d4e0cfc19e8a5f000e09f401c801d05491dd6402875306ba08dc1188239000e17243b6c4c70d51171e38e868f035a0c8c16ac7bd07a5041e1ec83db163a01ac0cb819b0172041c0c0800b005e121416a458b81b62c4a234c11706fd0c564448b970b36007c44e8351062a0ebc20984090e820f0c2e34315972e007c44e87750d920cec44e840f0e8222b4234859b003e136c37e83511062036c1ad8911045e1f7c49083cf134e19a4336867111520c5438186c901b62444117833b08d21b942a7856108fe1f5c411876d00fa2cd444f86211012) (ReplayFast.packedGroup 6 0x2e92337c58d18e1054663b88a10cde21d4623883101b60542623c83118fe227406d8ca70aae229400f8741062e1eac45686930d1e0674361848b0cda19d42e3854f12d20d4c6234c7f81b60edc493c36116de08dc35088250a9e1584382864b14f919be41888a118ee19bc493864f114e097c64e864f114e194c32585570dfe153c63e88a5100a222463f87410ff632a64568ca9195600fc0a481170b021c841918377054d32ae4028c2f180225a2654cc070226051a64ec0c501aa0db44238349068e3272493c927194f2814456855719471d04452492786a2249c45385650aae1c042a78561114a1d0445686c307da0d441de8c7d0f661ebc44487590cda1a3c38f8a51864630ba493cc5107da15942ab87010a9e15844528741115a0ef43d987a78f4e1d642df8bf30cda0c6c16786368cdf19bc4508c771946193c4538647113a20c437e874706420ff40eb825f108e30ac0758c39068e173c1b389270762130436d86bf120a1be45284ca586320f2c1fb4ca38cde1c0c63b4ca186920da264fca7d0f9e25a42bf84468cdf22843378c76993b30e464dc00f193301bc0cd43eb9872066c0ca806f00ea0faa337c89d10620c84347866f18f7324438283fd07ee1b9c3748561039e1c9e17f89688cdf22741dc88470dfa1d2c2cd8747106215842a7872711120ec433788a704be318e1b3836f06920d1c61b466f86421a3c3498c510cde0314271836f045e179a337c32118c61b24614866f15e220143ae87e3021e292c259466f98522fd43378ac1176a05241f8829d07011c9e418889d06421a3c33486930946166c1b88a01114e097c61580c501d603f4614800f0e4e22a43358673100a25a43f181cf14d612ca393c5cf04be1b6c1a2828f0c3608b430982d30c3a319422785b30a1214141cb872715f92806190868f18c6314463d80cb09c61d745008af098f731441908c630d1e1a4c6148c9918f612cc0a387e30fd2073c402866f125d326620e8a4b14d613940cf8106992f109411d8a72992b08c43a84c9384be30aa648c31f191f07841fe4c8d83a2044c0a54c8b808a1182644c21b0d51321e336871e8ad31f6c2b449e787ba279a642cc3910a1320e022846299030c8c049869298ff1b2444d8741112531f61cc8345150905060a082a4983b30742144c518b82314263dc6930d1e12cc3f287e30fc21d54402810d0cde1daa63cc5cb0c3a17da493cc2b0bf603144934c7780c6217a63ac3dd13c531ce1e183f898e314742da4c6f89aa1afa636cb9508c5018e03188aa97330dec5cc837c98d72c0c1548c698f22090a595c3dd18d1282e5058b2a98d30e642064c6783c21d6a62dcc5b029531962c88589010a01ac5d24c63807208ec1544c618552085c1534c5f84fa0a9a62ec66f0d1d316e5f382a697ff2fd45ff8c598ca2201262bc0cb021a051a5f6c8170cf529463318a50952b194432485dd15e21d7426380cb09c9294603a8a51152a065c1808bed03013156347869305fa2a4e54984b280c722840318b9c83ab00fc0ea814c98a7197c2434c498d8e27f2623c03f0551300e18b840e97430c8420bc1e507f905c63648872813729a438640639062026c44e873f0e8622b445286c3082e031406d80d50196036443a8847185a066c0ca888900c605c46018ba10ea230bc623867506363122623cc2f15822aac2bc81d1035d30be1e883cf15552e86062821504d20d041bf8141054a01bc1178a7f985e003a244c26906820dfc0a082a6882f20c404d889d0e7e22b43618743114a2ee453f8875082e2e8418d84890e1e31163238661114e1efe11c8b88882f20c444e887517720f0c6198417062e0c6c204807d075e1efc1b883d2987f209453e4417882e19d460f82fb0d1e227c1518647045e08e438788a70d661bcc37a85fb17ef10bc243441798661b0c2a48bb900fa2f243df864707a61c3c488833b0dc608c411b8239082d29fe44e8743114a1cfc45686c30a922ee461f8ba1063612243878a7f155615e40e88bf694ff191c62286611112229c1a2839914fe2ffa5d0c6c30a922ee4624866d0cea311c2bc81d10e4216942aa8ba1028e053434e869f0d0a2bc453e810d007213943ae87c90852314611985e098931c7c34786e315d1311e5e486470e1e122637186f30dea1c7c39084870cda12245dd4c3f913a1d0c452854917720f0c6198c3f062e0c6c2048aab073222242ac8847188a1c3c37986f5090e01d452883650335311618d86470cc2229c5ff823304760a845608148987f227439f88ad187e0bec1e782a3111208bc620c34507320d9a61fc89d0e86229439f88ad1792191c38786f30dea1564243884700ea30fc61c819a986707445efc1a9028d026e41883ed1882026c43a83b301b61c4c1f687490b3630cc3238c290d861c3c3718bdf173e1c7c39081cf03ae31225efcc330c8e1c3c35586b7064230a41f683c307920f2c1e6888907222f7c08581d7028d30ce1908c29188a2e7c0e781d7188d026e4188c4107da026c06280d5185608bc1a88321054630cc15482fb079a00fc0a18aab07fa313e3d783c0989b1564423409b98521b0c38983ed06421d242cd809b173e073c0eb8c470c8e1c3c3718c4b8e421c7c624c6750fe1311e36186930d1e122c336867515561fc440286ed0e41026e1908c2907da0f0c1e483cb079a))) (q (q (ReplayFast.packedGroup 6 0x11346504dcf811e022c2d24dcd82f2151a6e5c33b15dd372622284fc9b8f0cec1ac4dc5842e0d626e1c3c70a96156c6b14dc18956227a30ac615115136fe19d8ab09b7b020402f4dbb8cee25a25aec3250ca62d726dcc4450a0536de3fd85829b6b078c0a54db384da09a448a4db1838204d26d7cd8306b536b611785f89b531b4c08b84451b5136ae6498aaa9b530dfc35385009b4f1934119890a9b4b1b4c08b8445162d368e4538da18c9e1a3a6cfc1491b3b032c06c87509b37032c0a44d998a9e25a26cbc3c90d9e2ce26c8c33b1b220fda6cac7050926364e2a58a7c9b230dec14d83589b1f0fdc1fe8cdb078a079c4b44d8d863e079c1fe4d8b838e05926c4c5770ae225a26c3c10b0725361634e85de9b0703142774d8186c20d6406b88249aff2aac3ad8751104a03241ad4d7d971a0d626bdc64f1665331e58e8cc69af3193453e4d77883a227a6bac41d198135ce11c85e69ae308e41514d6f845e0d826b6c0c506c135ae2bd86cd0ce21c726b4c3cb1acf0f344b44d65882a13ca6b0c64b1ac1358e18e8b5d12d2358637387049abf211c6a784f509de357621a8d5b89a6003a6acc6750cda25a23ebc3610fae0d6a6abc62d12153556011802f0591354e25589f09aa3094c03782ef05ca18f416d4d4f81da03fc00747298e520c4c1f44d4d84ca182a6a5c043095e35126a4c6730d21351e056811e9a8b11142314d438efa047a6a0c6cb0ce22a9a56bc0fb04be2b5a554c6cd0ce22aa269fc64f114d34f612e800e9a770d2c36f828f072d34e61cd8c629a6f08bc1b64cc78f56102a562c41d158a08d452f86a3098a331a69ac4ab0b4934ce20e88a69a63144428581c1016e04d2697c3b507f116862d086909a5b057434e86049a570fec39189d303a6079c33a866d0dda25a42498bc89a5303dc0074afb8a1a144457d86bd03862df2693c4450c15344e3758d129a4b21d4691c239114d348626184fc9a3f099414488890d9e0f244fb837a8e4b0b2c1668265051209544548725114d34761e5831d07f52fee3248bfa9a3710844124d198162047a68bc4cf09d93456338815d0e461bac5dd4d138dda25a2688c82506b9313e6278aaa9a1f042c2864d0d806e0c5c1614d0b8d461812684c5d10d7d341e07c84f1004e05aa682c6ed0e39340e21a8a14975312c45d44d01822e2ac435384fe99ff034c5364bd58a9215545ea4cfd888a181267dc4ab0d2133e634f8b2a99ef1784117823906ce21d267ac3350825330606d8cc099e703e44b94cf181de33be081800e99db11144514ceb8dea1c32674c34707362592673c3c902b933961908bb695af0dac56b8349068e3372671c5cb0c2d338635e84ee99bf149c2784cdd8876003a66dc3c719b3074c1fc4cd78efe048266ac3b710e9334e18783110e6533463a88ccf8f9a111a666c23d06b9332e367833b07920df2664c68508bd331e54a85de998308e45c38cc0998b111c661c7cf14f9330611c85e2997f181c302826f1262111a65ec1b3026932ee2768cb989de00c421f49a78b6a16e42c889a681a300e4068814c996f1a8438f4cb587422c741c783910522286a657c345073a0e4a654c4c90996242a650c6e1025a258264ec11502222452649c34106861d42640c4270f8e1d8a63fc117070131de2198c770bf131ee36c85250b1a251263bc6b909e131963728c5d87921b3c3904c43876e0ee443a884718c6303e12e824b001e300e61c8ca096571b342ba871c96371b3427e8be50e39282e1888292940303544e4c1d714d525ae12f836e929f30dc42249278262135c4d7491b81d60db240ec321129d1f6631986a88b8f1a4c34784b1095225aa1f5c4d906921afa1a9c71d0d5215d43b7415198ee0544450883107d621d41a980db124d0d4e4188c7f113a036c00f831706661eac0ce8557114a282c45686c30ac2171c1a98bb705520a8c381803f18a90fae418815118ee0fac50088a10fb21bfc45087d90c9615842a787590ffe155c4528565108e32dc44486c90fb2191c51688a704be327440e8ca91392300c505481d8666246a3ecc705140a1a8437386e9115a155c2b08b2b114a11fc44487d9103a16dc251868d0d2619a418d8737163619ea500cc7714021bfc63b883107d6228444e832118f61a3a5d6c4c709c9280663b88a110620fac2b288470ac2153c382889d19220d44325874f0f220c8451683fd07ee229c0e78c9312d230e417d8215187632e21f5c15118ee0fac50047e78886118a3ecc56f165616345d6888887d7228441883ed196e0fac44447b58896118a1f5c7d906a2060c1de87b30f6a1c0c3f386c90aae15842a7847f0c5a31741f5824b193a320418a8caf022612cc0a481470d260a7c0d08380974b15bc2c68bac940331dc44e83b9108e1c0c380883111422274190869309461a3c0a88c770ac2155c2a788a50b6e16e42b78ba5100a1ee43f18c0f0d861c841e483cb0ce2310c5008c29196a229a607c56f114a20c445088ad0b1a3194451852d05e21b1c3ba89fd08aa045425983d7181d2e96316866d115a16442c48ba5090d32e612182a286cb0d941774c81807e32040a64cb787322fa265ac0c5192532ce17e82f7054532c62df85de995f292c0cf8a6a995b1a8c3044c69960631a262ec31b18b9329e06c875498e329f42e08754988f110c28a4ba580ea) (ReplayFast.packedGroup 6 0x8e4032889d15b22e743a188a517ea15340c5891106ba222419c86a5074233dc2f18651084230fa56cc23900ca227468f8ad90e8622941ac83610bc22fd406e8651104a153453e4ad99a3e08e42f086470e212b1e36f8cb4934f08e406f8b0c8113022445282390abe22ac2ac88a10a4e24ec35a89a713672ba42f049a784721a9468f818b06b924ee27684ef082a03145c385e28f0b124423ccb030f8a109a044c065113a02243a18741115622b4327814587762812044c239173a22ac1dd864f1a3e1782032c089114205144548559114a037c032845508f20ed41b0835b047208d411e833906760cfc412885f194222243a887630aca22ac3c2883103ae05341fe808d00951e161e185291bea2f8445686db0e7a2c8c040820b134d051604488a101be0ed40a2885f04720d820a2c0891142037c1da81451062075c1ad833906760fe444483c305121b7c5238396828b019402d86210112228406f83b503060d442ac88a50a520d6c19c833b15b222241d182890dbe0e4c6aa8b78811301941da8ac7045e08e411a823d10be02244548621028a20c402d818d11120cec1ad80cd0eaa1e1445281df031a222466d83f907fa0f146f84785958e08d411e83b5045e08e442f80891152019431081451062016c0c6888918f6149c49d8a19169906361d189b2828b034c1da835b158e08e442f808911520ed40eb83f907fa0c5c1e180d300ca188411783390676222414486df072e0b1c085803702890226563823910be08f411a822f00ca115423c83b50d8a06344528ca1127620c406981d706b60ff419f88251bca1d443c287630112012c6bf81a9028932861da8def07ed24ee02d85231bee22241d18df905860ca45a1893b194137e61d18285050224ec679816e9bef0ed419d83c7078a0d6c06687550eb637d60ed8de1864a0ff20c6cac70472217c11e8235045e019423c83b503be0fe41fe8de1031a20c26f9c0f9001d063602d81df076a0ff418b83f905ea1b14192818d11120e8c16182650c0e19c43448a2f035a16920c6c1df076a0ff41fc82f519b60cec0c6875a9bc30bd40ef83b501a630cc0a6808d1afd33b60468a2e99430e8c094816c98f7149c36386c9114637444444ad98676378444483a305120b2c182816e958f019422a8479076a0d641b0833d067e037458187c509b6178c2f08491084d05d61b080c50bc610540ba406580ca227c23c83b506b20d842f1833d067e031406f80d301ba105420c8755114220c40ba88a50a9a20665fa8a7c82eb149427a4065913e11e411c8235047a2b642ff8451158e228403283b5151e229436283fd07ee072c0eb81db106214940ba88891942228c22286050c120bfc13c85398f3e1d6a0bac3b5067605d40c6c35b019a1d520bac3fd07ee072c0ed83c50eb5019656388a10d8a08f411a847900ca031406680d3000e1d4441887a102ea0254046846508c6105422288a31032146c278417588f21b146f28ac7114208f411a82391556072c6f783cd035a0f1c4568d3504f222943048c7b19d901966f2823d046a08e41da835b06760cfc41280070ea21da43c287a104f2181c6f9841901122aac03281cb0cd6063429c8a7c811301dc0ed8089031a14e40ba4df38d0e177a6f7c6c5076a0fe40e581db1bca1d6c3aa88251bd5379617b82f30c0d2b6611c885f047a08d411783b51152379418b8ad9019a034c3aa87511bde0fe40e581db063a2aaa6f7c8a910be37bc36b86df1bbe22b26f7c2f5078620c418b822f1bde22241e38df1864a1d6a6f7c28907460e541c782c3024a0d2c6f6c04f001d2b661da835b06720cec412888905121b7c6f6883103ae051c1fc810b15b137b619d88890dbe0a2419c83b51bc20e8c1e1839305860fe409480550396076c04282f10eb5379611c885f1bca0ed41fb83fd06b60f0c0eb8de1106137961da818707f9378619c833b11120a2436f83a3071d2b1e1da80df136b10744fd48198982133c45080df158d11e61da86a50b8211e440c889f1a3e0d6c1ac80cd01a603742ed87510ec6119402381db136920662de88a9076a2064310885f1a3f1a94491481988f216f445485bf0d4a16ec1da8de506b60d6440c80d3045e08e42ec883110be1a34349805b0cd20bdc18b83250f7a1d6c33d82c7114615fc68f4479894616f445486a50b760ed41ad8359018a037c069822f04722284418885f1bc2227c293862100b611e4216843509de1af426984d1001e121c1418b829bc30ed4352835b01be228406988311bca0d642ec80c5103216fc2de84ab095e229429284f51bc20fdc3478be105fe19ea6f0c31d1bc1378e11a823d104a378a6f5c0cd06b5379635285c106b6033406e87549bc310546f088a5076a37940e5868b07f2177c6c283c3035206b41e686970d4622ac27f88ad11461cf437889e29bd30d6435285e29bcb025420a8de51555379e11a87549bcb0ed434585df0bce1a9410d823d1bc70d6c06687509bc30ed454781df07f215342ae84ab05ea169423281ad011a25a43248cb09bb7080c6ed4ddf879222226eecc63180724041238c029bb707cc0424dd9803e21d2562c5571141061606a8911046a0cec6668ac5030a2c0c3b080d5031215440a68a950096375e046808f0d25061606a810f176606140a34dd5973a22aa6e9c017085536166c287049ba3)) (q (ReplayFast.packedGroup 6 0x23e2680c6d51a0131fe36a8c7e88e7096c2394983873e260a6b5c6b91c6935460058d5099d31bb46b54a41801a33a2031c29900c528ae5158a409a930c6c6a44bb386862eca1ffc65b07fd0a36198828c9c1f188c7074e1b8db6386a48dc34912352fc62e58bf095031b845404e2d8dc238b25c9c5d117250ffe12683fe98230edc60888f29ca70c841514dab807e00e46d54e518b7a2f4a727c6ad1279393607b8e4b84ae0daa724c09f00c10176051805c9c8f10cc2784e458956117a721c35b06b2037464a4e4180fe015409d816c9c7f108411e85e29bf31a2c6fc4e3d892a12f271dc65d0e21342e2228d0b0a0112fe35685f688e7188c21b8473097e17f271bc2890dbe338a70ac51515f6133c298428d84a60a324c1c6210dbe0a2422689830c2e0cd41968e3693070a243108e15130533162ba8573198928ae3118a2a9c2b1aec35682890c42385271cc0ed001d338e30f8ce280e708d40394e378d762df658e8b7d01090286050805f059138d627684ef006202dc0074e338ce231ba718c00b0046355401882cd0bf20c0c2e582969c5f174c141861292cb00344b24e2d89ae04c428a4e2b895a1692714c15f1b29389e25684649c4b1064210890a9c4715d44e9869f09f906fe1c981bf071d3886372871c9c3f009c1614e1d869a04da70cc43b1c31386e14283e3071d00961628025059525961a5896494ab0d2c52a4e19943e03fc35c84f29c2f134c05b84f2995b32b4280447380a610dc23941b9817a06e270ac38f0596016458e47298512184c1c78393037e1ca26d0c6711b41253622687bd129a142a709c6711655384636583cb0cf21c7a707c0531c1b096c16644bf892e12fa705c6e502b93826007898f868e263a703c64f1409381604789369c07113423a4e0189de37fe077800e9bfb1b2c4904dfb869a2c74042812f072137e65d486890c6d37de0f28a6a837306e409b4df181ae00ec0a64def8a2e13ba6eac5890df21cd26bcc34b051e0e4a67bc06102d932d60b4802302d932a61a5800e81430b1405082c899430eec1da88ba95030d34540499184b6264263dc55911a931c61db899d86420fda1c6c99d071931be22286cd0aea181434e871c970f06c451446198dba1884226861896e30c2c187822c950f1be436c8c6e893f127c543498d849e26323b7c349074e25fa26cc4d90172151a17cc43515b9061611c833f02eb03241ae415f8dce1934382408989ca1a8c2ef40738bba2a5426284e480cb207c4558175114a022414c8065113a0be4039883101a607640a3815f11121b2419d8b9d1222043c08b8ccd0e7e08d43ab8755115a06142ae854d14fa16fc392ca7d0ede1bac354415f80e620c40ba88a503b2034c0a68037028e042c0448065113a0cbc2eb839f02be1c945b8822f0c4a0b325b8c08900ca227419780731062034c0ba88a503b2051c085814d006e0e7c39288a902be227c40f8b71115a268422c8d408e4b0a2436f82c3072608bc19c835c82bf019444e881f16e222b43618089073e01cc4188175114a0764069814d006e0cbc22a855d0e4a188445485bd02be19c4117860704ca0b0a5b8cb871155057e06989a106ba005c19e833f0ab211e2039c08900ca2274197881f02ea22941d5807302be016c62287250c4222a42de8b708e4b0b2c392828916ad2dc61d58b71065e19c430382650586277c129800f069a04941c6839307861b8450888a2988b22ac4568b878e7e3752577c2891151057e032889d02ea229403982f9103e22ac4eb889f114a2e7439f8189154a057c69a856f167a04b44f4407391122bbc03988a095df05d42ac88a4954b1ad426883d397621c3a039c6c9103e22ac032889d05f22e7439f833b01120eac1978175114a175c2ae8189031633341ae822f046a0f4c039870f0cca197424384d102be13bc27680f901d2105421f800f0bbe016c2de82c310330a0c454415f914a146c2938b3d1a6a227a039c6b50dea1bcc383848705ce0bbc039849d09e613b4074815f001e089416143d3845e191c2ec86490e1e0bbc35a86e30dea1bcc35484871952127455288a285f30224032889d15de20c41d582f90d922dc444443538b7e31c217cc81f115605d445285590aba1534032889d05f20d6c1ac80cd01ba08d43ab875514fa2e742df873f115a19b4375835285f305d4452855d0a9a0be41b080dd104a206217cc33b0d4a1a8440f88ab02ea22942ae854d00ca227411e8825173a1eec53e873f115a19b4324871f0e3a18dc17c81ad07a52bbe40f88ab02ea22940448065113a034c0ec8b8715de1a9419d8889073e0d840a6822f006e0cbc5ce82c30e7e099414488ad115219c43034b8781a62c4a1cac3ab066a0cb458e808502520e524b0c12d0dc2146c4b04b718d821b1436386c31152228c4568289025a2dc25a6cdc711112b664ef800e82eb05d4455881f87762de411a823d169a0d6c066875515b2207a5a6c3bb0d4220945a64b7987760d841ac80cd01ba1a8419e8755169b1c1456cc5530ace35e24d3c6a10e0905d6032889d0e862e72044c0891062034c42f823902ea22940ec835d14da0344352833d067e17842f185590f0905d6044883101a6217c11c8065113a0d841dd88ab0e86034c62287108113217c11c8089113e269c4508ad911560eec2af8d1f02ea229256cc089113e) (q (ReplayFast.packedGroup 6 0x12cc2b5869308fa195a795c4cf0a2e3d02772c92311b1385626785171ea9048e36486c50d360c8409183b718e20ff41ad8c9106b206840a18231054e0bec77241238702048c4e58e149e3b1cf43864e158d8e1a6c46988dd099e145c4618dae87030e044524c11876e0d6a1c0c3810246304445888611c2a3a462ab88ba9c2b036c3788c05164a22da608c85f18220e044618f3c9823048c4d98c109bef1b144688def9e3623a2608c3811142036c59288a687030e0442f4b6d8216052a4a1c4cf0a323d021c0c381114a250c44e405d899e10cc30e8519089a11d42378e8b00b9250e0f28942937310e424349439e6a230e1db88aa91371a5430e85cb128627ca1c0c85f0702048c4d9889b11c222d446182391d222eda44dc123070226cc378889b116e22bc11c86c9164a032457484209137079444d89b895673cac2f149b9827a1a5c4628239164a178c0628f2a93671bc4602489b86422edc1fe83571bed0e06360838110c221a436389b903ca219c26785190a22042c4d9438182460d4444d84cf0a321b145598f3107023c92559c1231136146426789af02163cc45b68ab31eaa23825b6cf55116d2ace0f289b3828e03144ed489b8de21a5c36286c711b6226c46c82391365226e2eb861d0b963c544f94123827a0d441d986c30d3622f44388b6d0d86048c36388df099e145c44d8af31e81226e36186c711be145c2678a6511361b046f78f29018a29a44f086bf1e3a172c5594b6d91aa036c5b68af306b52db63618a6901b61a6c5928c1106b51296216848682471b0c36388df0d921b1445e889b027a1a6c36088e703ca2db47ac88cb0a6201146fb814b1be2031406980c902462bcc1fe835919220fe418c8231035235fa091c10b09b61bf457b841508ca11842528443089638543e687d30fe61e042b681230a6606742cc4f598d861b1c46f8a650a32235406d8b2511da3d5e30e8dad8b9636b25b6c6c3117a239c0f286c711be2db446580451bee2b4406289db11a92db636188bd11ce079436388df14ca226c360844d15f6042c7ab8b6d11a93d5e36186c711be133c47b88ed1eab08e47924d7590de23244758d7511a5162e2c588be9ea706a40a54f51835a34d27a7c0c51e9b105427a4f4b8b9609542fc4f4985ea35fa7a3c2651e8b0f0c1c64f438d2a28b27a0c69b1b5d36c66d8850a9e7f14d42c24f3d97423cee437855710c93ce65b788d29e6f191c2fb4f3586420ff2799c70f1e5213b4332843e9e63133c790495d93c22572218c8ef076e22e2029c0530862380a74cce9911313cbe11c864f0bc1328642e88951e36223a424cca110ae0edc4244af395e623ca796c0db14e9028630f80a09e57105457b4f2989da00c427740a18b96264451580a09e4f2ba42ef453f8a7e1afa792c69b09de3c8e062835c880f101c20183909e43146447b4b258d362c9278fcf1b11d53c7634d835c9e3708e434d8a5c9e330ed440e4f17886613d278ac66111b13c4e24585a49b5b1a6434d80db14be0d7420a8dac9e23107452f4f0f802e24da786c325191d3c2e19283fa9e13023c3484f0783ce3782782c7b7077d3c0e132810b07193c060ff8a129dff0cbc00f4efd877628b277dc39f07193be60038797047d3bde10b89149deb01bc0cc4ef3882a179a778cdb306fd3bbe1dc881c95470e9c551417582ea1d52776c20d08193bae3c08bd08043064c01080609dd315d44fe4ee781f63aea742ce8506c13b9629c827c9dc703cc75d4ee1819e0d6a76fc1c71dbb0a640a84edb80de03c40cd4ed98d3e2fe276bcc5104f93b5612782631ab53b4e07b836e843f170410f4293844a0a4a56ac1d915a93b4608585029d9f36745554ecd868a0e741b54ebb868a3aea765c69d0c0d29c63708a709d930f2448cc3b512313b1e04a89689d8b0124761c7650eb53b0641283589d7f2e8c30d4ebd81f63aee1ce83689d73079c4974eb784e20de275ac4f90c113ace0808c2c9d6308e41524eaf8dc22512756c0ad06fd3aae1a1810f06fd3aa61d2898e9d4f12ac346495190e225444364ea5919e036c41e4ea381e60dba1c0c8e90472220a1bcc3810d360de219bc2e5045a0c0c19b4ea18d9a21f274fc6a50d2e0dea5bfcd4117f2110c5bf4b0f961e1c8274ecb030ec1204623f88110cad3a6e3a887e309653a661db888a9d2f08bc2f04e95876e2812749c32110b5294e126866314a53a4619088689d1f05744414e8d8c9e179a745c43501fe13c24bbc97706d93a2634a87049d0f010c56f4e8581ba2092741c6610dea1c3a039c0db199a01cc1ae4e8181b2325a73fc32306362eea73ec7b3077910860228bb7054a283c2f38c51063610843a88e7b8f3a09f273cc0c5045e0dba73bc20702a1303e0c18bab181e253e1b78367068e253a1b2c43b1029063e0c783649ceb0c2c1724e73883a0222738c24f06d92bd61288af49cdf1c8417f871c9cdb08bc6594e6b83760602400c239100139a618a877f024536061db8d809ccf1a841ac4e65846e08c43aa4e6387420e425accb5903d5398633185fa9cbf092c69e4e5d93ee24a272dc33b0da609c41bf4cd399a60e5a72cc6b90be9395e1d5805502c932ae3678caa9cab00fc6da4e3580822b7a5d9c0cb176537be2678dee9a5715d46954d63864a358a6e1c3ef1b85253636e894c9c471b3471148f98daa) (ReplayFast.packedGroup 6 0x133c21083b70d2a1cb4516850911c11cb6360805d00a6133c1db86c30d360794396835b07fa03141fc8a8309e51cb602e8289099e1b04284c61f0b96338c40686130d6e1bdc37c872d162626e41cb80c50a12206a029c289099e1464493844d0c42142c30b8b930b26174c0078053090d250e21083b70d8e017434a8b3f051221464288a2d11b12146360889b089e338a210c4211139203630f85cb143e28e2210c6c50ea61b0c09e8f3d0842203447788e30de207944a18a471625203626786c90ea6017409e86970d361b04406889311ca0a2437889cf06b60314069885115ee105454c8f2711c12a6630f85cb1c3228e64f086be939f133c4e7480d8d921d4c361813d0d361b040f2880d11321bc451c835b148f0ff40628af7180a105452383f89473133c28c844d1a6213ba406c1e50d36203451c835b07fa03141fc86c3027a2bdc541c415148f0bd40f286c7064a291c0d683150ffe3cfa523c6971a6a1694462868b0bbd28e602e8289099e1b044e7c519089a18844d786170ba635aa406c05d05121d4c09e86c10c3e172c51c8a1f0c26278433e8b13150e3d32210c6c5115222943a98f3d08421b241da84cf0d8e136c02e86c3027a1b0440689cf018a0d5c34b8ab3114d273e0f281470216227c2558d350ade303429a85850a2a1fec22187f30ada239e247845e901b187c2e588c3143e1bc435f89e1111110860f284cf0a3212dc6c18420896f1b144544421899e146452389ae8703121c20a8a2280bb017442f41238896117a02ec12300ba20343a084b707020f741ef86c9167e163449585b50a2e32821c0c12300ba203425b83810842239c06d88a091cf04f4091805d070212dc40686c508421d04473858d0e6e2c9454188e891cf1b1c46c8f1b119910863a086c11baa10842c689e30e6e1bdc4e7848688431b2436386c50e821b046ea8b3f11b623644d18239090e2c9406980c9109e081c47384211181273e35a858d0e82145c4bd89cf0cfe24aa4d1c6f71eb9203625b805d0d8623b440686c3096e23b478d88d4901b1b0c3638e1511bd10863278420896f017409187530e82203437b86f913461cbc1f083df090e021449584b70b6d268e091805d0ea61d0479e858d0e6e203437c86f70d8a04f44d188a9150719fc54149a38a2e26e468b480d824601743a9813d1346136c40683df150724ac0a8480d8702048c02e87531346036c40684db0d8e1d0409e89e31cee213a4d1c6c915060f7459f89a3111d2a0e3a089e31e79273e28585b1096a11424d1c5170e82278c1ef892b0fbd239e29189ce901b1a6c593438180ba048c360880d11ce1d0436286c70d92272c44c88ef11ba0f742c689e31baa1cdc35a86f70cfe121c495897b070235d24bdc5171531239e091805d101a1b0c34d88ed0d8e08e446f88e714ba2352473c4cf0a2e3c92406c80d1c061d0436486c711ce1d0438648e7913231d446e480d8d8623cc3a18a6912f5017634d805d01b620344738557164e2142473c8e71c061b1402e8a831bde2a0c02e80db15fa268c541c8e702462a0c47289ab8e7e26aa541c8e7101a01740918b371c063d6442b8a8311912cde02e880d166e1b1460fc55910a92cde7ab805c95ab156442c480d80ba2e5c02e88e7101a2b543788f1e95ab01744068ad509b637da56ac80d00ba036c56a8afd964a23aa56ac80d1347239c091873f00ba036c36486c70d822c9446c889507ba268c39a867d0b262e6c388480d91ce017426d86c90d8e1b14091813d15aa1bc4472889911de237440688c90d8a036c3638c1e95ab239c0918afd15aa239257ec8e700ba036c36386c502462cdc57e8ad5183e232259bc6c515aa23ba57ec8e700ba136c36486c7024604f456a889911ba28e41488ddb00c52b5639f897a91cf017406d86c311ce2c9447648e780ba1b0c47380db0d8e1b1456a8c1f11952b567ab8a6480bb0174450480d94720a446ed815080bb1d4c02e86f10d8a1a6c77e8afd15aa3cbc59b880d0abe2292406c80d06b13cbe3a9805d1c071bc44554afd95fa23ba56ac75300ba1bdc37c89b91dfa1bc456a88a5166e226c7974ad58d8e239446e885715aa00dc02288c90c3a14647014efd9dfa017445386b50d2e08e47b04f3d8d8e228a77ec75300ba1bdc37c86b50d663bf2797c6b51ec53bf64dc848709e603fc0768a53001d017602e88a095fb238c2af885480bb3d7c02e8afd0d2a3cbc4288efd11c13cbe2af8f2f10a52bf602e8f5f15fa3cbc4704afd8d8a22a47af805d0ea61b1c79788d9099e2bf47aa88c495fb1b2479788950d8e23642678519124e3a2c007834b15f901767af805d114a1b142af8855166e226c79e405d80ba22927a6c0c513722bda02ec6c5115204f402e8f3d8d8e1b1479e80c51e9a133c7b1cf55113d3d3609e88c10a5e01142558f4d08c93cf644f8c1f983e3cf451e405d8d8e01744514f61964a03146b285e29ebf1d4c4558f5902453d7633e89a29eb7288c2434f598e7e1c327aac0450d8e1b142558c1f147a119420a8f3d018a13ca79ecbb914d607445ca4f2f8d2e3cba78cc5cf0d7d2ca621c86630bf9048e091885e901f133c7a04123824622721c0c51d1651048e1c0859b0246036c26d813d0d321a6c1908f19164a0d6c1db8c2914be306c4078a6b038e018a407cc1d0f8e1f243f187f5101e))))) (q (q (q (ReplayFast.packedGroup 6 0x1b1c02e85090ea60f741d088a30d8204b473189950e5e22842048317071a099434c82a3047223842ab88ea8e5f04b428d8a3e8d3301743a98c950d8e0f741d088a30d8204b4731899508120c5c1c682650d761a6439788a1054608bc1ab84e5082a17e4306873b0b2e1eaa397c51b0e5d183e01885f88a131d4c4d5805d804e183c79e805d0a3e20c202ec50900ba3cf4307869b192a146c450889b11ca0d6c067835911af399457b489b8c1e142464a8f3d0a36203e52388a08e973cd44ce8f07145635840e987268a1326cc5f5805d896e14246918f3d0c1e325429085090a36228444f805d114d14263a985091809183e44e874b192a1b2434d88d7096e183c6388753113616340968985099e2a6411c8973119d183e36086c90ea6325446b874b113612dc14c86c70d8a0d4434d860f075a226454c82370462238c446880f111e2424422835b04020314067816f0eba00dc3e984e308961182471c44d11c628745c048e38b1a113430e8a1d0a162e4c5fb8e588c1f1b043a9889b0b1a04b44c2850d0d7a1ad430783c31339226e36388dd0d8e1a6c44d88cd076e2acc11b823106b6033c3aa8af691370edc363869b1dca0edc59f87530d82172c44d844f156608bc47186f70df22572471c5cb11c625742688a15147125764dc8e61090d238e2e58a630cb60a3c2fd843b12ba003a46bc8e30e971d2c46b88b704721a6c1ac88d7192a2c9445888d70e962c4c45b4b258d8e22cc4ee880c91af235c3a58beb114e2c4e59284e316252fae34d8d2306b1235e79e874b11ae2faa638c92311292fae34d835b018a0d644ed8239119d235e79e8c950f6a2774450474b8e96235c45a89b31d21235e36488890e963cf464a812d11ae25ca523c557115525ce36486c50d360c8479a835b038e03140b38037133a291c63082a705f639ea46bc7530a12301425b474b992a1d4c36486c70d821d2c459888b0e5e22c23a5c74b1142325446b880e8e5f133c50a85cb025a143c4f086bf0e5e13bc69d897291af27743da474b8d8e233436086c70ea6328446b8321136623743a5889b11823d0463886b517d633ea4d9c9b30ea5328628483b7180a237264ac027106126561d081f7052226524e7c3a30512273c4f0839298eb0e8c144838c97af278450ac43b14292f4e1448394974f0a241ca82ca97471be42c9873a96f710ec13085fa937709544dd4af78a9e2bda59bc51b13b92c9e1e2831d07ed2c4e34c869709ca0d5c2f14afd8cfe281a57cc6610bf52bde6b0856114f92ace1db8a998d360d623c7c78f03d52a0e147861694cb0f9459149c38502270a01ac25b00d200d2108c0810421291e34d835b06b200640678c9480af015c0424a2b864233ea4e7c04f07460a241c68393004a35544a1c30502c9162e30f8a2a8287013c65a816b060a00bc161405d8d2e2f4a029c6f51371009e360805d004e050c36286c90ea61d042c58053112e16341ee839f0e6a1cdc35b86f7139d162e36486c100ba050c3a98027027a250c3a0858d0b1622224a1c7410d82250c59f49cf9c361a024a1c28907ba0e7c2c5838d071e164470e458b85120f741cf8b7b0e69050e0a1802714ca1b144e588ef0b1623a44a18f428b17050c362802714ca014c2c689430d361b042c58b6f11a1162e28b84cf128a3c84228414392861a6c0a1858b0d922dbc44748518de21cf4398458b8286250c0138f2b167d050e4a1869b1532273c428814316de22c20a1c05d0512009c34d86c1148e16345598f391506017414486c119c6110c02e861f0d36162c1ad83591d1208bc32385fd082a118422f81430d160ff2541cf43027a3a941ad4a478d8e2a0a503c61b140e184a428ca99128601741448a470d8e1a5442888dc95332a644e74ab38a3a18842268ba30c2d2a0e34d8a829533272c0134a8396de2332531c67d0ba2186a4e7c6c312861a6c4e786c30d8e237c523cf2b004d273e5b788d4928712dc01388e38d8622b440dc73d0135203644e87b5876a211a396c5591089009e36280271151142637884b791862272026c8b1076e234a013c6c91112009c02688a10a121d4c1f2805d0512188402c84b6809b1b244448f3d004e228428486c100ba0a24310844d0c2e1aec1cb81330262174c3a986190cfe003c042804d096f0cc425b45098d32142452f8d33113d142602e861f1b5912de06d805d0d36298c163442182162e9a013c027096d014e36286c711b5009e210875300ba3cf436480531126206c01388e480a71b2479e84210ea61424444802780ba04f434d86c105120f74029839f071a2a041c7810b026602844c9872d06b60d64062822f0586205401389e08e5b1a5c20488a7038e193c0a383570bc1142636484210ea61cb4360805d0ea6108479e86c90a1213dc2ff869b05120f74029839f071a2954540838f021604cc4c9880d1036003c46488eb002212ac1ad80c906b208bc11a82c30eba00dc3e987b490370e7c1ee873f15f10096144802513c1203634b840b08121cfc0e388eb028e03141ab8bd71029142630f85cb143e1424396c9ab1131142614483dd073e27841c74421913a1084362850911c6079436386c511b60edc34a8a2d11d23cc439688c68a1310841db86c90d2a142444981e5145a225444d888d0e5b0ff42ad854b1ac63d441fc45098d8201743a989430512) (ReplayFast.packedGroup 6 0x4b40858021134621b4433897b0aea149c6dc886293470184096810b0042268c1b88061025a054c6388a1c9347220c43e85750a063124222887b0a4e21e20a9c06102ae054c4ca81950dea2932030c06111491c9e1da89b1161a32945f5419381162d62030c8ad1346064c0108061193621b442d884110ce25ec0ef83b50aea149c4318c9518de2d3c1fc854d1e2619dc3934c9b80c2064c01083711b06149c50e8575044e0f341e58c71110621e44218c6f088a32540ef8677161224bc7898af098e315d411383cd027a211c1da8a8f063e31c25eac855176311144254a1d90fa213c4aec1df076a26c454783f9161a2f5208fcc9518e101c642785591199018608f80f50a4e2c145ab895d033601bc030807102c9047e0c9802106e228741e183cd167a228c4508c4916ae25741cb839102c2047c5828195051602140bc8bb116e31d243884b578d56265208fc13d02c2058c0cd819500de01d400780ab02f6121c08f862d1dd52876451857516ae1c8a26ac1e70629089e1908d2a8327268c3708193072600841c8830f052a089c290845107d2070c28a86b509a9064e010852108a2146c370816102c6287435e834d069614546c189ff1ad6064a50ec51b1b06326c0b181610042148422886e116e228741cb822709a92dc635a8dda89ab1afc26a83d2943b1b840cd8a1d1b5a2dc41f481bb03292dc65b886b91bb714544ff81949bab19845b04dad85c61c3a64dc51b1936360e62688a09af3077c1fc8d75901a21d264dc16100421484228890902c6058464d4d6b80de003a694c24f04c6003a691c5751891342646e8ee911a500860108d0902a63aea684c39d13562b3c75d4cd987f2077c541ca8310992b3e0738d2894df042c6244159868a2472010c89d114a008466c887507460a2436f880d1a1229bc2278ce31a46216446f88cb11da077c1fe83f90aba34d4783831d062e0f0c6c48c7517ea05645674d238dbe0a246848a6f089e338c6918d4780ca229a66cc8750306008466c88ad1a4729bc1d182890dbe04f4684852b089e136c67188a30aea229c44f8d190d421a7434f835b06b238fc27f8235015a1dda68cc57505121b7c4e9871d078619a41c786bb140d29be1d182890dbe016c310818d059608bc18b835907ee0ce45374d0987460a2436f812d150231d41c989ab07860ce41fc835b038e0314683cded02c933664d98ca18e922e724a1c3a3051204b45408c751356003c12980f1009e250c1614c7193622c346388e6f0eb532560ee8e2a98e326c4350869f06b6390c27f877b1a8d1fce058877b0efe1fcc18a8e6f0dca1bb42b64bf78d4e132c1ad8359046e08c43bb4021913a00844524beb97260ff41fc8bd5863e2f825c9c1cb03b61d6a586ce6514b526c619f8dea804317fc1b8813d0042115429085271362221c42d887d10f615d42618b25189211243e687d30f9e1e045898b3f03a6079c5868ca517852cfe789854910092c4e3758b2b13a618cc1e68d190d5126c60108b13115a149c4508b4f0a4211542ff8371027a2cfc4338575164a312422489b101612d3e1e68cd88163351c08f80b106b52cfe29084550bfe32945a783fd07f20c7c1e68b3e969f074c0f38b3f9786228c592c5751a412c4e01088ad0a4e228429084550bfe0dc409e88a3167a130c62484fd08921f343e987cf0f022c347898549100a1bac59589d30c660f34354833f023d2c3626181d307e2351c4e9854918361bac53e4af7910a157c4214ab390b2157c4794a9b90de157c4204a998ab22a0e2ab885694b73a141ac4021804221d442f87b5108e28fe0ef8f348e971d6c5f0831907f5008601089b31156152c2ad889f0e96217a282c54b0ab61d2a010c505114203d451f89950dbe1adc37a892b004229340ca4a3f82c601c64ca80f503361bcc37a8071153626e424e843e9473217c44f8a15114d141626d852b025a14140b080e501e2003c4d5c6df1af114162828a4691c7216c1db886e8a0b26ac0b184db0a5604b44718d3b0a0a287600686f51cd60652282c34b0ba614ac36f8a390d7e1414315889a91c726ac0b184db0a5604b436f8a1d069a135c47180c302f6121c03a819a943b26ac0b18a1c9473172c35f84d517ba1c3a50ec995001e01c637a86f3090e01c40cd4a158472278e20e85e3161a271e2df85c117a926ae4d58a469367335425b88849357136c295812d0042268e35b89958e921c32010c6df12560e4c1c8816505220fa403f81bb004125ee4328559108124ae0ab892a92e703c4007495d82c624ae0fe89969213135c09880c313fe38b2471c6f31a11226e2e98a828fbf009c75088868ea725e40b580f913c21b064e3800e804f1b1445486c9004e2222284c05d1129009e64a87530d823cf40968509004e0e8c1448a8107260d2c0078741851a0f92397c085051a003a34cc12d0a36341c007458b8d760a242c589e0804f009c42f4509992a3cf4013812d18ea217a02ec5cb0c3e26ea013c69900ba1d4c28486c9004e2cfc417851f041a1f7a34cc05d0ea60f7401386c70a121d043608dd50d320e8477646998e82268c1ee82991072121c2c689e30e6e19fc495897b02a114265a78c9500ba1d4c1ee83a10a123cf4096838d132a099434d835b018a059401b8a5b054d14263a9805d07ba325436386c1114604b473186b7192a)) (q (ReplayFast.packedGroup 6 0x8401a8a1d036e114c467888111d2214c48488d8919f016c1d18623138611dc23a8437001e2784092816d014e265a0dbc05b0746008409689a5036e214c5478559119d2a3e09684cf12f21a620dbc3a300b604b40b682110746016c096816d07220e3435e89e1050a143c0db8e0e943b25741d1802108a22bec4518a1d151e229a50ec575143a220a547c3a31b062a3c35e8bd6951f15d4547810b07220f0c711891917a900d64ae80211af200d44534ddb874604b402889a512e500d61d1805b1bee188c4e1800f1bb603c422980349bef0494072816a9bb72b2c0284d7992ba0e8c010845115f62dc446c88e9118a15d454dc44515352dc63308b7095373b4454d4c1f956a05b257dc12d15f525764ae88a497ef03d46f54b3f835213fa4aec95d1139276e6e782a692bb217c4ed895d01ce03dc1ce843092bb276c650895d148e211c07a88a0823f047c4684b3d983e2342589cd79108d276e42f8ebb13b6060c0ef8d7507fa2d3c652831f10ea26c43ad49db86e204f44ed8875194226cc4558b4f148e156c59e88a317ee36343f984fe961b2c4c59f49db8042328452389db114125764ae8dda936326c458640518dc204b457d8df702d601442284909876a242270ac559109d014602889e09bef1b840968def82d605a404f89969bdb2e143874deb970a26526edc55f110924260ef857507fa2d3c1fc85a51e2615344844dbb8dca15d42ad854b1c2238845a7867712d2079c1fe8db9812a16926d6cb0707f2077c42b4d8b980a229a6b5c3fb1acf0c8442f4d43970217da683cb810bf5326e10b8608804300844564c6f848a2d0c16143e985020e8c12282c306520fa2108c1b504220fa25f5c00f009e268c194825315e70a14161447392020d9a010c021114900d621b803508e505663a8879d04f101861d181588043008403083a31d76263c5674a9b89fa1a7c35187211e8e1822010c021113923c64d1800f01ca23c24d1c04f01e223c6495816503e20212360c371027a02c64d98a9b115221d44558b4f140a388405884930a9619dc4ec40218d820084478810b025a268c5594a8f951e231c42a81df1a692a3e50e8a8f09fe140c34f84c917aa1c8438e8e1103be0ed41e6867707fa16947898ec6951f230442781df076a32545a783f907962a3a559cb3d153722a444f8db9114527d627f88a291e31b0447889a38a4e2282484c3cb012a344c4fa896891e31b040308021134623c42ba85730746242446d887d109e077c1da89b107f20f0c38d838d04ca181c352835b01ba157456148f1934615bc010845100c22cf41d186e10a2a269435e8acb11e1268e01088a90d82268c4848a1d0f6a211c6bc8b4f03be15341e585a51e26227c45184ad1b7631ba547cf13109e344c497854d0e3a19dc5784a1d90f2210c43e844503be31bc33b86791c462c2464a8f131acd268e36080610746242429580f51256268c1a6897102ee28724d1c3a301ea24ac4d1816503e228764e2889f11460f0c2228e2293470e8c01b804f001e269435784f3082a227c451844508c124ae02a81fd02c9242628d88a08d8324ac010811f12561b042908a9912f615d4537890892f7155c46e490980c2016c29083a3121205940f881fd143a2712484c3a3159628744cc46c180c20e8c26d852b0dc204b44d2892b004211444d986c11212155c2ac89a310ad24261a689088d8304b41d186c11156157c423492b92f624ac290810b16763124451492b96ae25ec030892b189a0d2c1a6806100b60e8c547897302c92a3e0308521074600840fe81f1138a22a450ec3c3167a28724e2c9c50719287633887229257016c1d18393050231344958acb02c925ee010806112f631324ffcd8b07f125ee26d852b025a0e8c4bd86c181ca03c465486e10d8125ee26d852b08a225ea4d1c00f0746013c0b281c703fa07c4042828518e60e324bdc12d0dc223c435e834d0696145400789ff1de923c609686e107460e4c49589090502341a477c59f07f1018603088bd873a0d1445ac36910e3039c07b8431936e003a08fc55711dd0186010813d00c2047c43b88bd10c222d445c88bb0abe12dc2ab88b10a36149c4598a8f115d047e452806100420dc42188af710922acc54d8a990a0a149c28d813d143a15d45a7811f0abe326c42a411f8aea215c08f88c88a0b21342af88d2886301840108371027a10c4443888310b62214282887d0aea28dc1e6855710f6149c43c844509fa3a1c28184cb1a862f82282c8850a36155c43d443180c200841b8813d086221c443688e310de2d3c372855710ca146c293886710c615d459584450cee140c6ca877d016110c6030818300420dc409e897b148e10c457988f111be23545fb85271196111427e85011d0e15dc058877f062a0c6413783f705fe182a218c06112f604f41b880210306291c4d1852717d6231c47784310a092fae0c1813d17d62cf464dc6e517f131c66e782a897d723744648575088a31bc7118b0909fa3a1c33b8679079a2fdc4b483f11e252a3e2ba8bf71b91268e46888d3119a0134372857517ee2d3c595855b0a9613fc33b88050ef602c24bdc51b1142018452341539a261aa2030c89d114a0184096810b0042054c4bd888710e223c446f8859076a15644d88a8f11aa0c7c18c852711962c34222875b0aee140a4bdc15300c2) (ReplayFast.packedGroup 6 0x28e44ca88810d661ad4371841d13861c7c57d82651485212e1e48879118a364411c8a8f07ea212a427c855173d0eb6010888880e3229444e80710a4e146c1d68021109e21c442e886710c615d41e481df18ba1a841bd88fb07f6325478982f31a2521c601080710a360eb442788711111213e422884112f2213a038c8a5113a01c442f485583a63ae2038c3ad004201c454188b90792215245cccd9077215644694071875a2d3c1e4807109ee14ac22a8909109a21c60ef884b87922e7a038c3ad00e2275c2908bd7169e212c0b088709097212c42683c90f02214c4ca86b70dc622e41b64bd7969e2efe1e48b12969f0084396888e875b229444e83ad0a3600845df8b4f17ab2174433886f0aea31925a7c88912f2146c45147f38ab613fc5a787f2977f00841d6851b1112228c2ba8b3d932a1b8c62e48d19eb600b6016843e918f0edc6c843ad914a217c44e80211bbe0eb446888c6942b0da41b783471a792346079836906de09744ac48c78042231c445887711622d0446884550a42135445948d191623a4445888af142a2dc445b48c7918e23442908b3d168f089c4664b3d8a422c3622a85ff09aa228a468c8d111412bee230845f053e168c1fd49c386f60de44fb810b0ade311c4e149c78472107455f89c70bc52346010888911a223a44bd4af78ac23562474c4b71b212346468887916e228e2468c021118e222429586dd16e228e4440862b132a1acc3718c5d0e3e2f944e148b998ba08bc45c48c78042231c22a852111d2242450888d09213284426a48e99212236a463c021111214ac27b8af68a0b141444188c7142a23a257bc13d0a0a22a21d6c3ad11492ace2118a0b8926179a4ccc6170c220884505497f81262d62436c2711cba3adc74f8b468f032a2435b8c0488e70f2413889291cba3adc4928341068606ac33c81210ef61dfc2398750875b0eb444e46c1812236e21d6c85f0d8217fc010813d075a13dc2ba852b08aa21b41e483cd0796223c26189fd164a11245e187cd0fa6079c3c08b0c90db089c1d644d5964a274c22486eb0dda1f342aa8804875b00846ef8021075a13540b181611932256226ac021075a25fc4ce886d02c2060c09e89990a56233446c845506da0d441178a8f063e0c6426a825d049615e4007875b155602ac3be812106fa1a946498a99884a178a547c3fb05460aa40e981e704da1d6c3b280490026325a4ccc1610a4226624e1c41d0b3a117a4cdcb0711552666450836d045e0d440c184d5113e08bc45c88a689ab1c8c5838cb307821ecc5cf81d309a9264612e836c92ff0584544486d82c222444478521111a2a2444a841d10da257669b88b98af215cc20e85e30d3a16fc2aa859f0e3e20141fd8cb3063e2aaa436c7210d3a34dc2f146c180421b044ae886d1172225c4bcc3c9044d25764ae889c92e71aa438b860692bb00844ae86c0929715d442e88650792252a4aecddf1421252e62e86a106f62c9430187228d831b044544909827a2424290889111ea219a484c88d10c623d61e485048d831b0444e4855911e155c44c46c1804204f442f8ddf1112141613889291d6e24941a189f70cf215e4090877b0efe324c239c315063e30ea1f4c019042e1dda108c2391a3e0d641b085e30bc20cf419f801b0f09047e19e833f0eed00d63b18048804322b44ae8021006a0d141d1897f009e0e8c70440b181f60dac72688f480a3181c34e8bf8804300844ae83a3006a01441a2847280a3039c092816a809b3b6427f4035914a227401a895d0042013448480511146084457b405180a21b7c1d189c302162644451405187462154028810b1321014614486df0746252a026c03512ba0084028804d016215d408f805b0d81047e058857515ee212428283a3023e042c27f86a70d3e0d6c59580c502de071c1fe86890b49047e1d1816b01f203a44248dad0786266a058c8dd0abe213a026c02112e61abc0db803500a225741b8813d10aa15d4026805b0161013601a805110aa15d41f4810b009a312443d404d8aea047c6248d09009a36ea1f4c95d074600844bc816d133207c41f44973806a01444ae802112e6270c0858a8f00b62aca547c9c30252049407a83a302de07f4042828518de0ca41618a1d84a6003a4e1c0f5074605ac0b4892b009e27844cb497392e621ec4bdc557110925ce42a85750746047c54d897b00b625cc0858d09076e36ea4bdc8c90aae22fa4bccacb02d521564bd88cc80a325741d180210dc204b40288afb10aa2694228805b12f2141654c8504806b00d444e497992f237ca4b9c3a31bee25ca4c8c57509fe1a7c68c418d8c3e26440c642118aea00844ae83a312120a244068d190d421a7c1ad84ff018a042c1088168806b00844ae803512120a2436f83a3114615d468c869f09fe042c4a5cc75134a0e4c0a1894a92130a2436f83a3025a2a0463a89a50286003a42ac3a300a203946ed447580b610cc3118474806b2d5c01a41b781ea13ba01ac875006a270c0db890900ca2152484c8a31212211a0dbc95d0746270c0968021036e016c0b6821104ca00d44d28a8f15f6110c5df8b3c842308441c649c392ba06dc02d83a3004237dc6ed8bf70746016c6fb88a30aea2284624810b12e726944b9816a919f019442341b792ba0e8c010845115f60e8c451857511522a6c44f403592ba))) (q (q (ReplayFast.packedGroup 6 0xc8472982a904de2a4e01f804515252f8e47f8898825f04bc0bb80c297af0944751856510892f562538b62977f1b9438f4bad888a19c467486910d1e181424684af0b8625a25d5ca9b088a1c6c3054a918dbe2a425b8c1e1155527ae12789ea96772cec4524b5b8f9230725abcc3710ad2d3e44c839b10dd2cee38983ed16752d1e06c8c24967b135c098850e967732845234b25868a0e6c4c78c8506d12c4e1a2839b06d12c461a2839b120d2c3e128836c961b0bec30347298b96162c39447e98ece1fa257dc7b1077d2b7e2548c3495bb373c0a54a9986b6153c61f48e58b9a17da41dc6650e1d11764508ca100422a6422e883b11ca036c1ad86e50d4e0cf419f854f0ac20d8452f8e95003a17744128b0314fa1e4431782410e3e32445f0445d95b6155422e4adb8aae20fa54ccca1096d2a3e00a80db047200fc022823118110436025810d1d392a0e353833d067e3c443a887630095290e19f8ee09473053468683fa9417023400a8d7e88bb0794568891f16de28c479683fd07920a8450586a7067a0cfc52f80170ea22c0c3bd87c50852117422c85a5164a2f8a506c6eb1009282e353833d067e3c4452f84250ea21d8c3bd804b00ee302c6e749dd8dda15cc390499b891e282a3f9c019100e02b43f94319863225a2131c0f704c60dba4caced3001d25d62198975144125e62198add12eb3b54278494f81f2262248cc0431b65008601088ac8fe70fdc1fc87f3167123be0e581b6916b19c46964283848a0a0c16347f385e6024477b4021804222923b9c34901ce0daa1d6c0df16b101c63ae877280432274010807104ae0eb2058c0fb127e02c212bc0fb0752095c45a43ad875a21d21f4ccb91a2d0eb63f983ad0042136c09e83e88fe723bc1d68021101a27743f948ef875a008426d813d0a361fcc1f4c3c906760d6c6cb8ccb1232371c05683e88fe7228c1e487f307ea34aa0dbcaab0eb6378c52d402180e200840db894f111e22c4469855f109a23bc1db87d110f5253e52381b7914206dc44e4273842e09ea0dbc1b7118e01c20dbc875075a06dc45183c90aea1fcc47d81e7133506de1d683c904e62d5c4ca86b50dc606da48ec0e1199921b64ba886d10ed09ce03888c704e621d23e8c0f307521f4412bc36f04ae25623e8c3a9123909ce4508273113913560678bac84e709cc2958455075a0f2419d8b710fa224444a784d48fa30f2422a833b01c2135645187f309aa23ec0f38a0c84e7148427b83ad16e21f444a7889f1b2e332c09e8273019e131c69984e4929f08f445347d19b2e332c29084f706760d7407080cf113e04f4139c3c904e615e40e98d3484e704843bd877f0efa1d443e8827304ea112c3ad8a0315bd23a6122800e918f0ea4436c90704a23b4c4ac4849908a300c4228bab129d21064df836f12be34f2239c3c910da11ca038c0711149089e06280f51092244a0dbcb0f100d01c644e8021044e01c40db8bd48a0b0ee41fc41b7836e25e445141b7913222446ef8a3680e3089c2828071075a06dc4338bf71082077c3f9c5750792317435086eb0dda0dec47d87230b4a0bf45d441b7875a089c0db850500e21fcc07d8dea8fe70f244744227804214140388889079227742678b1301f613ba0dbc50500e2008451c8a4317aa06dc1e488c7044e23720dbc4db027a3a6444c81b7112236342af84c10aea1fca521c0210a0a01c4521885d07922fdc48c8840948701c42828a4307922a0c48c8846950701c45fb8504948700843938bf7108923be37283c911de31720dbc8990abe06dc4224a398a0a008403889dd147221747648840947301c4282802113ba28e41a88bbe94731c9c42240518ce201424e3cd591a261c7a4e1c7230e421bb46ac499b8e461c8433a85551a25257607b8bfc918f0f24463494b84e2182c49989098886343a282c505113923d6138880891b7138c438c3530bc5215617982f7109732dc1bd45059142156442383ad0042141442588670aea2cf45ea484b914214141d68b3b1095213e055800e90970f2439089f70dd60dec136884f17a11416282885e8f0308ec54c4505914213dc28280f3075a0f24038813d11ea1e0442a88a90ade1b7446d88711095236e19c86bd16220df2425c4f711ea212c2ab88c891730a9c61d8048909715e42b783c909ee212c1bd83790d420d0c085871f024214343bf84431d0e0db4736831490ab0f244cd4781827a0eb427b88f50a0a0f24038878110aa22e42b788db10e311344388b5291b713dc47a88a891730f244fb872306f60df433488a904ca042c36e844d15b626ba438c10b10e1215644f813d09ee23d40798b3d0af20f24425837b06722574453484b84da212a3c0c0f30f01212e2cf859d07f60c7c14f8c6c8a0b0eb41e480210a0a212c432886710b615d44a584d518ba1bac59c872305fa2f4442a8d34909714141d688b91096291a45cc3c9168d212e1d683c90a0a04f445c8b711096236c474c22710f9236e1e489c7044e236245cc3c9027a1154586890911ea236a282c5051e7614141d683c911d222e44bd48e990f6231c46948b9879223a2282c85f075a13dc1e48071027a23d428288a90dba1134438810b16a626bc2b786b913ee1c8c5ad837a90e31b741bc837d04ca1a844fb871f0ade19a475f450591420eb45b883c9027a13dc28286dd1096) (ReplayFast.packedGroup 6 0x166c11c8d7115da280c38c835d123a033c1338c070d3a1bb42f18bff083a00d238cc6a10d4a0cfc603878104cd0cde02a82c282a30f2444489f9066e20c44238b3b04020f341e5815107de2ccc1d183c3152229c445488a30ce21a4438c8bad09462fe444f856f0a5216ca0a8c831108e3b8c43a8b3b0402054419c834b069a0d6c00780c51931054641883a305320f0c5488a711152228c38c8150866f27e40308b3b1062211c100833716670d2c1a68edb001d0cde771887510be0c841e18225180a229c5768337011e309a19bcee310ea0c846b883cb07922f843cf8ae9166508961f686b30d561bcc37a848700ea065c0cd8a4d01ca03c41cb8181001e01fc1108225066d2cce5998ed697af0f341e58c4e94b70cfc1ad49f98792222457b83b51bea0ed45f080df06b6296c4fc4bcb8d1e1a4424684b295ef20c445e887495a704cc0424a9983b60ff252dca5b17ee0d6a549c4730e4230346254a8583ae34ba475c0db06b628c435388eb003a13924a9c0db028e05241f889529387036c0eb83b515a2254e1ad8a31002a23aa4a8c3f9164e2dc409f892199260df22b1c8531676166c0eb883d1a3a045c08983150ffe30542b189c2907b075c06a8146875b2cec2cd86710e3e1c8c1fb83f90d42068c192831d075a0d6a030c06111551e4e0ae8723116a1a84376837d09f6160238cc67107861a7438c86071e0601320a8c67109860f341e583c91676166c41e80e1019e037c0a8832517c220943aa85c50d51054613e83fc80c301841db879300c20edc0a8846f81b60d6c3538561146213946b0801d153105461e4806102a222241e683cb07860edc74a864f08de20c445488a70746162c548446f8a9e15846b1846e91d70cf461b483d89860d6c1b086a5067a0cfc3038279182e1392030c6e502a2018441e8b070e3e1584334866d0cea214c47580cb01b224847478b6310fa2544132828910e60de41bd83411581254636e82990c32256c43c8881083a193c53b85df0b823be2490c83d00c21b9438f8b070ac219b433a885311d603140ae8151053222a4128836f073622244908c350c3e172c2998d4292431b9458385610e3e19b433a885311d60364065815d1242153c61a4921912a193c2a784e306a6177a475cc0d0a6a25a2429c1e11e1520f60a885651bbe21d4408c847073637723afc10b162d01860a880610aca20c43af87938dca15462a8871e8ebf0fb44d986278fa2211a2a8cc090e0901860a883c90aca154431383ed136620c403088468c4f1b945168875108e229c1cd825918c51546417887307522f5a0a8c151115511ce37586ed0485099e0c981eb04ce1d543c642438d3e30620a8c15104860edc37285610a9e0fdc1fc8c071ac5090e121885e88df2cec2cd867107fa159413ec97f0d21090e1e683cb076e090c502864b0ca620f2121c321079a0f2c1e483b71676166c502864b0ca60ff42b281930a9e25fc34886710ebd041e1e683cb06420f0c1f88c5b007e2aac3d78b4717e60f041e683c9078603540a3810b072e09941518233020e306c2a88d6882a322ac42f84730dca11bc59d859b0c4e05445cf871f0e4207840e7853515ed05462eb832107920f2c1e6815107e22d1c40882a705523184121879304f920462b0832115261c0c349474797ce052a0a8c13d09b63cd40e3815088e7217c372846f0e260fb43a38b3b064211cc39083f707f615bc0e387030f4511ce2cd83c9102221d4239888890230f341e583c90ac2159419083fd1ac2153c0c9875f854e31843af827c8c4f1b942b083210e260fb43a38b3b0c4e1c841fd856f038e34fc3d1cbcb0d25189e19088a717e60f2c1e483210c9e3144349854f15e21e8c13e82a7011e300a237cb3b0b3611bc2eb862710a621bc44283210ce21a44347848d10d61bac376881090d719c4190868f0d22123409e83ed02ba2fe470883cd15262f94630822f10d60fc45698c2a90d7324440e8ecf0fe1214e42f86710dca0c840ae83cb079a1584347864b0e0620f66488d988c4f11bc313886f107e221447f883d1131189e23786e50c4e214c673885c90a723fc44446278c4e216c415883d868a0e7454246278ce21b9459d859b0642057470885650d220f344bf83fd10ea11ce621839d106111be23784731676166c43788eb064219c4740892117e61a44347826f04d6123431386ed14fa201454a875516e2315c5f24627891a05745fc83cd17ca14d454a447388e6229c37285ff0e26193c313885312a1189e327895288e71b94703886b0e0a267479a864b0ca60f2c1e6854f03c225a2237c46f08e62f8c437447388e61b943388e071b420fbc38f447390d611cc44a446f8bfe189c59d883d10de23ac41f8885064219c41a2839d12421a4413284a308de237462ec6e1147511be6a0844309862aa4464852908de10544d08e7909c920f641e86e510a63684453485387de057241ec6e518ba20f438285650c9e3b8c429483d945a20f262eca2d110129263308a49137530fe20e80890bbe032c06c8352921322d4484837c986b19b46ac880502261e7461a837c96e3073c5b84c37904a35fc60e8de091df0fdc1fc8325063a23ba61ac379068209ea612c1a316b130760e78c669817318462f4b5790ae03ac5ab4c098d0e0fda601c32117e635a25fec045054d2fde00e882497cb)) (q (ReplayFast.packedGroup 6 0x2222587c561161d2cee1e283c70ac22c3c1f78b218e061a3a587c54f1ac2358c647896895ef1b1c690499181fa2642559c39b06dd2a4e4a7836c94930bfc34742d18d2e08741bf421f85a2087a51dcbf7146128061a38b0e93fb153c1a985e31b4e177a4f6c03716d925de1dc8976938730e442349c1806a22824bbc3b51109254e06f89c092a30dec1be827704ea2b024a7c2510761250e0eb8504923315d4680490d894a13b2484c6b90ba61e3a121c6b50de61bd412148ff8a6626e2475c5bb1d2d225e01684f290970edc425486b8b861812425cd811cca03243eb481184ca37f23c5c78b09dd1f8607f819a8fa3257c72f4793805a13d23c7cf291c011e2e7948e388e9719546b447298a6a132427e4721863a307238ac4330c4626a44a78c768c3310ec30c4675863e2a6230cc0f909e9158e019800e88bb13444dc84f501f2003c4d98486848726e42764225807a246203dcee3108d01762b288aa806b00d402e807b01b62a14112407b80f621d202ec07b00c21bf401a871309b60fb41e183cd0796377c43a802701b6117412189c312a6166c1f783f102162b44239856311521c5442f805d0c32229c19c891d0ce91c561e683cb00f621d412183f1006a2b4406d8c29151e2d1c688874a8ceb01cc3498e731c09186636f8289072d158e3388bf90d22023c3f8424391d600d203dc6c3006a018403d85630c32089406280d910a61bf4121831d0cea254406286c306a209441b6833906fa044c627467596262222121c0c50c322c4c1fd813f0486222230cc8111bbd01ee03d885e8ac71b0c01a807b10be2c446ef85631111090e1be8c930d4230045b84225806a1b0c4298b3b0b36018437e8a9283470e6c54841538736041c1b38369131e04c40a8c02f001d041e1cd89ec80f700d409e84db064201ec6ef8edf07f501ee3618035027a136c03d8edf173d01ee59d859b068a00d4190835100c21bf409e84db07860f341e5807b0bfe1b7c0a88045007e2f0c3b587e117961c6c690810700c6071c5eb83fc82a30dc462d8c0b0f3e3072083c321006a0f2c1e6837100c21bf406a881d140220f40ea810702a202cc734407b80f622a20a8cc2909ca306c5ad8be080f70c8401a83cb079a2cec2cd83450532018437e86710d1e1a44435848d17ca344c117890d185101863618060806b1b0c03081511676166c1218831044a068c3c9878f180a00d403c807b063a347433a81eb114e1c7c347878b17e61ca201acb3b02a220c40d180610b3600d43c9833b100e1f44112878f180a365c13288a9114e1c54192815303560474390872311461a7433486870c3235dc2ef47159676054441881a300c2166c1218793044a1e3c1fd8ae90e291f4633888b50e4613ec2b788a30a3e24223c7cd9704ca201c08586e302ba1c8438f856f0cd21e3c45447938486211c41882250fa221d23c7c6b30d6a1aac5bb8a06844b00d442f415380fa24bc18a87a110061dfc1128b6504f6085c10e8ab302a51ca63768c588e2b0eb4284c97f0d2500d61218b3b0b36054403084db0642068c47f81a707f6071c1d6897f03261a4c1548647045e3b742848875006a22a44538c7913de227c20a84648cb320344214509908e03cc4bb43ad833e301c350837c84870eb4284824310e9142641888c710bd0eb60a8832107ee06241fd41a38346222213ec0df076a244a0d3c67504da212a0d2c1a7034a27dc1be4243876a037c0d1815100c20eb4489885d112e23bc28442258ce21e4a0d1c831044a0e8c39480610dfa2cec2cd815107da1e3c4fe880d03460c9418e82431152250c451827d0afe15ec55587f106ae2ffc02e88a684871bf40ae82430dc6362a0d1c15107f61e3c4fe806116760fb44068831044a0e8c394859b0cb222a44a188a304fa15fc2bd81a300f219d40f586910d1e1c7c3c5848d1419068e0d18a3a84fb0a2436f87230cd2281c62486bb1b0d068e0d1871504f928ee51d871e93fb0544394878f07ee0c9418e8831044a0e8c59d859b07f2071c5e98b5913ee067c4fe835b1146031428f8b209477301c334897f0d26191c38782890dbe0e8c35986b71476281a3c7cc0904491966338815d0d221a3c39186eb0dda123404981a30f1d0eb60a883ac844b1ca44188b3b02a201841f68af717ce203442f8201006a229c32c8e83180a121c35b822500ea066c0cb80e51cd5220e43e888310f204b45a947299062300c0a883a300c22f8c1f68c0901be0d6c350806502ba229c454861f0e522922604cb1110e9300e4188be302a22f9e6b383f697c722f45764bd387f20fdc0488c24848719c42de815d116a1c8c37586ed04860d5c2f08e510ca2327a3f9c3570fe523be1da88ee92971b4c4a547298dbe1ca25d3c6df174d273e36f89ce91eb1b4c47a4a658db629923b8c6210ee12bb61f68aec975b09346ea49098d962422239c6e508e51ca630f8728974f0e7c5d340518d96014245ac6cb116902c61d480b08d33133c34c49cf8c3e273a5d1c6d11a152cf612d8e3096731b7c5e947718a421dc2573c02715cd04be1a6812e9667149c6814aed830635d2531c5191ba1294e30f8f4a93f3082472b49b38b9e294a403c027100d226e0138b388f031b8459e471987da26ca24ec6d917450c2636b8a6285271b7c44d402d893a00b2133c309052500d619083fb1676) (q (ReplayFast.packedGroup 6 0xf5e26d8415088213942e784c10d7d0a26144808285731b644f2858d057206d4428831307cd0ba619d8888857327942c6866f121e16dc24b84bc85130a24003891f11490a2601a881b05110ab659288688513001c45583f907ee073c2b0854f1ac5001e0038083806a22b2003c0350106036c0138351000e0f0c1f6813d055a130c52682b903ae07941f882e906e21b6c1ad83390d4a27ec60d8a3b0f761fd41eb856b05fe0bec29a8c4902160e441cb83b30512181c45442e985720fcc1f881e503c2020c06d82ad004e130c5268429006a0d6c19d8893145e1cf4388864714910ae604180db055a009c2618a4d006a10a453483c3082e0fbc5688147130e045c00b88890db6301445382e90e7a0ae445242e9979e1c4215cc58300f20bfc6118a8300e61a3a156c035085229a41e182e9085200d415683f307e207940f081cf0106036c1ad86a70676297c5178a31082a08bc52486470bba27bc47042ad914600d42148a690106036c013835107860fb409e86d90fe2105c1f784891206051c085888905d612c42558a2f113e0bfc17d868f0c8e0ab435d833906960d341ae8073001e08bc45384370bf50ab61c8839707660ab415c828905620b9c4548a4f101219044dd88a689131fc4041841707de0f0c01a842914d21b6406d83c5078e24445688549151e00541758489096224da20bc5ab0106036c01a84168fe30f0c01a842914d2279445245ab96d6020a244cd3500820b4220bc3fd05ea240c6768ad082a73c74452408390061b5c36d80830852054c01a8a690d8e0fc43f885ab07de22244548417078a045c6d28aab0ed6051c0a58d9d0ec20364244804a9007020c2148153006a1fc4401837114d216ac1f7872d882e1cb2401c88902a6020c01a842914d20fc41f783c30eea167417547f1806a1e5e40d88a485d71a442d2866905d5054e0a988748b0728bc1eb8a090f820d8e3248bd082a7054c01a83c308520d8c52a449d86da253c1b44153806a0f0c041842906c629a41f883ef0b060dc41a288a3114a054c42f8b47082e1274396ca2f05fe2ba4347449d8aaa0f0c62b8c33018a1524271836d0e1e08bc32388710d1e229c334849d17b9160e0c180350786001c041842906c629a444488a5078a0f1c627841795d228221b1ca6905d3279445142d196aa1612041c2e9085221d4041803506e2206c2d58f0d114a105c17a8a2e81071e5c39e85ab1e1a1cb40c180830d620b4444981e5082e3cd417a885d155609441b142d18d8e3c342d584c3000e00d41e281170eea2aac49788030b0607942aa8a751e6a052c6c480d905a224dc31886351d4d160e08b86c709861fc42c180d90a760b42396c83d0e5a224a041c7971e1a16ac39e83ed027a060c569889303ca105c79a831705ea2174555884904a2020c1b1c36d161e03140888a74810725641b18082961f246c4c8836d001e031410a814d130e005c3a84ad38d8e1e5c78685ab0e7a00d453484c307860f1408b877515562c5c2b7873b0cd222940f28a750ae23cd40a5855501b20b4449b845b100a18c43464a939076121a52acc4d114920f608b883d108d18fe31f830d0d011e5e01a809a8853001c45542e990ea001c70183c31156228c4f288a503ca3cd442f82e916222222174c8a503ca3cd442f803507da04f41e283c71e0e105c18b825100d2031406a836d108e2564041cd5100de02040418213033501a603e87a9062a1ffc3ad8765029a15240348585059e34d4001804a80d30c543ff8549029a16142d28d35126e005c272869f0d4637e2003c069076e036c1748371006a0d6c350833d067e1584518890313f61c1400e85dd0ea2001c58187b90f2e1f141eb842905f60bd45fe8240949b06b459f490383422f7a2d5c1a9035a3122034c06910e911be2a7890a85d301a466a806905d211bc43942e980d22dac43a42d19b3a324c16886a880d300d44568b9700d21adc1e1803505d20dc437c86ab0d6a136c09e89050aca211c2d583ef07e2310c03a839b10be316c76e803f008a240c44f82f1145e06a40d681471892031445181990b1a147452689848b5701a43718565108e136c09e8a2d114e16ac17a83fd038e3b7412f8d3910bd16ae03489050dc62c3c0d083fd0aca1c1479a8317108e191c42f807504a20bba174c0690d6a1adc1f6813d11120f141e38b0f07e20ee4621884707622644128891b06da003c0628215028e05340858117114616344c2851d113e041e020803b158101a601a88ad172e2a4c1e180690b5601e417f82fb05ea2c842cd86db068a00d426d813d020e228c1fe81c70a9e35842b088050ff6160c624810b07220e6c0d1cedd10bd041e1a2854f1ac2158434888050fc612cc0a98bfd10bd01a654986db068a0f0c0d081a9035a159462488471146163439d866900d20fbc0a380c51512368a034c6db068a3cd442f81a3073629540838e1b02622b4c3408901001e0ff431c863f00d20c5c17445ab95261b6c1a283c3006a0dc409e8a2f010e0c945878b5311462d6459d86db09b615bc2d5859118923b74042810b10be0a141cb4b598db61cd42b78591189202140858cd296a7163459dc73b0cd22c82549cb9716a60f0c1f6813d1112228c1e283c7022e1dd42b78b3b161e19a41f8873b028e1ac40628a9318852d4e1e186d90b1a1cec3348b3b9676) (ReplayFast.packedGroup 6 0x4b4549899f03ed2ad61d08409062e1eac0948165156a0e3258cc08b08c52c5e25883230d252abe3ad8aaf12d10736255854d0aea15742d28c95039a3564395869087a7262c1e94b0f8a963584502855b100a2fb21f9c31d07e634d42a581ad12d12bf612a8af882af07dc0ab899e88eb149c23a49fb81c227ec00e836095a7016c1d582cc957329cc53e84251a212abe0348bf4953309ec44d4a979ab21cac3474a938a422c62547c5270e292a1e0278e0c9507133c53ac51b09dd29861ad833d06c207940a3814d07f20ff40d4808d002a3d2252dc0f706d91eee1dc87ba834f0f3c0d341c9822607240a34a5799de0dba3b7c76f136e265672f8994942b26dc4af800f0206285252ac6fd00c52796209840d07b6264a274c4d109d2279219bc3a306960a0419b8a64949b0e8c092834d125629923f0c06f0fc129260698a3b8776244a51cce831525282e352835a9407288c27986b507a527ae5c08b6093cb1ae4683419387ee0a8c15481a105f6064a4e5c1d701a62a141ad83fd079a0f2c19e8361141605324e3c0691b011c865f083f90e420fda4ddc64f0bbd26466b285e6930b032452d446f948611ba164c05b0c420b224a7c5370d51246e2e58a608ea7016c28d83a30dc204b43a9490f808a2b42482c541152d239618d83230629049e26b81270a21238665a8cf691b70dfc1bd81a902411eee593856711260f1c3dd48939ac2154c2b389691ac62a6243fc14f016e32f2438c0270d8e21f2435c4331ade17ea139c29d04e50136366804c90d319cc137860a90a3010c41ec323054d206e0208db490130c8c18d89688aa31b94361855090071b7426786bf068e1e3a3facd5d09e91fc62ba85028fc706840c947d18cd621aa3ddc55307ee0fe40e58d628f53193c3d1ce670e091d2e27f84fd023a2f0a395c71d0e460bd468947198dea0602380c0cf01c20c32357c7d1188119be37283b90cea154c3a587048cb30a1c57e464180660db22d5c3450736392a28ec4d10a39160e6948a208ad7134c69e452d9342229a28ec6f90a8d12260d588068043082c0fb8020889b1b1c5574441868a0e641c7441b83423d4a1fac03b083611921ebc4a7095e271a1e0c48f0bbd0cc62688486857f196c4724289869a2e2a0f0c081066235420c7cab91a69043635784f281ab29f43748d9480d308f46f34007806a22b414483ed021a001c5768658800f04340c789cb17b2001c4528847173e03541fd82b900d104360c78289021a0794452873d14ae38ec388864707ea071c24385890f4504360f08035031e206c08642ad8b2a3732086c875114a001c1fd831d0aaa036c2a48ad110a6051c5cf803514d21c3c6028647114e30fc5c483d7002a08d408641e183c2060c01a818f0dfa136c09e881b057e071c0f2806305590afe15f81e085732c4442f41e1806a063c53483ed078207840f28441057222920f0c3c1030600d40c78a6907da110415c800707f60c7442981e111110ae639e82b90e21110600383e790ea222445182e915610f0601a818f10360f040f288a48783001c0c7828907f60c74429835103061bf41f38441067222241e086c906fa044c5d74441800e0fec1f6813d093a0314034c06911110fc632e870e87cf00d43cb818e80d30c9418e8007173e00d40a38113022e01a21ebc5490ed62aac034876117fe2b2400a804a83c3001c0f080db100e2b4444d89110226043c10b80151229078636480070dfa0a2443f83c10f621ecc18a811318ae0df453a8341194d063e455828903c21c6437b86f90d6e136c09e8905031e2c4442f8edf0512078438c86b70df21bdc482818f057f2c4442f8007173d063e14483d700ea310c00383ed027a22241d8825106da031461c870310a6155c1f881c7039e0fd40cb83e7114e2e040c782bf13d50fc610a8289000e214c1eb814707f6053418b831d187a2b045c08015002e29cc45341e18512078445583d78772211a186c5550a92236a0f0c2890e32078436d83d710be136c09e8edf06190f5e1a2825107360dbc0628c39050226940df810b18de00dc0a4430d85121c640f080071ad6001c128839b06de031461c828114710786144871911560a241f6813d03c20ec462141e183c22e5a167c44d1151078612882991112001c16786b10db21b5c4c8836d114622a418680c5022e261c6d281cf03c20de40a482771e1d0b3e1448889059e001c22081c7039e07841fa83d700de03f40cd43e78d261b24739808909160fc21ebc9591112166c12884db027a246c1b6800f018a1c0c349856109461cac1eb88a30a5a045c22a83e687af14741eb889f1ce6229c2e78a871a0d110644482cf04a2001c1fd8317061a01bc73a8d50861b2564444800707f62e9448d836d001e031410a8147029a042c08b8a0311460c7456080170076139444f84c10a3a2612167c59b04a20a24003830d0d621b6436b836d1322228c45480c5059e130c08b8da5039e07841fa8c1b06f21c0c62a430d85122e9439d8669061a0fd4590430d84a2001c1fd8317088201bc6a8830d05c9110612882cf800e0fec144895912360db400780c5042a051c0a68113022e280c45186d90b1a1cec334831d00fa2b043d48017059e153c2728b5d0ac21c04351863712d110a611b8910882f193c5e643f198aa1094259837b19261f8a1f3cc5506f1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8bc1ae80db049e01d424f422184420a522a2cba715de2a04227453f90be0954176449f818a093c5338830885f097c17643018e861c42176c2430de61acc4e6865f093e17ec2fb8415085e1c443a186ab0d660bbc1768317065e293c314889f0956291216dc6a709ca2282127c8a101be211a121c24311390296379880d05de0bb45f7830105b600340524243805e014e4e08a68805f1bd437986b3137200bc5ee85fa805f151442f82430be21c4437986f5137200bc35a84f3049e031429f8545114a014c3a18afd001e353c074884314da20b257ec6f30dea26e45d6424f849e37fa452c6f30dea26e435a84f3018a08bc43a83611846203229fc6f30dea26e460b8661113e1bcc37a89b90d6617ec017854509b61bc435a861d114a2bf4127853e805f1ad401784f295fb1bd435a86f3114a18744dc854509b61bc400784f301de14fe388874900a614fa2a2c6f30dea26e43598afc84871bcc37a89b9182d04160c1810480a7014c37986f51372305c2a28c250485014e3798053108e1bcc37a89b90d6a13cc611c0ed144d090e37986f51372305c2a28c23106229a401382430a3607344514c25984633fc42f4c238de61bd43a184870cbe1c422a2c89f0a8a1bcc37a8c528a8b187426d85449833191c6a94c178d6619842fa454594d21b8c388874311423cc470988a28a7f29a4371887b0e221d0c31486711e622cac43e43758d4a0dd4304453d8a7a14fa2a1c5430a8a1afa60ac54503011dce003883088ef09643b940578a42163c0428057097211da4f9c20d02d10fa626783e88b07148c2c148a98c3a172c4f945b1859e22a2053c5b5014e16c2606c6c30e392eae294820d0b712d8e3678b6295371b2c5d549518da62542549c6cb1535296636585fe8e971b543a549e587da3bfa1d6c1a10759069e36781a6834b1b3c0d2490d8756296223ac52708e92296291890c8fe31b446e446cd8d9a1fc2357c3990d5d049e29081268e73082439c47d587422a4a3a2c39f13c9020629187d480430204010459b8b361d12295c59b0a5514c62cd85308427166c109452f8b3614ba3a4c59b0e9112ee2cd84ba8b33166c2cc45b38b6622922dbc5b7114916d62da88a48b6316c445245b98b722292105c20b1149083e10788a483eb07d445241f983f222920fdc1fb1149161e2c388a4841b083445245a98b52229228bc517114916be2d788a48a3f147c45245298a5222922d6c5ad114912e625c88a48b1f163c45245918b2222922c4c589114916362c688a4896b12d4452420184022292102c2051149169e2d388a48a4b1494452473d8e7a2292103c20711491d0e3a188a48a47148c4524c09914a148c3ea870c98071b74167861694c3095448d424192260d6400c8240923f156c6c943f3876e3c1c2a5855b03ca0ff448f8a6101aa0fcc6b180d70eca1c66025841a814b1c6404280a5032d2f0673782d496c71c7c38e83cf16c528ce51989a0931310cc2938988946728cc22c8bc09803193c11c87a291af0edc52188d71b8d1f5e3eb8e6501c23b024aec3a712b929660fb828514b2267a48bc32f122d2fde3238a0497e31b741678d30833f0cec0138dc706b6067c1be494d8c4225325cbc62100b62e5a38ac6b71cc511d6219871508ea092412d8453001e133c07484f097db173c00744e7886631dc27384f292eb172c35f45838b0603bc4ba4a5b84ba296a093c2cf024d2f9e18e83c507f526be28c89ae97cb07dc0b640538cc227bc0298c0497c7174c36f834b0d7d1d4e3a9845112c12f7e085880697b70eac20089930fe704a41c645ff8ce211146a685fe85930e8c57782c8833f067c3f94bd989aa03841a94a29881a0c0c0d98a28946b09c419d802706fe2d040d48a351d620bd40468ec48e730cd439c4bd78dbe0e5a5e7c4cf0dba1afa30ac8190c2922a628c850a900308d440045ff888a19c45d1810b1e8a22d2288cdb10a210c1e2ff83068c7f17fc31f46598cb222a248dc91b1151200e40188a885930b2445445838b0622a25e6c5ff17b5242648488a8975f38bc4544a91952222a25d3ce37115125d64ba88a885070a0c454418d831a22a24ccc9991151298e53188a8935726ac4544b39967222a24adc95b1151162e2c588a8804b00944544ba598ea22a2184c3091151294e52988a885270a4c45447718ee222a25cbcba71151273e4e788a8940f281c45440a1814222a24c1c983115125364a688a89717338c45447bd8f7a22a25bbcd3b11512c6e58d88a8958f2b1c4544927924e22a25b8cbf111512db663c88a896bf2d7c4544a21944222a2522ca45115126be4d788a885230a444544287850e22a2147c28f1151183630688a88cff19fc454467d8cfa22a22e9c5d311511b5e36b88a88dbb1b74454461f8c3e22a2310c62111511b7e36f88a88c3b1874454492d8bfe24b214ac5ff05291a062ff8680852f17fc14b461b8c3622a2309c6131151185e30b88a88c23184445445d18ba222a22e5c5cb1151114e2ff84528c4b17fc31244518bfe1142314c5ff0c512d76207840d065e0eba5adc4af0d21067e0cf83f8830f061c0a54b59893212f24b5c3a712d52d560228a3295bb078c56e4b5381ae33325a3c11303a2051a59dc0ad09fd2c9635b870c93970ed44e543e787ce20c2590c0b91209064e0c983fc95172a2c27f4a9380b6) (ReplayFast.packedGroup 6 0x4ee27a8e3d00fe028c0b7816712822a0c1d0813a94cf240c5174a558dea288c386843f0b5e1f8251bc55b0e0a193452a88491b29139e31184e68f17356c3c54a0d841607e4042491984aa2a3a029c4db00a523e61da8dca90af174c40c8c028e2f3c1457846338a4a2502301c52916e518063a18b850e1908961e48550815f01b4602403b8c06157c01d80af14ce07760ff8846815f1b242ba86330676077401d813d0c02136c3018e210abe156c2a580af096e15d411283d1079e1b24319833b007604f4301855f03ba180426d8e210ab6152c057870307861c4c2cd840f062e2f22366c4cb023613fa057c35906b6281400c862f15e21de407180af1675180e0ee88aa8c0300ec319833b0d92077411283cf07a20f242ba8ac51176234c2ac8c4910ae0ddc0ff88f9098618042ba8af707861c4c2aa854904e625a4428859b10de0eac20646018dd61f64595427384e611245958a0d0f9909ce38b860080771b2411283d10aea09cc710803b0c0620dc08b8add09fe13242ad8d588c0707742ba8a6c807720c401d86c90aea09cc710822509ee045c48c84ff08aa130429784ee807718cc13986c90aea388411280c5122220c408b803b042e2b9a01dc57509fe132c56e8919029230bc01d875084e718cc36481dd044a0f3c1e8857509ee20fc08b877515ba2b9c27f850311a601f4260869f0f422cac48c860308aa14bc27780c5122209cc0a446338aea1b340ee8af70c6622aa366ca9510ea28dc0ee88ab15b62a8441881170c661b32550c8471142227c55085270d7a3a2c4ac4adb8aea08941e481dd10ea28dc45586c91c42246444e89db874e20c2319c6c90aea388411283730dca2a5443a8a370792156c2a589db09f2180635486010c66330c22449db86fe180c22487cd0f5e276c40249198aea045c56e89190a052a560ee89738abe22aa48cc57506e60f3c1e88bc312e6180c48c4a6d8eea2b6a533c2250792227251bca3709562cac348868d14ce2a5251bc71303ba166c11287170cda15d469a81c703ba08941e883c907862274455840d074e152c2ad883103c632aa4edc62f077a1c123a5c32d03ed15b629388f683bb1b2451b88f9044a0f3c1e883c9078615d4389874b14ce12c42d2869303ba191c536856d13b620c22b6c56d10bd29b63a4871093b73c0442347f78b9617da2b6c6c9146e23e437e8225079e0f441e485750e96276c19184b106ee1a443498c4909fe18bc24984c90eb21fdc2b6474b8aea29b45e1874b161233e46ac8f130aba07a2536c575039a29b254ac225079e0f442498d128adb16940ee856c952715d45338c70946f23e411283cf07a215d4364811709fe140c56e869f09922f0c5958a37008a2a4a51bc575022e1b2411284ff0d3e2cac1e783d115ba13241e48d5909260c9c5e443738d4e0dcc27f491992320dfa4b9c5750d46180427e49199d6a25ca300c69d0c022caa47cc2250aea01341bb80508ddb189c418448f80b6149c0b74225923215d436488f913a61c8c4fb811d02361a7c37686eb06f613f417e8603175228dc3b5807d0e96344c3b087a1091e11941128047000609ea51bc5750d92274c37687230dd623e408e89f706f60bf434f84fd0c062ea42d28a37152a299c6e781dd08ca123c3ac874f0d261fdc405856d083a195a54ac0770aea274c533869f0dda1bac27e8ba908921f3440284930d252a4e2558d59091e1192536c1e91a69276e2ba89db14cf15d43604a578792067a308c39f0e861d1430881fb1326102a110c14704420522422c873181e211252ac7a30c9a0d646f48d1b01a9291611b80d7122127563648e8113aa0a8c1198eab107a152454a869315be1a3a4eac9d5107a3a0418d82a117ea291418685490aaa2d1c40449d5907a3a0464689d5054e08cc18d8ac11b3e2aaa41ec03f1079291626380cb183615245a3896893ab323415482a506360c8c1348ac11b3636ca288c6bd069214424d4c623135106fe0df8b42801b002400680ef0f1e13cc291843e92bf1b8458e8b1f16f924061d2830392be263c4808a56852f0c0c14b492b8c9e0222097c12501ca24ac0978084939f007400d836088ef0ea423b49cd80d230746f0875a831b273c092818c931b08140424263874e26344c08263001d24562ba8a928c232c7410787448617113c30841b585de0b9c04c81b50615199e24084850ccd200e4018942921309c408b8932914b07ec10780848fb71f6c2b6430b86160212424c02700d2176419f86a9015e0d6a401c3b902be19ba02bc529025a2d24167850d0522015a3e3c4d111ed16c636e84cf0b61197e5a884268be33204025453f81f626fa24fc2d70cba0b9a217c84910e5101e484880285db1f1c21342db888a12ac6a285010a0600ec26585771229090e33486108443022c0f7406d84861bd437984870a7e00bc33082ed05b601b411786ab0d6e1c4452a81c7044210bc085840713a910be0a3883084432d14450406d85b600bc17685f100da14fc14c82ed0d561adc110812d0cc20c04534806d114615d453486e317f10b6e217887484430e841c98e6307b20882036c42f10ea19844e68b710cbe00bc176822f0d6e228418083ed0dfa227c036835d06c20b6c2ac841f049f209457d406d81b6093c4188ac700da127a32fc6f50de6121c2178875005e0bb42f8c8a105d2)) (q (ReplayFast.packedGroup 6 0x90c34645218bbe32c42de867a8a1f190421f44e18ade1fc226bc6e70dd229f2266c01300320a9224bc3431d590a6e27086a8823b1dec191829b1556236c08e837e88db1b244a3443d86861db2200c341072730bc5cc438b8e3a1c7c1e88580871301b44ba43879452102a0a8caef0c4205421c2c491091a1192185c5230a2e18ac18543358d1e1a3417a843c86530d2c78c42cb952220441c742bd8ace0ace1dd85531362358453e42af8a2e345a144c9851afa3c344e6823d046a073c3a883f90ec61c6212dc2ff05ee0fda129c6050c120bf413c420b930a056419e8dc484130d646f48d7d067a0cfc4e7878483ff148c3fa878e8387188442b41bb8b9e26a20bfc4450e5214043f88805022a36da0abc29b0d1d055629289f2816702cc08b84cc806700cc70f4151873e0f6c58e89931615050e2a18546825f1494319856309e902ee1ce83451bdd013e24d870e805720146db40218746228c09686e1134a02ec0a881550786055c290851b004211445778a8118ba32bc4e0800f0672013c0158887114604b437081570a4200842288aef07462694540800f0e820552015c35b018a27fa010c8a302ae146c0a18155069a0e8c5408285025e039c0628aef025a1b840e185150ade14841e18151017600ac0bf802113ee0d6a0bfc87b006a221a015c143114605541a683a315020a1409780e715de00ac0ab851b0a4205443898021114207fc4214143914604b437083a3134a003c451812d028605441d18209134606ec0bf42099146055c28d815502a20f8c4e088ac82ff0544451817f02a907fe2ac81428387228c35e84d70dc20e8c09689a5001e317414289a3028605541e1815101760fe40ddc1df108d055e0aa81571146071c0a8817f817631ca0abc155114604b41d1816d196a016c02a89e118ba0a14577817f0109050e0aa88a30dc204b41d1851f0286278462e828515de055c4cb8085056605fe0e1845116e9055e02a820b02d9050e451851f02aa1b8409683a3196a050c1058385132d055645186e1025a0e8c53886bd02aa147c4f0850f196a163c10589c482ab228c0968ba50ea60e8c1c682850dc20a244d28155001e268c4eb884c82ab31344d1800e82a3009444e412f874604b426b812f018638b40dd854102fd02ee1d186e1025a269405d8155004a21dc1d186e1025a269401281511019055614c82b907461b8409689a510ea1ed40a8c02b17d502ee5678b1280430d340108a65115900ae1a683a318ba135c142812e8043227c3628055024a02ac1d18299005600840b280c501d2039446a8859076a254c1ad89fb136a0cf43a6402b80aa02ac14c80bb018a03a4072802b0f6a175c450836106b60cf44fd874c817704941a683a30db60e441e18a4d02ca1ed450c402b81ca233c453402986522bca012c029004a0aec1d182af02aa02ea012c029074607fc012812d0dc22a0419a89a502a100960128029070e04941c4402583fe0e8c1ca899305960094014802b0a520e2a015c1ff07460e4c0158125071a0f0c19a834d13ce094c26d80251146284446f402b82ae07fc1d1839513260b2c0128029001e082412d802b08da1892015c02b104107fe0ff83dd07860994456802505571b1415e41ff80520a140fb82ab03fd0e561ed87f2870f0e8c1c3425384a622821c5c2550c49094e129838b001e0e4e1228028871704940748334871323a4129c25300510e1e4cf8be4866b0e8c4cf81f702c90abe01483a3055e015458e838c857b19c4765815c856b1ab41c542b380b614a40b6402980521d143a5890c829f1b1465640bb80aa0822014c02901760a140fb83a3029e05b402a82b304132c74204414f81760a140fb83a302520e244c9840881770e8c5ed82c300aa2c740a7402982ae00941d180290a3e328c29485250e8602ec20483c3163a015416182810712059415e88a31596082445f8a5911a908262b28209116a2162104c565176102ee01487430a4a14a4651851f02ae082401283a313260cd45ed840102522c8c13282b5056605941c386ad018a02ec1c5c60f1c9d02ee0128393118a2b241ca88ec8053055c10483a30faa00a44c9833517b604a44af828105660594679852a805300943ea815704120e8c2048b1d07ba01542cd82c3059a0a041c4838b0c4a05940368029001e02ec35f85e90bd627ba014c0310052208425d849713dd1f563ea852700b6055c10483a313f2264c19a8bdb02522994132828102ca1f7c4668acb1c291f7e3ef802493f3149c3ea805b004a055c1d1840915a60b0c58e83dd0712188c132828113f223143efc7df11bf23545658ad4918b237c6fe88d88fbf15d40284395804a0e8c52c4393918a37f4465438794e2279c1c6859b04ca149446a88d3117e23343728a9b02b908261d18209065e0b0c486838508110af647988c914b22372104c6b104120acc1ca420980aa2c741d1814f921a1022012c3a315de2ce401282c3009e01544f08ac6804b2ce41d1814f00aa0af40128ac6829f091457783a3029e1b7c1c981251439053e1a5834d029e08241d187df070e05440b247df829e082459c81ff874610220a7cb390dbe0e8c5638b1d0d761af41a2834d06962e942b18129025a021432c8409025a042c5cb820d03fe053c0ab84f10fbe29b463d885894db29b442688bf039a2332536cd231c29) (ReplayFast.packedGroup 6 0x205428984f285f3040c12e82f88ad709741258d5a8a2726fc2b5836c89cb0d2469e44cd8496158a073c34901ce0fac475836c898b1d0c5ce40cb81962bfa259c51f0b690c0e1cd8302891b17545c142d997a606b4015427f8baa09fc16c822c85fb0bf417f889a891306b4244446d8ef2038a22dc2710ece2afa22cc24d13d50a86445802110c1098e338804882db1bac643412f81f626fc097836c8167045c2e187f50ffa1fec2ad855701662082045c1e901160244153411d898a27645b240498da61234024851f0d9211b44a5869d0ade163438e88ac811f1634456405182da02dc0b74049891a012447a827105420a9c1908263011e0c6c19182a5124a1b4c09e86c908da24cc35285c50352046c08e875b1cca1d44266801d130e014443b88b1115e22dc29f8acf0a4a25e2150c48d0da604f413886c90542182c272869108b622e43f48bca854323d4024832100a222ec05788b680a31b4c246820d009223d41908263062e24941e18271081e10243a18ca3074e23cc44285131cb613ec028426391ba23644598f1500da1d0c385408f84e21b246934049891a1b4c09e82710d92249447a846d0c1624cc35286a30352023c13184b311ca1dfc024844511b2236c05684588093249413886c9126606a4272860b0da604f424684b306361dac3b0892f0fa60a8418b820d0786012422384cd09f62444028840f0812328c1d388868967139434786910ca6116c25987e9117113961918f0888b3116c22c869109ca0a8446689110a4a21f41d38ad684c7228c36482710c160a9c18d8925126606a4191875b062e0a94117808f08da171434e85bb078623d424686d31a4e046c27d8e650eaa1c74266801d130e213413187771026232a426c88111da204e1d3884c84c7204c131887a902710cc38c8d06811f09c4369813d124a1b2430589330352204c23685c50d3a12344598d27023613ec38e808f166a0a9a047cb350d1e1a4461d8653011e3a6a409c3c506421a44153808f08b63b0c45c47f997021fe2404c6b9166626223fcc5fb16f609344d6477790fa349c43c47678472133451a46d98db222b22e1cf3f0b4912363bb846d0d4a2494138893303521b24369813d091a08bc1268261054623943bf85c3109e236a2e1c1a900762cd2246c77708da17142dd892504e224cc0d486c90c1623d4369813d0b8600ec08d8b35054630ec2468c688b870a643b382f5064624bc3e9844708aa12ac3148f370d19123623685c3124a09c449981a90d92182c47a86d3027a123408d876705ea0c8c150892f0ff21f4c409844709561a341c286568ff3156c59a880d10111d9e67d8691088e12c43e987671171123611b846d0b861714352892504e223d4369813d0ea212342ad854b15851dbe1d3876e891b1b2424682f50239123667d82a70d1e1a44047848d1172195c3fc87628da720c448486d291ff154c4b446d3906209c441e8777053224c4236893308aa01145fe8b550b76170c0898629063608bc3698011003a1194253893d0bf20afc47f8968926309c441e86c91d5611b430589330b8a24d42238113063624c249acbfd187633423bbc8f5114d125e26684970eed03be1a480ef151124361a38e708bff038464b458b936e33c205ac11b016905460a8858a8723009c2ff4387870e0e42474c52311ed224e74a8e0b0ca6192c1e583cd11262fe429a856891bf1b8441448d58e1e20ec323865d090e177c20a8a1685ef1a4c17b868c919f1b1455343e58db60f941cb48c58c46095456947238ce212ac25884a9101a231402887230e3a09bc34e869f0dd6344c30288050e56333a462c671095612c425485750af232fc2e18bbb198a21a244bc4631ba6117a42cc5d3001d215e14880848b17162c548484d841a328c208472b8aee2cfa049c09316310c4e2948523062509ce2ba8b2b101a1c8c350869f04e613f22a2c6510c921b0c255804508ca17745db86871cfe0c8c69a872303421caa1f4c5d70a2e133c5bf8bf90dc22b942b7871f07d227a424a887f0b6502862a28aef01411b4e13886d3128e24cc2e28ac085b7111471a86d11b52045c13a827705b50c4e43d80071059086610c823e861f0c4c187861290872bc410a875c906f1d0c19784128a072d4421544c9888a1fc428184c9022a25a2414c5171289208e010896110cd208635688048fab20dc41687d5105110be417842f075221ca406c5731a0912b625687f58a6a16923f9c1d303ce2aaa217c42f10b91f7e17f8b0c894b07d44c6416b82d239240b542498d6a1bcc37a84a509e506ee12481ba8f1f13cc3c784f48fb3255428a47d58202205412889348f8f12bc34947b5920a065a3d2c07301b639ca3c7c4cf0a5d1e161ab80c90bc2156c1a944218ce21b240ae86a1116a0df421087228a271b24289464183a20f44320437398fe0dcc1bf476d81a22ed23a9c74318110e4e3a883928e971b94502864d0caa0d6442485d9129e29f23a2c64f1b091d0650685b28e3f133c28b84ee8e33148c3e346ad8c6a1f6210fc33b15ce226c0d48aab0eb61e943a88069043d190608981a50af206ba312c4270036005c0a641b7876a23bc6fa8b27078e06da307c6b5010201b444b45ed8cfa1cea0b2cbdf02c917ae34682f7064d17a60f28a091582051a287c4f31046143a295c95513d1090e32385ef0bda))) (q (q (ReplayFast.packedGroup 6 0x48646183b5108e0fb408e8121115a27045ce80f50e9214944c68b9b1bd9048646183b5108e0d4408e83b71c063014453815300062cdc07a870f1076191c24384d114460ab420a80851ae6177c42f85bb0b7a1b5c32c411d8de60fc208cc73d115902d667288c88107156c2a5831880fb0374066890a80a70e641a283870881000e43a8003101e020c08e88a100a6009c00385490aaa22246c5833b046a08e411e80b503ce0d8c48985dd0bb6137450488e1095a1b34090889b100e0464497807d12d21f4c3d086ad088e181413d412187de0f1c34786ad12d104760418875101e222448880b59142014c27183631b15020e43a880f010622840298d8b0aaa2fd438085491571020e40788a110ea000c02980b51142001c41880211892042c45080830ab2211c0038831074606fc14c822f00a6362c11e81e7113e016c01488f0816b362c11c885e80072b144558875000622840138083000e1b6c41880530a9215542cf859d1b16047442f8021098615dc05a831d064a36245578649067e1ab434640b5816a0fea08ec321173e02d61e182ea8007228443a8083158a000c44488a101061c4c0298d8b067612242ac8363123a047405a8a0909c6177448840b586761d6c55583150eaa1e0c3ff84c7019e15242c281730169047617e85a080070cf445080270e26000c10b821d06ba137c354811d0c6a18c42ce868c823b14ec37785550eb1000e20d88890e260cf400288a100a615bc01380070912226c57383ef078a155400186d70b8a11ec304866b09f6047409086a90efa14ec3f5400391360f0c013873b0cd211ec2f683c1000a000c11a869117ea12c410f447b8b8a181a20dc88911420cf41ac821715ce122410d8235000a014c0038f07164e0c5466b8713004e130c2b886a90dde18b41e0ca39114d0cde1f7868e84b7156c6b0854b19b61ca208fc361023e0d620dfc6db074609141a58281037e0cda105c18b1205073e0e783b70fd1073e1058c11039e23aa105c3b70d4228b20e7c3b7004e057c4c28183000e0d645a981cf0d3a1ba440083c10ad1073e0af87050caa17644a7856882471c4c3cb404b8dd20edc013854b145a229c4c287050c8e1f9409180d7039e212c025825b05f6298430386a50b8a1d341ac41cf876e1ba4013812301ae14dc78683f707f20c740e78c1d1afe36044128c8882470edc2a586e9004e28b43f28705130a14d429b8f0d06b60d8448986a5067a1d3400a801d029a05240e7812307ee0c74343868b183a39a4232879f09fa09e43038bc28247009c1db86e9145a229c382835b0d4a191c425804b04b60bec3038a608097212c1db854b0dd228b445387e50e0a191c29a85371e1a11ec003804b1226240c517889314c1012e4c280271e1a001c06b89a50d4a0cf419d820b16061d843e2842b1afe1d740e781a908361f4c1fe84ff00961a1c34586070245269601386a906b2086c3a6484b8a96217c3f2c3b71e1a0c844ce8f3510961f9460e825b05f62ff45e549a38d6e2b324cbc32f05c9144e35e8512932b13bc6708512931b134429284ee9313066c42343198632363a3c0c26517ad06560ca88468c8b0e9c4db456b9d66211a29ec65b16f513c609884cf0a8614f406184eb0f01099e1338644817702ec7668125099a15ac278498180ea211a4bec6e5165525d64be832f149e0b92184c321006a0a8c4568265061114ae2c3852b0a8d21fe43f835a92db0cbc204495f8b8a326a43fc0c50e3d06ce2b2888e827306cc43f871f027125465d786150dba113a4a5c9c1113923b6430800710c912b6212841d11da12b20b8c02702e1251e2c6836d128b10541178e8c82030404423416b824a05aa49ec4330e3211621d6c02709120eb469a42018402211a49ac05500a23902499c8631c66219a498c8c91c662372492c7df035a115a484c4f511f703d4423478b8f16211a3d2cb4706760d745a987a500e608d447088f3158224dc0a448f383c6375c568477183c6375c0a64141846209a4488814115cd1d8e21b877083871b740e144ad846a009c034875d0ea21d6c3e9879d078e23ec44d8bd1088e1f4413d43638676247426a830d046a01a43ae836301122824470835719b61d6a0f3c41d13c62aec26a823500d21d443b1804703ce12b45fd8a0891db1774470416f94aa262a0b4ca0d02de05a402a8a1a91d7034c423428b85160b4c5c7458b893a0ec42c54207840e211a473c06510be0e9443a48e587da0eac4b6885a91c30bf434782f305ea226a121c415178e090a466c3c31c15127e1a38f188563127c158848c9093212410442d1895607944a88d350fea0f1c16847299e0e25a2071c00501c5122e39485690916239a2f4c1e517ce17a2465c0790086302a462c4cf135d22de19788c48387070c093800e880b101447047d79486153c2b08d610fae29f20f4cb95147a07a22d0c31d0b422f9a458c1d112d1221e1e88456853f1b143388dfd0e462034137869113e20c8c14f86490ca2345420d896891030d747a78d72909f20f4560484d93ba15cc5e04821845e1ac41b648138222031c0a347e9930a271c714855b09ad1dfe01088908bab1d540e8875a85af175416b86448eef10744fe4767913a0e9c4ae8ae08e17097c57c40f7868a256407b882e8da7222c4478007105d170e4df898113290c361868a728b1b) (ReplayFast.packedGroup 6 0x20ec35b812f1062075c68e889f05722224083849c801b270436184810a661bd42688ceb001a32ec2d385250a2e151c418817d03ae06740b68d1d10a62aac44f82b9114620141eb888907ea324c55840c78102049c6ef81ff1382227c42f80c7048f03ec2d08830818f0d141e1836d1d7608bc41881d7008a03446188bb714d6052c132831f018e042c5eb8be104d61d520ffc9c10202377c1a28ebb06da20c4117889f19ca217a093cb111bbd020645581270b5a270412385e90102148c0ff80c501f633c4418898f03ae0e6c44a84070bda22541e489c10a461082203c9c1080e17b655688d883ff148c0ff42478a4604040ffc1ff19c2091c1b645e98d8602042918b11132a1c3c07d8aa50c8e20c427684150bbe16ec352869d0b7a253445188891bbe2ac2093c8ab0bd22704040870f0c8e148c453812707da265417c8cf1154a2564276858b082a29ec5f145e9915616b61f6852d898e2e72093c9c10a4e03ec4df8ebb05f2144c0ff800f19be0d2420a836d045e222401d852d024e228a2d5c1011329168606289c90201041e0628cf1029a051c10a81068883023c36c84408b3b023c36c88288b370ee444e459990de012444c4597840e104a2cac3e107be02122c9c375076e10ba2c8c38b070e121a0e0c51903811626005834e89f7231427d85b08b0b0eac0ee84128aef26041114373899e145c36c808f06e627a2027c06b032d00c601681990062013c21f4571805a262229ec52511f613ba009c01b00262aea29dc2d70c1a123228ec8fb1505144607f8d5a89ff03b407f800e89fb005c0a641c1899e23142d88bf10382262c25044fb83821282278c66907f513ae1b0835901c20cf448544df9582201c481822080b3016425c806b01511376075800e814f16d405381f50109060e04e89888213060c084417d830605f20cbc197108d06660cc884683eb07d44234205840a211a0f8c1f1108d07ce0f9884680d701ac423406f80de211a078c0f1108d03fe07f884681fb03f442341918322211a101c203108d0396072884681db03b442340eb81d6211a079c0f3108d05e60bc884682ef05dc423417b82f6211a263c7130e9112b6389859a894b1c4c37d44a18e26166224ac7130d05117639d88ac88831cc4456442f8e6a22b220dc73311590fee39b88ac87e7164445643f1994622b21f7c67d11590f9e2ca88ac87c30f8445643df87be22b21f1c3e311590f962c988ac87bb165c45643c18cfe22b21dbc3dd11590ed639f88ac872b1b5c456438b8df222b21c3c6f711590dd636d88ac86e714644a441e983d207ba1b1c239110105fe368817e86331b0c3a5424186760902182c6cb0e450bae367838a82a71b540a942b1869a13c2041c3cf10a900260048082855b091415840a1814a0282145c4d308b90a26362860685031b4467e4169874605a2115c24d1a85087e217885c802f005c2f840578c3a015a10ec6b10a210036269800c84371a6c1ba41a587a20692109c015133907f6128899683cf09341454151873e05420f0c015180106d618281b4839f356c700419b8b9a14f20b7c3a1072905ae08185aa824f1b74093409d813a2d620a9c11706e503d600a8dc6814b00845d384f7089d020e074816a80f31294423404b82be336c041402f805e012c455402f80f2001c450813d005e01d2025c015009635845d083f28097054c07a80a5002a001c450898500f2175c02587e502de0d6c43f835901ae08bc5c0874d042e086c42f88a3089a246a0a9c0a5108e0054003898500f2175c2998153042a1f940b7835b06b2035c3a6416f9ac21a840b7870482a7001c450801500f2060c2998d6102a605be329856882a713445028705115a1a842c4851d153e05ec66e40f581ea227a091c589115903d600a8007114201e429188f71e2e1ae4062886b1822191c4d34079914e073c03c80f5115501e645381cf1156229c0e78123115a001c450813d002a01d4040889f00f20d64352833d067e3c3471f87550e41048e1f688ab0e922e7207ac13d0de201d2052c01511f2075c06983fd1e1a272c542831d14cd01d641880a50e1e01d407a870f0c8e00544c28d7d04720fe41fe831d139a06b40a98d35051103d60f28122814b20c43878647002a22b46c58d7d00f300544c280690e4201e403b89cc80eb19844534015802a0fb446183b5108e03d40908b9d0e9202bc08e88a702de1bd4383848700ea02942d785ad033613ac25040a580ea1ad46f6893b09da03b4117849505de02945a181f50f6a16ca0b7c015115a0d4446180f502420ed442383ed015e229c08e8b9d0e92009c41d848709a205bc07680ff001e079c49d8f3311aa08e42dd869d0b7a217c5f1894d03c1079e28b85231146227c5548be303c3377c1f3416f9316148c0b7401591860ed442380f5076e380c38786610cba19942438121114e20c426882ad0246191c1f6801509e610542f38d730bbe08d41ab823d10be16ec2de85e90dae222435f89e10fc207841094015876a211c46180f5076e380c387865d0cca121c09081231062198445381e509a20ab432380c501da03fc0a3814d0f7e2e24007810b002a217c1178235168617a4444834b05021b6c1f286bf00d608ac17241218ee6228207ac8c3076a211c1a8812103fa01ac03f8b05032e039407a8c15000627040dfc1531159)) (q (ReplayFast.packedGroup 6 0x192056ca6902321c24332865d03f10196259889d015a019401781690c56221418188988c57227403288a7096618ac0eb83b9145a0ff434a869f0dd21b9c18e83250e8a159c1fc8415100a0abc55581ad035227d2315c89d00ca04d4017813d096602b41cec87503eb2c4430741699156227403284b30f760dc409a802f027a183c43a4065906202b41ce81f510ea12cc453862b113201941d1852511f605a4670832c8c57227400a84b30a4a229c102c745145a10543508a9d09e907d64558875113a229c00a81f50966149410288a683f3121c09181f90f85183e080849c896706fc259460d824222720cfc015033d12ce45380ad113a22840038831114222ac2b2862710ea193c00a8a431afa28b42b0806909ad0cb61ba832c83f3149431981f882d705ac5598375148237fa1cec8c701590cb6142832c840b242420a8744815b02b442f41f58772244c2b380f5019a01a42a9815f14f901f62a9807c815b02b40fa8119115507d60568204817704d42c540ad913a02ec0568eef106102ee0fa839d017502d605a8486873b03ec29289948177229c44e80bb073a02b220ec06511090e760df8321110a25dc47789b11ae20ff417d8b92817707d444e80ad073a149405d83e38f76222205dc0fb06ea02ea1cec0ad06d3229c148c06510e907d645080ad03ea046402e41f583ea081604d88aa83eb22842b280ac83c31b141ce8170832703ec4ca40b58ba216b2056c0b510c202b4415802f10b623b4080813506d20ec41b888a7037e251c5a7411f889e16b205ec875002a08e40178d1f023d02d645380ad113a1dcc0df80bd032620c44508885020226546158523045e02d20c9c015047200bc0c940bd914e02b444e87731142078409a860d020226542c583790b1a30ac291837503ea081420a802d045e13340428199134202f41f18291072d07860f0882d020216344a28c2a86132e3452e40ad815a06fc45541938642064a056c89d0dfa229c05688a10a4a24242d584150e8a238c05688a10a4a16ac30740ad815a217a11fc41d1ce6179c2ef8cb1003217045ec874f0f2208fa11dc08f096502b6453889d015a183c100852901e60c24119823b0c9e0c8434984a30a9e15844c481950b6626040918905090e02ac6ab43098c9e0c8450789890d26260425185b30ade023c09188a3090e2bdc22183088c1f229c44e860d83c221d21cec6c710e2023c44140ad914e18ac30680f30c1e08bc11d836f073a227c3278321083a24ac2b089bb157a1ddc34785bb0d4a1a5c1ca80ad0cd2184c132837f1111183e55b889e8c1b229c32781e110f2349453b46098b6a059c0478b9083f711246904137873e04dc1978406826f0edc1f8839f004a0dd40fd88a5050a267c1c789a3069a164c04781368c0f0dd41f88207076e0e7c208899307e610bc1fd86b7070e0c1c5484605882610342f8c3e10f55170e197839f08110c7e29288fb063d142600a802f033e0ff41e283c70a1106fe53481be83f316d40fc817c8923133c57184fb01fe1bd45f1800e83d32ee449787cb149616bc5358c9d085607a42488d528b4f18ec31c87bc8b0b0cbc2c2457d8246164a1dac3b5013515c61d380f30b85158e4b4890b021e39521bcc1010b5616342918570835f26044c4403f807e36ac77841a587a2301c0d281af06f205b42be8269121508861108c07028d148641e832304d231aa263c06f001d11a63648468886b2fa40f98203198d0f2610180848673102c206832b11490cde1078cf4865b0f8c1c742c182f6066215dc3f1041a01542ca841113260cb416082bb07e60fec5e68681097e0e1c217431581e60dba152c3151caa00fc087875704d208cc15242d18d6e1c3c61586470cba0a642ef85e71962121c2e0823f0a661e443f7874f09520bdc290868c826b04f41f68007114204bc1a38349001e33c440a84350d7a3ca419b852f09ee07941a2889f1112158c20a80110d620ce42638be7157612ac69a804108be15bc1688443172a14540ce8134866f001c450812f068e0d2400786bd1e520d146788365114e20544448563082a1adc35883390b4e145c4518ab107860f2408c845d115619a43a2864f066d158e59288ab025e0d1c1f68007114233c409e8349102a158c2f88299185517c600388a1025e0d1c1a4800f068a33c41b288a7102a10d444486c9005a17c420a8011005e2f9c4dd8e8d0b7a170477c823f1d561e443cd827a8be3071c0eb89888bdb03fc21a88148bd322cc017887c8b5f011455d45ad872a0fbc1c382670c35143e07f8988880f0edc1f8841081e301bc078898880a70dd41db8052852f133c4f4400b8016355414b8a8687eb0314221875f02cd070e3b181c287af005419d86c906b6031415b43d38a2e081c108c7931311003600688aa823f047c71f8208801b0034108431f8ae22422108c8750b5a00bc41889c1114e019429281ff0d6a14f20ffc8fb07a504be0178874824f005452b408190ea217c00a8210801b22ac040800d138216b4080812f03fe1c3428984f309de00b409341ff8d6e1ad4287412f8e1e1c445c2860f024f16bc4c440c786d213cc0b18570801b031c04088ab1382003444f82470a26049c0ef83f9025e20c475d8889007629d4451412f83be062c535412789de149441881d7173d00361f6852d13820fb4006811d090e) (q (ReplayFast.packedGroup 6 0xea448380f706dd00c6008889d008e012c14c803100660d44588821f0da604d40fa403394d201d443a4031914e29a4027862710ea000c00a883b11f6147438786470cba35f41178f5b082a177c2dd85bd072a0c741d18aef0592281c018843f005a0f042878b870065004644e804f0022077c0238a6900960a644538be704ae048426d883b036e0944168848709a21c3c3238a09106204d41b681f90aba031408384fd0bbd0b461288831026a0d9c1b682ad19e106de0db887484af06dc168825710e90b46463800282c7013c22882e30db20f943ec87c282bf0e542e986be80232274025815f008e0dc444e804f14d2012c453831509b620ec18e816300ea09440fa81010faa0d241a38415001e0044168431d94d21c3c32e86471076229c31388fb090e13444c58a23082a177c0fc8527006210fc0bd8588862b2274025804f0dda000a11fc5490aaa08fa0f8c1f102f20652171c52f19750b0606d87a4840b24745218359046a15544854047808e22aa0afc02f000e228409a813d0739011e44e804f008e001c4508135005e04f4025855f0739011e455889d009e012c4538831008e157c3138874808f193c14c80150aae2b143a287a90e0a08142ad854b047a1b9c26b851b0cbe1d9458a84ab1e0e0c743468047161e057c6a2877e82bf12ac3278693064a0c7400a854b0ab6057c6e188050fe60fe2105c7030dfe28da0f2cd7d0f0a2e22073c5eb0d2501ee5008a7e8097217c03d804f027a012c534889d000e04d40f28b9f06420ff445080e704162bb42c583710e59039e025807b113a001c4508a69005e0b0443a407b8096227403d88a101ce20c40278a690e1e03ec1908647132a149c58a889e858320ec08080c70b1a1c3c615865d05c61334160848681cf012c03d88a1113a039c027832103be2bb41fe40e794d2058c02788a710761c3c323865d01cd058e03a882c81cf0c8447d8b1501ce08e424388790a4e262a073c3810bcd01ee027855902c6039c03d883081cf058c0738223876226dc4e18c2b09ca1272073c163009622744538a69044616f438780f30c8e039c41085e08447229c0258a6902c622741ca870f01cf03cc4df832114d2191c332865d0d1e19a424380e7001e01bc4c48199038e24145cf83c308b9058e26d889d0006013a025c04b10bd02d602287471861012e455804b0137157c027404b8096227400388a1009e04d4453813d025e0404307836d06ea08bc05a81e5000e193c04d40b5826a0db411788a703ca0114618814b04ca042c1cb83c307f21c0c779858c8137152c2f385e10ab616fc5a886248097217c45588310446012c773809a809720c4111889d0136013c45380b50772012a05ac8a7009e02d402540c78a7e03ec289899509e6149c01680c7131213940b18314818f03ec4ca85270a26031a025c04b111102d607d8c43016a2564037899502c626220adc5e7082a205205ac8890a7e03ec28988a7009e0db452d822f001e02ac19b8647016a227c2938cdf1316105421684870bc60e1c0fc40b5914e1154519893f02c6146c0ad81af089e25c40bd80b4866f178462885e70a9613bc2df8e250a4e227a111c89d0136013c45384db10ea005411c87a30c9a195449183611bd2152c19f801b15e2157c236420f903e21da0fcc5bb0b7a0e5435f40b98aae013a04dc80f009d012e6c6804a80cb0e3c70e838c809f019402783f10135014e19b8594809f013c029806507e2229c0fc80b9067107e61f88181865e1262027c04f00ca165402983f1114e0cdc05cc29911cd013e032805307c216541ef820f00d6264c02789890172060424286670445029e1078525014d061e035804f164226220a9c38b09a2262c26c817d0a8d029e1d5893480a722ac029885e811f15944504053914e01941f8864f011e0edc02980a705221262053c3f10965023e453864f014e01940c381f90aca2284444864f07e20a44628808f07f619a434788f5062e0f04235408f87e215bc1f9808f0f56228c2078153038e16a4136876d018a26520fcc06507e212cc24c4187814e22240328595078604f41f881f9080e159445084170a2e148c451889f008a061a20bc20f0b69101e2b7808f1a02228a0fcc0650b2a083c0fc8edc814f029c4554295825205bc14a834b1cc50dce1ba83b7074208341b940a7814e01941f888a7080e20bc1db8053105a105c40f8499840e103a20bc3f1062e1eac1f9841707f5107611c8b78880f01941f8840706720e844444407876e2222053c065114e101c418841d014d106e1ca838707de106a20ec83109e21072053c86f00ca08341f880a7081e0ce43d583f307f619a4024839507de10bc1c585b50b6e121c0b084991311101e0328407106213c61f8820d074e1812203c369080d12e625c8baa880f019420383f109e2276c19c44f187e20f843d589db0b2d101e032837103f2101c45340a7840e0fc41f0859507be1eac209806b1312013c0728161120a029a203c20707e2193c203840f09670c5c3d5868f07e613c2203c20707da0f843d58dd9114104e628b8138830f045c0c38b0086e7101c3d583f302521c542c94139811e0dcc09c85b488d7229420741f980ca081c1bc83f103f20ebc5ae85f1082507e6032820707e2149447d831f121216e40ca846b0c1105a61c3868082330e8421a4065837e) (ReplayFast.packedGroup 6 0x159c3268ca50cea154c453801112d219bc0e58504831701040868189802220c44538803023b02c444e4113914e0ee40c9820e821b0e04058c0b10a4a0474089810d10e904760588525023a23ec30088aa823b02c46a3852510ea044e4ae8645039d02c614b80b10082047429181890225055e45380110ce2283c0ab8dfc8313062443a839905f226dc0e741899062229c3278011140a062c0c48889114e314400881a70ed905565eb817710ad049619187c6823b02c408e8113822621d208ec2970162010408e88a70c9e0044502818903160494357882c824b29ac44f411d914e193c0088041140a06240c58c51106229ac068888d034e2ed2089c20706f102c6058810d8082229c00886e504721b0c14c84db0c9e10747468d7b17ea266c2f084150ad216ec352853506ba0d8c38e80c50cd2043418540b18162229c0208239002220c41f681131a8e081c09280c5131206541e9811d005a01ac0dc88dd1192205458e8aa90f0230c2092c8a706ba0d84352824f1c7e227a089c0411a8e081c089811d1155044e45380c5157e2222051c0e9024a0552020c85f0022229c02085230146044c146864f0622229c146864f0dfa004408984b714090a36008837f022708341d5860300b600444538cf305a220444ef40a38022028c0208523114e044c327828d062328142cd85ab10e90a3645381130c9e00440518e951139044e1c080a38672044c3578875114e193c1f680410a46004450283bb051a028a089c311114e0ce43278011065e0fb4020852309b628141dd883111120a3408986691abe188430a8283175e119c5724113914e004432788e1110e0cec453864f00221b0c50283bb06fa2c1c0b68dbf021e044c29a85810ad21ff4034899a86730104058c75311550106020852506de02c443a88a70702193c00883511d2a0ce21c0c01106ff003444e436f8082229c18f852501620a5c3278011140a0eec43a40418022229c02083ed001a20c4327802f026a28141dc839c8083010414b889c823b04744c481af11a10d9e30888aa852f131445540418082240444e4041914e004437286fd145a21d402084b6851b229c00886c30c9e1b942de86711c1624945fc404180221b9436188a7145a0eec103864f1062227c1b380410a2e228c04e82e911122ac4470811707a2088422b83570e362a2a04ec39f0dbe170c577896507b20f6c58e872f00d603b44c4404180221b9436188a7145a193c44f836710620eec10380a305d222245a988e1051a00b404e806f09ea2b942d980c501da15bc1108b8910b2003c6068113046a2064334827b0c36010425787e6851b1b0c4c48197018a03b44aa8221120a045c14b88a28147081c1cf85c315de2c74035828d030e26242d980ed01462b621b3c0110dca229c55483e911450ce64538877103e0c7e100831e866f22746ef8942863b20c418ac02f11390c46480887485db0044453833b16a61b0c2de83190a96156c3818a0f0f0a177c11a865f08f219dc0878a791c410b8e00886eb0e2d0b4640c89de816302c407d8ce080670eac019427b95561d6c3a8879f04f63aaa164c6cf185e2c1a156c7bd0b4e300c188849484af146449384908067077401941fd8f9a1f4c402892f0dd615e45fc4173899e146c4b1415b82e62eca0a6ceab021e09ec40d853881cf1b0c19d8141148a0e4a059c4fb013e16c2027c3cf126d005e076800e8023013c0a6855f0166013c00888a7029a005c0738ac502b608bc1b689590b1a17b420a85af113d056e327815b128d039e0808ac4813f15040ca4011829a013c2af80108133026442f4011809e00440a6801701ae155c04f886515ea03ac07e843081af0e9442f40b3829a013c00b80111062155c4ae89591546228204dc10115e901d64b48aab05da32c200bc01710e9006e0e881e30b46039a00bc0170136053200bc01b114e0534008804f00ea035c00b83b710be170c05981c703e6080c1178085138a27b40144075809e053400d88a700ea035e11c80b280eb004403a88a7009e053400d8011002f0fb400b40b38c9e152c5c4807781ae079200bc0270c9e152c2ab888905d223845a981e5046a02cc03b8b470912074464683571e2634d400b87448167115c02381e30962375c059814a808f2b040234075873e217a025c04b066601d43d540b984e224a41bf81a9166a171a00dc875114e053405c804f0472155c3278e8d1af62fd42f0854b0ab61a944028a7d06ba205c3e4801b084e2c54255831b0cf61a320dbc239036d02e61b48011009e02e40fe88311142217c0ee8a1311f600cc2ca81af097601ac39c41fd906200441d5885e817302e40a6409f8202210204cc251065e0e9448b84130b2a06d404c809f03fa18f44ba421f95ea0e944db8b5683f30d4c2f0418f842a003a09fc10b027e063a0fac147021e2b043aa877109621fd45fd41df872a17441f78612836f28cc22d414d829a22aa0b1c239198228c452e8425049d05361da8010820f07cc1e440f790ca009444740758b2a07cc206404b8816104c1018594808f2d2c4908aaa806723ec2474031905e00bc4394011913a011c534804b0532013c45380110062077c01982911622094441786d31076001c09a836706da03146788aa5055a121c0fc815f02c605342ae870f08aa191c3b880170bbd00ce09e829104a2))))) (q (q (q (ReplayFast.packedGroup 6 0x190447081f504f6115c06484b10ea216943ce871b153101c64538b8d1afa2e242f08b53077e03242e08c2080d3217c04d887480cb00cc00886c3114e00b402086fd00c6191c24986490e1e1f6c35b86e30ae614dc4068e6f0d0a1fd40f181d100ca0ba43ad8b530d5217042ec817480cb217c5468874809f10240f98064806722ac03188a1005a00cc0278071114e010411c854b00d201dc3df40718ad621d2034c0410ab6152c00886e500c6229c326820b0e06212453e404f8066217c0088041073e12b421a403391560fb404480330022010445386e50c9e28b42a5855b032500ce01688890022010437286c3114e018c01d864106762d4c01985bd05da1aa418c854b0ab6082c5078785046a01c40878eab028e206c13b859f12d219dc6064033914e0044020833b16a6190401d86c300c60c6401980950a96156c38181e506a608d4034804e812b01040088005021e05341e7880680670cec00888a7063201045a986410a96156c381878503ca08d4019408987da058c01688a7008208e40c28889165a29142a5855b0e0607e2027c7570e4900ce02080110066043c0a388070292078c027403380c6229c1a984790bbd00b60e78831040a20c405e802d1112004402081dd11f600ec0ad803310bd00b605e802d11f60fb404a88a7036e2222016c063011220c401688a0811302244188205808200440ffc4ad0231022604481cf817a20c4016c1dd11f626240e7802d1405073e47d8527049207fa059c0410956229c2318abb089610646614089906202244448011008200ec0e788a303ba23ec02080b30021073e031804100222194089c4ad0b09022641880890082004403181dd0226234c46e88fb0167146c05982108227022444480bd0226031e063887482c7229c02080110dca193c516855b18a2152c0b14113817a23ec0ee811308aa056e451851b0421044e4538b2d0676044c38183628227149c28d88c0817b018c45040898082004401d888881031df410c875480c7004426d894b00821564089815b00c601ce15c887480c7010445380110102018c26d89c101b601cc2aa88f30612022411a823d0bb6073c00886c3008215542a4808103a202f20e7c8a7008200443618113047e227c42f854902b6136c4e08a971ab215d422b868f114637944c1415b8022010403184db1382056c29688ba82b701042ac811302b6217c57a8ea91385056e43a8113114e020402082c11111044e00884db138222740ad8113008215640c5c875188230b4125825d09b9056e02085591112010445380110a9202047408641034e0a944ea878702b609a402088a71b661d545fd8b168227044c0c540818082156404041138ab20102040c1130102004426d89c1039e20c445e8876839f044c04081cf105a31046168399136e09745e241cf822602041d081ce8227004426d89c1113a20c4040818b004a217a040c01109b627040408113040a21844368830840b044c040820510561bb441642058102044c47281cf90ea25740798ae08227004426d89c1113a020400886c3114e010441881cf192e15542a4820f040a00ec089821904662ffc3bd421984d20d0446d420f83ba02ac078800f0c8a21d20e7c081039e20c2102c873074e21120e7c011018a136c4e080958ece21d2040c081039e2224453823d0082004436185490aaa018c26d89c11226025417184d50bb610f20e7c8a7008200442a4855500c6136c4e08bf514e629f45788425104a1edc1df835e810302041aa8357019e004436188a700821524034820517f616fc375829b1961020607080cf0101062e45382390bfe020419f80cf06b902060208011114e15245fa806309b62704186842315e23c1427540638aae010602088a10022018c040418984ba03f41b640b1898e2622031c011008227040c480b1114e018c37285610c9e28b4628854f0316058e0b18e7c831735cc27187be82c700443d388a680c7004402089c1031202c445380630472058c4188bf511561d0c18081190c8e199432e82e918a235cc48e835d0846033c4858533090d058e0b188a680c7018c262876f1109018e0c48207016201040314073914e01cc3538a5f084a17741278a308163004402089c1113a217c45380b10c9e00442b0854f0dca28b40c48207008227044f28192816302c4262886e81630d9c0c4820701620eac41b88aa816320c405888a7002206243618041138222ac43a88890e861c4406d8b6b0302191c332865d077e0f0c04484870f6605b421185330eb102c60588011008227041a8818b0dca229c51681890c9e153c2b08193877a229c00887b10f661e543ac85bf17ea32c43368637003a08620c5c4c50312087c4374189808222842b28297016104761068025074221bc3a18be8812b229c11a801100d21d444858bfb0cda05b45f9868d012a30ba089c011114e242c3a8816d14a22fca086c011114e16f433888fd08ad02f64818c5702da242a058c0110103252c020c1130162031c02088a7023a0a6426d831f08aa0202058c0bd0312148c08e8011016220c409a8041021a229c14c81130dfa0404307851318561634117825d082a26842f1843f0dbe16ec2408483094a1afa0c4c1130b5602f645380410226047426d80bc8227043402081130a4a0622089c10d008202c40c58011114e044c0c9820f140a) (ReplayFast.packedGroup 6 0x9040ab81cd025a003c0bd80ed032a06644c5820703e6080c170852f095a021436e830f081501d610c823502be0a9c19781e30c8e01d4007814500c901d611a8951050636f424a406581da0a2c11a81e3039a0cbc10c815f02f606540f9820300be021414382c6809b02f4102822f049a09846ad84f305d23c8a01fcd5b017a121c00782590abe00b607684f2801b00b443a800d007e0134032825f00ea03ec766407584be21bc46488bb048e30aa032c39b014100fe1a28ebd106200fc418807500c90036016818b10e9002e005800c85770aec006401180221482184cbed0019070e0e1800c83d300440f44303944a00320cdc19b00190c061b2800c814b029400642438486003217cc91900190bb649e800c85c71c2c00641e783ce0032130c2610019095612a800c85a322dc00642cb90120032160ca8900190afe4de800c85731984006425f84be003215ac011112d0a9e530800c854b2dec006429f9652003214dc7f9001908ae115800c849b0934006429191d20032057c0af00190a36723800c8517294c00640a18142003213bc329001906ee0dd800c84e70e24006426d9152003212ec0110a0501b6036800c84b31c64006405780ae003212bc0110e99093e273800c849715b40064249856a0032120c7f7001906360c6800c847f11d4006423d8022090211ccb5f001908d630f800c8467256c006421f9236003210cc5cb00190846274800c841f2db4006420b97160032104c61d00190816510800c83fb3c5c00641f988b200320facb81001907965b0800c83c70afc00641d98c3200320eac28b0019073e4bc800c839b26e400641c99e6200320e0c3ff001906f64d9800c837312fc00641b7967a00320c9ca270019062e63e800c830b00443ee4175802217220b1c8270019057e50f800c82b7196c00641578bf200320aac5ef0019054621b800c829b004432b4149802210aa0a3c6630019050e21c800c827717cc006412d88760032087c5f5001904362fb800c820717ec00640ef8bfa0032068c5cf0019031e2e6800c817b10cc00640bb8c460032059c1bd0941027624684950c35026e1f8838b0af9022638f8207032a26240dc806f00d62c745bb800f069a0552039c00d02a20e7c050402d805a01cc442883f00ef03ec034407390ea00b4039883100ee022429288890b5602563dd889c8113217c031859b147e227203dc225113901de006825f01f6172c30f8a1f075211dc4ab836a80e721d4016800d106203ec4b54071841a149447d81951282241409d85b2805b00b445540398716048c2688142805b00b443a8039007e01c403980758b36207444e4073827a02ec4304071801a097c1ca85cb0c3e287c59482bf090e0e2c26883eb093e003a01fc101027a01c401f4039805a00e443a4071801a172c30f8a1f04b201ea01fc00d04be04046154039866e018a016c02d10ea018c01c8069001a097c08184e919e225644d9859102bd00e62af88890d86069c03480c503aa07243ad87cf007200342c180c50392075403888a28073045c5258149089200e401f84cb0a0101c627b8b95055e1054645889e80c70034080806280d30034031c90d01de2a241b2800e809b003412f8a2080830fc4025403784da0c6c153402d809a21d2008c5d7001b00dc0208011005a157c006403780c600dc4504009804a0e8428d8a63025a00244d58698806f01a401b80fb0ecd01a605e889d00d2229c01686af052101a603188a1113a20c40088041114e01a414f804100221b0c453802d0a9a01cc02281cd0a8a12ac03880b280e7010400886c3114e00b40ec854d01a2018c039888d0aba0704448857504e6204c2d2866d06a6242c342865f04661792039c0410022229c01681d90a9a03440318641034e15740398649162e01d2039c9690ac609a441e40718cda1a32034c037009b240442f403786d200b2019c03d08c100b6016801100661bf41bf4033805a0044019803700d23a54026406980d2018c06388a080d3013401b88a700c62284418813510ea0404289836d045e2642032c30310bd0136016889c806f00b469f80338022003445d402d80c6228401680410022229c01b829f00ca00b401b80110d86229c020803306e21bf41f68063031608e45fa80710c8e19442a2870f113e0824371825704920efc45180c50f662a4c4e98903109a1d6201bc01100ca010401986c3114e0fb401b85bd0ce2233c03485751422013459584f90e561f7c3718ae908ad01a600886c3008219c440688a70b7a0a2446788a30dc201a43238d5313e21a3c22384a909620bcc0fe4069914e0044387885f0d6e1b8c1cf8c13059500de0198b9d00ca00b409e86df006e13dc42f832f073e2bbc04e8403009d00de019806500d21974332864700e6004401680410dfa0fb44518257113e12ac346869300e219b418b822f10be121c1cf8aef0a660b0c01b80b280d31c3c42f86b70de61bd4197839f1522121c1ec857680cb02f4034802d114e019401986fd07da01dc11c807080ef01a40208011005a019458b8157111221d401d81a70c8204044ca88a3172a146451e889e80d300cc01680650c8e1c3c37a8011114e01044448545053e00ec44f84fb1145019605e802d00820fb4032806900360044016804100661bf41f680711112190408688a7047a08d400886c30082)) (q (ReplayFast.packedGroup 6 0x86401c8525096e01cc052889d1d2a191c329864b054a278403684ef0a7a36bc0628553067a0cfc1b0885f046e242a039c26d113a191c74a40398012003444e8e95002a194c3258f070a9635a42a84037801a00b42938205113a08bc1268261002a356c6b6828c801322ac0048647009a00b40068031028a01c2004c04d005a0024136844f04320a941d089e10062028c03d4031895a157c08c402d806200e4418800d005e2274006803700620edc039808901360fc420d81f5039a07e400686df043209b41528103045e00b443788c9001e30c41a68e1715d500b60e681f9054a356c42f800f057a00b2044c03100e600dc42f8089028e056c04e80b31192121c67f85af09a20e2c20a8be301f502ce01b855f01660cc401886df04322f8c35f834d0156003a04ec6df0432081412682611ab6056c0a3809d01670e2c243409d8d7e0d340c9408980e6217c10c826d054a022446485af082a040c67f824d09fe356c279408984320a9413683b70dbe157c4f0806d0d7e0e1c1c581cd020607e4117800f113e121c05a80ed038e06ba036c4d11ab606f4147824d091a121a01bc031006e00e60368039037a0d2c147824d091a0cc45f1403984320ae415286df1ab6003c1a68272806f20c4455800d005e00dc018889d0dbe086401c8647140a0eec044820701fe03b400781f506960a3c1268065845a150c16e8196807301cc01c8041857a217a01cc21900720a944f08073011203b4007824d113e217c0818065082a110c645403984da0814176814702b600e201bc831001a00bc44e8037115500fe1a684cf008204c471680b3018500de0188073006e157c01f814702b602ac04e852f089e121c4c584d101da13b400781550525027605580310dbe086404e804103e902761a5809c815704b407f878e813b056c0f3828f113e125442f8a3d088608e201fc55f006e00c410c82a5007e14bc227809d09a603b4277409d93c201ee0c980658dbe086400781e7051e027201fc21900620a944f0855f00e600dc36f84cf007e0934020819301da04c40618177113e217c2508c471479010600780ed05621e3a01fc219054a27845e7855f0dbe040c20a803f001e079c147848d092a08e422180aa807f040c0a184cf01da04c415880c3090e05dc32187ab05cd00e6130803e806f22ac1028261049a09b40ad8147007d00c605788ab0dfa00e41178037001a01341a88255075e0194018885d11160af4020406586a20ebc19d806501ea0c54419406587e22cc40254039806e0134006807b06a200c4445806500720af442e407b801a013401b831d06a201941dd80391226034c15e882a80730fc41ca8219046a02841c584d10072048c217854707c203040be406587e208141ca8219009604e41d7844f046a057c03286171032003a01bc889006e003444e8047802a2c9c12d4037801a0cec0268037045e24441ac824d04c203141dd804700f602c409d878e8163095410c81f5021e07341c383ef04ce077a03dcd5b0716262c007852f02f60f942a3404784c209346ad80bd09e500de006804d040a0fb403d83bb019a031441880ff01da02c45a38027001e085442f889f008a291401b8bb9008d033610282190162049c06680e70432081409380dd0a5d058e081815b090d0336102898b019a14ba093c157082a0662058c205072a0a9c145889f0956090a03dc33b153a157c102854b1ac2156c3a78791043201ec058898b023f0284073c21909ea13bc0e68155099e047a058c2050a5e02c406680dd899e0e5410c84f3025a07340aa838707de16b40b182d70a0e003c22e80c1036a0652066c4cf04320e2c1f28bcf09e6151c1808155018205e400787ab04520b9a058c2050482191c4708b0f1b821a3203dc20504320a6411a815f00ca063c11e404d801a013403d8899024e22ea03dc0cd001a013407384b700f60ba406e407b80f6222c10c80b1025a075450287270c8e0a9c42e41d58a4a086447d853d131a1af435a8d5b03aa02840fa853a81cf0134066800d01ce3a64445855f0a9615442ad83cd0a3a22444be8f071ab1039e026800d113a005411240cd801a0c74026c04d115501c629288fb03fa01c203ac29d092d0136444804d001a0cec03a80cd01bb08bc12682611ab62cc429e40cd840a149419d821900e20eec058812d1226031406e80cd131a154c6d781cd0ace356c316884280eb01342af803b807601d2055ce45113d02860ab81e3039901d647d8a83114501364558075049a09840068255045e013444f800f1112217c4188bb701560c8c0734075801a013437283ed004e086426d807503e6028410a82b30506191c0aa81f509a2222427988e1018a20c40f482af12de08820f4c91111c20fb401382470c821dc444f801d03d209ea141c21507da040c20a888910be227c41881a7148a16bc0228465095e0a0a159c00d009a01d40f980a1042a0fb410c824102ae191c20a888911c2091c44f885f10620494522828381ce032426f424791c200ec44f84ab15760eb422f8dd7172907ce2b382b31056292442e40b197ee040a050c00d06a2013403a83af014202c420a812d02aa003c0768199040e06544c4817b02ee01ac0e687ab16d10666418889f0b5e217a058c04d0162134c01640b181f6081c27f80b080df01bc4c440fb89fe1e3a050c21903c6) (ReplayFast.packedGroup 6 0x160578005002222f40088005001204840c5889c80230024450805d00860014008800900722284015889d1156010400a87d710bd00ae00488a1110a21dc0208009158a3a4c42d813d06e200ac43c8cd507ee3cd46b0854f0ac206843a7847f0f121e8446581ea805701040048ac51d261154189805703c221f466a83fd07ee35842a78561034229f401587cf03f5010e01c80a08083029402d818c807300e40088005115621d401280090aca001a01cc011000a21d445581dd008203c41d083ed0dbe007c1958333158e37ec65440118072004445540398012048444e8039040e21d44558009008200364f281a2800b01cc00281bf00e60034002402d80a20422006c009098a252a002c8ab00e60014006802d09e2010c04a8888808701cc002802d007b03cc1608959040203c2016c01100e60014016822300220222019c34901d60b02016c073000a0034008802d00f201b411a821904a2055c24d839503c6121c1c583eb0066003c07e806e806701b41288219068e2064032400d91560034008c56500810036002800d00e6018410380090ae2068a006c005046a0134030400590ea0014455800d001206ca006c3bb165e0102003c2bd10c900160398085000a21d40068009114200cc01e889911762324437833b000e005419080f5033e0d6c00883fd0a1208c41e283c7019e1f8c4bf8b030d220e14405862f029900f600488a1007a0024450886110ba218c4718b270ac2153c0584033915600244508033007b00f474c87d6807b002445088d7113900ce0048455114205c4476886110ba238c051400d800a02140064027840e0fc401385b4801b01cc10383f100960ebc00680270b6a16dc0b08182804f081c1f883f3030e1eac2ca8498801b14a41f884b90b6a2eac2ca8123096a0032002c009000a252a008c0e108510016444808500e605c40138005008222ac19d820707da0024372801f062e0ccc3d5819d113e217c76e81a7027a006445184c30d5200cc008803d0166061201ec26904620a8a019c41f01c2261a00cc51f0b1e04ac20285b480231da43c6875b03da010c2578323024a025c3298066800b009c042817100e621cc442887910b6004409e800910f60fb43728005098600f41de87b10f661ebc019801900f61d5c354811b030a0df43258125185d00662b080190a9e049403f8758807b1b942b087051ac2153c402847f15e20064019875d02ea10f2019c34104d22144617837a8033107c01e898708ca006434582a8800b1b9404e83bd0f621eb43e787ed089600cc0408005087a061423e809e813b1b942b081a70e0a35842a78a7d100a2bc43e787fb08960bac019868508c6010c61782c9125e06ac1be8343034901ee1a083430ead00ce20f803280230214442802710f201cc439885b105a002443d804501960fb40b881a700f6045c3ba8b01029615fc06c801103dd01ee02280cb00f60ef43d887af0f9e112c6458c83083e12bc200875480f71b942b087051ac2153c53e87590f9e1ffc22582eb0d0a320a013c00912960214039809d10ea22ac1048529004e0fb410380091142007c3d5831710be228c3eb80bf016a051c0ad82e100f6121a05fc19305be03944c440b589861b9410c81b9163615bc3818bbd0b6502ce325866d0d1d027603980850113081c00481a2810b027404480851156002443a88a1096e227444f85610a9e222459380b19ac2067c40283c7102e358c4b4867b16b5028e19d8b2701ea290c48985610a9e358416c801914fa11bc3e7877d042e112457b88da814300244a5409f8cda0baa04ec17100e602241ca802d00f2027443a809f0a52016c0e184b705d2222400488a1113a228c1eb835b07ea082a04fc4b705d200244508b6f106102760398089005a01e402cc3f1065e060402c8594811300244a5808580e6081c43a804113ca22aa03fcc2f02d901361d28a8d15ea26dc1a481b7001d00b61ca83c10099009e016802680f705e40cb4073815e00e2030c0091142018444e406d84a2087a020c009114100e6004880e805b086410482ac804f1b7410c8209059e2664107400d8836121a004c0af004e00e4004802d001a00de02088aa805b00b429289090a7a04b44f0806c801322ac00480270072003425b889d006e35842ad854b10be227c1098f35100a28ac17f87f2801322ac0138009001a0edc01c802d10be0af40ee88fb156901361438232804f22ac0068009005a0864013804d0a4a12dc03d807305d22d341ad822f018a263408f407b805a149410c82f9046a057c12a829f01420754268838b0246054c2a3807f036212f42d9404d801a0024013889d008f011c4444027805a0134013804100e101d609185b4804f01cc1a88395005a009c1dd88fb03ba06bc44f84ab00f601d4221844f02e6117a03dc02d11f6056c1218f5a80eb00b447d81dd035e01341ca82190b5a121c268838b013e1afc2a3898903e205ec03587ab010a0d3c0c982d305cd009e03d802700e600b409e84db0a960ba45a6835b046e08c46b0855b04ba222444f82bd00ea2aea03dc04d10bd01ce016852704120814058824d04c2134400780e9051901361ca802d04320eac11a815f04aa0cbc05082cd058a13441c58055050e206435f8595010a07dc00780c1017e0f9c0e24039805a0be40524009915600b4026800d0012))) (q (q (ReplayFast.packedGroup 6 0x2efc5fc85531ac2159c0084019800a131428f820d00320474437889914260f0c210401980e2083400483ed006e219400f833300321eaa01bc0050063233450940259146009400084c50062023c4554031804a000426288ab000a00040048451000a1b9426785170ce230342b7850d0e3e3ca405b8104804b001400084c50ce221d4103802510de1b94606856f0346006e10380090a2e133c00d83030b660ccc25e4025800a081c262867100120fb4197801b004a20fc46980db08e630340ae8535078606b42c085c30ff622643d783bf12250096197820707da007c450401b800a114428b84cf06063ca43c581c1090e161c4148eaf0d5614aa008c1ad12cd000600883b500360044012800110ea00dc0184039857a218a018c375076e00a600281dd074201b2000c0250036004443a802b000a12ac004837506e2114442f8831115616bc51e8d490aae111400088a11146133c014803114d62ee40e8876b0f8a156c0a44031800a01140648357027e30c472a814b04d61752014c5af0ab600a2000c001002629ac5258bb903a239a2014c005095635246b0854b0062004c12e402592e6006c008802b000a0e7c0128375076e00242288255065e10240e38203020e34d41968285005215bc35e804f00be142c0558530803700441da801110ea006c01c802b000a12ac1f6885f1a9222240208004807325cc01f401b90ea00441f6801b007212ac01d8005105e20ac6a4804184e2396c5a08851008100ee002801b007622642cc886f0ce609c472d8a450282213a01dc88907da014201cc00907da232441a888d0072218a00dc973005620c4255832f04aa0a6400483ed00761654043820300d60bbc32381470d260bdc00d84bb064e02a40e881ab127100ee444800509560cbc12a829907da0b6c45186d90076191c0a3815b0d1a006c24386690ade0e2c22e403b800a1b64177803b05cd006e00d8d34807f0014197825507560774509859500aa01ac161892d05c900ee03589810c7e164422e83e507ba2d9c243403194d62ee4458402d800a0bcc17a82aa802302bc4558005095a0044018855f0b0a217c13188888023004401d84ad12f600fc1cf802c807f00ac26d81a31062217c0e3890e8077001400883ed0ce225ec01584ab0d2200ec4448263000a1b2c1d68083064d00ee048808d0aae2b4441f4017800a1fc43518280802302bc450801100ae00ec43a8011000a00243148061119220fc498886f008633fc323803f002d018600286cb0ce200244be8e210ab6018449988c119f639fc3258d5280c3001436586711c4215bc25680090abe10d470583c308a2133c3708515070604cc3d5840f020e079c00b4057800a00241d0845112c207fc2af88c9122a2372015c009113d005e00480ab002e00aa01fc0d1049a0432015c0050dc2133c22880ab0f1e003c0a189e1007e04c4716802b0a82030a01dc011073e12b4016c973086900460578973000a00b409e801100120fb443a803b11a622fc4478865168209c4024871b07a20f3c33b854b0ab6022c7158968807700ec444402d802200140048875005a232444c883f0b3221bc0a08a450cf22d0472d827115821c6c3608bfc805b21d444483ed00ad0046450897302260042013c445056900464b984ad1156001412a832f0d9619c4406800905320fb47058e210ab60f0c2bc8b5d020e0bc422b86470c960b9c1778ba917760b4c0c886910022023420a8e27113d008e1828690801b01840024009815e0022005c8e108ad002645580230ede008c016800900160094013400b8012009c002800d041a14a400480bb0756002a016c00d0a5202f412c82cb0535002e02d8603001600b2013c565004d018642d826310e5008e011808f0011008e00685230046013602681ce804700140e48453001a00242918259017a0a440fe84d3020a008c23884b50336121a026c2ed19e1009e003887a801b22ac2af8009801a15c44558009001a0134294820707da018401383a1114221d400f83170f5605bc0948c1e804f2224004800d009a14a4013826300090136168885e801b0024006804d00b2148c08081fc809b013442f400d801a22aa033c3f1076e126419587ab07e6164c0b483fa801b0024006806500b3081c76e400d801221d41038065001a019402c886480cb02f429182ed09ea14442764059800a081c36283ed00b21b943388e0b0e3a06b403286470669019612a80bb01de02f4450400980121dbc002800900ca0fb4168806f00ce221443788990b322d0472d82fd0352098c33583d50f822f42037c00500120b440ee83a1023212b41ba83b700db102419582950f55019e2ab806480c30774030406583ba2284030c0bd0a4e23ec165828d035e262c269819302c5017601986bb01a20624007404d831602ec0264009948e002202bc83100a300e442f404183522d2a004c009114100e600286c5148a050413880491682396c75582fd03521d443aa87b9123e19dc1ea400980c6002401c804101a202f412681f902061344323885f00860dd41c582768087001418289f0808313fc05e8010807300143628009017a21d401c8889049a07e40f2833b0a66191c42f8263017100e641884ff000a2b8c444885f05d2228c13884688057031c243401189e61ae42688d5b054a066c0a38486801306ec12a84ff049d) (ReplayFast.packedGroup 6 0x1c00c8011002e21d400a800500123cd40e98f070a96156c6b0832101aa25a43b2867304de28ac45c4011802221d400a854b0ab6358426d801300361d3c3e2889f000a12ac013401b800e0be442f4013800a001c00984511046011a009c00715c60be443340118dfa25cc000801110ee1bf426d8013000212da009c0050002001c00484ab1ac2156c2a58af10e9e1de43cc87c5056a11141508913047a004c07140198abe23ea008c001000e0014430823f115d002609e8007802e048441880af1156006c00c800904be005c09a8007113e217c2d0836c800f001400b80110036001c00c800908a2167412f816b07c5006e0578973002300640808017058204d4418400b800a153c53e879f0f2a290c275895f08de08f40708a0b04a5001e0038831002e075c005800d815e22aa005c0050dca382c1dc83fd07960f3438283250c96194c47f40098a460132003c0010c1a018c0028001015e20c400886e500160ecc5fc856f003601942288007001200bc00688df14b217a200dc001000a19c444e802f1d26008c42d400b800a20c40578011001601942288007025e002600080050d9619c43728c0d0ade136c00488df0bd211143e8848a80130004002888b001217a408b8ba2801720c40978001000a02bc008867112fa17a426786e5181a15e42b7829910ee002c44586e10036114400385150956042c348881b005a0c9a00dc1bb09fe2b8a005c0050dca156c3388c0d0af2152c005864b15e21e64381803a803320c4097801780022272008c001110a00bc45d40098002145c26786fd111621dc19d84b71b5d001e0008879005e22ba000c0010316004400380171889001e4448005002e00240038299009209c4314866900320fc40158029106200141f8866904e201145aa8bfd045e1a2423288a3082a110435981568033001400b800700120a643148001005620c412f85af0abe105402e8156800f001c1f880990001005e0088017003202bc44c4019802e0a5c0028263015e0014000801700121144437890112622a34298821c802f00043b78005003e0a6400c86e50d960004004845104c618a4446882f17f215bc00b889104be078c00d808f00d2145c1088829053e1aac29584868037081c00d8edc803f007c42f8001074a2bd44db800119e2023a00fc019040e001470580010786217c1d2896c8033157c015800705320014000800904be01743148c19021900463b78000800f000406b8ac5142a000600080110032001c1f88372800f000400c820d00220fc4003801f006208ec01240318022001c1da8898804b0fc400483b5000a23242cc886f11ba19a41388028803f0004008801907e20eac02983ab041a0fc41978410800f001400080190022002443a80310c52001401880070786007c42f40078062001c012885c800f08341f8833b006e0eec597800706b2149403a822f03c60a7c2434037841a0fc424c83170f560fcc1fd86690d22128c2db4031800a0eac15d8299041a0fc40048451007e279419783bb08220f0c2ca8037006203da01bc913018a0592018c59d014d00a600286c5088a053c10d837b089a0f0c35184e107f500660008297000200440148137000a00240008011003200c41dd8d610ace11442b288a10b3a00e415e8005077620ac43380d3006d00c601480110002019c0024019800a006400880010052026c00481f5026e216c3148005105a002443c86c507e211442b2887b0b3a21f422287d110d2320c64584af094e1054264810f0ade1acc2c94019800a20b400488790052000400886070032216a014c0050012000400886c508a221d401483bb0aca159c6b088a10b3a00c4020882f107228ec6e3844512be01f2020c005077629240698891006f0d6c353817e806320d4524888c80530014000820710ea002400883f108a2012c1d78b5d13ca0ba41e1883111122284558859d114500663148005076e0fc424c83170f562edc1f9822f07f6078c183401180020a5c002801100320a6400080090c52001413188751c160f0c012c2bd041a0a640048071111200a455a80e503260922008c0110049005e00280450ce211146a280171a961f444348bd4804b000414b4011800a002400c80110dca2fe42bf86c51c16098c1f6889f088a352c43482d48023001400c86e500022fe443a80110ade016400d88a2803f2d0444440198002006400f820d098a009445580050ce21b1400486e5006e218c222815d1746182c1bb885d07420e42012c00510b600c4442401f800a002400c86c500020fb42628671003e21bc431882b177e11146748ba305021f443058117022a171417d827908ae1e743298804803f001400480190d8a00042628671003e20c44648445174622d4305810b022e0f0c1328efb1131007e00280190012000400f86710dca2fe42bd8025077635842b38a7d0f2a00ec020800500120e7c1c8889e80830014417888d01a6282c140403b800a1b1411e827508f5009600280090dca2fe42bf857b0ce21b145df83c307da081c2e18025105e22342228ba30502182c08885c505f6056416a80931be1009600282070ce22794372800907da002c325865316c629f43e4889f088a12bc15a401f800a19c4004887910b620b45d1811710e60e7c52c4019800221d401288a3098a22ac00c80118776001437286710d8a)) (q (ReplayFast.packedGroup 4 0x3200fca430019006e01a800c8033261c00640138aca0032005c0df001900163148004801321d400988ab000200140048007001a005c00a86c513f6000c1008299148600d42b0854f1ac211bc561800b09d60cf410b844506b60a2444f80c50ce614a402d82d914de059a009c00700420a644558005001a002443a8017002a1b14174835b01c22d3452185610a9e358412b8a7d042e1df446d888880230004407400d914200060038077000e001436280170022031447d8001064221d400a835b12260ff435281cb03b6084c3ef8727145d000642f8007000a08fc00880c5001a000400b8875002a227c1ad86a511f602b4174867105020082000c8ab000e001400888fb002e25dc062887506c208bc1ad86a50d4203a407c8309001a149438282110c8e092c276810d082a18a444f800100421114664828080030004003801110ea089c444401180260a6400840138026217a008c007000a00344c685250021004e0098005000e08fc44f800d131a14944a081d90e3e13d42778ce1001e1dfc20a81cd09820914222845f0fe209fc251856f0e81004e00b887501ea08bc0028007067600344c686c50a4a25040ec84f519c2003c0e6827f141a0adc24640118022076427789d10c5208ac6ad4011800e149c0fe400d801a00442af80628023) (q (ReplayFast.packedGroup 2 0xafc171800502a2003a003c0010022001a000c009002e000400d81be8013005c43a801500120034455400990be005c43a8015003e0a64004800b00260094011835b11320cf40108257003a0062003c03d000d009e3138006800703cc00340018002000a006c7d7001900860108006804b09f4006402392a6) (ReplayFast.packedGroup 0 0xaf1156004c0008003004e26fc019805d000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2480233 : (runProg 6 (evenMask 217) (s2480233,get4 s2480233 0) p2480233).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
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
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h3 h22 h28 h29 h44 h46 h52 h58 h60 h64 h93 h94 h120 h122 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u110 := (R u46 Z2329 46)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u67 := (R (R Z3908 u29 29) u93 93)
  have u86 := (R (R (R Z4001 u22 22) u29 29) u93 93)
  have u33 := (R (R Z4051 u29 29) u93 93)
  have u97 := (R (R Z4052 u29 29) u93 93)
  have u39 := (R (R Z4054 u29 29) u93 93)
  have u103 := (R (R Z4055 u29 29) u93 93)
  have u56 := (R (R (R Z4061 u29 29) u93 93) u120 120)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2480233 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3756,(R u1 Z5 1),(R u1 Z5 1)⟩,Z797,Z1641,Z2606⟩,⟨⟨(R u71 Z321 71),Z4028,(R u71 Z321 71),(R u71 Z321 71)⟩,Z945,(R u101 Z1891 101),(R (R Z2855 u103 103) u120 120)⟩,⟨Z485,(R u71 Z1158 71),(R (R Z2194 u44 44) u171 171),(R u46 Z3168 46)⟩,⟨(R (R Z651 u69 69) u93 93),(R (R Z1366 u28 28) u155 155),(R Z2404 u39 39),Z3430⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3866,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u65 Z840 65),Z1728,Z2683⟩,⟨⟨(R u71 Z366 71),(R (R Z4056 u29 29) u93 93),(R u71 Z366 71),(R u71 Z366 71)⟩,Z982,(R Z1957 u110 110),(R u57 Z2925 57)⟩,⟨(R Z515 u3 3),(R u56 Z1200 56),Z2258,(R (R Z3234 u64 64) u191 191)⟩,⟨(R u7 Z713 7),Z1426,Z2444,Z3505⟩⟩,⟨⟨⟨Z159,Z3960,Z159,Z159⟩,(R Z887 u22 22),(R Z1762 u97 97),(R u101 Z2745 101)⟩,⟨⟨(R u65 Z430 65),Z4106,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1015,Z2064,Z2999⟩,⟨Z548,(R u57 Z1250 57),(R u101 Z2317 101),Z3300⟩,⟨(R u71 Z749 71),(R (R Z1525 u22 22) u29 29),(R u57 Z2497 57),Z3612⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3984,(R Z190 u67 67),(R Z190 u67 67)⟩,(R u86 Z909 86),(R (R (R Z1842 u44 44) u52 52) u164 164),(R u86 Z2797 86)⟩,⟨⟨Z460,Z4147,Z460,Z460⟩,(R u86 Z1118 86),Z2126,(R u121 Z3041 121)⟩,⟨Z588,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u46 Z2346 46),Z3351⟩,⟨Z775,Z1589,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3774,(R u65 Z21 65),(R u65 Z21 65)⟩,Z801,(R Z1653 u94 94),(R (R Z2618 u52 52) u179 179)⟩,⟨⟨(R u7 Z337 7),(R (R Z4034 u29 29) u93 93),(R u7 Z337 7),(R u7 Z337 7)⟩,Z952,Z1905,(R u56 Z2869 56)⟩,⟨Z491,(R u71 Z1167 71),Z2205,(R (R Z3205 u110 110) u122 122)⟩,⟨(R u46 Z668 46),Z1384,Z2411,Z3469⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3939,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u65 Z854 65),(R Z1735 u33 33),(R (R Z2698 u120 120) u124 124)⟩,⟨⟨Z386,(R (R Z4060 u29 29) u93 93),Z386,Z386⟩,(R (R (R Z996 u28 28) u52 52) u148 148),(R u56 Z2025 56),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨Z525,(R u86 Z1209 86),Z2267,Z3246⟩,⟨(R u7 Z722 7),Z1434,Z2468,Z3524⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3965,(R Z163 u3 3),(R Z163 u3 3)⟩,Z894,(R (R (R Z1788 u3 3) u33 33) u39 39),(R u56 Z2754 56)⟩,⟨⟨Z443,Z4112,Z443,Z443⟩,Z1020,(R u57 Z2076 57),(R u60 (R u57 Z3003 57) 60)⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R u121 Z1271 121),(R u46 Z2330 46),(R (R Z3315 u120 120) u124 124)⟩,⟨Z759,Z1560,(R Z2511 u33 33),Z3635⟩⟩,⟨⟨⟨Z284,Z3992,Z284,Z284⟩,Z919,Z1851,Z2806⟩,⟨⟨Z470,Z4153,Z470,Z470⟩,(R u86 Z1125 86),Z2152,(R u57 Z3111 57)⟩,⟨Z595,(R (R Z1337 u94 94) u122 122),(R u46 Z2351 46),Z3375⟩,⟨Z779,(R Z1603 u93 93),Z2568,Z3696⟩⟩⟩,⟨⟨⟨⟨Z35,Z3816,Z35,Z35⟩,Z808,Z1657,Z2641⟩,⟨⟨(R u7 Z342 7),Z4042,(R u7 Z342 7),(R u7 Z342 7)⟩,Z961,(R u37 Z1911 37),(R (R (R u56 (R Z2884 u52 52) 56) u64 64) u184 184)⟩,⟨Z497,(R u71 Z1174 71),Z2220,(R (R (R Z3210 u94 94) u110 110) u122 122)⟩,⟨Z689,Z1390,Z2418,Z3488⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z3944 u29 29) u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,Z866,Z1751,(R u37 Z2708 37)⟩,⟨⟨(R u1 Z401 1),Z4070,(R u1 Z401 1),(R u1 Z401 1)⟩,Z1001,(R u56 Z2031 56),(R u121 Z2938 121)⟩,⟨Z535,(R u86 Z1220 86),(R Z2275 u124 124),Z3258⟩,⟨(R u71 Z733 71),(R Z1445 u124 124),(R Z2482 u110 110),Z3601⟩⟩,⟨⟨⟨Z182,Z3973,Z182,Z182⟩,(R u86 Z901 86),(R (R (R Z1814 u67 67) u97 97) u103 103),(R u56 Z2765 56)⟩,⟨⟨Z451,Z4135,Z451,Z451⟩,(R (R (R Z1047 u5 5) u22 22) u29 29),(R u121 Z2096 121),(R u57 Z3013 57)⟩,⟨Z575,Z1288,(R u46 Z2336 46),Z3319⟩,⟨Z765,Z1572,(R u121 Z2525 121),Z3647⟩⟩,⟨⟨⟨Z291,Z3998,Z291,Z291⟩,Z926,Z1866,(R u56 Z2811 56)⟩,⟨⟨Z477,Z4161,Z477,Z477⟩,Z1129,(R Z2167 u122 122),(R u121 Z3132 121)⟩,⟨Z599,Z1341,Z2383,Z3386⟩,⟨Z785,Z1609,Z2580,Z3742⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3821,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u1 Z817 1),Z1724,Z2645⟩,⟨⟨(R u71 Z362 71),Z4048,(R u71 Z362 71),(R u71 Z362 71)⟩,Z970,(R u101 Z1935 101),(R u57 Z2921 57)⟩,⟨Z505,Z1187,Z2251,Z3227⟩,⟨(R (R Z703 u94 94) u110 110),Z1421,(R Z2432 u103 103),Z3496⟩⟩,⟨⟨⟨Z155,Z3952,Z155,Z155⟩,Z879,Z1755,(R u101 Z2729 101)⟩,⟨⟨(R u65 Z418 65),Z4074,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1005,Z2055,(R u121 Z2942 121)⟩,⟨(R Z544 u67 67),Z1235,(R u46 (R u37 Z2285 37) 46),Z3262⟩,⟨(R u71 Z742 71),Z1516,(R Z2487 u110 110),Z3608⟩⟩,⟨⟨⟨Z186,Z3979,Z186,Z186⟩,Z905,Z1822,Z2784⟩,⟨⟨Z455,Z4141,Z455,Z455⟩,Z1062,(R u121 Z2109 121),(R u121 Z3037 121)⟩,⟨Z581,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u46 Z2342 46),Z3324⟩,⟨Z771,Z1584,Z2548,Z3665⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4022,(R u7 Z305 7),(R u7 Z305 7)⟩,(R Z938 u3 3),Z1870,Z2824⟩,⟨Z481,(R u7 Z1143 7),Z2185,(R u121 Z3143 121)⟩,⟨Z629,(R (R Z1362 u28 28) u155 155),Z2392,Z3420⟩,⟨Z791,(R (R (R Z1629 u28 28) u64 64) u160 160),(R Z2591 u122 122),Z3750⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3757,(R u1 Z6 1),(R u1 Z6 1)⟩,Z798,Z1642,Z2613⟩,⟨⟨(R u71 Z330 71),Z4029,(R u71 Z330 71),(R u71 Z330 71)⟩,Z947,(R u101 Z1892 101),(R (R Z2856 u103 103) u120 120)⟩,⟨Z486,(R u71 Z1161 71),(R (R Z2195 u44 44) u171 171),(R u46 Z3178 46)⟩,⟨Z652,Z1370,(R Z2406 u39 39),Z3443⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3868,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u65 Z843 65),Z1729,Z2689⟩,⟨⟨(R u71 Z367 71),(R (R Z4057 u29 29) u93 93),(R u71 Z367 71),(R u71 Z367 71)⟩,(R (R (R Z992 u28 28) u52 52) u148 148),Z2011,(R u57 Z2926 57)⟩,⟨(R Z519 u3 3),(R u56 Z1201 56),Z2260,(R (R Z3235 u64 64) u191 191)⟩,⟨(R u7 Z714 7),Z1428,(R u46 Z2450 46),Z3506⟩⟩,⟨⟨⟨Z160,Z3962,Z160,Z160⟩,(R Z889 u22 22),Z1765,(R u101 Z2746 101)⟩,⟨⟨Z436,Z4107,Z436,Z436⟩,Z1017,(R u57 Z2067 57),(R u60 (R u57 Z3000 57) 60)⟩,⟨Z557,(R u57 Z1251 57),(R u101 Z2320 101),Z3306⟩,⟨(R u71 Z751 71),Z1553,(R u57 Z2499 57),Z3613⟩⟩,⟨⟨⟨Z247,Z3987,Z247,Z247⟩,Z910,(R (R (R Z1843 u44 44) u52 52) u164 164),(R u86 Z2798 86)⟩,⟨⟨Z462,Z4148,Z462,Z462⟩,(R u86 Z1121 86),(R u46 Z2135 46),Z3105⟩,⟨Z591,Z1317,(R u46 Z2347 46),Z3352⟩,⟨Z776,Z1597,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3810,(R u65 Z22 65),(R u65 Z22 65)⟩,Z802,(R Z1654 u94 94),(R (R Z2619 u52 52) u179 179)⟩,⟨⟨(R u7 Z339 7),Z4035,(R u7 Z339 7),(R u7 Z339 7)⟩,Z954,(R u46 (R u37 Z1907 37) 46),(R u56 Z2875 56)⟩,⟨Z493,(R u71 Z1169 71),Z2217,(R (R Z3206 u94 94) u122 122)⟩,⟨(R u46 Z671 46),Z1385,Z2412,Z3470⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3940,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u65 Z856 65),(R Z1737 u33 33),(R (R Z2699 u120 120) u124 124)⟩,⟨⟨Z387,(R (R Z4063 u29 29) u93 93),Z387,Z387⟩,Z997,(R u56 Z2028 56),(R u121 Z2935 121)⟩,⟨Z526,(R u86 Z1210 86),(R Z2270 u124 124),Z3247⟩,⟨(R u7 Z723 7),Z1437,Z2471,Z3545⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3968,(R Z164 u3 3),(R Z164 u3 3)⟩,(R u86 Z895 86),(R (R (R Z1791 u3 3) u33 33) u39 39),(R u56 Z2755 56)⟩,⟨⟨Z444,Z4113,Z444,Z444⟩,Z1021,(R u57 Z2080 57),(R u57 Z3010 57)⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R u121 Z1276 121),(R u46 Z2332 46),(R (R Z3316 u120 120) u124 124)⟩,⟨Z761,Z1562,(R u121 Z2516 121),Z3641⟩⟩,⟨⟨⟨(R u86 Z287 86),Z3993,(R u86 Z287 86),(R u86 Z287 86)⟩,Z921,Z1857,(R u56 Z2807 56)⟩,⟨⟨Z472,Z4156,Z472,Z472⟩,(R (R u86 Z1126 86) u94 94),Z2158,(R u57 Z3116 57)⟩,⟨Z596,(R Z1338 u122 122),(R u46 Z2353 46),Z3382⟩,⟨Z780,(R Z1605 u93 93),Z2570,Z3701⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3817,(R u1 Z37 1),(R u1 Z37 1)⟩,Z809,(R Z1658 u94 94),Z2642⟩,⟨⟨(R u7 Z343 7),Z4043,(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z964 u67 67),(R u46 (R u37 Z1913 37) 46),(R (R (R u56 (R Z2885 u52 52) 56) u64 64) u184 184)⟩,⟨Z499,(R u71 Z1175 71),Z2221,Z3211⟩,⟨(R Z699 u94 94),Z1391,Z2420,Z3489⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3945,(R u65 Z71 65),(R u65 Z71 65)⟩,Z868,Z1752,(R u37 Z2712 37)⟩,⟨⟨(R u1 Z402 1),Z4071,(R u1 Z402 1),(R u1 Z402 1)⟩,Z1002,(R Z2033 u39 39),(R u121 Z2939 121)⟩,⟨Z538,(R u86 Z1222 86),Z2276,Z3259⟩,⟨(R u71 Z736 71),(R Z1446 u124 124),(R Z2483 u110 110),Z3602⟩⟩,⟨⟨⟨Z183,Z3974,Z183,Z183⟩,(R u86 Z902 86),(R (R (R Z1817 u67 67) u97 97) u103 103),(R u56 Z2767 56)⟩,⟨⟨Z452,Z4138,Z452,Z452⟩,(R u86 Z1050 86),(R u121 Z2100 121),(R u57 Z3014 57)⟩,⟨Z576,Z1293,(R u46 Z2339 46),Z3321⟩,⟨Z768,(R Z1574 u29 29),(R u121 Z2529 121),Z3651⟩⟩,⟨⟨⟨(R u86 Z292 86),Z4017,(R u86 Z292 86),(R u86 Z292 86)⟩,Z928,Z1867,(R u56 Z2813 56)⟩,⟨⟨Z478,Z4167,Z478,Z478⟩,(R u7 Z1135 7),(R (R Z2168 u110 110) u122 122),(R u121 Z3136 121)⟩,⟨(R (R Z623 u5 5) u29 29),Z1353,Z2385,Z3388⟩,⟨Z787,Z1614,Z2583,Z3743⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3823,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u1 Z821 1),Z1725,Z2646⟩,⟨⟨(R u71 Z363 71),Z4049,(R u71 Z363 71),(R u71 Z363 71)⟩,Z971,(R u101 Z1937 101),(R u57 Z2922 57)⟩,⟨Z509,(R u56 Z1189 56),Z2253,Z3231⟩,⟨(R (R Z704 u94 94) u110 110),Z1422,Z2435,Z3498⟩⟩,⟨⟨⟨Z156,Z3953,Z156,Z156⟩,Z880,Z1758,(R u101 Z2732 101)⟩,⟨⟨(R u65 Z422 65),Z4077,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1008,(R (R Z2058 u103 103) u120 120),(R u121 Z2943 121)⟩,⟨(R Z545 u67 67),(R u57 Z1239 57),(R u37 Z2290 37),Z3263⟩,⟨(R u71 Z745 71),Z1519,Z2488,Z3609⟩⟩,⟨⟨⟨Z187,Z3981,Z187,Z187⟩,Z906,Z1825,(R u86 Z2786 86)⟩,⟨⟨Z456,Z4142,Z456,Z456⟩,(R (R Z1075 u69 69) u93 93),Z2117,(R u121 Z3038 121)⟩,⟨Z582,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u46 Z2343 46),Z3325⟩,⟨Z772,Z1585,Z2551,Z3666⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4025,(R u7 Z314 7),(R u7 Z314 7)⟩,(R Z940 u3 3),(R u37 Z1875 37),(R Z2832 u39 39)⟩,⟨Z482,(R u7 Z1146 7),Z2188,(R Z3155 u93 93)⟩,⟨Z632,(R (R Z1363 u28 28) u155 155),Z2394,Z3424⟩,⟨Z794,(R (R (R Z1631 u28 28) u64 64) u160 160),(R Z2592 u122 122),Z3752⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3769,(R u1 Z15 1),(R u1 Z15 1)⟩,Z799,Z1650,(R (R Z2615 u52 52) u179 179)⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z4032,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,Z948,(R u101 Z1901 101),(R u56 Z2862 56)⟩,⟨Z487,(R u71 Z1163 71),Z2198,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u46 Z656 46),Z1378,(R Z2408 u39 39),Z3445⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3869,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u65 Z849 65),Z1732,(R (R Z2694 u120 120) u124 124)⟩,⟨⟨(R u71 Z368 71),(R (R Z4058 u29 29) u93 93),(R u71 Z368 71),(R u71 Z368 71)⟩,(R (R (R Z994 u28 28) u52 52) u148 148),Z2022,(R u57 Z2927 57)⟩,⟨Z522,(R u56 Z1202 56),Z2262,(R (R Z3236 u64 64) u191 191)⟩,⟨(R u7 Z716 7),Z1431,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3519⟩⟩,⟨⟨⟨Z161,Z3963,Z161,Z161⟩,(R u86 Z891 86),Z1773,Z2748⟩,⟨⟨Z440,Z4108,Z440,Z440⟩,Z1018,(R u57 Z2070 57),(R u60 (R u57 Z3001 57) 60)⟩,⟨(R (R Z567 u28 28) u140 140),(R u121 Z1265 121),(R u101 Z2322 101),(R (R Z3311 u120 120) u124 124)⟩,⟨Z754,Z1558,(R u57 Z2503 57),Z3632⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u22 22),Z3990,(R (R Z270 u5 5) u22 22),(R (R Z270 u5 5) u22 22)⟩,Z917,(R (R (R Z1844 u44 44) u52 52) u164 164),(R u86 Z2799 86)⟩,⟨⟨Z467,Z4151,Z467,Z467⟩,(R (R u86 Z1123 86) u94 94),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u57 Z3106 57)⟩,⟨Z593,Z1328,(R u46 Z2348 46),Z3353⟩,⟨Z777,Z1598,(R (R Z2566 u58 58) u178 178),Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3811,(R u65 Z31 65),(R u65 Z31 65)⟩,Z803,(R Z1655 u94 94),Z2627⟩,⟨⟨(R u7 Z340 7),Z4038,(R u7 Z340 7),(R u7 Z340 7)⟩,Z956,(R u37 Z1908 37),(R (R (R u56 (R Z2880 u52 52) 56) u64 64) u184 184)⟩,⟨Z494,(R u71 Z1171 71),Z2218,(R (R (R Z3207 u94 94) u110 110) u122 122)⟩,⟨(R Z673 u142 142),Z1388,Z2414,Z3471⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3942,(R u65 Z68 65),(R u65 Z68 65)⟩,Z859,Z1749,Z2700⟩,⟨⟨(R u1 Z389 1),(R (R Z4064 u29 29) u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,Z998,Z2029,(R u121 Z2936 121)⟩,⟨Z529,Z1213,(R Z2273 u124 124),Z3252⟩,⟨(R u7 Z725 7),(R Z1442 u124 124),Z2478,Z3598⟩⟩,⟨⟨⟨Z179,Z3971,Z179,Z179⟩,(R u86 Z897 86),Z1799,Z2758⟩,⟨⟨Z446,Z4132,Z446,Z446⟩,Z1022,(R Z2086 u33 33),(R u57 Z3011 57)⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R u121 Z1277 121),(R u46 Z2333 46),Z3317⟩,⟨Z762,Z1563,(R u121 Z2519 121),Z3644⟩⟩,⟨⟨⟨Z288,Z3994,Z288,Z288⟩,Z922,Z1861,(R u56 Z2808 56)⟩,⟨⟨Z473,Z4157,Z473,Z473⟩,(R (R u86 Z1127 86) u94 94),(R (R Z2164 u110 110) u122 122),(R u57 Z3117 57)⟩,⟨Z597,(R (R Z1339 u94 94) u122 122),(R u46 Z2354 46),Z3384⟩,⟨Z781,Z1606,Z2573,Z3703⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3818,(R u1 Z38 1),(R u1 Z38 1)⟩,Z811,Z1712,Z2643⟩,⟨⟨(R u7 Z344 7),Z4044,(R u7 Z344 7),(R u7 Z344 7)⟩,(R Z966 u67 67),(R u101 Z1932 101),(R u57 Z2919 57)⟩,⟨Z500,Z1177,Z2222,Z3225⟩,⟨(R (R Z701 u94 94) u110 110),Z1392,Z2424,Z3491⟩⟩,⟨⟨⟨Z87,Z3948,Z87,Z87⟩,Z873,Z1753,(R u37 Z2714 37)⟩,⟨⟨(R Z410 u137 137),Z4072,(R Z410 u137 137),(R Z410 u137 137)⟩,Z1003,Z2048,(R u121 Z2940 121)⟩,⟨(R Z540 u67 67),Z1225,(R u46 (R u37 Z2278 37) 46),Z3260⟩,⟨(R u71 Z739 71),Z1512,(R Z2484 u110 110),Z3603⟩⟩,⟨⟨⟨Z184,Z3975,Z184,Z184⟩,(R u86 Z903 86),Z1818,Z2770⟩,⟨⟨Z453,Z4139,Z453,Z453⟩,(R u86 Z1053 86),(R u121 Z2102 121),(R u57 Z3015 57)⟩,⟨Z577,Z1296,(R u46 Z2340 46),Z3322⟩,⟨Z769,(R Z1577 u29 29),(R u121 Z2532 121),Z3661⟩⟩,⟨⟨⟨(R u86 Z293 86),(R (R Z4018 u29 29) u93 93),(R u86 Z293 86),(R u86 Z293 86)⟩,Z932,Z1868,(R u56 Z2815 56)⟩,⟨Z479,(R u7 Z1137 7),(R (R Z2169 u110 110) u122 122),(R u121 Z3137 121)⟩,⟨(R (R Z625 u5 5) u29 29),Z1355,Z2388,Z3390⟩,⟨Z788,Z1620,(R Z2588 u122 122),Z3745⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3824,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u1 Z827 1),Z1726,Z2676⟩,⟨⟨(R u71 Z364 71),(R (R Z4050 u29 29) u93 93),(R u71 Z364 71),(R u71 Z364 71)⟩,Z973,(R u101 Z1938 101),(R u57 Z2923 57)⟩,⟨Z512,(R u56 Z1191 56),Z2254,(R (R Z3232 u64 64) u191 191)⟩,⟨Z705,Z1423,(R u46 Z2437 46),Z3500⟩⟩,⟨⟨⟨Z157,Z3954,Z157,Z157⟩,Z884,(R Z1760 u97 97),(R u101 Z2736 101)⟩,⟨⟨(R u65 Z424 65),Z4078,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1012,(R (R Z2060 u103 103) u120 120),(R u121 Z2944 121)⟩,⟨Z546,(R u57 Z1244 57),(R u101 Z2313 101),Z3293⟩,⟨(R u71 Z746 71),(R (R Z1521 u22 22) u29 29),(R u57 Z2490 57),Z3610⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3982,(R Z188 u67 67),(R Z188 u67 67)⟩,(R u86 Z907 86),Z1831,(R u86 Z2788 86)⟩,⟨⟨Z457,Z4145,Z457,Z457⟩,(R u86 Z1112 86),(R u46 Z2122 46),(R u121 Z3039 121)⟩,⟨Z586,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u46 Z2344 46),Z3327⟩,⟨Z773,Z1586,Z2560,Z3668⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z4026,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,(R Z943 u3 3),(R u37 Z1885 37),Z2843⟩,⟨Z483,(R u7 Z1148 7),(R (R Z2191 u44 44) u171 171),Z3158⟩,⟨(R (R Z646 u69 69) u93 93),(R (R Z1364 u28 28) u155 155),Z2398,Z3425⟩,⟨Z795,(R (R (R Z1632 u28 28) u64 64) u160 160),(R Z2593 u122 122),Z3753⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3773,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z800,Z1651,(R (R Z2616 u52 52) u179 179)⟩,⟨⟨Z334,Z4033,Z334,Z334⟩,Z950,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u56 Z2863 56)⟩,⟨Z490,(R u71 Z1165 71),Z2201,Z3186⟩,⟨(R u46 Z665 46),Z1379,Z2409,Z3446⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3870,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u65 Z853 65),(R Z1734 u33 33),(R (R Z2695 u120 120) u124 124)⟩,⟨⟨(R u71 Z369 71),(R (R Z4059 u29 29) u93 93),(R u71 Z369 71),(R u71 Z369 71)⟩,(R (R (R Z995 u28 28) u52 52) u148 148),(R u56 Z2023 56),(R u57 Z2928 57)⟩,⟨Z523,(R Z1203 u22 22),Z2264,Z3241⟩,⟨(R u7 Z720 7),Z1432,Z2467,Z3522⟩⟩,⟨⟨⟨(R Z162 u3 3),(R (R Z3964 u29 29) u93 93),(R Z162 u3 3),(R Z162 u3 3)⟩,Z892,(R (R (R Z1787 u3 3) u33 33) u39 39),Z2753⟩,⟨⟨Z441,Z4109,Z441,Z441⟩,Z1019,(R u57 Z2074 57),(R u60 (R u57 Z3002 57) 60)⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R u121 Z1270 121),(R Z2325 u110 110),(R (R Z3312 u120 120) u124 124)⟩,⟨Z758,Z1559,(R u57 Z2506 57),Z3633⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u22 22),Z3991,(R (R Z272 u5 5) u22 22),(R (R Z272 u5 5) u22 22)⟩,Z918,Z1848,(R Z2800 u120 120)⟩,⟨⟨Z469,Z4152,Z469,Z469⟩,(R (R u86 Z1124 86) u94 94),Z2145,(R u57 Z3110 57)⟩,⟨Z594,(R (R Z1336 u94 94) u122 122),(R u46 Z2349 46),Z3359⟩,⟨Z778,(R Z1600 u93 93),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3692⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3813,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z804,(R Z1656 u94 94),Z2639⟩,⟨⟨(R u7 Z341 7),Z4041,(R u7 Z341 7),(R u7 Z341 7)⟩,Z958,(R u46 (R u37 Z1910 37) 46),(R (R (R u56 (R Z2881 u52 52) 56) u64 64) u184 184)⟩,⟨Z496,(R u71 Z1172 71),Z2219,(R (R (R Z3209 u94 94) u110 110) u122 122)⟩,⟨Z683,Z1389,Z2415,Z3475⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3943,(R u65 Z69 65),(R u65 Z69 65)⟩,Z864,Z1750,(R u37 Z2703 37)⟩,⟨⟨(R u1 Z396 1),Z4067,(R u1 Z396 1),(R u1 Z396 1)⟩,Z999,(R u56 Z2030 56),(R u121 Z2937 121)⟩,⟨Z531,(R u86 Z1219 86),(R Z2274 u124 124),Z3253⟩,⟨(R Z728 u143 143),(R Z1444 u124 124),Z2480,Z3599⟩⟩,⟨⟨⟨Z181,Z3972,Z181,Z181⟩,Z899,(R (R (R Z1813 u67 67) u97 97) u103 103),(R u56 Z2764 56)⟩,⟨⟨Z450,Z4134,Z450,Z450⟩,(R (R (R Z1044 u5 5) u22 22) u29 29),(R u121 Z2093 121),(R u57 Z3012 57)⟩,⟨Z573,(R Z1282 u93 93),(R u46 Z2335 46),Z3318⟩,⟨Z764,Z1571,(R u121 Z2523 121),Z3645⟩⟩,⟨⟨⟨(R u86 Z290 86),Z3997,(R u86 Z290 86),(R u86 Z290 86)⟩,Z924,Z1865,(R u56 Z2810 56)⟩,⟨⟨Z476,Z4160,Z476,Z476⟩,(R (R u86 Z1128 86) u94 94),(R (R Z2166 u110 110) u122 122),(R Z3129 u29 29)⟩,⟨Z598,(R (R Z1340 u94 94) u122 122),Z2382,Z3385⟩,⟨Z782,Z1608,Z2579,Z3706⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3820,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u1 Z814 1),Z1723,Z2644⟩,⟨⟨(R Z360 u136 136),Z4045,(R Z360 u136 136),(R Z360 u136 136)⟩,(R Z969 u67 67),(R u101 Z1934 101),(R u57 Z2920 57)⟩,⟨Z503,Z1182,Z2250,Z3226⟩,⟨(R (R Z702 u94 94) u110 110),Z1393,Z2427,Z3495⟩⟩,⟨⟨⟨Z141,Z3951,Z141,Z141⟩,Z878,Z1754,(R Z2722 u181 181)⟩,⟨⟨(R u65 Z415 65),Z4073,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1004,Z2052,(R u121 Z2941 121)⟩,⟨(R Z541 u67 67),(R Z1233 u120 120),(R u46 (R u37 Z2281 37) 46),Z3261⟩,⟨(R u71 Z740 71),Z1513,(R Z2485 u110 110),Z3604⟩⟩,⟨⟨⟨Z185,Z3978,Z185,Z185⟩,Z904,Z1819,(R Z2778 u22 22)⟩,⟨⟨Z454,Z4140,Z454,Z454⟩,(R u86 Z1056 86),(R u121 Z2106 121),(R u121 Z3036 121)⟩,⟨Z579,Z1305,(R u46 Z2341 46),Z3323⟩,⟨Z770,(R Z1579 u29 29),Z2541,Z3663⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4019,(R u7 Z304 7),(R u7 Z304 7)⟩,Z935,Z1869,Z2817⟩,⟨Z480,(R u7 Z1139 7),Z2170,(R u121 Z3142 121)⟩,⟨Z626,Z1358,Z2389,Z3412⟩,⟨Z790,(R (R (R Z1628 u28 28) u64 64) u160 160),(R Z2589 u122 122),Z3746⟩⟩⟩,⟨⟨⟨⟨(R Z61 u130 130),Z3854,(R Z61 u130 130),(R Z61 u130 130)⟩,(R Z833 u145 145),Z1727,Z2677⟩,⟨⟨(R u71 Z365 71),(R (R Z4053 u29 29) u93 93),(R u71 Z365 71),(R u71 Z365 71)⟩,Z976,(R u101 Z1941 101),(R u57 Z2924 57)⟩,⟨(R Z514 u3 3),Z1199,Z2256,(R (R Z3233 u64 64) u191 191)⟩,⟨(R u7 Z710 7),Z1425,(R u46 Z2439 46),Z3501⟩⟩,⟨⟨⟨Z158,Z3958,Z158,Z158⟩,(R Z885 u22 22),(R Z1761 u97 97),(R u101 Z2742 101)⟩,⟨⟨(R u65 Z427 65),Z4105,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1014,(R (R Z2061 u103 103) u120 120),(R (R u121 Z2945 121) u122 122)⟩,⟨Z547,(R u57 Z1245 57),(R u101 Z2316 101),Z3294⟩,⟨(R u71 Z748 71),(R (R Z1524 u22 22) u29 29),(R u57 Z2493 57),Z3611⟩⟩,⟨⟨⟨(R Z189 u67 67),(R (R Z3983 u29 29) u93 93),(R Z189 u67 67),(R Z189 u67 67)⟩,(R u86 Z908 86),(R (R (R Z1839 u44 44) u52 52) u164 164),Z2796⟩,⟨⟨Z459,Z4146,Z459,Z459⟩,(R u86 Z1114 86),(R u46 Z2124 46),(R u121 Z3040 121)⟩,⟨Z587,(R (R Z1313 u58 58) u154 154),(R u46 Z2345 46),Z3328⟩,⟨Z774,Z1588,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3670⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4027,(R u71 Z320 71),(R u71 Z320 71)⟩,Z944,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2850⟩,⟨Z484,(R u7 Z1149 7),(R (R Z2193 u44 44) u171 171),(R u46 Z3166 46)⟩,⟨(R (R Z649 u69 69) u93 93),(R (R Z1365 u28 28) u155 155),Z2401,Z3427⟩,⟨Z796,Z1639,Z2594,Z3754⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2480233 ok2480233)
