import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2478513 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3441023) (lf 57349) (lf 57349)) (lf 11476983971) (lf 117111747289221) (lf 16040943843)) (node (node (lf 9961593105864873607174) (lf 116558702215196) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 97318121824393) (lf 6107603027) (lf 137454121795762)) (node (node (lf 117110136348821) (lf 138550679928886) (lf 117110136348821) (lf 117110136348821)) (lf 7084346957107568115856) (lf 14698569883) (lf 3547567)) (node (node (lf 88521223348365) (lf 126458870415456) (lf 88521223348365) (lf 88521223348365)) (lf 1126002723126591642) (lf 6778806307) (lf 3375433))) (node (node (node (lf 2483101701) (lf 12483354682) (lf 2483101701) (lf 2483101701)) (lf 125905692565667) (lf 12101532535098593280008) (lf 16980484325)) (node (node (lf 5436088337) (lf 116559507521576) (lf 5436088337) (lf 5436088337)) (lf 97318390292621) (lf 12544182333624451366932) (lf 16980599019)) (node (node (lf 118208171548823) (lf 13893107776) (lf 118208171548823) (lf 118208171548823)) (lf 12282388627) (lf 139103053766869) (lf 3473689)) (node (lf 10805829787) (lf 35738356211743) (lf 13134568226422339960868) (lf 3490133))) (node (node (node (lf 319495) (lf 15436144742) (lf 319495) (lf 319495)) (lf 8412526040113757855876) (lf 1053962173398220994) (lf 16040911023)) (node (node (lf 10403111059) (lf 1753260) (lf 10403111059) (lf 10403111059)) (lf 7449468971) (lf 999917878962077846) (lf 140754468831452)) (node (node (lf 84628054252196339615170568) (lf 15301640259) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 93696104703966975552176150) (lf 9298167940976811278492) (lf 3195179)) (node (lf 35736342732817) (lf 864796144299262110) (lf 108203214782563847118569510) (lf 3539301))) (node (node (node (lf 684626317392527492) (lf 14362542104) (lf 684626317392527492) (lf 684626317392527492)) (lf 8486285992611741450374) (lf 8707854109071898083468) (lf 974947)) (node (node (lf 46732801122309) (lf 125356405981236) (lf 46732801122309) (lf 46732801122309)) (lf 97318524526761) (lf 136904298930329) (lf 141303956119745)) (node (node (lf 87421711769747) (lf 2031695) (lf 87421711769747) (lf 87421711769747)) (lf 31339772715033) (lf 12986944728738600517664) (lf 3522871)) (node (lf 106113677861009) (lf 581699) (lf 136904835916005) (lf 3424627)))) (node (node (node (node (lf 9518817198302440767492) (lf 10201653272) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 29139809902627) (lf 954875284410613892) (lf 9224444023324234498218)) (node (node (lf 1695889) (lf 126454307012636) (lf 1695889) (lf 1695889)) (lf 8560081976655523119240) (lf 14698586323) (lf 141303956185305)) (node (node (lf 7822230218758660702340) (lf 12482895930) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 3557187619) (lf 53332555816989) (lf 3260687)) (node (node (lf 990879889489084564) (lf 16644866148) (lf 990879889489084564) (lf 990879889489084564)) (lf 8389140539) (lf 15772475619) (lf 3490121))) (node (node (node (lf 11074084997) (lf 1105987) (lf 11074084997) (lf 11074084997)) (lf 125905692598437) (lf 876623) (lf 16980484269)) (node (node (lf 14026940557) (lf 126455112319016) (lf 14026940557) (lf 14026940557)) (lf 130304007577765) (lf 119311307415701) (lf 16846119099)) (node (node (lf 118209782145171) (lf 125357211287616) (lf 118209782145171) (lf 118209782145171)) (lf 3557187621) (lf 139103322218709) (lf 3277083)) (node (lf 10671579287) (lf 34638576148527) (lf 130307766132933) (lf 3375457))) (node (node (node (lf 1368199) (lf 16912539772) (lf 1368199) (lf 1368199)) (lf 56628540153895) (lf 7315529805) (lf 17248936113)) (node (node (lf 15944596496403) (lf 2031788) (lf 15944596496403) (lf 15944596496403)) (lf 11879702695) (lf 53332287332377) (lf 1720442135784570942)) (node (node (lf 88520954929289) (lf 2031811) (lf 88520954929289) (lf 88520954929289)) (lf 105015642742935) (lf 6510338139) (lf 3326257)) (node (lf 53330676293649) (lf 4362592313) (lf 127008828350631) (lf 3457383))) (node (node (node (lf 95117487743109) (lf 16644243480) (lf 95117487743109) (lf 95117487743109)) (lf 31338833174565) (lf 909391) (lf 1007699)) (node (node (lf 117108257235091) (lf 102266795671606) (lf 117108257235091) (lf 117108257235091)) (lf 11879702697) (lf 1117015867454570648) (lf 3195139)) (node (node (lf 102815008776339) (lf 14363033684) (lf 102815008776339) (lf 102815008776339)) (lf 35737953443865) (lf 141302345490593) (lf 3277117)) (node (lf 8264866511433774596240) (lf 1630403) (lf 136904835915945) (lf 3187075)))) (node (node (node (node (lf 1597573) (lf 11275395112) (lf 1597573) (lf 1597573)) (lf 55528894308389) (lf 963883583311200390) (lf 1639370194860933196)) (node (node (lf 1695903) (lf 98967321215016) (lf 1695903) (lf 1695903)) (lf 1342130966160039970) (lf 14698569875) (lf 16712007896)) (node (node (lf 30238247673875) (lf 123157785346106) (lf 30238247673875) (lf 30238247673875)) (lf 3691405331) (lf 53332555767837) (lf 3277077)) (node (node (lf 1302559) (lf 16913465468) (lf 1302559) (lf 1302559)) (lf 4362510365) (lf 59930162520101) (lf 3260747))) (node (node (node (lf 13221601413) (lf 14227767303) (lf 13221601413) (lf 13221601413)) (lf 99517413499013) (lf 1679555) (lf 130307497500845)) (node (node (lf 14027071633) (lf 12215222326) (lf 14027071633) (lf 14027071633)) (lf 1062946280693907596) (lf 990909030104334484) (lf 1711436586065690716)) (node (node (lf 7896026205551422750854) (lf 1597519) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12148162708) (lf 139103322218653) (lf 3178789)) (node (lf 14966579351) (lf 96111964126363120197550110) (lf 1062977070778040484) (lf 3490145))) (node (node (node (lf 2751537157) (lf 98966247473176) (lf 2751537157) (lf 2751537157)) (lf 88859811084653856798556166) (lf 14832771277) (lf 17248886993)) (node (node (lf 46732801122323) (lf 105565196386356) (lf 46732801122323) (lf 46732801122323)) (lf 16040452267) (lf 136903762043093) (lf 17249050873)) (node (node (lf 720660063086346376) (lf 14228774996) (lf 720660063086346376) (lf 720660063086346376)) (lf 100617260679318) (lf 1008928926708908190) (lf 3473717)) (node (lf 106113677910169) (lf 141300197744801) (lf 1044962122311188646) (lf 3342701))) (node (node (node (lf 918820095555379332) (lf 98966515908636) (lf 918820095555379332) (lf 918820095555379332)) (lf 89462576903014139050622984) (lf 1958095) (lf 679987)) (node (node (lf 86321931657349) (lf 12214460470) (lf 86321931657349) (lf 86321931657349)) (lf 11879686313) (lf 104576584825608357357961242) (lf 3285391)) (node (node (lf 1286173) (lf 16644735060) (lf 1286173) (lf 1286173)) (lf 138001528610987) (lf 9445746397716005191888) (lf 3375425)) (node (lf 8265006124671490523280) (lf 5704884293) (lf 16712016041) (lf 3416479)))) (node (node (node (node (lf 1597587) (lf 12080701492) (lf 1597587) (lf 1597587)) (lf 95119098552483) (lf 12101532535098593296452) (lf 15906726061)) (node (node (lf 2214731785) (lf 11274838056) (lf 2214731785) (lf 2214731785)) (lf 129205167038635) (lf 46734814781461) (lf 8389615723)) (node (node (lf 87421443301523) (lf 138550948364346) (lf 87421443301523) (lf 87421443301523)) (lf 12148170915) (lf 68725718556701) (lf 3326231)) (node (lf 2080595991) (lf 1423205655862738972) (lf 13134568226422340206660) (lf 3375445))) (node (node (node (lf 7231862348606289805445) (lf 15033171975) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 6641602578041397330052) (lf 1925327) (lf 7449960495)) (node (node (lf 10134659219) (lf 1597612) (lf 10134659219) (lf 10134659219)) (lf 3288719399) (lf 118211661586583) (lf 1153060609606910172)) (node (node (lf 31337759285257) (lf 1753155) (lf 31337759285257) (lf 31337759285257)) (lf 1499191) (lf 139103053652125) (lf 3424553)) (node (lf 53330676293663) (lf 106115691372719) (lf 1892455) (lf 3391845))) (node (node (node (lf 84122371432581) (lf 13087473688) (lf 84122371432581) (lf 84122371432581)) (lf 127005875314855) (lf 13758931085) (lf 1153052362329948336)) (node (node (lf 46730922074117) (lf 13893009460) (lf 46730922074117) (lf 46730922074117)) (lf 35737416622121) (lf 136903762043033) (lf 17249050817)) (node (node (lf 972865490711117960) (lf 15034081376) (lf 972865490711117960) (lf 972865490711117960)) (lf 31339772813353) (lf 53332690051105) (lf 3408183)) (node (lf 106113677893785) (lf 1153027620231053472) (lf 57731273498665) (lf 3309935))) (node (node (node (lf 647185) (lf 10469531676) (lf 647185) (lf 647185)) (lf 89464347826477860678582280) (lf 15101206733) (lf 2056371)) (node (node (lf 117108257235077) (lf 123157516910646) (lf 117108257235077) (lf 117108257235077)) (lf 106114751733905) (lf 14832853147) (lf 3449251)) (node (node (lf 88521223397517) (lf 15436791910) (lf 88521223397517) (lf 88521223397517)) (lf 855786745484361882) (lf 9445746396616225063072) (lf 3522881)) (node (lf 11208532131) (lf 6778560517) (lf 7449960547) (lf 3539325))))) (node (node (node (node (node (lf 155655) (lf 3473791) (lf 155655) (lf 155655)) (lf 15235113123) (lf 125907840311429) (lf 16846282987)) (node (node (lf 1187975) (lf 14362574876) (lf 1187975) (lf 1187975)) (lf 128104447402121) (lf 5704933395) (lf 974951)) (node (node (lf 117110136283269) (lf 105565599039546) (lf 117110136283269) (lf 117110136283269)) (lf 1466419) (lf 9224371956933029675162) (lf 3162383)) (node (node (lf 121506840682645) (lf 16644833376) (lf 121506840682645) (lf 121506840682645)) (lf 9224227823600260169882) (lf 15504023779) (lf 3408201))) (node (node (node (lf 4630585349) (lf 12885426183) (lf 4630585349) (lf 4630585349)) (lf 125906229436579) (lf 647245) (lf 15906676941)) (node (node (lf 5436219409) (lf 14362673192) (lf 5436219409) (lf 5436219409)) (lf 95119232770189) (lf 12544200348022960848916) (lf 16980599003)) (node (node (lf 118209782161559) (lf 116561118134336) (lf 118209782161559) (lf 118209782161559)) (lf 12550824099) (lf 121510733455517) (lf 3490073)) (node (lf 10805829783) (lf 4362592311) (lf 130307766132963) (lf 3539285))) (node (node (node (lf 581639) (lf 2031623) (lf 581639) (lf 581639)) (lf 1368103) (lf 1679437) (lf 1076488969238724782)) (node (node (lf 12013756563) (lf 15033794656) (lf 12013756563) (lf 12013756563)) (lf 4228243495) (lf 999917328870719638) (lf 8255299679)) (node (node (lf 84628054252200188107210760) (lf 15302418532) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 93696104730989123407757334) (lf 9298154428528259072156) (lf 3309867)) (node (lf 53330676293661) (lf 864796144030826654) (lf 128108608643239) (lf 3359079))) (node (node (node (lf 756683911430455428) (lf 123155503644696) (lf 756683911430455428) (lf 756683911430455428)) (lf 8486322024707295297670) (lf 663631) (lf 974931)) (node (node (lf 83417800140907063963435012) (lf 126455917625396) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 106114751783085) (lf 1117015867454570708) (lf 17248821441)) (node (node (lf 102815008792731) (lf 2031823) (lf 102815008792731) (lf 102815008792731)) (lf 35737953542185) (lf 12986944728738332016672) (lf 3359035)) (node (lf 123705863905425) (lf 680003) (lf 128108608659625) (lf 3539315)))) (node (node (node (node (lf 1106053) (lf 10469212167) (lf 1106053) (lf 1106053)) (lf 55528088969251) (lf 1026932878448541828) (lf 1941613)) (node (node (lf 1302663) (lf 16644276252) (lf 1302663) (lf 1302663)) (lf 1044928033423917192) (lf 14295916691) (lf 140754200363224)) (node (node (lf 7822230220957683957892) (lf 13893058618) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 3557187603) (lf 68725718605909) (lf 3293455)) (node (node (lf 990879889489084556) (lf 138553766936676) (lf 990879889489084556) (lf 990879889489084556)) (lf 3959857181) (lf 15504007331) (lf 3539273))) (node (node (node (lf 13221568645) (lf 1597575) (lf 13221568645) (lf 13221568645)) (lf 99517145063557) (lf 876611) (lf 15906480301)) (node (node (lf 10805715081) (lf 16644374568) (lf 10805715081) (lf 10805715081)) (lf 130303739076749) (lf 990910679573217476) (lf 1135045110511911098)) (node (node (lf 118209782210711) (lf 126456722931776) (lf 118209782210711) (lf 118209782210711)) (lf 3557072917) (lf 123709890928797) (lf 3522847)) (node (lf 12819095707) (lf 4228341815) (lf 130307766132901) (lf 3408225))) (node (node (node (lf 1630343) (lf 85772107743256) (lf 1630343) (lf 1630343)) (lf 30239724199971) (lf 7315497029) (lf 17248919785)) (node (node (lf 29138736029715) (lf 16912842876) (lf 29138736029715) (lf 29138736029715)) (lf 12819243183) (lf 5973385241) (lf 1720442135784439870)) (node (node (lf 119307817394327) (lf 16912449603) (lf 119307817394327) (lf 119307817394327)) (lf 855784546461073558) (lf 6510338079) (lf 3375413)) (node (lf 87045020344130017658339344) (lf 4362592305) (lf 131407143297191) (lf 3539303))) (node (node (node (lf 95118293082253) (lf 138548666662936) (lf 95118293082253) (lf 95118293082253)) (lf 26940786663433) (lf 1712335) (lf 1007667)) (node (node (lf 99516339626131) (lf 105565330604086) (lf 99516339626131) (lf 99516339626131)) (lf 12953460911) (lf 1117015867454554264) (lf 3227907)) (node (node (lf 120409073868947) (lf 123159530176596) (lf 120409073868947) (lf 120409073868947)) (lf 1531963) (lf 123709890961569) (lf 3326269)) (node (lf 8265006124671624773784) (lf 1728707) (lf 16712016101) (lf 3219847)))) (node (node (node (node (lf 1204359) (lf 1409031) (lf 1204359) (lf 1204359)) (lf 55528088969221) (lf 1035941177349128326) (lf 1639378441399517260)) (node (node (lf 1695919) (lf 100066832859176) (lf 1695919) (lf 1695919)) (lf 1342130966965370923) (lf 8043744303020015894674) (lf 140754200363224)) (node (node (lf 30238650343447) (lf 125356808634426) (lf 30238650343447) (lf 30238650343447)) (lf 3959840803) (lf 68725987057741) (lf 3211543)) (node (lf 2214846487) (lf 8389140533) (lf 55531981545509) (lf 3293515))) (node (node (node (lf 11074183301) (lf 14228185172) (lf 11074183301) (lf 11074183301)) (lf 125906229502117) (lf 1794253) (lf 139104127393965)) (node (node (lf 7674638256168252833928) (lf 12483657786) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1062944631225090188) (lf 990910679573102740) (lf 141304224768237)) (node (node (lf 1253401) (lf 1695939) (lf 1253401) (lf 1253401)) (lf 99517749035156) (lf 139103053717709) (lf 3211559)) (node (lf 14966841503) (lf 106115691405495) (lf 1044961022799544484) (lf 3514795))) (node (node (node (lf 22541666230281) (lf 100065759117336) (lf 22541666230281) (lf 22541666230281)) (lf 100616656707747) (lf 15906513101) (lf 1153052362330144976)) (node (node (lf 15944596496389) (lf 12080144436) (lf 15944596496389) (lf 15944596496389)) (lf 12819226791) (lf 119311441764505) (lf 141304224751841)) (node (node (lf 972865490711134356) (lf 1753167) (lf 972865490711134356) (lf 972865490711134356)) (lf 104465886920854) (lf 1004422578034032798) (lf 3506485)) (node (lf 123705863954585) (lf 106115624206496) (lf 1071984270166769830) (lf 3211631))) (node (node (node (lf 918828891648401540) (lf 100066027552796) (lf 918828891648401540) (lf 918828891648401540)) (lf 89464347826477860678582308) (lf 1712209) (lf 13651140118577370775602)) (node (node (lf 99516339658901) (lf 13893025846) (lf 99516339658901) (lf 99516339658901)) (lf 106114751766673) (lf 14967087323) (lf 3326211)) (node (node (lf 2214830101) (lf 138552693194836) (lf 2214830101) (lf 2214830101)) (lf 138001528610971) (lf 9445746397716005191840) (lf 3408193)) (node (lf 1335331) (lf 6778626117) (lf 1117020816129425576) (lf 3441021)))) (node (node (node (node (lf 1597603) (lf 12214255623) (lf 1597603) (lf 1597603)) (lf 99517145063587) (lf 12101460473105837752328) (lf 139104127639781)) (node (node (lf 3288473609) (lf 13087604776) (lf 3288473609) (lf 3288473609)) (lf 1053937981860438178) (lf 51132995510293) (lf 1007723)) (node (node (lf 100615582834835) (lf 12885450816) (lf 100615582834835) (lf 100615582834835)) (lf 12148170899) (lf 123709890978005) (lf 3375385)) (node (lf 6375596059) (lf 1564735) (lf 13134568226422340206628) (lf 3391829))) (node (node (node (lf 1105927) (lf 15033491552) (lf 1105927) (lf 1105927)) (lf 8412526040113757855906) (lf 1794243) (lf 7449927727)) (node (node (lf 10403094675) (lf 1409103) (lf 10403094675) (lf 10403094675)) (lf 4228259887) (lf 999917878962176198) (lf 140754468946156)) (node (node (lf 31338296188937) (lf 1753283) (lf 31338296188937) (lf 31338296188937)) (lf 93694038668630720082395158) (lf 9298167940976811344076) (lf 3457321)) (node (lf 18143888220177) (lf 106115691372703) (lf 108203214782563847118798918) (lf 3424613))) (node (node (node (lf 92918464454789) (lf 10201194520) (lf 92918464454789) (lf 92918464454789)) (lf 127005875298467) (lf 15906611405) (lf 1153052362061512880)) (node (node (lf 46732801155093) (lf 116560312827956) (lf 46732801155093) (lf 46732801155093)) (lf 35737416572945) (lf 136904298930389) (lf 141304224555201)) (node (node (lf 10404224882845128286226) (lf 15301640271) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 31339772813337) (lf 53332689952801) (lf 3424567)) (node (lf 123705863938201) (lf 140750441808032) (lf 7047274537) (lf 3482023))) (node (node (node (lf 385055) (lf 13087506460) (lf 385055) (lf 385055)) (lf 89464347826477860678565896) (lf 14027432081) (lf 1859795)) (node (node (lf 117110136316053) (lf 125356540198966) (lf 117110136316053) (lf 117110136316053)) (lf 12953460905) (lf 14967070931) (lf 3482023)) (node (node (lf 121506840682651) (lf 2031830) (lf 121506840682651) (lf 121506840682651)) (lf 1126004372998078634) (lf 1859683) (lf 3547567)) (node (lf 11476967587) (lf 55531042086981) (lf 7449960491) (lf 3359103))))) (node (node (node (node (node (lf 286727) (lf 3506559) (lf 286727) (lf 286727)) (lf 8338730055520019054755) (lf 125908377182341) (lf 16040943787)) (node (node (lf 1302673) (lf 123155772080156) (lf 1302673) (lf 1302673)) (lf 792726454291169416) (lf 12470404363979179180050) (lf 974903)) (node (node (lf 7822122132367603810436) (lf 12482797626) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 3691421747) (lf 1810525) (lf 3211535)) (node (node (lf 121506572181645) (lf 138553498501216) (lf 121506572181645) (lf 121506572181645)) (lf 4362559541) (lf 15772459235) (lf 3424585))) (node (node (node (lf 78582687194285503361908741) (lf 12886007872) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 99517413531813) (lf 630851) (lf 15906676909)) (node (node (lf 9731940489) (lf 123156577386536) (lf 9731940489) (lf 9731940489)) (lf 130303739125925) (lf 12544200349672429617172) (lf 16980598971)) (node (node (lf 100615985488019) (lf 14362869824) (lf 100615985488019) (lf 100615985488019)) (lf 12550824083) (lf 139103053766813) (lf 3522841)) (node (lf 12819112095) (lf 4362592303) (lf 128108474425541) (lf 3359067))) (node (node (node (lf 1122439) (lf 2031751) (lf 1122439) (lf 1122439)) (lf 30239321546787) (lf 5436448837) (lf 17248936173)) (node (node (lf 7748434236364146507923) (lf 15302230116) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 7449468967) (lf 1777753) (lf 7986733119)) (node (node (lf 84628054252200188107194376) (lf 15436636262) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 105015642841255) (lf 9298167940976408625308) (lf 3178801)) (node (lf 53328528744465) (lf 860289795624386718) (lf 128108608413863) (lf 3408231))) (node (node (node (lf 15944059559941) (lf 125354526933016) (lf 15944059559941) (lf 15944059559941)) (lf 1384489) (lf 647239) (lf 974899)) (node (node (lf 86321931657363) (lf 16644472884) (lf 86321931657363) (lf 86321931657363)) (lf 11879702701) (lf 1008925627905638552) (lf 1157563659344150720)) (node (node (lf 102814874558611) (lf 16912449615) (lf 102814874558611) (lf 102814874558611)) (lf 35737953542169) (lf 12986944727638820388896) (lf 3391803)) (node (lf 123708011454617) (lf 811075) (lf 16712016103) (lf 3252619)))) (node (node (node (node (lf 1204357) (lf 10470088732) (lf 1204357) (lf 1204357)) (lf 55528894275619) (lf 1630279) (lf 68726792478821)) (node (node (lf 1433735) (lf 138548935098396) (lf 1433735) (lf 1433735)) (lf 1044931881915957384) (lf 14698602707) (lf 17181909224)) (node (node (lf 7822230220957885309060) (lf 116560715481146) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 3959873587) (lf 53332555767885) (lf 3326223)) (node (node (lf 990878240020267148) (lf 16644882534) (lf 990878240020267148) (lf 990878240020267148)) (lf 8389091381) (lf 15772442787) (lf 3195211))) (node (node (node (lf 10000375941) (lf 1105999) (lf 10000375941) (lf 10000375941)) (lf 125906229469349) (lf 12175328519692063703106) (lf 139104127590605)) (node (node (lf 11879456905) (lf 138549740404776) (lf 11879456905) (lf 11879456905)) (lf 792728653582860428) (lf 990910679573217428) (lf 2072701)) (node (node (lf 6715326495144419672198) (lf 16644571200) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 11363446580124630417428) (lf 139103322218701) (lf 3178785)) (node (lf 14966579355) (lf 4228309039) (lf 128108474179749) (lf 3440993))) (node (node (node (lf 1122313) (lf 92369177608216) (lf 1122313) (lf 1122313)) (lf 56628540137507) (lf 7315496973) (lf 15906709681)) (node (node (lf 46730922074131) (lf 100067638165556) (lf 46730922074131) (lf 46730922074131)) (lf 11745452199) (lf 6510288921) (lf 1720442135247568958)) (node (node (lf 119307280507017) (lf 16913031292) (lf 119307280507017) (lf 119307280507017)) (lf 104465887019174) (lf 123710025195735) (lf 3391797)) (node (lf 88521357631641) (lf 11806208975238511067168) (lf 1071984270166999238) (lf 3359083))) (node (node (node (lf 95118293049477) (lf 92369446043676) (lf 95118293049477) (lf 95118293049477)) (lf 31339370061861) (lf 1695943) (lf 811091)) (node (node (lf 117108525670547) (lf 12214362166) (lf 117108525670547) (lf 117108525670547)) (lf 106114751766697) (lf 1794139) (lf 3252619)) (node (node (lf 981871590655615122) (lf 125358553464916) (lf 981871590655615122) (lf 981871590655615122)) (lf 94905178124557991190806554) (lf 123709890896033) (lf 3277119)) (node (lf 8265006124671624773776) (lf 1859779) (lf 15638241449) (lf 3375485)))) (node (node (node (node (lf 1335431) (lf 1409159) (lf 1335431) (lf 1335431)) (lf 55528894275589) (lf 4765294601) (lf 15906726117)) (node (node (lf 927837191354318982) (lf 102265856147496) (lf 927837191354318982) (lf 927837191354318982)) (lf 102816082665643) (lf 1744981) (lf 2056315)) (node (node (lf 10256524826167014998022) (lf 126456320278586) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 12282405043) (lf 68725987057693) (lf 3227927)) (node (lf 4228128799) (lf 8389140509) (lf 59930430971941) (lf 3342667))) (node (node (node (lf 13221666949) (lf 1753095) (lf 13221666949) (lf 13221666949)) (lf 125905692565637) (lf 1925325) (lf 1957999)) (node (node (lf 1204243) (lf 12886310976) (lf 1204243) (lf 1204243)) (lf 1062946280693858444) (lf 119311441748119) (lf 141304224768221)) (node (node (lf 13745439023113) (lf 14227767363) (lf 13745439023113) (lf 13745439023113)) (lf 99517749035156) (lf 121510330736797) (lf 3375401)) (node (lf 1318945) (lf 106115691405487) (lf 1062975421309026468) (lf 3539297))) (node (node (node (lf 2751602697) (lf 102264782405656) (lf 2751602697) (lf 2751602697)) (lf 127004935774371) (lf 14832738501) (lf 1153052362330144944)) (node (node (lf 29139004497941) (lf 13087703092) (lf 29139004497941) (lf 29139004497941)) (lf 16040583343) (lf 136904298930391) (lf 141304224751809)) (node (node (lf 972861642219094152) (lf 1753295) (lf 972861642219094152) (lf 972861642219094152)) (lf 855784546461073558) (lf 1843297) (lf 3522869)) (node (lf 123708011454623) (lf 140750441922736) (lf 1908841) (lf 3244399))) (node (node (node (lf 253969) (lf 102265050841116) (lf 253969) (lf 253969)) (lf 89464347790445215167578120) (lf 6510223437) (lf 2056419)) (node (node (lf 117108525703317) (lf 116560447045686) (lf 117108525703317) (lf 117108525703317)) (lf 12953460909) (lf 14832853203) (lf 3350935)) (node (node (lf 6241361941) (lf 15034138720) (lf 6241361941) (lf 6241361941)) (lf 102816351084699) (lf 9445746397716005126304) (lf 3440961)) (node (lf 2617548835) (lf 6778691653) (lf 1925227) (lf 3473789)))) (node (node (node (node (lf 873787397950718084) (lf 12214919222) (lf 873787397950718084) (lf 873787397950718084)) (lf 125905424130211) (lf 12101532535097922191368) (lf 130307900350637)) (node (node (lf 5435957257) (lf 11274936360) (lf 5435957257) (lf 5435957257)) (lf 1053944579064422562) (lf 12544200349672429731908) (lf 1007707)) (node (node (lf 118207768879251) (lf 13087801408) (lf 118207768879251) (lf 118207768879251)) (lf 12550856883) (lf 139103322218715) (lf 3408153)) (node (lf 6375596055) (lf 4362592315) (lf 13134550210374361710628) (lf 3424597))) (node (node (node (lf 73735) (lf 15301640199) (lf 73735) (lf 73735)) (lf 8412490009117514285188) (lf 1925315) (lf 13503516619794991923246)) (node (node (lf 12013707411) (lf 1695916) (lf 12013707411) (lf 12013707411)) (lf 7449485359) (lf 999917878962176150) (lf 140754468946140)) (node (node (lf 84628054144109948558278664) (lf 15033172035) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 93696104730989123407855654) (lf 8265136760400524181660) (lf 3506473)) (node (lf 35736342732825) (lf 105015911309487) (lf 108203214782563847118798886) (lf 3457381))) (node (node (node (lf 92919001325701) (lf 13892780056) (lf 92919001325701) (lf 92919001325701)) (lf 127005875364007) (lf 14832738445) (lf 1153051262549885104)) (node (node (lf 46731190509573) (lf 14362771508) (lf 46731190509573) (lf 46731190509573)) (lf 1369121227842846736) (lf 123709622493337) (lf 17249018081)) (node (node (lf 10404368998033204142098) (lf 15302516836) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 35737953558569) (lf 53332555735073) (lf 3473719)) (node (lf 106113677893777) (lf 1597507) (lf 7047258153) (lf 3359091))) (node (node (node (lf 647199) (lf 10469629980) (lf 647199) (lf 647199)) (lf 92919941079177) (lf 1008921229322190992) (lf 1859763)) (node (node (lf 99516339626117) (lf 126456051843126) (lf 99516339626117) (lf 99516339626117)) (lf 11879653521) (lf 16846151899) (lf 3514795)) (node (node (lf 121506572230805) (lf 16913186940) (lf 121506572230805) (lf 121506572230805)) (lf 1126004372998078618) (lf 6913040483) (lf 3260743)) (node (lf 12013838499) (lf 55531042021381) (lf 109412288176133265261609002) (lf 3383707))))) (node (node (node (node (node (lf 548899) (lf 3539327) (lf 548899) (lf 548899)) (lf 1351717) (lf 1026937276964839618) (lf 15772442795)) (node (node (lf 1433745) (lf 125354795368476) (lf 1433745) (lf 1433745)) (lf 1044931881915957412) (lf 14430150867) (lf 7986798647)) (node (node (lf 7822230220957885309074) (lf 13087752250) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 3959857203) (lf 53332555817045) (lf 3244303)) (node (node (lf 720662262378037388) (lf 126459138850916) (lf 720662262378037388) (lf 720662262378037388)) (lf 4362559517) (lf 15369789603) (lf 3457353))) (node (node (node (lf 10000343173) (lf 1597447) (lf 10000343173) (lf 10000343173)) (lf 95119098552453) (lf 745551) (lf 16980484301)) (node (node (lf 10805715085) (lf 125355600674856) (lf 10805715085) (lf 10805715085)) (lf 97318390243469) (lf 121510599237781) (lf 16846250171)) (node (node (lf 118208171532435) (lf 123158187999296) (lf 118208171532435) (lf 118208171532435)) (lf 1482805) (lf 123709890928845) (lf 3195163)) (node (lf 14966595743) (lf 4362592287) (lf 128108474425509) (lf 3318163))) (node (node (node (lf 1237127) (lf 16912449543) (lf 1237127) (lf 1237127)) (lf 30239724216359) (lf 6241787981) (lf 17248936169)) (node (node (lf 1220629) (lf 15436447846) (lf 1220629) (lf 1220629)) (lf 7449600047) (lf 6510288981) (lf 1720442135784570974)) (node (node (lf 119307280507029) (lf 2031683) (lf 119307280507029) (lf 119307280507029)) (lf 100617327796375) (lf 1826911) (lf 3309873)) (node (lf 53330676293657) (lf 1581121) (lf 131407143526599) (lf 3424615))) (node (node (node (lf 86321394720901) (lf 126454038577176) (lf 86321394720901) (lf 86321394720901)) (lf 26940786663461) (lf 778319) (lf 1007715)) (node (node (lf 99516071190675) (lf 138550545711156) (lf 99516071190675) (lf 99516071190675)) (lf 106114751783081) (lf 1117012018962530456) (lf 3162371)) (node (node (lf 120409073885339) (lf 16913129596) (lf 120409073885339) (lf 120409073885339)) (lf 31339638497305) (lf 123710025212065) (lf 3522875)) (node (lf 123708011454609) (lf 1614019) (lf 15638257833) (lf 3449251)))) (node (node (node (node (lf 1335429) (lf 11274616839) (lf 1335429) (lf 1335429)) (lf 29139809902597) (lf 12027736546106338197510) (lf 68726792429645)) (node (node (lf 1433759) (lf 11544100904) (lf 1433759) (lf 1433759)) (lf 1044931881915941000) (lf 14430134419) (lf 17181909208)) (node (node (lf 1237015) (lf 14362820666) (lf 1237015) (lf 1237015)) (lf 3691405347) (lf 68725987057749) (lf 3358995)) (node (node (lf 990879889489035404) (lf 138553901154406) (lf 990879889489035404) (lf 990879889489035404)) (lf 8389091357) (lf 1876069) (lf 3244363))) (node (node (node (lf 11074117765) (lf 1695879) (lf 11074117765) (lf 11074117765)) (lf 125905424130181) (lf 1695949) (lf 139104127590573)) (node (node (lf 11879587985) (lf 12081004596) (lf 11879587985) (lf 11879587985)) (lf 1062946280693907620) (lf 972894631594852500) (lf 8389501021)) (node (node (lf 7895918115861830975622) (lf 138551351017536) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12148162724) (lf 123709890863261) (lf 3457315)) (node (lf 12819095703) (lf 4228309023) (lf 1062977070778040516) (lf 3473761))) (node (node (node (lf 22541666164741) (lf 11543969816) (lf 22541666164741) (lf 22541666164741)) (lf 56628540203047) (lf 14027432133) (lf 15906513073)) (node (node (lf 46731190509587) (lf 102266661453876) (lf 46731190509587) (lf 46731190509587)) (lf 12819226795) (lf 123709622509781) (lf 1720439936224313406)) (node (node (lf 88520954912905) (lf 14227767375) (lf 88520954912905) (lf 88520954912905)) (lf 104465887019158) (lf 123710025162911) (lf 3424565)) (node (lf 106113677910173) (lf 141300197744817) (lf 1071984270166999206) (lf 3309933))) (node (node (node (lf 112711552966797) (lf 11544002588) (lf 112711552966797) (lf 112711552966797)) (lf 26940786647049) (lf 1827023) (lf 811059)) (node (node (lf 117110136283283) (lf 13087719478) (lf 117110136283283) (lf 117110136283283)) (lf 97318390276241) (lf 6376087635) (lf 3260675)) (node (node (lf 981886983952621714) (lf 126458065109076) (lf 981886983952621714) (lf 981886983952621714)) (lf 105015911211163) (lf 141302345474209) (lf 3350935)) (node (lf 8265006124671624741008) (lf 1613893) (lf 136904835899561) (lf 3391869)))) (node (node (node (node (lf 1335443) (lf 12080021511) (lf 1335443) (lf 1335443)) (lf 10773348921001831055364) (lf 5436383241) (lf 16980484331)) (node (node (lf 1187857) (lf 105564391079976) (lf 1187857) (lf 1187857)) (lf 102815948431523) (lf 51132995624981) (lf 1024123)) (node (node (lf 10256632915856606773254) (lf 16644522042) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 12550840499) (lf 68725718556749) (lf 3277079)) (node (lf 6375612447) (lf 8389042205) (lf 59930162274341) (lf 3277139))) (node (node (node (lf 13221798021) (lf 1753223) (lf 13221798021) (lf 13221798021)) (lf 125906229436549) (lf 1794255) (lf 7449960551)) (node (node (lf 82814444134824463330082835) (lf 1409091) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1433647) (lf 119311441649815) (lf 141304224653533)) (node (node (lf 31338296188949) (lf 14228676692) (lf 31338296188949) (lf 31338296188949)) (lf 12148048020) (lf 139103053717661) (lf 3408169)) (node (lf 53328528793625) (lf 106115691405471) (lf 1062977070777794724) (lf 3375461))) (node (node (node (lf 2751668233) (lf 105563317338136) (lf 2751668233) (lf 2751668233)) (lf 100617059377319) (lf 15906480325) (lf 1071986469257216176)) (node (node (lf 46731190542357) (lf 12080242740) (lf 46731190542357) (lf 46731190542357)) (lf 1450033) (lf 123709622509721) (lf 17249050849)) (node (node (lf 972865490711134344) (lf 15033172047) (lf 972865490711134344) (lf 972865490711134344)) (lf 35737953558581) (lf 53332690051153) (lf 3359031)) (node (lf 88521223381137) (lf 140750441922720) (lf 7047274597) (lf 3285391))) (node (node (node (lf 385041) (lf 105563585773596) (lf 385041) (lf 385041)) (lf 89464347826474012186542088) (lf 6510223377) (lf 2056403)) (node (node (lf 99516071190661) (lf 14362787894) (lf 99516071190661) (lf 99516071190661)) (lf 11879686289) (lf 16846135515) (lf 3391749)) (node (node (lf 88521223397525) (lf 15302574180) (lf 88521223397525) (lf 88521223397525)) (lf 138001260044443) (lf 9445746397715736690848) (lf 3506497)) (node (lf 87650737709102135901454371) (lf 5704818693) (lf 7449976939) (lf 3506557)))) (node (node (node (node (lf 1089541) (lf 12482723847) (lf 1089541) (lf 1089541)) (lf 99517413499043) (lf 12101532535098593296392) (lf 139104127639725)) (node (node (lf 3288604689) (lf 13892911144) (lf 3288604689) (lf 3288604689)) (lf 97318390292645) (lf 12544200349672429731860) (lf 1007675)) (node (node (lf 100615985504407) (lf 12885549120) (lf 100615985504407) (lf 100615985504407)) (lf 12282388643) (lf 123709890977949) (lf 3424537)) (node (lf 86441664369572614550798358) (lf 35738356211759) (lf 13134568224772871192612) (lf 3473749))) (node (node (node (lf 188423) (lf 15301927012) (lf 188423) (lf 188423)) (lf 8412526037914533249156) (lf 1925339) (lf 16040943847)) (node (node (lf 14161191059) (lf 14228488276) (lf 14161191059) (lf 14161191059)) (lf 4228243499) (lf 972895731106496662) (lf 139105000063196)) (node (node (lf 84628054252200188107210772) (lf 15033983072) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 93696104730989123407855638) (lf 9298167940976811344028) (lf 3522857)) (node (lf 53328528777241) (lf 105015911309471) (lf 108203214755541699262988326) (lf 3506533))) (node (node (node (lf 92919001391241) (lf 116558433779736) (lf 92919001391241) (lf 92919001391241)) (lf 6715398561535624495238) (lf 15906480269) (lf 1007735)) (node (node (lf 46732801187861) (lf 123157382692916) (lf 46732801187861) (lf 46732801187861)) (lf 1369129474381430800) (lf 136903762026649) (lf 17249018049)) (node (node (lf 10404369013426501156891) (lf 15436734566) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 35737953558553) (lf 12986944728738600517712) (lf 3506487)) (node (lf 123708011454621) (lf 565315) (lf 15638257893) (lf 3391859))) (node (node (node (lf 647215) (lf 13892812828) (lf 647215) (lf 647215)) (lf 128104447402149) (lf 1728595) (lf 1728691)) (node (node (lf 117108525670533) (lf 16644489270) (lf 117108525670533) (lf 117108525670533)) (lf 12953460881) (lf 14967070875) (lf 3522821)) (node (node (lf 121506572230797) (lf 125359358771296) (lf 121506572230797) (lf 121506572230797)) (lf 1126004372998013082) (lf 7181475939) (lf 3342663)) (node (lf 15235063971) (lf 125908377247941) (lf 15906726115) (lf 3408255))))))
set_option maxRecDepth 524288 in
private def p2478513 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2d46238846d0ba529b61a7834d023e29b25a7c25706992d3631a86c8969706bc04a4b4989ea13cc25d4b4787760ee404a4b4585f228e25a1c47108d6196a2a2c43f0a7514fe2a284330a7d2d0608784bc967f208404a4b3d821e151c25e4b3b8b0616143214b3984320a5c1564b37852e081259ac16503112cce3f986b096631a5c3654b2f80d6075c0c746e78fd21b9c0044b2d85720cf23cdc7f107de1e6c24e4b2b82220502594c4bf098212342a84b2785da0f520a7c0ab004e053c0304b2589aa12f2591c45d00e1287e2f88a1e89d312c4259848709d11e563ca842c96430c5c19a49d58992036c28781450e9b27543a64b1f8a6e12b251ec351069e0b4c51e4b1d869609f41994b1b8d4e090258cc67f06692c5e199867f095d2c563d685649627143c24f4b118cd2127a587c11302221bb2586c21116170c141964add87ea2b723a6c74d0f362c261968a3b8ce2127a39dca3b0e752c1e3708b0589aa1a3a581c6df13592b161e987f585e60b8c04a47bd8d621fd43de4725899a2b1238fc7e70e3d1c0638087248e0b1c140404b0181f60cc257fc10106612bf603782b28df71bec39d4afb8c662ada57cc25906992bde36a868c936719e400b80b913660d44169834e95eb19e419747398fce1ce2579c23306692bc622c85b495df177c2d84aed81ae2b12575c6d113592ba613d89ab879a26ac39c4ae78cf20cc2572c12906a11e3e3c7842c945f28bc5664ae38e761f6c3904ae193aa1e6a56fca370e6d2b762be859895b719dc56cc123097d2b5e26481c7027d2b5626c869095a7037c568c51115992b3e2ce866d09412b3626383f509492b2e26c868e958b06fc5624ac987de1292563c4cb158b015c0a24ac389c21a3a560c6d50d812afe091834e8bc7178c2d84abd81b6128255dc14905092ae6129834c8f230ffc2da46f1885a1bc43c84ab780de0ad21d4c24707520cf2391c7b30e45268e33a858513461ae255ac9ab0e3d2ace14c82b295630c541a849d183a62742557c12306a12ab6343824906792aae2ec824904e529d612485db04ed07c60f886bb08aa29d2554c5eb154f1b7c3464241863a0ecc1be423b8476003c120476d8e121f5c3b64aa5815e0252551c11f01290ba61748094954303e42574a9f85fe0bac04a4a738fd61ba20f8c6c10d7a185c3138a7283d707ac04281f08133026c04c83cc8d9f17dc2fc859889ff06b427f85508d9b1b3c32f86cc953b199433586ca9537239410889888f3b1f9c3ce4a998d0a0eac19f4a9785c20a1254ac6d714612a4e54580951523058c1df837c95170a545454a8f8cea1afa546c78d08592a2e1de837a95130c541984a878c4224a2542c29707012a0e07a8a818a6e121c2564a7f863a0efc1a746f58e3210b437a8794876f0ed41db4a5f83420df41c081a514bd29f6170809494f7095c53cc3bd069529de0ec815094eb1a84539c6a3088129c61c288b294df0ecc1a74a6d84ae0252535c9d3094129a61c9886a94cf0a5c1574a658726232a531c2f104520a3a530c3250646007252fc2cf012929762c185ae94b71b7c3494a59843e0cd252bc21f065d2956305865694a718842d84a518c16141435c4a4f85e218a432e4a4d844a292e178828e8efb1f5c3be4a49844a0cba3fac7db0fe9291e1768225051d2916129831f06a126a619689a90b390ede1db809494871ef43ed879e9483095c1dc8352947f0b2c51ec1a5012928ee37d875094730b9c04a4a378fe21ee251ac21b065d28ce18c832e946318a435d47278fd61c9a517c56513e727cc3cd4a2d8636039c1984a2b85e20bec45a4a2985da08941424a278d4a289631786ba8e831fac3a04a238cf21afa510c317065d287e3688692926f24dc00e4a1d9066254404a47bb8fce1eea483c9071042007250dc2fb0519286646888e70daa239250bc5e10d1528563638a138ff61ea2508c5b508aa1b02507c31b066128364da8734941713443474a09827e1d5e3ab87fd0e35281e040842d0e0a1fac3c64a05887e1502501c34d06a206bc0974a018a5612b24ffc5eb0d1527f635289fb8a6e1af24fcc529095927de2f0868c8f631ecc3d845ad8d1216b425749f589be1a423f7c7ef13e71fc43d549f1890e12fa4f7c31b01de0cc24f6c67d065d1f1e3f387c68ec31c043b049eb8a22070c2b049e98baa1a423fdc7fd0ff5279e1b483cc93cb0c541a749e38d4a1a024f0c8010eb71f9c3ad49df89a21a424eec4890d01276e12485bc8153189417b82b5015219723aac7010ea9276624384ba93af1d344eac7f10e39274e37e875293a3078c04a47dd8fba19ca4e7c2070b6127360808334939701ac15a49c98efe1c3604086f50e19271e0358094938b14542b049c18bd627024e1c625046616c24e0c6250b611e8606383308dfb1bf43d049bf856a0ac40fd829c937b1fc43f749bb89be1a3a4dcc7b70f871ff43e149b78ee226d63fe87569367007413089b181720d424d7c00d002e08f24d6c5f10d1926ae3f387748ddb002404086e90fd61c12375c0090dda1baa4d4c751134f1f6c3de47798e021de24d2c7f10f35268e28e852d0881268606383348e9f002421686eb0fca1e3a37cc6f90e9d267e3ab833e933b1fc43a6499b86de0ac24ccc5e704b20a324cbc913121a0fd424e443d887a00724cac35711c9264e1ab835f10a1) (ReplayFast.packedGroup 6 0xcba3f4c6bd0d461b04319861f1242024400d87e8976724cc42b4b9590ba2e52039c073122e0e1403988c900e626444728b99922e2e645c18b9106620cdc0c7867905561afa5c8c0fd01d61f6a039c07317222ec61c28918975f13543454b91870a1b4453885fb92162e42039c0731232239c5d788ca85831a7c364836d058217ec04087d90c792ebe5d7838711192ebe5d780c301d62e0c3f040c383120cc406183190fc101ce5d68072972302445c84baf80da03f40c74b9581222e525d6c6d102dd2e9e18d80eb06612e1e02b827082df18a436040918d7a1b0435086a30c660042039c073127e22bc07e818f005e0cda039cb87174e10bc0448091086e2364039818f031603ac0b74bab8da22ea62f2868c974f1b4435e86c10d421a8c3138ba58032006c3c44ba3936a2ab24d0c20713412e863fd86c8973f1af436086a10d4618cc52f4b9d87561a141868361153226cc19e4b9b922e2e661c3888a972f0e1c4254b958d7a1b0435086a30c662e4e00d80190fbd2e4635e86c10d421a8c3198b8f803600644834b8d803600643d24b8b870e22025c4c6bd0d821a8435186330dcf006c3734b879192232c49f8933116926ce12389b296ef240c4998918962b2614546c4d512f9297e00d80190fb5272636a86d3124d26ce1228b0e929b1c7c58a494988ca2724207494586ba0d7c426493f927e21ba4a1c5b30b62115c204493f870e22ca49dc6d1126f179434549338daa1b0457b864d07b524c6342833c826306a40608130923b01ac15648ef8cee12b246ac93d12ae20e4376478587ba1e1437648b987660f4c3fa811f1709226e14b8b770035140e354850290f716143404859864a0c8c21d483f82ce1aa4120482b86120c2c375482990522dc41588459096120a622d8457096112160b183bf06f10b8e17182f3104d05a62a487950de2121437985810fb90466192848b023205a40624827876e02540b1837882d713e4354816b102b0c8c1c0480d8cfe12c23fec305067d1cc6182833c82d71aa421d816b064a0e020b5c16b08751b9e00c87e2842f1b9c37587310f1e183c10b47f185620ab430c86250036004411f47eb92420a640088921052e0a643f4c0190f991f9e00989b28fcb022c52f401d907600723f0c8490fc11f7e40487de8fb721143ed47d7903a1f5a3e6c8250f991f2640c87c88fc720cc49b47b3906e1eca3d3c8410f4d1e9640687a48f2f20fc3cb479390221e4a3c4c8150f11110641784408f0b20b43c2476f80761dba1f4c04b07d10f7641483dc882311b4208441388da104a3c3c82f0f0d103e23283e1081d110641584408037006c22040118022110200cc0190881007649f801c8fc3253400e47df90b200723edc94900391f5e477801c8f9b247400e47c991aa00723d9c93b00391e9e4a2801c8f4b21ec00e4797928600723c9c89b00391e2645c801c8f0f24cc00e4785926200723b7c827003910ee21d801c87d30fa400e43dd87ba00721f5c3eb003910c6218801c87cf0f9c00e43ed87da0072379c76f0de51dae3b7876a8e931dbc3a447198ede1c62216c7a7085902063d3808080131f5c00447158fca1c523bdc7eb15191ba63f586e88dff1fa437f419f8ef6067a012c77b00491cfe3bd873e8e0f1f9c38347658fce1e12381c7f10e051bbe3f886ee8e5f1fc43b2472b8f661e220fbc7db03ed1c3e3ed87c88e171f6c3c345fd8ffa17f2278c7fd09e102de3fe80b68ce71f8c33947078fc219ca381c7df0ce517f63e685fc89e31e9427844858f2e1212216c793085907de39781f6833f1cac0cf40b78e1e02da040c70b01011bfe38180808def1c1c04040258dfe0092377c6f70049002637780088de71bcc0044a61887629824d9c01913652c3e01f8b0e95270c74549478d88d21e32576c4c715d907c61f381f094bf024452f49a387da268a5c2c31d069d2ace30f8ab295170c745454a7b863a29ea52cc31914b12a661868a9894c717b4531425180820942242c3e3090918f6234863c881f010c2074117807e045a08ac03f02292cee2388b3a97070c6452b440987ce1022031c04500c50186022806088fb11ac23e412f808e04ba098c047026104b6023812c84c30124130425f8092097a131c04904c51546237855089270fac249440787ce101a205c3e70815154e237855288230fa4208464388e2190a209c3e90825053e022814e89ff11bc27f4b818afa16f2539c7170e131c24040476d801229cc38943b18eda0ec2374c6e900112dfe02d828496fb092413b47678ef61d9a3b1c7fd0ec528fe0578a3e96f704a41a747dd8ffa1f72172c2f705ca02525bcc29706f52dde353837a8f1b10b431e878d0fd61f4a5bac4bd0cf6173a5b9c12b069d2dc622d845d05612dbe09184c086972cfc04a831d008e01241a54b3f92162cfa5b6c31d0d4e0a641bd4b6b909a08444324b6988a2116c32c4b678c4a16da5b2c397071a21d23dcc7f10f7216825b1c6c90d6218d4305865896c30fd4396c4990939072e04081cb0e061fa43964b5f845216da5aec087010a0f124cfc7fd133d1db63b680808e131f5c384437f8d62081c30582b486f30dfc33c837896b7182c3584b59860a2ab2530c4f916ae061c0368a6096af13dc27c837c96ab18ac32c454382e2150a39dcaab0e760cb224cc66d093216725a9c11d0979)) (q (ReplayFast.packedGroup 6 0x329644480fd1919328e43980fd0fad32860758334992313242878c910d61327e18a8332993b1c2c3cf4c9b86c20da44754c9986360c643ed4c978a1e1ac43f9879d0f76325a5f1c31517b20cc4019821f17c5325e18a8bd90662081c063859b0cda2c4a64acb4707ad324e2648b1299231fcc3ce84a4991f197432982eb0c85323644480eb0f4d322e2c189c29913151c598419d832606742b04c878fa618f2642c5151101320e07e80eb0fc531d615c8c7499030b1415e827298ff0af43c643a9861a0ea263ec78f0b021baa63dc80b10f2281a627c32f066e0c6c18c8c4e98f328dc4d283fd04262b3a63bc389071a234263ac0810f9f1d1c16f46118c2210b43e74c7389021272638c1b70226050a637c3d316e61fd2636c88501d603f400e4c6b862a2a2419782370466088c3c480eb10dd31a623184670abd319e18d87d698a70f8c1ef849c9593160462946af8c161abc56485b4986f302c61b8a06907b256c4a0883d140d30961ed8c2507ad319619e89b3067d318e2c385b498c3013c109827a98bf259c00d801100321f8262ec5470d951b9e4a886e697271a8c350885d00222e4a5e0c6211781316e3138bb697832574313801b00222f0262cc6211189315e35086a3177131561d783ad0e09314e105859a98a303ac627c0fd120d2e4e42e86a10d462e4a626c20704e5312e139802104f1312607580fd0fbd311e15e86c8988b141c2b04c43807e00f40a14447888e11142524c4187d60fb43404c3f88c6119c2b14c3d8896129261dcaad058130e624087dc986f0f8c1ef84a0986b1c8c0a24c338c5e1afa278c4810a0e1524278476d89061db408b4197832a065c3654c3188d2119c3634c2f87c60f943ee4a8f951e16d2061c073115a030c455436d913e0db260ecb051145030e44a8c1d113e1b0435e86a10d46223c04886330185307636a8897070a22441c38c1c985b2a643ab8ad6983b21b44478b83183a0c6c3c98c2b81fa30a61188336983b0cbc19882311839309e368868d0bd60c543608bd90d7a0cc431486170c4e1a8c019801b0479308e18a838717b20cc4447886d006603ac5c18792983b03ac3c9436d8022030e00d80190f2501ce039836d120225cc4358919132230744738c231092259c06186df0d1a2aa434785d50bca262c262898f17ba0fd402b857d0b3a1f043df87010e561bf421084a512fa13544c2855d027a043c4f283db184b0eec54f4c1d98321b7c60e4c23925e308618a838717b20cc4465888d183f08c410f80eb0fc1307642489671822232a60cc385125d300e1cd83d286db300c48b836d1831306e341898c98332e7c47286d9070a24b260bc38b11152e662408507093d0db65cf836d1732232260ac6a10c361afa373c0110dcd304e2ce87c10f7e1d5437e832d0ce22af2608c3db07ae0eec3fa4bb792422eda607c92709aa24925c6c0111719303631786c0981700fc01e814097cf2f9c25f4c098e1e1d42603c54b022d30161d283a70ded300e3688bf697f7035c2888bfb15d9300651b878297ff13544938511159a0fd45fec79f134e16725fdc71d17f326945664bf78d821af43508bf58d462f1e3148bc697e71af430b86270d462faa5f8c62d0c362ee646c8bb897df0d341a881af17db02e40974beb91e6006c00880190fad2fa616981f904c12f9e0958be58aa212ea5f1c0eb0f992f8626480d70a22127a5efc2d304c12f761038bd897b7160c2f085b097b30c541974bd784660cba5eac0d101c21d3a5e9c5eb0d192f461fa859c979712743798b778a0e14343ca457388ee11d45df42a9840e0cba039c073055225cc497886b123226445bb857317952f36124857d0b7d2a3615e8b0e8ae7036c186836112ca252c342869f075615cc4c284c9151a2ab419e898f048617945e687a30f82201c36486350b9e160c4c58211179f17741fa8ace979b0c341b087010eaa2ecc196820f17392a3634f87590eb62674400832d0d92232c108863505ea262c31285eb0ca915ce1d5869f0d0a0c341b08a8d0ae6151c36588070ec21d54556832d131e084450b898a9797239c061891907561a7c342892f061a0d844b2894b108e2f0c4c284c917961d643af875b134a1c8c4008bb30d961b243468aa90bca262c4c7863b0c6e2b342868bbe97970d845568ba9131d2f0e546868e96ef264436f892e8187031c06b8337111a030c017818e855301cc1548b77122d2e3e0088b8e855301cc154836d173d297e0088a5e8e87258c3a14b9f92c623243a1c091173d0db636c892c8523020438487430e520a440ae836c977f15242a58a069767014c0e28144855301cc5d982a907562efa05bc483022202da5dfc6d117862efa5e2c93b13012f0e5e18b89917e25440488b8897871a7c3428361061a036c5e18bc50e961d4c4da87fb0e461bf455687310d961b2412186351182231c49d85e509aa173c56388c30b0615645e4cacd11892f1e45e862717492f1606d832d117a084436086bd118a1a84351862d174b00445d24bc38c522b025e0c0190f2d2efe36887e98fd222d25dec483093d0aa649982a89777236436086bd0c2e189c3518bb98036006400887c885530aa445a4bb78036006400887cc976b1b5445a42a98552234450c88d915821af4048861f0c661a8c00d80190f910aa636886c10d7a19e43f483db0552) (ReplayFast.packedGroup 6 0x300420c4a5b8be2296a69fc5f10d2534ee2f7869099fb17c43484cdd8d0e092453a84150b7d332642a890f09b234fa661c5eb0d2124ce2f0869090431b744ff45a79a761a3c2d38cc31206332469d8821119e2f4c489868d0bca24542be85d50d1e168c48c890f09a224341fa89330a1e2b343cf89a719b9330e69d868f19fa34ec34785a71a7620844678bd312261a341fa85e5122a15f42ea868f19861e8c3e08d430b3a031c1038c9e998720844678d3b135a22543808cb51985332666489109a5707740e78b471a5525364a68144921717bc34648219a76168c48c890b104233145b2890311660bd460883d503ba2d1a6a1c4c50b462464252890f0a1e13544884d4187ea342a69fcd3b0d1d27160df89c49a7b17a42e94cc3998621d269dc5a312321b7c69cccc51205327664e8420945f28bc3d54d3789aa1a423f7c6b10fde157a69ac5e50d2134ce16983c09a63168c66289189a23015c1828687049229d4688820f04122c3a664c6e1199134be18f825b06a918161788d2f0cae0abc12b82590c0a190a697c2f1050d192e35e864b0d7d34b610383349a571fd41ea4d298d7e19d42d84a0994121ff2693c4bf097606c405c812c969b1fec5a64d25898212fc594867f03662dca691c0fb151134861e0834e9a3f12dc2e849f393e6127268bc69b1a2d347620c85bb0f861e0268dc7af0831346624384aa9a2f1a745034d1581e60cc22d1c6d10b4534262c486809a0f03e4257802b02a91ee634e86c68b47342448887b910aa341c48684c90d1a26b42ea85eb112a244c1fa8d0b119e168c4594b8f8d1a26b42f58d168b4718a4683890d0b46240c3dc88551a2a342448886bb171e19e443a832f135a08cc68bc89517f6244a68ac369135a2252683ca0b121d167e336859e97ab141c2868bd48b4f169c42a4cfd99fa243267cc5e90d19314635185210d7917ee2fd88b2984f17543464a2f934a127a4f3c1c713cd1ee634785a789b2243a2d1c90f0daa168c56588548b471b543dc8a0b0b46182c51785a695ef2bd435d45a782662bdc36a889506c20d9c47488cf17b22a2435d8b8f006604142f287e68b471b543dc8a0b121a04cc57b85a3184e244c2f7889506c20d9c47488cf18a2169c33b86ba984f309c57b45a38daa1ee4505890d15ee168c4898c278be23424488890b112a0d841b388e9119e24cc5ec820719da141461345a38bde33e42d188950d4612341b083670d0223a418a88ce8f732bdc3dc8c958be222525c7c90b0d821aec29285391a0d043606b810c945f17c457b410d837e14445174107820e00340864a3994d632545a381cf14720f52535c1dd05f20f6a499c0c701b62a2446747b98daa1ee4474868f09a2243449980db1a32233a499c6d50d1e131457b85d5126621d45c7891307ea29ac4678cc3998622ca5c7cb8f0d7a1b043518cf8971f242c292853919f22e3c67dc6a10d7531465ec8cfb04463142499caf71a1224cc48847b995ee1b5468489111a2e233c505890d0f7221d4499cbfb1a291ee668c8af70baa1b5462782071a3624cc36081b50c1616ac56389130e3a0fd43dc4d1b840e2bdc36a8d091222242c28285250a722e3c35086bb0c1616ac67689129a33031c198833706360c6448382311165345e68b80c701aa036c43a890d09a22a0268bcd0912222bdc2f289150baa24144848d13161a34562f589129a270c1426682490d0e015c688874b0ea61d444da87230df62ab45d98a7504f2082410782bb161d34461a087570281343e37e875e9a1b290c24e4d0b81b629aa684c6d31991341e3508b8e9a0b136c3474d038c421aec0f886750b5d26de55689b7079933ee198831b063233ec19b4d0197be279267fc27b15c6050a3d7c70b0f5d33e6485861b0c5a2e3a58bc333162e0c6c18c8cf899fb13444874cfb846e241a529c5ed14a533e620283e699ef0e4c1c488ce998b0e246624c2198420e144734cf592060e3c63b887719e72f8c45a4cf189a22762677cbb906c60db2676c3f50bba2b3452185a085fb0b3417e4ceb842a0cb2674cce70fc22de61918b7899cf0c940b2837c85fb080414d42e985fa0ba2672c30507460cfa671c225144133861128bd8982700cc0824a6f863a29ba535c3670422304c337866d14d60cb266fccdf17871b745e14c138422304a66fccdf19c217c44568369125e1b7c3474ce199c217c44564ce1930a17ac5fd898a99bf2614344851101ae17544d685e50bd622b44c7898b0afa2b341fa8bfb0f3e0d841b389a71202239c66ecbdd0b39336e3808ac6996732cc0d1812c99b312ac66bc4ad19ab00d42054cd3809e034c0a24cd18cd61b22551cb47069a0d3c12e8aa2999f0c7c19083e6999b0c3c18886e896ab0bdc23d8b54999703ec5904cc9960a243a663c71f0f5933161c98395119e22cc43a8c4f0462087c4838c51141d330e18a8bd90662087c6284cc1862a0cc45ec821f190532fe17a83d8991f1b7c65e44798b5e16c401b8409086a11e46474cbd85ea0f6a65dc23316cd32e61fa85dd0b3219b424e4cb78b0e270a65ac36901ae06f45634cb3898612ec0968689035e0f5a50aca150abd32c611982370446329a657c331066e0c6c18c8233046e1e22656c98119572c1c4bc45a7862a17845ec8a89046e169c08287e70d0132a64608b071185329e4378ba70f11))) (q (q (ReplayFast.packedGroup 6 0x1a5c4d686dd160617c430086351a7a04dc0068013002e0c8424781290826130c2a384ff0d9603143318683018e36bc17c8a2f191904de2f886010c6a34f42348dc70d2e277c4d68b031aea1a0c31d86370d9604dc18f82531326246400a813b05d20a1c10c8b1b115d04de28784cb0d2e1b7436885f11b4636546f68365038e234c40b8573026e159411787ab137a1ac430588af0b6e00ac5314ded8996246c4118a2b116a15cc1138137051e00ac5b34da39b4636ac51586029b470c546e98da31bd710f4620843b0d56338c3c44d759b8e26b458185f11b5e0be46f58919862a2462300cdc70d2e26b458185f10d9a1b242a386830c0234f46d782f910820c542098d711bd6246610d82531aea24626f5c7a71b4708ac6e14d71891e04a42614603845637b2300c6830be219246d18d7105f20c546f5825704a6190c30186010d02123c3d38ddb1bdb327c013828e9bd70c54143828d06a200a410d81290f4d35c63418deb0be209644cc8287005235c457287c9043222ba6b8c259062a1a441a88129096e35c26f5c5f1064e0d9417c82591a7a33d43248b1b063a0a1c113821906a204a46d54ddf8bae15f45e84d3d9a7a1a426eec4770392159259dcb3b0b5d371e4d686d110d6371c4288b030726215a6eac1650319371e4d686d110d62c0c6ee88569b2308ac0818c9e9b1f134443043f387e60fe43a7491992320a2a4c9c351035e0d32404cdd5101104ee6c8885c8273363c4c98856826f36646e38db305f2209c1fa850f0bae04dc2b287ab0f5a26943b28acd0272108209bc3f5027604dc6ef4de989fe130a6f3c6970d8d379632a865b08a602c423e4de3910e03f46df4de191f20d7c4934ddf993a2b326e0c4351b8137766628ce3109d2c662458b191bb7086c11583ea9bb314d429180109baf12bc2568455081536666cc88e69bab004c00580151b29374e023804906a137461c7887699430c6c6504dcf92020d7c4974dcd934216726e5c28700520a326e4c2ef00b6089c1474ab9863e2ae26d9c8df06ca249a6d0c3ef134a2af26c5c25906a12c6e1b288b4818303046c548279b42236a17cc8e306ca24aa0d4c31d07660d3c1a6825704a636cc17682f9012a209c0d48b1b0535371e47083651251371634183a50c761b22517c1c30a2228ba6e1ca21198928d618c8a349b7703f46dd4dc1887e14f26dfc79701d6221a6dec6a5171936e64398ba71b720c643eb8ca31b7708ac19b4db990e62e9c19783310436328a6dbc6d1130936d636889729b67313c1e94db18dbe1b444974daf8dbe24aa6d6c7ff137a1ac26d5c6df0f9936a625684ab01de0f9a6d3c9c91309369630382cf0535368e0228049051936861b289229b3f0ecc1ea4c558d0a3154382854b0d9528be51785609327264c4294d9d8dbe249a6cdc6df124532160758c849b330d944974d97924a0d9446e4d9191b20d944904d8f9b1e36444754d8f86ca363a6cac7c906ca1f326c9c6df12493646468835b10ad363e4c988cc83e318840f886bb0cea16d26c6c1c706d235a26c5c1a9025d27e626789f89b130c7c6c3c25b06a136160a9802702ad360e2e284129b03360444b8365109936061b1836710ad35fe6be889706ae224a6bec36306b223aa6bdc31f07d135e6431896b1aef22944bf8d41899617746a04d75850e02b41454411809610422e3ccf904b217a42e38d710c920a326b9c397072224ba572c32115c934f612c85e91a7a173c25b867d06a135c602282590bd22d4469e85d10cea19f42c58351069a31040d782d500b602525c6c31706f921fe43f8b8c9adf27cc2af4d6d8bd21a42552c9630c3618b452f41a183422a926b5c9630c4e185c52f4d6980ae13340a24d678d4a1aa462f4af1859e0b4c102445f88be2bc26b2c2231465358e58886b08197084418580cb06593586250866d0b31142628485490ac131f62bf8c7c9abf0be41738b47012a357608f83529ab7048c26989f09ab305640d181549aaf08343754d398bbe2972645c5df191534c629c86270d7d344e15a82ad0c320a72627c1dd189d332617d8286922f02a448b4c9585e22ada627c1cf01292e3e55682490cde16f251dc9b5134a28ec19f49198666009c030491387ea32422d3c2d70519168e24384d1095902a62d189191a7202a444a85a705da22ca2d3c6df07aa0f6c0d280a9112a332409985a7078a021c1698913050e0a34014806096cb1b7c1ed491381523252376c247048a1bb2482c1b1025902a669889030152245440fc6df175102a669889030dbe1a3c2d388e90492176c48784d109aa244440f88cf060a02a240fc90d1a62240c36f8cc900ae169c474836115522e3c40f88750e6e09dc1038c4e8153169c4748cc906c2176c48784d51222134448684c51a62240c36f85a3123224144848d4101b6244c68985eb065a2d9410388b305ea18940548ab708fa19726aac3190636241a6a9c1c71aa3132428785609a9f33343824a138d96284c2b04d4d890e134467889f11a4e06c4256899789e6154240fc5a31232243428789130bba3324265881f120a24244d28a37159a265c65c80d9019a120424c860f1a971834105874e9a9304045004d47818e05121d0c0cd01b21ba21cfc3a1073e0d843b0873f04ee09e4109820b05b62c3c3828ccd0681351607a84b29a8717a456a4c018b32) (ReplayFast.packedGroup 6 0xc5c70086c78632319a30ac6cb058e1b1a09dc1c500a6050a056ce09116202b46ff813b1c2a2d9417a8cbf0c2a0e344744615903a23cc1db806b030e266c27c845b17d511e626c88f6815b04ec70a8dff11ea23fc70788930d5a2d944798435087e14ec23c85eb11f6350442984e102a602b40ac4479886a1ab421f853b11fe18544298e0f112623d46a088fb0b0a2ebc23c84110c7e173230ac4e10d2511e630a84789c13385409d8dff1c122074479838d11d222c417a8cbf0c320a646fc83b6827738546ff81df0d5a04ec21a843f0a7623dc50588fe827737fc40e88f3189e073c54f81df11f2076442981b50a0a382447a84c901b623fc70b860b1ac61c743d5856508e604ec70c865a8277036c2f8889302762b1a6b1c9a5137a358a70bc1df103a23cc62781cf153e077470b8e1908fa196270cc2d507a9385e40e88f3189e073c54f84510cb20b445b888b09c2b1b7c47f4e13898a1a3a708c9a51611383e17d83da96cb2d944584e0d8b6a11542044e0b960a23da6ffcdff1201205635388149bff1b6429285391bfe33ec5f54e098a6a148c5f54dff88b637fa703cc8f11fd2d9617a818316ca23fa702c6a91c07059c1be4e019c022404007800d02e223a41c688b1119a08c465183369c031b6470086270c2e2fac3518e029c031b6436088270a4a2fac3508e009c07149435e4e018db21af435d8d311bff149430b8bea9697185c35d40ad808a0f6c1eb82cb015a2d2a5a9c48f16a537f63848717022d37ee1d188fa896f179412d81ff0ba20c7c00b84b710be0d440918410896f04cc1a88a03096e1a426fcc06b05611aae4c9834d040a0b3c1e0420f988210f421d86aa8413083c10486ea8c47188c30a8c5e9bef2e9c51a8dbb0fc137d610f82310fc137ce2be8685049217642df87cb0f8e1d844008df1953a2ab259bc3230b16086459b4dd9895a37646eb475782861d5c1a149ab935609e21cfc2490d0e015c1cf8dee93b3121c4ec8d270362375c006812c94130d64108857d060a1a1c12483410eb21d7451b86fb0e1e28242ce4c098bb23022672c68519c930262be868704922c3460485be9bdf092434380570ec21cfc556834314ea09e4187821305b60b645874dcd8f461f046e684a09aeb18ac30c8c5e9a7b059c0c64d118532186431f8608985f13846ba450382ce140a3b6c05f02a105a6617816887c70f8c3b64cdd8bd234f205bc0cd016d27e624389f882d3119c0b44c7b86c2344223cc6e308f131961b08c649413176c66e43f387be0fca2b9c4670ae50d6e1ad8a088ddb01043764b8f8d0e2e3a4dbc35d136d30b61af8c2c8f0b1dbc3c24bbf88ce2efa086c4cb02191db601f876c90fb21f463d489b8646226a51ecdd31479032e1b380ca992b18ac64a4b0d86b22c3205bc311016d1f9e00687e696ff0bbc5bf4add8bae2b726f6c13300c12bbe2c18aee99eb331467a44f18d3a13c2610c3891841252602189488fcb02143f24d9d8dba36722d2c5a5115534e63108d38990704046414c4981e6312262cc62918b137ae36c816e974b22f45d24a5f92c6297a08cc0e90231360e0248d829acf1a9c6b34d55862e3552209c04b0825080610082609b8f050c57182708ce71d843394db38da228c26d1c5570939366607b822b0665365e14c83809b2b187c35d4d91956a04fa6bac5f10dba1a4a6a9c775079934864b8848712f50a7e034800d006e00a414f82a506fa02cc230817b02d913ee0d984fb0aa1335619087da993b03fc3ed4c8d87660c741a64b7f844e2dfa642cdcb050e08643ed49dd80de26fa2d2c36711c913f667884fd09e62f9a27ec9df09a2121c6788be7095613f42d28405199e27725e4c06905692d7e1cb88829407374c5014b1b968e2dcc04a4a4d863a095c1de834c92331a9435f4833993a1272413c5390d81202633f84ba8c0b1b5451c460399e22f9c21984f30b463354255460191ca0d6c47f43c987aa0f5c1738c4e82770d6c1b388928273035c5684061960626b43688dc700c204e46e78a350c0204ec18d8ba7065e0f241128395116918061158dbb07920e3c197831701510f26439835f10ed04ee3eb835f1b5501866e38b0300c2365c03089ad0dba17c4348891909ca364418a833101de1eca030cdc7135a1b7458185f113be01846da8d9b12d620cc4138697038e133418a89190c021f8c247812906a20d3c12c839b082625bc6b886830a8e13fc5098c85018901866e389ad0dba1b4458185f100c236dc6cc892f1092133448c8315038e18043f0848f02520d441a782590736104c4c78d710d06151c27f80c5018e03ac4468511142619a451740618be2371c581806107362ae4301813b101218141a783c902523652302c31d18ee02a21e4c39b069a2dcc12b80951b922c6c1e488d08c0701841cd8ab9135a279409483151ba61b446f5860184562f6217cc547142504de0d583c080c326b436e81371606371c6d988c30be2246418a8a4d05e208946718603050e007403082570252021469041379b8e132c34b8b030be2143c09b87ff100a26944de87b10d62182c17c88090c02234406d84a5159a2c6c1f78b5f1251180663b80a9063a143c2f88365038e354c2b28547115e11cc17886050cae089c10c8d95025235c41a885cb08250be62878315065e0cc41168225018e2f2209bcdc70996)) (q (ReplayFast.packedGroup 6 0x97c049808908d611c4368865906021f9c35d4a85887210dc217896313da17c4677889f06ba23cc18a836910ba0e5464b49ed92c62bc4542889e9053097c235847112c617ac32986df0da2259c49088290112097c235847112c617ac32b80930ca61b7c6be8301138608cc4f64d7d92c611c4235825f0bd6345632b82f11179325e68a887e98270c5c68a4bf984662c825a8c1c90e1929ae124833a94af089c01682b492b30c34703482f82022a223c3c21f04621e1a3decbd918262a2212fc96304be257431288bc84bf097c45e45718e3a28dc56e446f90ba13644aa446d8da21a3212fca6b04ca182c2368437012611c43148d750d2e11bc4af85e50b9a2d442c5825f154e248441485dd0cfa20bc5ec868d0d2208c419886dd098a0fb44ac80ef192e2542237c60b0d2e11b42378a5708d611bc56e87bd0f7625643f986dd0d6214142b884d512a92d364ac8b0512a91ef628787bd15b92d0e1ac8b588fcf19e45ec8231043e0cc43f3878695e325541b48ad510b9295e52b895094d710dc44f88bd0c5229ac6ba4a8592aa2b540304a6b92c617c41788a8511b208941978a6b050d2a164b182f10be22d0c36f8393124129ae236809308e219f418a83190b9a098a498c357060a0e8c4984a5799e2255248ec31102220d02414c39311b1205629c852500351cee36985310d7912164b382ab11950f2653583b707910dce4c98a4d01290aae1558219102a18ac57843438646295a155c32314ae086453e88e484330a5c10c80150556205424282e50e75086640a8015052e0aac10c82e30e75086640a8015052e0aac1a1891d147e0dcc10c88290566058c718437385560a5c562881506e6225c31582b3043e386248ec2970e750d0e1b98ac50d5a005414b82ab06f2058c41482e506860ab21b9c297002a24741b98b4d06f1247640a829705561cee31582b086e7205414b82ab06e618ac1594373802a28fc16b8815158a05f40078a85052e0aac7108207043e2cdc48e83730316061c282852f018e38bc5fc88d1125224ac47583050e752fe61c988e3119a236c4708aab17f21cda5a6c16305c9205600a800f150a0a5c155801b102a058c70d8015001e2a1430c801a9357071c02b89aa8687087c70f433b8686199419d4af185560a5c15981f9169929f66be8a7d064e2b141558297002a003c542891d0fe21a9c00d862b056607e45788e28840b0a5c242801505ca0c8c14b858b04b6081410f8a7d002a003c54282ab0fe138f61ac88fe9c772dc429d4d7d802a003c542829705c629f415582ad043e1fc23fcc0db0a1e132435887f90fe61d543ce8b08969b0a5c1558af105612cde6be88d106ba2332578c1ff0bca173c324868c958b0aac14b8015001e2a145788ac505660ac410381f903fe087c10c82d705c60b9448e8163090a1a5435283791202264447388ad125e0e6c51f8b370d0a061c4c780c70bca2c342e78b4d0e9538e63bc83cc9c6f1a3c71ac4d912f938c622d818a966f0d8c1d18b369c4f2cf43654e2381b621a259bcaab141a2d62578ce251ae92b1600a800f150a0a5c1558e2113161a94314891d043e0aca44dc39311d50aae00a800f150a01bc155889a94fb095459b4829802a2ce41778a7c82fb0a5c5788b79002a003c542889b0cee389c0be83231c4623944c88ac510520b8c7144ac582fa00541918e231c4e264414b837902c605dc5624e29872624b2562c8e507262b144964e2184423884159491d86460a5c1bd838103560aac00a800f150a0b9448e417d802a003c5428af111362de41918e2302fa0a5c1bc867702c638c47138e288f23088431887909c6738cc4be4e318fea20a40bb83d295e32bc400a82ab147e38c40d582e49c670e4c46e417d890e13440be4e2b9c560f32718c297002a003c542818b102a14d400d4e218c3a3882717c8df1c5b0e4c4934e2b838e29a44284af185560c8c7118297002a003c542891d923a1fc2155c297002a003c542832300de01ac00d83b70b1a205435381ab15260f0c57882d50556182248ec297002a003c542832304322ce448e806f0036163440a8af103560252714c97d138e2372713c015001e2a1435285370d7e3896319861f00351fc6158862b0fe1388e10f89cc9c4318c400d4e1f9122387644b8afd872622b24e3c393124905f614b8015001e2a141918e1d02fa08842c38af115fa0ffc00d861d102a0acc0d589c695fb161c11084ab0b6a14d430e801a82fb387414b8015001e2a146eb8afd095614d40be881500352bf614b8323002a003c205845708aa116457e82b103fe28fc0c583730d01387614b8015001e2a1444d83790a6a01bc0b184ab08ae386e17282b09c330e4c4484e1787262142208c4d90821385635d845b0d79288e51183349c0f0eac4984545886a1512700c3170661281621a8a049bff18bc35186be950b059c35488591509127e06d849e98f3036463c4bf3819a2ef23ebc7d7066123a61da83788faf1b1c11888b087a30cdc1978319194502b640e88f31bfe077470383b7015a2e9c70088b10fae1b1c52b40ad919a23cc6ff81dd103a381c1db88e907a202b470b8bf31c29385e3608e15871a2402704c405101937962f28de49c0f37fc40e88f3039e2a7c70a83d49bff381c4584cbf8a1e1292633c22306692d9630b86c0815b02b44668b650662) (ReplayFast.packedGroup 6 0x16a640f8917071a207c48b874306fe12544c885a907162d322d4c74312f61a0c4c6823b125a0dfc3c88983099e1b6c68c83ff139e16a435c8a8f8d421a8c52f47918d061d0c4c6858306fe125469088c906ce19943178c33182a1a8c52f83ff0f2212c454780c70066081c3ed832d01da1d4c44587230e49273e60a88c90c5e37fc52e83ff14bd207e3418743131a160c1bf84951a421a1447f831d0d021a9435386a91322297c40f8535107f0e5c445481f87fe160c2588397111603fc07687db0f2223223a1c37f04761a0c554892b124a17844ef46c5871a245a35bcd411251117e246850286ff02241bf823b06ce1a0c22f892b124a248c2f286c509aa249c6a089290d6e36c4681892e8d6f036c33186650d6d1b1606d83670cc6199449d892f1a8224a450b8d9d0d6f324c3d18755116a0cb4312820717b5117e1bf868308be207c1bf459b9a3e0d4222fc96f155235044c3437f86fe2322229c6d9173d0dfe229897106fe2644341898d064e166c1038a9b0b0618bc2da82b50062117c204459b811208ec496897106fe26442cd89830992036c34288ff12f60d9c09986630cca0cb43a986fd17c2127c55e888b0a0a0fbc35b89890c5e2a3c6198235044219e435287db00e604a40ee8a3c8d6f35044b8459b86fe264411d859b12591ad64c1859b91921b6c3a1852d0a3a297c3508d9488a708ec49682f511910dfe11d892d06ce0e341cb89171116232417a868511fe166c1d98b6d107e297c03780db0cc6197c33284531306324c3d1879d0eaa1fcc1bf832c88a702241d98b6d107e297c03782ab03be14bc0c7818b01761f6c0058033004e114a2cdc08907662db441f8a5f00de0aac282850f1306077c0c7818b0176058c3ed800b0066009c3fa8453855a0ad41bb845301662a4a11dc3930d8a08ec4c88985139e35e211dc6b50d8a1a0c11d86b713021b4c2cd8987181a231a2cdc6830d6e2b7c362898112f21b4c5d785d506ce19843328211065a1d444d3859b0c1627e435c4adf818e036c64b46b78d6e1b1449d8adf12ea136c4b48d411a7225da56fc4d509a225ac6a0897f0bc2297431788c28d6f1b141b386630cca0fbc49d84c515be1354268896b01b61adc55e4adf811213141b386630cca25d426d86d312d2036c55e8d410f4625dc3aa832d040e07c24fcc6a513270e1448b46ab95be167211dc6b50d8a0f1c13286850d060c9c4c1898d12f623fc70c8e0712e234844fc84ab04760c840948ae5097a27c41a7825d0b92153c4f183c0847700d43ed831f0b16096c340834d13261a8435186a50782297c35582cf0596115c1ff8459056208ea703c6b51c0d387e6a089889c370c7448b4e1992f61b144c186b5099e25c4703cd41131235f61c2891711921a9461946b58d8a1ad44e78d7d130614c46674d7d898a141436283670d06198c3328d7d130225d4268896b01b6127c35bcd410f4625fc3aa88c30b061ada6bec4d50a622c561c88882939f2c544c846b58d061ad44e78991131e0e44446852b12e63504499898a9af31b7434749cf8a621a0c4e78ccf8722222a4e7c93b0722222235ac5050d8a0d9c13286850d0604cc33186651302260c4c288f91afa0e44442853712d6350406d84cb093e1e8c35a897f0eaa230c33d86b78bc20cb431789ce8d6b25d45f3804b1af2285c2c185e10d6a1adc34085b114ba00dc6674d7d8a4a0e4444246c5899a1b124aac43f0a4226aa46ccc590c4a232a362c955040e084436288d8992f25e42d1896e91b31a0c1c28917072623644c788cb131618945774af18eea1c7c6c6496391b2263c465898b0bca2d9a362c955038e0d9c33185050722258c06d849f0f461e743bc87010f5a05142b0826f0d89258e1c9895504221a0c1c28963122d259e394815c92c72d344b386a715e234524aac683192e031c06d80d5070a245c1c98955169a259c3538d1512c614dc441888909a224ea68ac6a7131e232c677c5891a211b1636283cc992f0d9c33289fc93af275c1964b4d92e2222c29b899095e33164542c6d10d7528c6135814293fb0cb43a987231b1927b638a811692cf26ac4af896712e126ae4b9888d0a6a148c62f49678d4a257c4b1cdb5146222fa4afc5370a4214cc43f495592aa23cc352895d8da21af24aac9911192254635289218c521afa479c97d0b4625ca46cc6a518b21afa45ec715022e015c0a145a78e021de41a8834d021e0e6c0a183cd009a169a44fc31d06a121761c98391070a264444589fd122d20a62f8898c8fcf17a44fa47878da62c12329c6d50d7516b6369868e88e308ac12f446f89b234ea0bac06d031905ce0ba81730ac111ae0ec83d2887303cc544443781f6137c4fa8b170b5a088c11b842f89160faa12fc0f7066d024e07983368113258c238846b04be022449086df0cb20bd445e408992c6097c2358471011217c468a4089878e258c12f846b08e2227c3c389670da2194c2f2809311e6022434788d908de258c414895d04be1b4421b8439085e35044a8839110fe14dc360409392c61e1c4b386d1169a227c4b1847108d6097c3c389670da2194c2f2895f04920e8c32c82d70baa024c4aa868f09b226ac42e47878726236445e8437087210bc1ca8dc310fe2e9c3c34093878e258c21b8439085e27b42f885e5113e33bc1ae88f301122a144b3408992c6)))) (q (q (q (ReplayFast.packedGroup 6 0xe1405445d181aa35b472344119c9217a412c88611ada10442e885d30cfa0d4408d85c693b300ac204445f88be25ea4e3c661138d0816102892d13b22f461c9899093b3081449680d50efe21a24e3c5dd17a11dfe3568845064e0e441c2888b1192245c56286290d4a2a4c17b806b13960ac414c8e2f1afa2cbc078823e840b271c4ec8e4d09c23954341892b124a048c3bf84b916ae08140ed81531b0a03943e64e55938e276472a8e4c9a0f048c68389de9cab13843bf84b916ae0e4c0ed82ab12fa048c0a98d8501ca1f824ecc9c701aa275e3698b050b5a138443049c793ae27644e38e4c9ca72b2c72449c78efe1a0c18e82df1ca6271c4be4e5389b2048c55786931ca3171460c4e4d81aa29a24ecc9d70d1a1a3c4ec84d90bca39224ecc9d701aa215c1c883851096213c42a82ab0d4a0c7435e8e150d76149430f89d893af035472686d10bca03545348ad513ad29a653488569a0f121c6ad8d070b8a35ec5574e4f924a0e441c28883118202a407a8537165e1a9418e8dd3152539367238e4909b2392e09184131831392634189789c8f1a0c4334e3187fe297264eccd516f61f6a63bc0ed19392ec61938bb118ee0e4c4814bb1976224ba43ace3107220e1443a490f92fa0e344874e458026002c00a884907261f32721c923072625ca483c385120d39064918385121938fe292853917d538c6481838b10ed38be292853914bd372e33e82590ba2372c6bd4e298c5a386a712c257012938860c4818d0346029c0f74e1d891e1a026bdc3211af5386e008801900361eca70cc0190022006c00e4e07840e09da11cc01104710ffe20283ff0882006400d83e69bb3006400d80110f4d12ce29a84b29af31af470a852114bd357e12d8a0299ab0c7c66a4c5b8c2e316a695c047009612fa692cd41118934864c58d4112e5347e023804906a530966128be09a0725fc56e8980992f149430f836c992717742eb88a893b3006422080111881241624389d9097d205648284ba8113022440a43c981120f22155c08905550866044821894fb022453e42058112081263ac0891bb12d160448b4498df022471247f181121fc2562c089158905f6044817c834302240d04c4f8112357a0f8c08903e1181604486049637022458d4a39811228e2612c0891a5530660448d24982302246274aa381122a8a174c08905d130360448c2497c3022460840118112004200cc0890031024604480908feb02243fa42e381120b8a00dc089003522e604488b8968f02245a34a3f811228fa536c08914d90d2e044834a85cb02241724a3d811228f2594c08916512a7e0448a9e934702244d149d181122742549c08915250ede04483b6812b022404a42df85be263a324c6310c91226e44d8900975f13fc25e4b7f80de0ab45b88033031d2d5e53288b48eff245c67a8c18896703fc20084b28e8708d4324c4030b6d12e66b9888d072621da25bc08916ae0064008844118810dce35e8e150d761cec28e887f0c3e21ba0d4c0db06ca2b5a06ac685035223fc341898d01aa22ac12c837313220e4c1c684b71259117e1c289170d4a0e44464888b0a621afc30f863314be153422f43738d0a06a447f8683131a0354455825912f62b942f38373122e0e1449682fb190a23221b9c0d5035222ac341898d0bce1a1447f825912f60c741b983510cf612e42e84373811206a44bd868511fe1a0c4c680d511560964572831d0d4a374c1b986810b161f6c229cb7f11910dfe2558035095908ee290853314bd06a634281a906fe08ec480437f8d0a06a41bf423b83521a1434188fd01aa1d0c44941a981aa1a0c11d88a90352114c4c741a981121a0c1c98397071a24ac4448917063a374c0d444538d0608ec06a88a9105211b211dc23b01aa114c26a88a30dba33e2229c4530efe08ec67c86490b52245c1c2838d1b61192624a823b0266139225bcc8d122d114e3bf82590bd208ec67c845309a233745728649050e372c25b87e288a7114c3bf8cf913af364c4d4c39312f9225664686c48eff022422980d5114622b41c98397071a225c4368895111e0c7464683b31ba609746278c6e88a7114c3a1c5e908d919964c985a984b22b9466e85e9063a171c2cd44e9870a386a229c0d50bca1b445538897070a225435286bb0c52223a1bfc393072e23ac056887285bf0e4c495423b81aa1a0c11d88a910521a4211dc0d51ada179449d8aa71c39064e1c2889481ab0b7c22989a906fe03544c1852b107d035616f84530b5226a44c4832715361a1447f823b125a210c4b0837f099a064c06a838d1116245c46485230a6a0ecc5b68a5e85bf16a44d4898906fe08ec341897b092a34842ee8057064e2a6c421896106ce04cc3308743098a133c4c18193018e12c41f7859d0f821efc274873f0e5611dc13d8277083a0ae420782df0e921dfa0c9c5dd00ae0d9c332832d0ea61d4439186fb176605040a2827b04ee064c63a4453935216a41938a9b06fe125411d892d06ce19944c88453169a14a406a89d713052b7e06a89d793ae1c92274c6650f821efc3aa872b065a108406383ef09d11d0e330866509561d0c25649a986fe08ec34189a9139e134456f8daf0d1d2b7e34189cf09a21b7c49b49cf9b262ea44bc49a98d0624ac492881f8bca277a3c8c5890d4e34423a1c0c707de26a235cc38b122d) (ReplayFast.packedGroup 6 0x101c22b82b511812ff6103822f09b23af446e888312ee175c1fa8ad30afa2ff253dcb1511b90736271877f148a13640e6805d0f6507363bf84e3148a29ec76b84d902a23a0c0e68e2507820d1416582850f663a6611388c094f73b5c18e8a7b1db20efc6e980949d030ba41474d879dae361a271c4e3062a1dfc74c8e809dbb086c11587e29d1f086c11587b29d03138c3bf84e9082625ec18a8a451d2e3a047474edb81ce03dc3d944e389c624b26c3c1cd0129138e2718d869db33b5c53f8e249daf017c0eb815089c7138c768cbd111c93a061908e809c4b347c712835298bb11fc3348c5d0985138e274877f09c63b0447249078d92371431b8bbe8d87199c36185bc89c712542718123120e03940788cd506a2094c3ed4907892a138c20981231da219fc190831f063a130c4838a7109fe01740368151031a073475b4ed18246374c1a783511d063a0412982d302a2017402f890714fe02525f4c9e517d22ac2686c57d07ea34342ce477f8efe3b4476ac4d9062a0cc419780e701ee051c3d981f915613b4e1ca843911153b463bf84e912f60c540918ab1069e0b4c13081f9065d3b3e3d98b8311811dfe3bf8ecd925a3b2e26c89249d9313644ba4ec78da236cc31486a10d461b0429c8e188eff1dfc4728ec389b223723bfc77f1d853b1631282e505692f7e18e889f17be0d3a761cbd109b226a23bfc77f1d830e444458ebf89b2220a75ec97b09be25a2166c31d06f60d34100c2cd04013aee374854b0e092a1626c89688eff13a475d8385122e2a143bf4b2f8da22f4a542c31d1ba61a94460821915162a4c1308351028e2cbc29285391c36187c5424ebb89b21dfa0e5c6150ac2157c0cb80a18142072a75cc1cd030d3ade29285509d6b188435f4eb38c5e318a758c38710ea233a749ce93115d3abe118801c9d5b018c1994eab862a374c3528a891d53039c07b8c409d4f1ecc11888c09d4b03c43e449198c662462750c00b0f6503767508c32819f14444d28ad11d3a033c06e820b0dd53a8e37b8c0505b20f32750cd3908aa02925eac3f5146e26941088bd49d3f29944574afd95fa2242538ca71115d241e48387c897ab167474e8bcf0afe16045ea4e9d87ea28dc4d2872d15993a6e0dc85609a2333dc5d888e68327064c44840a59a721884204803715dd01661df86a5012a01640528d1118813a6608d81471d1f39fc19944e989d23a3c6c38315092a138c0918ab104b63a5c1984063810a06940a8802900c53a5e07380f70fb53a5635286ba9b0f361c4b84e8f862a0cc426c80e701ee051c558825b0f65361e269897a89d313a46c388dd1d1e2c544924e93872221ba748c09701293a3e46e89250ba6137c18e8dd3072625f4684cd0911813a0e0a58e829a131a9418e8d089d1b039407887e09a130aac5498d091d17039407887b29a1301ac0eb8b2f030e149429c81650926342470d4d8789d225ea688c165030d13a609184d911ca24b42748ccf01ca03c466a8d8689d31364472892d17a21364472892d09d23442744c92d070a2392033c1d700b2019c743c18f007214e42034a7984ba29e2688c4d911ca24b40918d11091e03141c2891702ca333a688c4d9024634446c3cd870fb5344626c88e5125a333c26c88c9024601b468888e49d0b19dc2468d6b0d7d3a0e0eb8a3c9a2334440c78b2f147934464968e2f0d421624688899294fb23241c8838514fa222a740c48f0252031427f8d709cff086c11587da9ca30ccc1158dd6975f0c842478129175e0312102ca35066208141974d098d423422540c10115012ca60948e5115c906b659484c1035a069c0c34d5f802e357a73ec0ef0206310273dc92506d2228a735c0d511b9306e0b280c4972b18cc15a4aa18022006c7354405880a2a82426c949083d035642680d518352dae12c8c4e840b00cc3ed40d5972a03544268869108a081434288ff12f6048c5b58be111912dae42281e1168e2dac0f081d10296025412e83529cf3115429d4a7d94fa245a739c405046a16d25cac20501aa2134434868511fe25ec7388917172a394e1c68990972b1b641024b6b908a0d3c1a98cd504ba36144e7c1e103a20252426c20501aa39cc4268e531c8d213606a89f7139e282c34784d509b2218c432885f172a21ac2878e590f3e269c67c884d16d6271a5cac0d513ee273c34784d910ca282c42f83f5098a198c67c884d16d6271c3df884f0dfa12742828b949cef1a1448049cf8b720f1c4e74e758d06263a739c6df040939c60918a6e9cdf2324315861914bd39b626c86929cd700643ef4e6982a60564090805f0129399e008801900361e5a732c86d192f325c4474e638a1e2cca730c1d702a2397e0788e5d81ca1f6a251c6630cc2166452184a28ba321141a883530ba233526a2c5371a89396e04381ec95ab131c4b44205840a2b5434288fe9cb3198c1fa84c709392b5656a8e578d061a1447e4e558d0a23aa56ac5e501aa104456a8d438d0a23da208c68510a5081606a8205082221a44968683131a25ec12c8123113e264a2e8c05d1b0a055451f80330509104606a841110ae1a0c4958d431249104620885d11caa13846b681230d221a3c2098ad9098219fc2b48aaf0506055a72ac4e11ada3922208c0d50822174426c81231832393634886658bd2104a2e8c0d50822391c33285d08ba7)) (q (ReplayFast.packedGroup 6 0x8f22aec55d1c67134c26f897a9be324844644bcb9d6a305433b86a307fe12c2205c031081515762ae8ec9130615762ae84d9124a13645e58e331bd303cc4be8da386620c5c6624bcb89b2368c0798bca9b4723746d186a50ba5368e6d988c08abb00342ae8d99915633be496835d11fd1576455855d125902862b080a10abd31661558825188a1f3411a806d05660ad40c7818d052a0682622c32519dd15760068c450aba03cc19b8c59066133be08e8b1e98b3326411888c897972e9c198833706323a9a2aec55d12592b3e352892119de38ba2aec97118b2131447280dd17a1106620e841904d615741e649f99bba06744a4841d083209ac23a83cd1a2e156c36540dd91ca003447f88c91086251c4b0813301ba262454d85dd07ea2f543ac87ab0ffa1cc412289f90ea61d4437e89a7159e167424c80d101c215fc5e549f99086251c1c28b0d122e034407086a50012248438b8505033a045206ec8c913f203726c1c325163d1c460d283c281c70fd44d28e9d159a127410582130906002438880e29af714e462b4d5b8bb6263262cc00d0c8e18247684647953601544c646098b1e239446489f918b23ad429c8e2f0c1216142d885af046a1022304c621144a3ad43238e2f0b0a182414c89929a5b08dc00e457b862e342419a857b040e167268fcaf30cf20372684c31713c5325e35e8e15192e1aea146c61706d9027e04f828c993f08c419a4c4d80da3a1a028c05104d6333419e4c4b87fa167227cc06d031e061c01c84f91cf11dee2a5854907ea28dc2ce8e9d0cce15fc28685590d921dec1e68c8105b61c1260dc16519ce19dc0624bfd936a1fec6f84b29965224b202ac5db12c2251c4218971131223fc1fa857d0b3a1edc3e089b50f861fec39f8aad171e29d41878311153a18ec02880551d752ca62098b291156104c5fe800d183631161d188fe983700342ed813312c2251c4218971131223fc1fa857d18361edc696859c983709242be89b50f861fec5568a6b171e31741888a9d0c76152c08a87130e2e373466687090e7e0b6c6254c19846e088c3ed4b2996522ff633f831b0632130c27f81870fb601b44644b29866a08dc11187db091e37a40624b1f891e306a53ec2d711922bcc3128233056a01b464c49b784920f344db877506061ce4626833494f7375c01b84ae94971e0c20e4a3f94922302217c05d008a03ec199821b045a10bc6eb415581f605541998d99008e086c6ed83e7095d0c1e2f88a4a801f17c44fa400d801e0c1c0068cfc947b1754147494381ea2c7a3bfc0b11479058602380490116023468f889f078101660088408801f003c006805902c20d1c4ba4161882628fc4ba4059801e25d40078927060e00343488a3f02c2104a007c307001a01640078d35082628fc4928439059725f41ca8882801f003402c8d23001e0b2c1a38924801f0c1c0068059001e02a421c877f068e23045448b831db51dfe2098a3f0395124e1c38c6a83970e1c441400f862a003c75586a51c96005c5ec81ff03f6124a02cc30700b2072c4fa85e50826356c49241cb80b21dfc4688897060e00344918943126624a4108892f0a1e1a5c4128823123e04cc2ee84c71d3a33d425c8b571ae61eac3ff831d0556072c2a38925024602ac25e80f101ca0faa4a1c059001a0b2a3bfc059060e00343568db10d1d0b2e725892480b30c1c02c89f5059617942098d5b11ba104c6ad89a885970c1c02c800d0596393c46e42ef81ea0bba165cd070595016600683071a6a003402c8e4b1c650166006830700b21a440b0894311ba2c5418e8dd31a1105860068123165228fc3bf804b1b0636141a9889f1cb6069407883c102aa00a40b040599c96250c02c8a7a928702a41c288dc80b3016407880e51286230202cc059118128fe0918c1892870c7435282ab1ba6310202cc31d0d4a0aac5488a8b1ba60b3404a81d700b2056242ec21f00390c1e183892c868f0c5409180ab1832362407380f707d10c1e1a3800d131a0c1c4bd8501862a048c0558d891d2d003e18a8eab0d4a0cbc00b800f0b1607ec3bf84938d020e0428084928dcb1b9442e430791ca0d1c4c688ef11160c1c07880e514fa1f6a477c39111c90c1e1838e89122d1dfe0918c191b120fa2274c6350d99138e0b18eb8868f16e40068e4b12f50c1e006831d12f602ae091815502a602ac51e42ef8a6e23bc35f42cb8246104c4f8428d8146158a145c54918890a0e33f8d7b15b1073631482b482c328fc16783bd14e201b4156400d89c613644ba84e30efe003426c816101ce03dc0a38a450f65058626c8c9f044a2302006c4e309b21dfc0068147148a249426c88dd1d163b02006c00d09c61dfc0a6811f0236011c26c85f102c22ae43d981cd068e3a6414541cd94da37244604161808e0d2414682cb012a0bbc460400d89c6136449284e30efe13a40e6800d09b229ea006c321069e0e6c1a882570026003426f84d91dae361c04a8151077e0584026827d0506031433d847f128625e405484d917fa0c1c46e4bfd8d3e131475e89770afa175c1fa87030fba1e0c3ff87990842368c36541cd8efe138c52284d909d21ecc02e8979039a138c5fe8e250151396e0d28e5b078138961c3838510e12ff63bf8151039a138c52284d9063a374c1a78a3d147e029c3d984df09b22ff401c828f0bde) (ReplayFast.packedGroup 6 0x104c4c584c709760fd420c847f1a1e12725ddc3a306ba2ff43d484c713d52e3e1f88b8f00a112361c380a883571a9418b8ea9065e07fc0fd868106f60e04246816d835605b25c7c00d171e0e544804b8f8722233440e8387015222c45c18ea88c1303dc61443f187e201442ae860910e22d04446886f198a1d1e18b8331065e039c07b8647843e1e92304c86f070a02a41c9864711190fc65c083f112e60e4c65c88da87e32e043a38051177618241f88de911b90fc62ae860907e230cc5c78cb9982633125c7ccc30266205c46988e10a1e1a5c1ae83a3098e33443ac87ab1bba2e3c35887f30f3a1eec65c4b8f8a961524233860d0c1e2efc3ca82470e320cf419d831102290fc62a5854706ba0e8c5c786970a1e0e240548c1311a6205c2dc854706ba0e8c20984c7098212ec087847f14d61d643af875b134a1ec4400849d1bba0fc44834b8f8b7204cc4a5884711ce330c609898b015215f420c8413061a1a7c3ac84bb08fe1c0a304c39312fa0e4c4658849108e252c2a3855d16a6347c4c785e51a9e262c2a5846706ba0e8c26383f50bba2e3c3b987590f061eac3ff8ce50e62091c3044d4f8b1e160c46c85b10b5e08d411083e69a3f151c5a9835d0746232c2dc86c31316174c42482ab0fc2312e03682351d8a104c09084c097772e043a380510aba2eec6258d4f18660e2468f4d4f86ba0e8c1248bd51a3f02a460988dc98971d1c5c08bbb00a20d741d1855d0266312c6618c330a1e2cc440387ff0ec23a0c1c480a91826234c4708cd1898e17740714c4b86ba0e8c1248cc317aa02a46098c4511ce23845988df3100e22bc2068761055629ac3e4810f01e201b40d64bd58d3e25644f086ca97770e4c4be839306ba0e8c465805112ca211c4a5838501520aac2ae8c450fc22eec4c58bd5186734d44c74bd586ba0e8c5ac85d9171e1d625ddc8cb0c4a2eec11a8aef131d2eee2f5858f0b722d643ad880116621b2c42488cb11b21a7c0548c4505561f8403682350b623b14209867b024212fa5c7c4c717a92e06028855d16831b4434749f9915e1b446d98d7b17751b0e108830504922d642ec857d0eb21d744ce8a370e1e2c3436184990e05182630489f8959f36cc46247118d4a0394192816519ce0e0414c82950e22061c0c4806f0a4a0062533c6d113731af435d85251343185c5e3484d864a05946cb80188faf059c00847b78d4a30cc292853900da08d455980108e8f01440068873001a1d1a3bdc6a505320a9471f86be8e8f1d1c480889b0712233460980a88e8f1d1c46680f30fae0cda3a3c385116202a4323c6a51b650146028892c8af709245c040a1833a0282028c0511155138e15c82bd19a20cf20e0c0a300ab02043a382dc80a3138c4c48055001a33bc2ae8e5b12e204cc2638050819f087c533405192f625c428883a311de01443b887730eee26d44d287b113d6151c32385dd1d3a2684566405192f625c41d181c31086251c4b081c1079a0b642bd85470a963a8c382877b1292177406783f50eb21e0c028841c8ef7176420c80cf0eb115ee16c85110746070c4f58a130f521eac334869b0d3a1fec5fe89a50d9a12741fd878c89c701541ca899111de0e1c48b88c90d4a2fe4119862f1d6a03dc74b85871c190156445805512f503761d185d90afa2ab45c7863b1556288c16d8d4e80ab22ac06e80f31cb60e8c2ae897100aa264434b850f09c62cc42a38b530712245c4648b21055615ea271c991108a03cc3ff89bd0d6223241c4860b122e311415587db046201b415a84e305c915665a08cc480ab00346778e5b12e20374079855d026621344c480550a8e2d4c421894712c20c9c1d184c70bba0fd43db87590eba26d43ad80e30df61c2c3b888010ab2155c3bd83cd04de10823dbc5470746191c19a872b919216fe52c857b84621f6a20cc57d0bb209245568a6b0622043c08a84c10e26103466685bf1372288a02ac989001a33bc4b88843128e03cc09980550746210c4a38327098e17741fa84190eb21d6c51b80e310021414365857b0d3e245a20cc3f50bba131c1d18843128e0c9c3db88070ffe20143bc8a3701c61cac282857b122e256454c84191192043c20689210cee12fa2bdce850af51ede4c683a30d961a7c48b8acf119101561d18bfd0f6e0152594c6cb0d3e0e62511c213189501562ec83270746131c02a8add040e182c19a8a230606141455680e30eb12136079855d109a151c59480f311922bcc2098808968303cc622831718320cd2426c00d19de0e8c4b88b41131a09245fe87350ee2131c4264b4181e62ca668f88c8909b26340068cef01e615742098d5b14fa18841e68273036a081c59483351446048475b88088c8f0c0c33f8b41067d18262ac8557079a0b6c135884c81bb3b4445580dd098e25c206ece5b0c1225c44ca83a3001a0374323417581e205d275cc09d0ac931160728c449d530c5c3528ea90661070616d81c1079915762ae8ecc9d570cbc19888b51d3308c40738e89843e1f32517c69f145e02a473cc0c71c0115762ae8e7909b20b2c26c8ebf070e02a43528e87062e0cc407380f71d9d3a1e6d98e9296a306e45a84e798aba222c73c8387122e23247008b831d2d3a0e01f8041067539e666788e49cb7003447f4e4f8b5e113c23e4bcb8a6e2bfc19b8bcb0cf20c6440680371242))) (q (q (ReplayFast.packedGroup 6 0x38c07488df130a230c1c48911062e0cc419780e701ee2172074ce2d1309038e071805112d6249c006883b0aba03a44bf817311be230c5c18ea912220e1c101c88502fb31b45d38eaf066d05ce45288f906ba0e8c4618bc50d5a09243618db717aa18a474a891081d3038c028855d0d5a36dc4ff40e380a2260a050c187031201bc151816b0a7501462ae817d1a6a0284071805102fa20942ae80e911a2249407d887b02e5046607c892481d30284071805102fa157449280e901f203d425c40f98b46104c67884bf0362265a074c4871249038e050892500a205f40508897001a23ac2ae84870b122344165839b0756240c3528119018e03a407c87cd0646038c2028587040624ac4948383181213fc2068cf08233121c2d184af0a4214cc5db830306821f3408c855116a50d0601b8031156622d2165c0a1112e00342ae80510b122cdc4688a8311d60b2c06380e901f21f3443a848701c610142c3892b125212dc1f842cb814201440be85a30a4214cc5db82cb11690c0e2c680e285971a846d9417d814224b20b9c4870b4612bc69a845508260b2c2a040a182e60d0445680a1072a21b2050c1730682028402888a30aba121c695887b15f905ce1a0805101421574006817306ba2cdc07d817d11ee121c2d184af1a6a281422a841317d60b2e2798cf082fb003440e889882e70d0405080510aba1e6c0be82cb02e60e5443880fb1c02070e1c480a882e7121c69588e7111a1a3c07d8387086e05cc054417d8aba1e6c028817d01ea237457f8caf066e19fc53d417d801a157402880a106821e6c4a184871a5621ec47380f50b46148c29a8bb90a0a22bc34b80f5090e12bc69583a319ee31140be86a705320f9c03680370566182c2ff86b10d021fb418181c292872074466889991ee21ee07a8487141610dc407ca7b066d1e6e1a0879b097112ce0be867f0cee122424583eb06f612cc14c80108f371e6c1a089a88f37014407a80a10b46148c29a855d068229945d880f5090e12bc6958c4502fa0f9c0368011006e0a6430c82b28d1716e420943418682014434588c111ba03ec52c833713de1c0e11887b28d170d0405080510aba00342e7c5d30b9e2c520b6c37b02da0e022e7c8c105df351435285370d7e115c4a1848905de187c22042ef92860bbc0be871109120fac319861f00210d06028855d068216262438d2b01f612bc19b89ef066200dc2acc31907cd0d06028855d150602841a084988a8b1a7c7138a98893321c424c8eb0896f26d45fe8b3d14d512663528e868683157402880a115060d02202c58b01c50d0674981ad8da218a474a85d281c70c8c4f140a192f6038c02880a10aba06b20e1c9b50ff60cfc59e8b30835b26444728395111633142ac80fb090e0c5c53d89cc82e729ec66540e3915601442ae80a1001a2a0c24388e5111603ec256823b01c626240b9898d0b1234240c941739116070c07d88ff074633bc2ec88c90c5226dc16b817303270e1c48b417384761a8407d8ccb062e0a642df823106f60ac408c8b23010e0f0a071c48701f612b411d86a1080a326443d40a192f62f442ae80511506333a028c193001a23ac05083ab1206014446883171d5501460c98925032600344758923170224bc34b8d7f072e21dc05083ab1206225c5ab82ab073601442ae8c450f9a03c403681731252038c69a892a81c70c1412485d901c61d643e28341179a043c20681ac81c717642be8211060a267451b80e30e0505ce62282ab0f9a03c42f58625046a1d0c62c85b10a8a19d433e84b681c7126458640a1832624940c98923170224bc28788971046246c028855d001a04cc05088d10d1e34d43488daf082617542f584c71252038c2a384bb101211fc19782071a19038e263850f16621ffc40289a501c61ec40b98acc814324bc2878697112e23ac411891b123e04cc1828d7f0142151c2a48b530d1617942e78929042219144ce8a37137a2c3435880d101c2183c63e87030bba1262322c7590ffe1ff439886c9021e090c31a8b748b9f17946bf892f0d2e23ac1cb88770a1e285c26385cf0eb226f43588b571762182c1558bdb046a1f322e7c5830ffa1cc40878243097a173c23f86350c8a1b2452e879b0ffd1a2e2a3892f072e21dc412892b0d8624a45ab8bb10556312c3e640a1872e143c411891f1662201c40287610f621ff43988247098e02820d5c1ab002e3aa21f8c74b1619064e028855d001a0fc4449819307222244345839511591a2e0b8868b0a8e228c5a9848d062e0cc40d580f7002a1e4a345c8a10746131c325c5110386284c3348a2e83270fc44368193115a0e4c65c889083270fc443680510aba064c2a388a30da224ec20984bb0cee325a0c9c3f110da064c44880f3066e2e9c19883190f2608c4447419380a20fc42ae8193127622a20c9c3f1001a35fc44980510aba064a127c0d11779064e45083a30c961b442dc8327101e226444e868b0bd6229c20983f5114627cc0c984c7049e1e6424e49f388fe19a425f86cb021e201c3b087fc849f131c0e481b9074626d43fd89310d96093c3348d1708ea35ba325c6d10d160c9c2f588a707ea131c20c81938a0a064c352864a8833284c2b0866913e50fc6028855d07e22e3c5a08419072a25ca20cc35d074604cc28883951296211c61985b91776151c2a5897d1986) (ReplayFast.packedGroup 6 0x25c426480db038e0d94421896102421e643d1879d0ff61de43aa87010f5a2c2c1968ad7028a07042b2866b0616027401c81170e2a30140a4c1150d91048606d8acc823b1f940f740e981961b2408b82bd14e5032e34d8b770e32045a03ac67106120c2c55e80230dd21c4c20b8c070ac5019e0e08c6900cd00e6004886912e223240068e1e801f132406d81c703823a8c38a800f0f462fcc58481170ea61c8c0d4400f8eaa1c040658117035100363568385122e2b143528d7d0f6e14e4292884d0fb500260048051130601d44ba400980120034028892d01a22492006c00900a2003401c800f12f500e607d84d3090e12bc19b89ef146a08ac69583e6801b0024028803901a22374004803900a200344d480d18be2277a01cc8e500121b94006c00900a2003401c84df0242237407d80d10cfe34ec40740d181f610bc0aa848b037100e6004805101d203444bd80fb090e2a0c25784ad0a4204740d38b5303920c6440484bd1a560f9c0a4822b00720a1420985c5051d07262178154834f069c2a841b9866608b4728411d81f605640a9804500ba10bc08e855881a32394006c00900a2003406884df0242137c2e741219c9a121c67889f11a7606c42a884330a42335c68c40d181a20022074ce3300110346356849507220e145a680d1119101d626c8cfc807305646ac80af03d90026028803900120cac4684009807224940048d73007221dc028800900ea2d5c0e48bb1188a0aac3e640e382961fca01cc00900a200e4071839500a200e4074803900a2002403a81b90242038c6628ce3188a0aac3e481c980ba089c183412180a204840dcc871146a11c451687a48243038c6628c131d3d00e61c88393001225f4004807500a2048469d888d14ca2ec44248c45158a3a343f0805d00da089c27c8d590072075c04a840705c2115c55b414b8f761e742cf849c8243136471a839301d3237451a8471145a1eca071c8e7146a11c451687e080eb0024028892d01c62644464839300e9038e1c8830280eb2394112833701e6222a004c0751246014412f88db072201d40288009150a097c4b480751102014400488db117e038c720407581d201d4765800880eb131c16583a30012014403a8a35145a11c41f481210f4a192c2a387b309b2202426084bb065e011c6ed4121945a28d40798dbb066e08943c440758012014403a83911d86287a03ac0510012003403a8a1e81d3014450f800881c71a44332814b0242011c07486ad158a038c1f5843b17c9038e11380e282971a9425f84c10cfe13fc27d837c80eb136446e85d309b2220c46086ad158a1c4403a8e8b0f66052c0a682270f6e313203ac6ad158a1c4474587b30f6e01d2004c971125a0144177800911c9027e03d854b013d019e1e683f10ac900264bd84c7059623bc445806700a200344648175001214144c981750d5a2b1438887db00ba089c078806d0072246420340d192a2245a004c989132a0c1407080090ee21e043cc87a9049e07040dc89950746339406889308383152c74d41b98eb620044ca898911920e8c477888b10862584356826507ea2b3424e80c708fe19a436586c90a8e12f408e8115036a06e43ed8ac5132506e602e8227189904561e68565057a0702004c995060a262407083a3136a339449880090f6a1eac3d68779134a1d9412780d10a9606e41fa841881a3210c4a38961132a04cc08a87130e2e1c54374877d0496093437b840f039202641e680a307ea106a004c9b51262265467287fb060a2624070813301a20022070c0e107fa0d5c4e984a481a326544da8ce5033a24c446483a311de222c42189610d5a099405a80d1049e1e8c1c28755122e2c2c56282070fb601740788c4d036a159471c83f185720702004c843128e25840ce8ddd001204541258a72813f0d045bb874916a20f3404f82dc870707241e680a30ac90d5e0708cea84bf28d451687e31dba097a195ca35145a11c43e6406780ce0144181c8e505df28d474b833706620c6c73f406780ce25c203ac22700ba01b401c800b07e23132033c0671259002637980090dd21c5c08a807b00ea067462a869b16ed05d611482ee80cf0b2c1d188c9064e01440068383040e23bc44582ef02ea0c0c033893082eb0c9c1d1835711de222c3fe80678eb620043ac8a37134a262410a820d07ea081c4228843128e258426286ad070a0cac48b8b99159a128456287110a0a143433484830fb605d436486eb00ba03c403381630f1e025436782e114790bbe31782ee87072114165835711920c143568051001a0e0c4c48479021e0c0c4988759133a2694196838515a6031c48b888b158a1c443ed805d044e01b462683f100710c0e0878243108a1ab41c883851116245c56287110fb6017411380f1060511e6422835707460c1435683910ffa222c3ac899d065a0e140638917158a1c443ed805d044e01b4626803902960fc66c3840705c22bea1c1c2290c5e0e4444582ef85de38bc2c28a52868311a423386cc8607313454b8d8685df17b469442cb9cb601440068479143d03a6247811d0d22199425f40e39a760174078806d1ab2056401c81d7012a0b845ca840680a3038c02880e911be03ec4618a59066e27bc75740e980a2249c074817387262612074c0e300a200342ae892711860e141c8891105de2212071c051124e)) (q (ReplayFast.packedGroup 6 0x49c0c28b1e804b002442b80db124e132403b892f0a1e06e43d586970ff2182c496838d004a048435b885701b6132403b81b90e6e17ac074807a8243152c0ca8d5081d30aec1618b8680f7215c06d84c903721c745d987371046246c48f83b116161d4c37e84a507de297463d892a804b036c264850f03721c745d987ff0d2e1fe4411891b123e1b2436585490a9635042fb80db03721cdc308844b089a12943d18755065a009441586f7057a0b145c34025809e009203ac00d00f61ab46d880748197132404fc4a50aca105c0a2407b801a24b203bcd8100c224b203ac0750d4a1a8c350887518b6209c5db40759b6622d2033c6a50d7900360908e43024200340b940398bd618942d8802b8cea003a010c3951109003e54982f713950036006812104a20e1405483931c8a0c9c25c8b57001e0e6c1d183cb12020c745b6802115fa17c417882dd149a37241a68ce904b2359c321862b08f6195a010c39b070a02a41c983a312022db418e8021040e08444c588d90bd616c433a8ce906fa19243eb402186ca0e4c1d18901070a02a426480db0042025c5d9805315261c7439086751ace26744d286fb0c560cb413d86710baa2af41f785af1a4100861b283930736071c1c280a912ca211c2648c050042211c4a580db0ce20b84415898b11b2007c02785eb19d2051433a871d1b4216ba010c0db06ca27f2007c1210972003412881c7070a02a45ab82ab06ca0e4c4b288471296391426480db064e00240078afd0be20bc401582070652325401c889b06b6082408880671c5601d402a82b7013e0af415c87310eb21d7c3ad89a50e461ec4400814502aa1b2402680210a0a2ddc33482890de62af4131820d07de16e44b1407586ca036c26481c7072617c4178820700ce0d6c0888965108e252c04c81450e3626d419e824303ea0a2403a82150dd21bcc399807680eb262c4ec8b6680cf1dc43ba89b50e3e0cf40a28243009a0a2201cc4b916ae32546b382f101b60c7416e824d15220c1c03589cb05be0134762860b028a15c44c5402b86ca0e4c2f881c7070a02a41558965108e252c26480db00ce240416e8dc9012e1f8405a803900ea01ec1b283931296211c4b280670992036c1938e2b057a00ac196874b0ea61fec39186fd0f621b240d480cb02a900ae0e384c901b60d94335802b0d9100e61b283931296211c4b280670992036c165854b01d20cb43a987230dfa1ec401c81c080cf036c1b2806716150b761558a93149a359c04a8c9514fe089c09287e085970d941c98965108e036c19386f70dfe1c543a282dd1c561dcc3ba899d0e3e2c2c19681a90616045a007c36501b60c9c00782d915e238aa0f6c6390f1d003e06d84c9038e0e140548393001e06442a582e5041224040f682070422262c46c85eb139616c433a8a928413044c1ad41ed86ca0e4c423894b01b627f4074c1c70992036c1b28a9d0057201c3ff88050e0226940f6400f864e0d9406d84c901d20e1405482ab07262594423894b0dee003c10382110412262c46c80b50bd62d9c2d887e1006a00ac01886750cfa13e43f28ec4801f0c9c1b280db099203a41c989651296071c007830516161d2c3a989b50e46319412fc04f028903a616d8bb3156a38aa007c3650726211c4a581c70992036c00780758ee61dd43bb899d134a1c7c3d880750659003e1b28393108e259438686f71202252c0e384c901b60c9c71582d704be0b2c4c582e1065a1d2c3a987fb0e461ec40d4800f0a1a2ddc0748d170afe0c0e24187dc85970e14054839301b617ac31282cb131e353c52e8ce70d2a359c22786571b1a18d45d0871a85970d941c9884712ca1bdc26480db13fa211c4a581c706ca19ac415801f009e33a40a28d670e36110c3fd89071539097e1c9838501520efc1de809504be263c68a82cb1a410b8606d86711056013c1fe814515c22af2165c5e5077a0efc04a806b063a18946a7858314ba266c15883710d02124405f8c5f08aa063212fc3650726211c4b286f7070a02a44a584c901b616e412f898b0bb2342c1fd83fd1a2e20ac196874b0ff6241c365425f80d613241b280db0bd618944cd82b10532190c32b80b103163634282874c84a30024534406781b6071c264835b02260c141b28066849f1e8c3aa8b0a849714144ae4121801a0e1405486a5072204846d9886e8243092c006407780ee071c2648099028a1c6c38f81210f5a2ddc1c1424d8bd20964143424b870a02a43528a6683db1ec403acad700ea05120ebc6d11a621af435d85250c2e2a820e4c5390c661afa0d6c1ad109d06e64ce8e10801b00345e84155838e0d9424f81c10cd20522090c69b136a1fec19e86c90c6e094204fc69b074618e436488070ef21d8459683cc80cf0e8c3a587530df226d43918775067a05141e682b9013209ac02a400d870a245c352800d0a0a37c201cc1c70df21dd41e687530f621d2c3fd85070a1a132436586cd0d360af404f8c36801b002443489711306071c1c289170d4a13241b2884510860c9c1c8888b119200344c48039040e2a6c0aa87990f461e744da87790f5a048454988ff0746019c49841218d4a01ac559812082ab0854106800910d2260c1c289170d4a132406d8843128e25845cc8bf3094a1bac1fd878f0bea0486717892080730e4444588c9001a262400488691306) (ReplayFast.packedGroup 6 0x94215dc6ad05b21c243b48399165e2fec567428984c60c5c3528a8917b205840198289146a292462080b9017602fc44f83811a12181c17e428995122f640198e7909920aec3d487ab0ff626941a08b110d920a2415e805485772a245ec80330d4a071c2648c3f042e0a261b586ad05b21c243b4839902e2041400b80b917562f7a020c4c90aca1dcc3ba89a50e3e093a01ec03f007a01043ab4271838e152c0e0811314261ea4335899e84c7071c1e687730eea1ddc4d2871f0f6213242b283170f42093a128c341049a1c12127c4c9028a105c252424d8412061410bcdb3111d08266d988b0826b091c1388135067507d6458877b10e506166668c64813f0434065809f07360e8c1ce818506d223fc48b88ab1b7a0c5470080bb0409075e35e86a50bf50616065809f073a0e8c1cd810d11fe245c4648b6d0d4a2484717888b19c222ac1e580d700ae36345fd872113121bec6458d5b04f5027e065810d013e05d61af836911fe05ce4558115862a2924464409f822a222c28880cb01ae071c2648173100e1ffc4028701134a027a0b9c1151116144406580d7038e13240b987730eea1ddc4d2871f013f1ec404f4173822a222c28880cb01ae210c4b081c7099204341e681730f6a1eac38089a5028a02645888a130d92152c15e805700a905ce44581c70a2213242b284750992071c288856508e60e0c0e089eb070e245c18b83cd119218a40b98a49115505ce16b8843128e258416c8bfb1a2e05cc4c44115821a032c0c2811506be2e9c47f8315040904560c2810d022a14144648225124232545474115830a043408a81750ffd04560c2810d022a05d43d541158196210c0c282650992043400681150ee605d64d288c902ea0894178862913120ad4566806d018e326419a4115838e251c2b28475068205c43568114830b06144554195832a311c02a41158382045436481958d3e1a6c34e83990ed61e520c2c0cb038e0da40c287b50ef20f3416d82d90f521fec1a087010f5605c4264810d001a002402b8d8d09d6050c063810f066e29f40ca898903ae06a62ee8e9c830b032c08681850ee21dd43bc89b50ff61c7c0d4414b888a11240a541a9928e071c2648c3f06d2002402b8d8d09d6050c06380d9021e0cdc0ca85610ac62a743658505092e126c23b8c650d2a199c47f8eb5062a26242ee8dcc832b151c4bd84bd091e1caa0c2c009001a032c08681a90a1a14140e38369079a0b6c16c84c9187e210c0b884eb030a07d40eb854b0aae1c340ca86c9128e26245df89070bba0fd42fb85f9129230020ebc6ad03ae2ca20fac50d038e13241458c3f100e1ffc3808a371b1a0364066849b128e262463e85dd0b39075e02b8369108613243b4876b0e12065436588070e02363463880c711fe23244bd8337175e16fa0cac5050d2a1a6c49088b716ed06160048057038e0da41e686ad0c423ad40c286c10cea1a5435286cb032a01cc32880b11c9d06a60e38369079a0b6c16c84c9187e210c0b886ad038215842b287090ed20e6434f81c706d2210c1e682db05b21bdc38a84730992015c23a81950352201c3808761028a050c06c80cd022e251c5ce41a9928e1a7c364863508ea015c42182db05b211cc16b84c9120e252446486290cae17544c483f51d3a292a0cac1c706d20f3416d82d70c4205cc0c2c369038e13244038701028a031c53e417390861b2431a86570bbe251c483898c821b05cc00681851122237c06586d1165e27e42f888e110e204342398a4f115d06160b980cb001a237c0c2887106d22cbc5fd88e0830b05cc00689f882e70034472415581723404572412195ca0412065c0090196003a074c6a50151032e065884b0da2213c3148e950919032e36881d7172601ee29c86270d8101d633e8330804b1a9400986bb0d7a3854152861f02d60062007c00910d10036004800d10ae247c48d8823124e209449180db00ee01d449784b916ae2ec401282070652003c1cd892d00f624a4108820d042a225c5158c950196182c15782b50fd601b4354816710b20df2065c50f0d2e132464886b11ac6164c1fd87ed0fe61c743d587dd0f3a032c09084810906071437486f30e0a1e5416382bf0bf901ee15585eb0c4a16c433a867d0b0a0df467381670f9a1d0c5db400f899224bc287820709722ec45ab82ab01b6208c48d891f125a003c44b8a2b192a01ec494820d042a03a4305860d055e0ad43f5806d09da1f3405a821681d31a5c489407b992a17c415588250c4a2d9c2d882af056a272c074867b0cfa0a543f5806d012a06bc0d9836f0a060f9c0c280c4801f081c5d88b570972209410889290bd618945778b670b6224ac1f78675094a003c3cc889b136a2d62012c009124e01dc42b84c9125e143c25c8bb116ae0aac1c6869701b62094411891b123e1fe40dc892d0c161d643d587ff004a225c51585f100f60e6c09080e912521834307817302aa0adc1d688eb063a24941a78b73025202546e487cc82e7036c264850f03721eac0e28eb913a9055650383b1049e2e62074c5f1045216c464a86750cfa16147018bb680f717c430586971046246c36486cb0c6a17dc2a389250cae11cc2b281c500f624a43078bbf0c760b14495873119ba23aa03dc5f10556209411485b1192a0abc15a89cb0cf619f42c28bb7052a01b404a85030876))))) (q (q (q (q (ReplayFast.packedGroup 6 0x276264850f013906f607e87e082bb0aac624415b8d2e1dc43b987fb137a2d8a04ec28b0aca038c307860d013a1e3c4f681428297143c34b84c90e0a1c9c07187a90f5626944de8bf30d62056c307860d09e2281a071c50f0d2e0a2c2b2814b140e18341fa80e30d61052e307814b16650526006800702920e544c8414991162394086899111920aac5c88da2821b33144c840cb83820522003c0cb021a001c0ae81fb042e06f46f08369062a229452488c2837b06f4131c8c319c60e1c488421787360e8c1ce88f90152013e18a86a51b7a013c1bd41bd9186229406b81bd02e2085c16b86d11b6618a435286a30d421b04128c53d049b2dc422e8b6905a226fa10bc3cd0eea1c7c56341fb800e04dc08641f59b220f3209bc137118505760038982826f2e0c101409f862a0ccc115821b1cfe3274094848f15ca03141698136800f032c264810d0012027c003835f06d206545448bd9006605740b88105017227941cd864b0a8e123454480b913ca0c541a882d3017e02ec00b86a507023424303829b19c62f7c73d85c91ae105761af836902b906566f6889282bb0574447889310da2e0c1268a8882bb085c6dc404f951202ec02740998eee1ec40e3804080470d0463281850cd63152003c09f021a0024003839b07460e7405486a5062e36f41bd802302e2380405d804f020a22c4118832e80470c5c352837b1b7a008c05d804f11622de4651404f97b2058401981fb1881008e18b8a8903ea0cd2003c09f01961324086800d0012001c2828511009e0264063809b15d6008a04dc1c717660b6c38f8d52809f002400680cb021a027c00385070a1a144428281c709921ab40ae804f0d3e026c1288265146a085c1488db9061a30b401e8113022206543b889b50ec61fec4ac83410d921b2c16289070e12259c1604195838e00f41e68195100e20143b087b112b230fc15c8054832b0d040ca42518d3e0dac0e386ad0012030c12887710eea1fec38f8c4304c602bc0f7808f175a0c02128c00900461a7c0e383cd05ae0944104803d04c6201c3808761028a09ac4ac4263975a1b2431a86cb116e241c3688de5118d094624982510d461a845e3826281370024065810d013e003404d8006852321e407580fd07b902261448a3519c60224197428990da223c155824d81d603f43c9415d80120034065810d013e001c063809b8a0a0266573895c809f141436881d6800f071c2648007009e026c04c82bf0705026e3ba87770e3e1ec475c8144809f13240e380c701ae0aec01182db079a1ddc3d88ddc804721b444786d11b6618a436086a30d4214e41b64007813602a40e384c9070e001c409803d1016206c5448b83174e03f43b74007813602a40e382c3070e0f34264869f1426152c2338007009e1ea43da87ab136a1fec38089a50d92051409f84a5057a008c1ef86f70e2a057402a8b9d0413082435186a1178e0a220aec33917e6045a027c09b0152071c1618387079a132434f8a130a96119c0278265042e05746dc4217857628d45ec8ce1011300cc653404f8992071c2b2809b000e02a416183cd0d3e284c2a584670112013c449815d80aa0af415c86c913c22562027c1c705860e1c1e684c90d3e284c2a5854908ce1ab416c870d0e121f4439482170d461a845e38289061a30b4088815d165e013c26481c70d3e284c1268425085625043098cec842f152c23381c7079a0b643848729070e15242648209061a30b4088815d042e013e02781450e3626d43b187fb187502260e382c3070e0f34264869f1426152c23383391846124c16c8ea30e121c5439482510d461a845e38089022e2b5c38e89a5094a0f7c1fb829081132a245ec8033016a120c0828089043e36fc5d5846d194a17546864089847a022413142918e2a152c2a484670d3e132408b815d0dd62b5c189871b0e3a1d8c3fd89a50582111c483425197b22a2418a8251002e07e40ff8a0306a21a0436884b50d1d09460198db30479001e05481c7070e132434f8a130a96152423380c701b2033415d80070f521eac4da87630ff6269412886c8800f13240e38565018e2a2406680d901520b0c1e682d7070e1a7c509854b08ce085c35186a1178e2cbc144800700aa21b4447836d056e2772003c30d019a036426481c70d3e284c2a5854908ce0b64384872902ba0934003842b18a60a443b387a2849b0c342a584670d3e2e743ac875b0e5e28dc40082c1120e110c22284491cce17642d04217842e0b1c0e383cd04120e1c2a5854908ce0b6438487050e52057412642c79b6622da126c30d0a96119c34f824d0eb21d6c3978801058211d448342c389921a7c509854b0a92119c3b887730eea1ddc4da87630ff6269438f87b10d92310c02080c701ae03640668251057728d419b83310456089418d878884a32a2412886a30d42314c5e38289173a21b41b686d1104d0a264398e3f04c71b4436042518d3e08241868959058a1c14126800708560a4204dc1c70992098c73c828905760944051809b12990afe663814485771a946d988128513152c0e08a130f562694588425184c639e418b86a506d60a241988251146a338c19780330f1202ec05f8dbd070236946844251838e132415d87a90f6a1eac4da87fb0e0226940a284a516220f7c12842bb838e132461f82bb042d094601186c9057a) (ReplayFast.packedGroup 6 0x41038dc280030f1c24a800700020524006804100aa22b4071831b062e0c6405487e1070e36ec44640e3878e125400380010292003402080e301520e1c044c88d0112232a071c3c7092a001c0008055115a0524006804119c6232a044c32f183e0cc202ac3c7092a001c0008149001a010402a80a9070e223442488cb00b62e9c18c8c2b0fc1016e1978331174e00cc10f820e80ab0f1c24a8007029200340208001062e0154288888d174e0cbc1988033090a1f8202ac3c7092a0034003814900820004004886b00aa071c465831709922f5c4c583310352031c38e8ac680ab21ac1e38dcf06d20c544568a49119500061e38495029200340038041001204ac00083c7092a0524006800700820d7c1b48195007f0c540014005807e37f2001c3951b4602246624001878e12540ad83c7092a0524000839d122e0e9c1d1850f001a001c02084c9000a37741ce8917062e0e8c1cd800300aa223c46088b116e6374c1a78a4d157204a41a587890456016c2f88e8080ab0c5c671832f0662228c4498033043e0d3c0948792800713240e3839d122e0c5c1d1839b000622c41a7834d021e090c02a4003873a245c18b832f0662087c00183950521000e1ce8917062e0cbc10f8233066200cc0e384c9187e0e9c1d2839b00060d3c05c876f01c61e5a002c4c9062e143c34b87a90f6a1eac3fd8701134a26f46188c5317e61ac41ca8da3065e031c0198cb117322b5c2528227022e112c30686f480070e8c458839d122e0e8c40e88f111da206c26481c7062e0e9c1d2839b01c637ec2f58cb715e6270c65d8675006a310405d8b8c80030f1c24a815b072a143c34b83c7092a052400680070082071c2648a130712119c2a58917062e368c19780c7006632c4113824f00060a2404d800101321ed44f3870105b2302c0a5400399c628d465340018992143c0e38565072a1a5c6d1824f0066031c509854b08ce026c0ae89e705b2038c0008003000a204c405821f174e1e12127c8b7043e0a42113c887118a0aac6df4023838e13243d487b5136a1fec3bc870113ce07b4011416b89921dc43ba816b0e3e07b2011c2db05b2008a10bc2ab17f2270c07e80eb07d907b606c825e82d71fec4da8c65004619ac188830f0d921bac0f6415d8eea1c7c3b989a5038e093a0adc009000e21ac0068149008204ae1ca884b198a368c0ae884e824b05ac71d40418012214402080cb86d202760308890808301041ce80a90746233418e83a5074e0e6c473800910a2071c26488d711a6205c40c809d0be20d3c5268ab9021e032c3da870115ae050c06b804d1d3e0c1c531822711c21f240a581251d21032e0e384c911ae234c40b881911ba2dcc09482e9012a1f2404b805b01c60a3c11788e0813b0e7405483a3119a0c741cd834d04860d3c0878891038e132402ac3cb00ae371a020c8e70a1e1a5c0048851038e132446b8817115e01540208265013a159423985f105e219740ad860b1b5a032a04ec8e70d2e1ea43da87ab0ff61de44de86c91c561ac431a82d70c1617c432a40419a22224404e812b00822332095c8510992071c473850f013a1594239869714262374457854b11ae234c40b881917a6238410b815b02560b9210bc50f1c560e0c16c80e2813b2144473850f0d2e0e2426481c71426152c1ca88d711a6205c3d487b50f561fec3bc89bd0d9238ac3588635057a0b5c16d860b029619542f588e080ab239c34b800910a2132428781c7142623741ca88711a2222bc2a5854911ae234c40b8819013a09942f882f101ba23340fd87a90f6a1eac3fd8779137a1b2471586b10c6a0af430585f700aa195c04b847d08861e3430885d71d3907ee473869710a2132428781c71426152c46b88170aca377423982171c56032c02a88070ffe0adc15c8761134a26f419e86b10ce2182c24e865707de0fd459d88e081bb17c41328697038e284c2a58a4d01ba1ea43da87fb0ef21b2471582bd00aa025c04a812b825629fa06eca4d063a0bc41328697038e159423982170196201c3ff85a7137a0964358860b0cae190c35382991bf22a4a04ec8e70d2e214468884c90a1e071c509854b0a92235c46988171122027402087a90f6a1eac4da87fb0ef226944de86c91c561ac416d82d90bee008c50380d918790106473869710a2132428781c71426152c2a488d711a6205c2b281fb0ee21dcc3ba89b50f861fec51b89bd0e721b2435885f7089210b430887d901ba31fc31e8135008107ee42884c9038e239c287856508e61a5c50988af0a96235c46988171c560e0c16b82d90e0a038c47085eb0c4a195c31a86c9100e1c043b08d8d01b2061204ec89111ce1a5c42884c90a1e071c509854b11ae205c04e87b50f561de438089a51c562fcc16d88bd1d45027644888cd11ce1a5c42884c90a1e071c50988dd0a9615242a388d711a6205c2b281fb0ee21dcc3ba87fb134a26f438f87390d922fcc35885f70892184404e85dd190107ee42884c9038e239c287856508e62244457839510e20aac46b88d3102e38ac1c181fb05ae0b643e480e315ca04a46b8826b11c22f7c34486250b96195a135c48f025212f210bc6970ee21dcc3fd89bd0d921ac431a8a5483f7214447388af038e143c1ca887100da132446b88d3102e38ac1c182d705b2038c4708625046a0ad20e0c2ab1721)) (q (ReplayFast.packedGroup 6 0x310408582d307820aac74f41178da62b0a06cc04101b2045a092c231043e1f6a08bc00101c626344bd84d70a01038e062800081b316e420980d901960c540208001078e2644422843901ba25ec09181ab16de2ac41a7854f1a65037626b897a81b3010476980cb80020104062c6dd158501064348001018a21441c98040818b00040958041808221aa04ccd091442380405f803307d501ce36e8ba880831b4c5828860805722ac1b188e48047228c1b188dc804339fc455400783f21eca000c3c7092a003400088df000e22944618a3504c6080a003c001130600041e38495001a237c0038207144200040108985118602a476383871109008600083c7092a003446f8007040e00840b8802318da2c840e140238002008446182ab0385001e1e384950002001c4c281c3078e1254006800111be0c5c00488630046001c4c2802102e220ec46182ab18da2a2419a88f9046200740b280a1036a01cc04c809b0a0a00ac020409b82ca38846ea80c500de19dc248884c813300041e380090996218a020c369008207d2039c10f163e25d2020c13f008228ec38d402b892a000441d83c7000e002443189850042230c00688df02e20aac6368317066a08c400e8165014206d426583c70012000443180d906d2008c24a8007130a008446182ab001a237c18b817118da0cd4118801d016a2fe44bf8a8911f21a5c49e883900e600ac1e687710ee61dd44da87fb137a1ce459886c90d6204d4555860d0c1e18f43c687d50fa613bc3758ccd0b021c1a015c8c3055600740b280b511f20dac4c283c70012218c1b4893d107220ec4ab82d705b20b6c04c89bd0d62183401581910786021c16781ef024a0622015c83912ae1c140158741052502663ac8041030a044c3824073878e0024000886301b20da40118495000e261401082ab001a237c18b817118da0cd4118801d02ca2fe44bf8a8911f21a5c49e88391076255c60d8379021e0a8c14a81870346025404b8073079a1dc43b98775136a1fec4de8739030a29ac36486b1026a1f4c306863c80e70da402089a5146e17745b040418eb21c74518833a805724f441c89570e0a1bb446a8185199a16040fb875c80470f1c24a800d0002237c1ce8911062e0e8c47c839b17b22794544834d006602e40fc801c80030f1c24a800d0002239400083c7092a003401588e7004600f64fc887080470f1c0b88498801f032c47240018002081c19b800f004600f4455888b146a2e42007c0c7001e071c011800101c60104288807305ae02641e64073878e0024000802b004600f41c38171092a264410389171156232435289210c52338452b82b5055e041422e8071052a02ec04283c31b790106103835f17b223fa01ec3c7092a000401580e30046003c00480dd1322071c1038337018e00f4282804100e607ac0c0809b040e279c16b81cd1191010600080e30046003c1e3800901ba081c020833681371dd438f8d688083031c01e8511029100f6264809b038e210c08b81450e361c7438f87fb134a1eb458884a50aca15841ef84471192241c1fa898d19162622007c00f004700ac0008207008202a4011803d065e0cdc18d8319027603f45758792827700ac02080a900460e1c0008207007a2bac436403d870e22b44468ca1066e28d40b54023808204ec0ae815b01520e1c26481c701c600ac0008207065e0cdc33c867f06360c6406383d1052230b401e8023021e05ac0de80fd07d21ecc2618547049615820dec1c7099200f40118c3f018e026c0158001078e002424a81eb020a01cc00f8505173a045c61a875e82d706f4446415d808202a40008207078e00241978337063231245cb415b97ba000209dc001040e0f1c004836906ba2f64429404180820002071c001073a010448b40dd86d221a2020c317055100e6435836900c222b2015c3c7092a003402088e500820f1c24a800d00722244287800910a2132401588dd0d5a032c74f8cf7072a21c446b8819102e000410385f105e2037414380e3119a090c47081fb07ea1ea43d589b5134a0cf4338849c807301041e38495001a143c34b800910a2071c264802b1426152c06580010072233428783c700121254006804110a213240e380cb11a6205c01185650d2e284c2a486ad1d3e0e5443888d70002081c02b8ddd08ea05ac71582d705b2099c3ab80e311c2084c1058b0e81c718942f585b7156e0ad4018c031081100e634b8cf7063a0ce413286ad1d3e0e5443882ab0992235c4698819102e143c103805700722384109820b07ea038c08783e317be29fc24e8a7905ca1e7404a87f316b6272a071c20b042613240e3850f0286038c38f80cd0eea1eb437583831d4500ae1e38495001a01041ce88cf0746233418e839b0002002442880cb027622441a7810f0d5a081c01588e101c6035c4388e9f063a2db464a8e05177100ae40c86ad1d3e0e5431289c1005621c209dc39d119e0e8c466831d07360d3c087834d04860e9c1d288d711a6205c34b86ad040e3a7c1e5813b02b6238209dc4c90a1e082c07183a10e0a04ec029871d0e4226f437d86b10b2a09e2071c4c90a1e038a0adc265074623341ce88cf0736270433a85830599032e065885082972e44445414991920704445411784de02644f340e395ae1c744d28d630b2e129202ac3690005003e1e3800e8083) (ReplayFast.packedGroup 6 0x2409d85ad01aa0f1c00481ad092a03d429588f2835b0e44446415980a204ac0208393027f0f1c0ac8009027e239c1e38159001223743698a0a82b31a0c3428e6b11c6092c466413f915e33dc1ca887103b603d4295813e808304ac02080d5000e0f1c004839312e61b4c143404180a2010446d413b89b213847358008825701444288e17035a21aa08bc57d0ce62ab208ac09b018b14d4291811480a30c9c02083c7018a04ac028897111fe03ec342800909ba045c4c881ff1c022e6a08bc12b064e010402882b712e1014609580c5078e04ec02882b7022e00243428e570fce224a08bc4df01f6045c42488ad163234ec25682bd02b215bc56142bd80ba375a028c12b0276137c06283c704ca06ac02885891a850ade07d8da282770c9c020812b018a0f1c47a8685001204ec08b897282770c9c6628395182604ea154c6dd050f2c144b4412b864e010442f812b10d107fe0808537039b12b433f8330825704ac43586d1050d031618a8327008207fc0628b0112e103160ff8327008203140e681171a4625bc4b484d9068d07361938041039a07fc0628973131e092c4be40c5878e1a0c062800883ff0c9c02081cd10be21a40ff886a850f282c43041ff862a374c6c78861090e2a04425838710aa288470089e30d4a07ae0ff8e7c83571b746824041878e07ac341868500822394434897b108a263447f8123062a362c6c48ab1069e3a5c12e8ed3132210e40d58286808307ac3428041056e2eac15e404183d61a0c02088511cd60aa4471404183d61a1415b82bd0bca1a4476a8040857b391c72484d90d1e1b7472541eb800e07ac4c880070056000215cc60f0b310ade20888ff1cae350c154c4d91a690a8e1b4836511210a7e44588ab146a2e9c5c88021066d0a6e1038336825304a46c14287850e0f020ebce5f03ad066e2c18e1d183106663fd89b50336066454e833e85271a14322428986c20a22042c4330109097e343825e8523088475942898bba0e7a042c085053d0a1e0d78eac84cf198c62e426387ca31f2031c1af00c5097e2ec857a849f116c732424b89b2341a116c5db1411065664d8194845714946ff422783c21db210cc58f11b1085e24a8954841f1a9432942038c5235d20fdc6210c4507de22c840a83eb0c5436341eb800e0e544348cc51116304c47241d7831e01b43ed41cd862a0e540958a89087228b419780f70387191c43741bd845a370a074c6291d29001e00086dd135a001a033ca4315b9001e0de8001000e03a400080070da6019c0e181cd14e207d462b8a248387125436981c303ae24fc298873b182a1b04351862d1749075e35281d6838718bc11981f5144a268c2da86a10d460162033c1c30002001c36981eb11c2019c05489f91c49019e1fa85dd09961a94033887101ae32d438e89a5146e12945288d6083d704cc369849503ee02a41c381eb0a621cec3608b6517e907de352831700ce2a5435e86bb1c2a147430b80190022006c11e81050669026618a8d5f1c0202642e18bee83d724fc0fa81f70d7a07ac35d41f78d421a8c43f41f58a5a18cc36040e9870a03a4369839106e507ae30f851d10fd075e35d86bd1c2a186c28e8ba4839b22bc1b586a51d2a075c70a861f0399019e2988066839b14745dc41c38002275c003c00117860e4c00381bd80021b7460e4007800e179400086dd0d19001e00080070bd634dc46e80010bd634dc1c483950152064644188c10466085c65b8ca11d41032e40e8873042e22c2011c6dd17a5001e06580010dba001c0c880010dba06f45828022838308c4590402392ee008c649838901520c5c1fa8057099625e44a988f7106a24e42be8def0f161f046e6842115ba288c2ce8481090611246a541bd8746382a003c0cb000e000436e8191960a23720c2c71d0281001e1ca813300021b7418a8b051106368c6e18ba701fa001c5f7416b911a03ac0b5415d918a2f645448231043e36fa0adc317000504fe155818f031201b40b287c8827721c43a3886e826b015c13c4115909a1a9c00c40e590e632846518b2081c70c5c5eb40dd98d6221c46282191bc62a22020c12b10d5008e011804101b900ae36b802a81bb0da4455836511ca0d7c08a88fe81b30c541a880b904090276010805595ca25ea020c041004604cc1b4836501390106011836906be065400080550da62c140208315147d010600083c700460154369804080ab008c00080d906d20d7c0ca831500aa1354348800319be37dc446405586d20d7c0ca831500aa25f206cc36906be065418a8003115901065828e7a80572e7c296851d14be35ac67d4023804600ac02080d905de265447f40d9808200ac6178000808300ac03088688057008c1e3802b01c63662015c94510a5008e011804100560004072825901ba03642e840dd80020374072c4e11ad90366091897a805700ac20980230082000406c80e512f5042e72e888a81cb21140918ad90ba2291424783eb04ae27446c240d98056010406e8000805700040208c2f004703640208023000200ac27085ad15fa000401584e10b5a042c1b188dd0246362407280ab02a619fc59285690d1d0396072839510e103960728ea48217239c1b188ac804703640158001008213843478413078e05842d684950046048c5b78adb15b215a42a7867f091e054c6c28aaf069e))) (q (q (ReplayFast.packedGroup 6 0x945758002804b00945978002804b009400183c7007a1e1c044889101aa03740064089807a010400180250f0e204409980891142026448b84d115020e1c4364099890e134435283170132026c6844089800e1a0c5d588a8807b009400186d11416034404480030082039448b8387070a00f2072c6a506d236cc45f800701aa238446f89f917f621c2068c0030da20094505800301ca245c36880d1117e05bc6d984f70d421b9c29c8b8a81a3001c1c386830d0a08245d580d11706329454440e58d4a36cc45f80070d4a36cc34180d19756231a04dc1eb14f5026626884871a560c5c3528bd9066a353473e8405082502260128787000500960018b2f0049013e33b86a10d4603d2012c0030082009448b804f03961b4429b89fb16ca1b0435186271c35013e099804f09ca24ec072404f827e0222012c0250d4a1b4470a86bb0d7a185c2908e1a804b026c09983c701a20c5c352804f17b22a241df816117de00cc5f681f918822f7c11e8099004a1a4436984e4821b136c2d640dd8da2282a04dce6b0111008e08180ef0fb5003e4f782048007000c0868003132204ac0018991062e0e540a483308007000c011800f008204cc06e815b122e308404d415b8266056c04dce77000e25cc268809a82b70c740ad85e10b0606444b984870d021a9c35481fb1c61064600380d511ce038c465415b9cea001c4b984d103210376001897c8143040c077801c80070374001800f0082056c0508cc48253121c69584fc814304cc09480a10137026c6a640a187260282094c1291a6a06462438d2b063a104c07c89f119e22f9c05c84f30d5234641bf86810b0e0f9a094c3930251056e06e8003008233141c984d1014304cc46e83950141056635483fe82530e5444188dd063a2bfa06ec00309b6208400740cb878e0d7c0ca4003878e008c001803f81aa0032001c023001e010401f8003037a236a001ccc5000e1a14132800302b62332001c0070d0617bc1328133063a1a4427285a90006238a01fc023001e0104662803f000e1a0c34280dd119a23f41ca85e10195037600386830cc6163c18e8191072a17ac0e1850f0992071c63580dd02b22bf474f88710b06189415589c114ba08d41f787c9093a04a43d180c719b5070e46f8885174e2f646b28d2c83230da400182a282b3064446e40dd81ba238a011c023001d0396724808881a3350c044c00712d100fe46d80e3117d003e0078089007e22b4068897c807f00fc044804106ca003c0998057178626140e383850722245c0ac80e51a6a104c028897c81cb22344c585dd04220994424832703860e6c1df83bd15d2025416b88cb055601ac0ed80e5091612243f0820301fe266c0c641db892a085c4d582990fe1039607284ac83870f1c4468849092a2d5c5b682ab096626ac0728c7482b313444be413b81fe063a093c46308ca049a044c393007f0104099800f011200fc4738159027505763fd89b50a8905665ec89ef1bea232a044c97d007f0e2448b800f008204cc01f80890277014440f841282230dfc6d4408991ba0e54099808901430c5c1e388c111060aac4e68101022a3a9a044c39509b60c5c4608883055627346a4848b1d4d00fe1c48917072a003c04484d1090e34ac0508e9f10e20aac088803e8143121c26883950142368c5ec8d4913de040c0e14089872a022400741278ac61ebc20f41118a562804072c4ab06fe03b41f340a189a200fe01f809b9a6a104a044c8dd105e220a028c4d1120900fe26884870c05003e1e3800f01aa001c72140398d2e03543a5899d0ff63224149400f808204cc09d8039007e236c47088e711be001c26583f50a1e071c00786630d061a1424e85f111c6233467b87a304b20c742d3403f807204ec020813300a21a0c0d684e50d0a1a0c01f898f1202179412c8cdd062a022201fc68504ca00fc1ca800310e636ec0fa40898b362b942e3405182b200e609d804100a2198433180390546236c40b88d311ae2384473889111be015c26583f50bba143c0e38e5910661e8c3cf879d08ea1c044d387ad1b1a07b44e38599051603346a540398d0a00e447a81db117d00e634280410266026c4c588ad120200e44c2831517f6022204dc6850cc601041e3809b11f6224c0ca88f909960fd42878bfb093a0e2445888730f3e245c4d382ab138e081c072409b862a000c04d839502b9026e26583f501361e7c4d38bdd138d026e33184a1018e2a22028c0410276001c46d897312da22844b588bf03b623d41ca88810222026c103838900a2243204dc96b00ae25cc1b48969117e0e8c1ca8881038e13342ee8935129e04cc1e38389121a0c5c1558c83164208c43f18013016a026c0b28d830a0a0284087812704e207bc67f87570286025c16c872112921bb438583f90839045e19b832f0632320a088c3a3038e001c26685dd06d21a5c02b8935129e20c42dc82890492104c3c587cb100e25a43ab825f1662371408781110c6e15241338573022e108418783f283b725cc6608395110106b63488d6d1051056600388db12e622fc1128dc2807f099401f413b827604fe36e8073160a392209dc0070551014659082ab190500de01b83e68083010409d899100820144472886901aa0f1c22f800882770144020812b8726239207ac3ff095501060ac80510256010409f80d5078e) (ReplayFast.packedGroup 6 0x24e1ac8092814b03ec0a9405b8882006c008801907ce0fac255400580b60012039c57d07ea17743558a74800b26b43478897014a01cc42b8925141613544918927000a326c05588b4800b001454440a5814a17ac49489251416248c44b88d11a822b2c42b40ab8aaa016c06080ab11a21a345f185eb10ee2fec49440c1814a23ac0028823123e17ac2f2892912563504468829b00ef015c2648a750e6e00fe2ee8c79146e26940d48bcf019a032a01ac5db02690016002805b006a00fc08380c10d1a26b42f28ecb10ae01dc27281fb01c62342083c05b0d1d00fe01f89290bd6029602d868c807f00d4060803f014a234408380d50011041e05288d11246016c42b84e51a8234fc44b40a580b601cc061403f818200fc002805b1596029434689ad0bca038e0068cf30209029601a80a48183016c071403f924a00fc46880730b1e016c02880c11245014602884d1126e104a060c05b007e23444d6889700e6215c4758035124e00140638bfb10ee03ac3e680c1159a141428787e9125d03060f983f500ae1774266891f12361e643d1879f01821fec380870b125635a45d98c71084210742f2858b0ab610344a485cd075a13a2060c2490afa1e643d1879f0f861c0439f89a704be2ecc0a0827914462a3201fc0c1082600d40ba8119007d030601a805b007e066c49b4093961a1d444d386fb0bba08442be8c0914ea10542ce4005800a249c01ac05b0125001601a8033000a24bc060810700e6040c07e8857124621dc5ec81fb00e6215c02d89ad17f6225a083c55511a2035400488d10aaa041c07f803e820f016c08380e394162492060c929150e17ac2db40058d5a0014491810301fe12e44684005800a22d2055c495007d001600284950aaa029601f88d0800b00d407e8877014a24a4039885700b626b400240a58bd632ea02dcdb10dba22d4052803f11a2016c1188c2901fa21dc1c78a211205016e6d886dd116a029401f88d100b602ac43b8a5903e102ae1c78d550661016e6d88d9d0dba05d4052803f11a222d4368892310ae016c43b810506360cbc119822503f90016002889680b7209407587cd06320aac02d40a58dba05d442b80c103f6395447588b51b3a36c407188d1022a240c4928d4d027e103444b80a5015604046e840ab890e13440558dd6814b121c26883ab020602ac257892907de057426680570bba029208ac317068604540818c9e822b27bc3e640e3916a1b740ba86d1176212e4155811503861f34036814901c6004420085350c56118440684b1031e11ec33b811c81c71b740ba88b501821b445d887910355030636e8db11b3a22d40ba86d119ea0c7407188d1007e12e40e182ab022a1f34036814903de100429a862b0b46063c0c6846101821dfa0f7c825176e1fac353861905620bdc54940e399ea05d442b8be303de338c0718877124607f644b8929000b13240028bfa83f737b464d889683e32e9c3e6417580e605d20f7cbd9032a2a220acc6a702b106ae20981199a9a2492055c1ab104a2c5c4998223046e1f34245811880e707bc0398009124a395426c8315015507be07380f70f9a0c6403980090d06249472a892b04b62aba039c1ef00e624ba0f7c6d301272c144924073916a28b40398903071e21dc04982311d1104f621b89ba80e70c5c1988e99065d00161c78903062e146424a8171104a247c09980d706620cbc45a8033040e08cc10f8225020a24a444b80b50172326c1b08b85113e0e6c1df83bd17be090c34b8095012e17940398691124e06fc49281a90bba015c38e87370f561ffc5ff813d04ea00143308c4683db1a6430686b083d71b640f841db85a60a120e5c29905c60ac20e3cc11052a23a20e1c2ab022a03fc3e641bd8da600fa001c31500062fba0cec6c10d7a1a8c637419b89a2249205ec0bb017a00aa0cac03301de1f3410f88b48327134468c419193921aea0bac00901aa234208ac0ed022905860778b2082b700045da88c8825f068c097415583f207f41a64115864a04520a4c5231a7904fe26889df1a761994482412b86422dea092cb4b1af103d64b580e589a225d206ec2151aad036607e8ca681971434283849b008100160ce80048187139434740a58f02107204fc4130985000e00182608137254c49c8835140d02661af80cb11fd0226618869712c90106131859c80631a8c00c400f801e098c2ce8d4b0b3100ae3538d96804b1164018400f8a1631ca006c01702a9000e18a8bef011e0b4c5f689e48003009400088e51326000c0068495004a000447286ad0d4a2324490839116990036012800111ca035400183c700560032000c0250082000424a80030d5a003c48b88c9044a0e1c4458b4d139a19e4490400f804a01040008317001d0006020809b011200941e3897100021a0c3428099131a23fc18b825915ca0812020c041004a000c04f888b02022f2a04fc003004a010446481930d4a0c5c4908521047614dc14c89ef02d90106012809f0136000c04486ad008204cc4b884eb0002198433186830d0a263447f831501b226243108d39014a2bbc21984551832066c13586a5034e030a06cc3151156260c26681c70bba0fd46e68701158e031c19b8baf01a30494464409f82ea010204dc003004a00aa04cc6830d0a263447f825901b2027a044c02512f500f608187b2804b)) (q (ReplayFast.packedGroup 6 0x19fc18d80a911f21aec70a81050c1614f400f84f3034e25fc0d5868b1966027a0d3c36100ae035c1fa84a509461e643d1879f136a1c044d383a9159206ba05fc8630592260c4c286d509ca1a3445282d7026e06740198105017202fc0d38251135d069e36a81ab013e13cc0d3855103660f5a16bc05712d604f446f8983130a1b545448331066e23e433c820706c21aec2d5897f00e609fa164c0e5130506764c189850daa067211ec32f066200cc36a89af047a1ef40fc8a0b140504de09e88df02e204da115c22b03a2012a128cdc10c520bd435d8e950d46094209ec13d130506863528d9f076609041eb82e7034106ee02f8156835f05140a081bb161d04b609681af03460f62138c04906f908ae15183d507720b32083c10700be022a09fc3cf1aba0b1209ec0d5130a04f44b5813f000e272209fc13d12d60354003813d130a25ac115829310c6036c4bf892707ea132c6bb825b0afa175c0ce8505094a1e7c4d382710b3a182c103820f11860bb45938191056a0abc35186a108ba0b3c09f419d833a1af2115c22b122e289c461422b8716230c442862f144a209c11586a11c310676350819d11850a4e5658974827b00046d3813c833b06740488ac10d7a00743198030827b125407a868e8253234458388de81f31344243812901f204f469340af8766367c1eb82c9034602bc023416d824a032c0e88292802f005c14b82ab02d9051e24386808017002c0a34135801604d2092c00b02490b460058c2482a7002c0a94175801605d209ec00b0279072e00581ca838f002c0e34037801600da065c00b01950446005811084eb002c13a42cd8016273a165c00b1cd10b1e00583c8858b002c5a241a180160682161c00b189d0b060058604857f002c6d442bd80162c6a15bc00b14710aa60058c1084ab002c12a42a38016303214ec00b17c10a6e00588588527002c3fa428b80160f9a144c00b07d90a0e005843a832f002c21e418180160faa0bbc00b05c502560058430811b002c45c408b80162d1a042c00b14d9020e0058a608097002c54f404980160eda023c00b0129011614181231b0900ee005845108b601b40b1817b0fea2dfc15a899b052a0ddc1ba8085012900562a581970ac1004e40a84be8017011401d800b002a004c3d988450096011c26889f08077002c00a80130076052400a800b002621141e38daa807700540058013007601243ef407795961eca024c84500921a3c422404989b21eca01dc00b002a004c3c9803b17a6211201dc0150026002c041808d0116287400087cd02ee0d84024801d108a20b401d87971a822fec3e487a500f601dc1038a21066e1e2464782f50302344a143ca7503721cda051c5b9014501ee5d4807a822b045403d40038b72000a083c10700f5027e2dc809e801b16e40064039807201ea07cc5b901f109fe5d5807a84eb2dac03d42718b72340a135c5b91cad08062dc820084cf322c03d42619a5e01ea12ecaef00f5096e67c807a84b324cc03d4255954601ea125c25d00f508de12a807a842f190403d42158c7e01ea104c58b00f5081612c807a8407178403d41ff8bce01ea0fec5e900f507ce2dc85f283e316e413041ef8b0601ea0e4c99900f507162ef807a8387179403d41ab93ee01ea024c845106e00045838824808b00540058013029221142f88049008a286a0d4c05716f905de0bb81c3035220640d5881d00920054005804700260e2c3c487a506a219e40e281c90d7a36542928440838b1b5442241c3802a004c0058148835721240bb81a9071a20620d4c81d001607d46e94177903a0234045808300920054005804700262cfc18e83550766052600087cc827f006c14e407b80f62632051c2d50c8501ee051807b195903e624380f881bb03743c7413582ee071a092c3db07ae0bcc1db40b38d4a1b5435e407b800224ac0a480b311c604d448a807b0716222203dc1a9131e01ec09f81250d7906a605988e3026a0e3448a415382ea077460883b702a505d61eb817507b504d6000892b108204d40d483b702a600044958135108206a41db8c1107ad06a617f81dd07b505d617f83b6826b04d4000892b05ea231a09ac8890166238c09a817511520844000892b1082367c06588fd10ce0c141ac8ade824b1aec292812482eb26340ba89ac818b03140c4419b876611aa0c6c48709a612b209ac987000204d4495417580020524495411d89be1a4a059c11d014500a601480b28277021c04781e8823b04744c3813595522632092c6171bb10476463898d078e36bc092896f131a047409a8cab01ae263409d88fd130206fc34681390f461c0441488a906c22b1a09fc6a30d423762092c9ef024a2e0c09f8336826b219c4638a2d1706049409a411d823a22220a9c2eb07a9052636f898c828f0f6c1eb83bb168904fe08187a68277263405186df027e0c54197833100661a34347813b028e05c408280b906a209fc5f44147862a0cc41978841111232940aa8b4703ba303209fc315065e27bc09288c682770c541978331145a00cc0a387a7146a2fa209ac33701ee1e9a092c231043e1e9a08ecba71706329461487a6823301b409d40a3800224aa029c1c500a61594051827a822b160c2f141078bce372c57c40e3973e0494350823a81970f6c1ea81e1076d030605586df150a1a3a055c6df1375) (ReplayFast.packedGroup 6 0x244a7816f12ca1194231809b113a01e42878c690f5a1d944a9841f1596015c42d4007800e043403cc2ef0d1d001e3318075000e235c0b789650012253c2148427084601fc03e807908ce118c28784c718d235bc3d583f5134a20f45898203018e1a1c54488f080eb001c46b816f12ca00244a78429084e108c03f807d00f2119c231868d021a143c2638c690f562694050865f0cc639643f78d6f162620f430583ef018e01d42d740a18d1a05bc4b286970012253c0b7896508ce11a4231810d0a1e131c50a409b8012253c12d890b032100264a98961000e235c17f8009099a028442d400992c21344243800711ae0bfc2328463001203ec4fa818d095e175428283ef1a3631a2004c96109a2216c0048cfd113900264b084d10136015c4f4816f12ca11942318009083d026e4b0800711ae10a4213842300fe01f403c80a110b61a0c04d84d1035a227402b830105fe258400388d70142216c2668429084e108c03f807d00f2119c18a869115fe175443e81bf024d0c0634288f085ff0bfc086c96102ee043217fc96105fb04ec347413d827a1a3a17bc1c30d8105be4b082f712a61b445e9868f1416256c262894f0d0605ba17bc9610002247c36a807a85df04f44a9415d8d0a05720d4c5db0351066634281988187069406142eb8db203e2174c55509d507a62aa81e885cb15542a042e38aaa14ea170c55509c90b7e2aa855085bb155429f400d8aee003216dc57500190b662bc800c83c7078c00641e783ce00320e9c1d3001907560ea800c85af153400642c98a3e0032152c51d00190a7628d800c852715ac00641e583ca003212cc4cf0019094626b800c846f15b4006421b8ace00320fec54f0019077e293800c839314bc00641c38a5a00320e0c52b001906be298800c83571b8c00641a78a5200320cec4e1001905f636b800c82ef1b84006413d89aa003209dc4db001904de0ef800c823b1b4c00641158db60032083c6d905f6032a059c229022900262338469035d001e00381c301aa041c42d8009027625940d3817d01660032004c009113a001c0d5895b020e216c6a08176820f001c0e18001123e1b7c34984d912a5002600381fd001211b44b24009800e0354004885b04b605f40068107129e02ce26480b2820f07f40ce40b382fa0034356850f011331a43d487fb01110026003825b01aa05f436f8008800f043400380b312b615f44b0846708d2035408e889d0bb2041c3e388011bce259436a8136823b258400380b312b6035408e4007800e258442d836700c22272059c10d15522582003c9610166001c44e81c1027a256a0e0c9610166001c44e80d501f20476617800d0be21b7c736811d15aa05bc4a740078002247c00385db08d2119406a81c110061c3c2e08243049223c4646838d121107063568088832305bc4ad40b38166003442d800708ce11a4232846301aa064444e84cd0bb6015c20f81af8f021fec6f34191801a25842f881a708ce11a423180d5099206420d3c94f033b277c4a941918a1e1a5c50a40b3816605f64b086e1021902ce4b08b0512a5001e4b089650166001c42d84cd001a1e1c4a9400782fa25844b28191129e254c58380068323258436989ba82fb02cc4b08965001a04ec2638177929e282c4a9410d8002247a059c9650166253c086889d12c203540b7895b0002247c36a890a82df11a423284630afa175c1fa8d1c827b11bc4a941379596254a086c95312c211a4232846301aa176c00386d51596216c06d8057083e1e043c587c30e02170456381b5049223c414e88ba800f258406a8007123d02ce4b280b3001a04344b040b392c2259406a81370f521fec05981370f521f0c282896112ca04ec233846908c6035450a8667184e041a09bc13d12c902ce07c8c31016604da09ec46708c6157c4b0813b0a0a05bc45d413b8daa03e209bc69f1211041e23284690b7503e600080be81bb11d42898564817f001449640bb81ba184204fc1030381007e0bb82ac801b02fc0008927110a260c07a809f003e003405d40bf817e260a072c2cd04ae2aec52040c5820e072205fc00d017e237a061c1a3170902fe1cb801e817b059406240bb871a237a058c21b046e07fc66440a3862a290411382cd01162c740a8409f82a6244200ec587051100360068863003a0cbc19b80f7013d00760068863145a028c00e8b831185028e11888c2814328b407d84df06620cdc33f8319006e12ba006c0011b3a0004493813311862e0c07c800d14420cbc19b809f005a32f417a813b1a2500360508001124e02fc07288c30462027c1988b83003a02ec07c8265026632f417a813b07aa069402380b1001a0f1405e80a316aa196470c82a50d520e02006c00d018503e65c1817102f903960008d9d00f502fe45280011606249a050c8c301422e0c05f40a18632027c0508c28817f039405f80a1066629ec243897481eb00046ce40bf892a03d44ba82590d1603e204fc3190636007200fc01f0002249a00fc983130a1b541498983130a1b543478137110a218c164896b01ae13140ce8505027a237c4c189850daa0f1c34685d5003e17bc0fe897f0afa0fd4252879f134e2b742ce860b040e2bd40c8401f9306261436a813d11be218c16484e50d1a17544b584c5033a141409b8885127a255c45282d7017e0cbc5108bd90cf2)))) (q (q (q (ReplayFast.packedGroup 6 0x21414d80d90d761af430589a10a4222fc033813881b309940728051115e23240278085026619e4352832f01b209ac459820711620eac11540e580a222bc464804f118a1ab402f808b174e0394063810101fa22fc3c48319065e081c14d8ddf0f7e1bf4566850517ed039602888af0d5a017c1988679137101464648051111e1ab402f868f009e23140428d41117e134446040518d5a017c02888b1056e06840f1405191922bac02788c1111e0ce446286ad00be232404281331a82014445f404f8d5a017c02782190d75036618a823c818b22bc43780d91511022e4648ca90011021602a81eb1191017e0ad88ca80ab0154464405d9416230202ac6df0011008645589ef146a00840118336801705cc455805d0176002c02a899111ca028c02a899111ca095c1cb83d30552222a02ac8e505d606840428916801722ac05d805f11ca002c1a680550766245c1758085856e305a02ac8e50766394c48b400b9156017405d805500be2394042800b063a245c072808b018a23246f58e52818b0c7448b8e5306a61a2c190867f07a6068c09780c505d206d416f84ba818b0a4c10d868b0975021604280c481cb114c66a40c580fa2642042c05f010a02ea051c3b30d89027612c897a810b2254472405f813a2f6202ec8ab01760bb44644055915608140ff88c905e20154642400b9156002c05d404583860a9400c400b8016048c7388a4100ba291448b82cd02ae054426c8e971cbe305c472400b92f6011408d800b00be08bc10e87b280bf017c022811f058a067408d800b040e031475e89771d1e0fd42be85d711ba16743df86fd15a6220c0cd82c1121d016e0cb8283012a0b9402d405f94b625ea022c04500bb002c13e805f01160d4a022ca41059a05445378917148a3a2c441800b00661ecc051838b11b9002e022800b057a0392022c05d010a095c02282cd027e0f1c6c9897a827f048c0dd823a810b04fc142805f01160114042405d80ba022c1d983cf00be245c142828f04a60d243448e61044e222c74b838b11c901760228abf00ba047c0a682c5051e1a244bd405d869e0116022805d050a03941a283d280bb0b140e88045023e054402e80f1062a0bb445782ed063a078e0f888b280bb0bb418f83210f1101160228281058501160728321063e01743d9804509b23352062c2750189074e0f181d3008d06062458180836706cc2a942cf85f60f4a15ec2e7059907a60c4802d0315069617580e8811f045400581a503aa0b141ea408785ea344c1568087011e0b3c1ea83d303d206aa14dc6df00f50a461798bc882f705ec0e34263853609c2009c67f0636004a11dc08b169e0af211cc1ab1979028e073811b0145030e1518d9f0186012a111c04906f5080e15281c30dcd06d615282e91691069604581e70015049e1ea83d703aa0b12060c0c112e103561ed80a7856a0abc05380cb834a088a060c07f040502be0ea81e7008d01fe36f807b018201fc1cd86df117e0bd41ea407f80fe2c0c450407f90be032c36f83c7155225b4108807911ea02bc48680d500fd01e61b380791685035606a8211045623d416888be8197032c4868aa70be2228446d86df00f61a0c0da83d507b60e6c0d280c110be048447a8b5d045625a4103813d022e07a2090c3b901162f64544868f0552079c019812702420b82115c249061a0d840d48a0d067906d617a88be81972a9c2f888a10bd6236c36f807b14420c5c0a981750662081c01980c701960bd402589af03a20412065c1b507aa032c6cf804910be23d40f383611ad22b8c0d44223859e011a101c0011245049609283d503ce0122057c923191a366c0578a6e83f31f5431e404f965e013a0f8c38b10dd07ae4278acb118102ee000892c800f001c05d403f800e00fa007c007001d06f6003874e8083001c02041ad800e098a0c9c00707e506460038c54831b001c376416f800e1bc2040c007010104a600389b280b3388c4b8404f951e013c47280590d4a245c1c5888b05d6209a093c1f903e103ee08a82f68143079c045404f809e08cc4644079941a06a202cc6a10d46163c5e0404f809e18b403c404f809e028407d81270d461a8433a85b50d82115402c41278daa06f2086cacb114503ee00081eb1259028600086a30d4219d43568af514322fc45088bb881372b2c46e40898252237203cc6a30d4219d400c801b00220a2c2da862f1749013e35186a10cf219d41ff804f0b6a18b40008bb700f20cbc5f8404f8d421a8c1ff86770112028429984b1009e026c11180ef0129026e472800100f224b2027c0a10a66013c04d85ab0d121b02050c6a10d460ffc044809b0b5619e400c801b00021f3403c8bb901421b0411d8331094e1a3a050c6d5151d026e35086a307fe19d42d786b30d1a2a92044c6a30d4219dc01980110a6612c203cc09b0d421a8c1ff8675011203ec08686a10d460ffc33b895f09620c9c0508079011216ac3608c770522056a050c0a1021b022444540a18d421a8c1ff867712be12c433a8089014203ee55285b48143087463b409b8d4a1ae2044c6d50d4a02a435086a307fe0e2c4af81931c521b0203fc38b110101f617580e280f31a8c35086750b5e16cc316862f003608e203ac22b0545002600088b4800f2584004894f02de25940038075021a143c263808880eb384c00380750baa) (ReplayFast.packedGroup 6 0x4cc0ab803d018e0a6c6ef87bf0dfa2b3465f850517ee00c2090c00300b6024406084c9026605540ab803d018e049c6f181bf135a0a6c072824b114e0f5409088fb024a0d8448b8aed14421c8410386fb0351049e5548154824b229c47d805706c20c34072814507aa1c6c1cd8ba2812300040484111871e245a048c6df000900f604883c7045e0cdc198811f063636ac19b811f06620c6c11782bb0f2607d408887df06c232bc3cb805b0fc6000c01e8bfb0f4900f60488125007a0cdc09382250096073c0c74127812208bc198831b066e047c08883e9050619fc544800307b604b40e782df09861eca092c3310cf2097a088c091045e0cdc08f833106360f1c6d58076812300041178337023e0a12022c80d008a12c202dc09102ae016c081811f066d024608886d502a2282c04885210a66386a048c1110daa055c4f78a0b01221eca088c127023e070c092812f007a27bc088412f824e04940ad8001124a06542688a7a824f28cc0aa803d065e27bc19b867f0206044608884d10f65049608f81c3030103d633b809f002e0602022c22f066a047c0c0403190d6337c0b5400381ea1a3c07a813b0182067400181db02ae04f40d0812f024e015443088a312fa0d8414d8057006201cc3d980e5038e081c01681e2806303d40ed8151033a04ec5d380450061015607a81db027a03940928055122e0e3c441400381ea04f4347819d11ee076c07a813d151209a400141db81ea0004607868e834303d409e897702b608f433e8262824f06dc093821507b602bc0a781da8063024456086bd020a07ac10e80308007055c07a83150546000c0d08bee82bb0eac0ae4285941e1f3208ec45708b612aa004c11d0011007e00f8008817b02f400441498292002201ec03d001109361268008824b049400442819ce6002213ec291001109d61688008834b06940044087810e0022053c0a7001105b60b6800884d71824004409f813e002200bc017001102ce059800884cf099c004403b807600220e5c1cb001109a6670800881d303a4004402b805600220ebc1d70011098e4e0800884bf36cc004425b8556002212ccaf30011095e3f8800884a72c9c004424b997a002211ecbd7001102460488008847737ac004423996e20022046c08d001108d659c80088107020c004423396da0022118ca8b001108be52c80088457291c004422994520022035c06b001101a60348008844b0a9c00442218542002210fc2990011087630f800884371874004406d80da002210cc29700110856176800884130acc004420585620022037c06f001107c6318800883d718cc00441e9855e00220f1c2b50011075630c800883a318ac00441c78c5200220e1c21f001106ee11a8008836f089400441b585e600220d1c50f134a28dc3968cbe8343092c05740cd819a2caa067c0cf0011067e671800883370a540044199855a00220cbc1e5030708e4004408181021f3a0bdc31918cd05ce00486a517261a8408ec6330db20bd41268dea813721a408e809a82b708cc00441579706002209ac6250011007e155817b03ba0aa40e38135052a05940bc801f006e20342588677044505560008004823317744c440bd855631dc08c80bd0fb505463508b4a829b085452f41498d5204dc1648167031607a40358262827f0884004413984120a22097c331066e0c6418d8ea6823f08c40044117941625f204ac2290011016e4f78148807b0f1c5c1803d02ee02544f7805b046236aa02dc9ef092a0cdc08b805a812b2e0c16e8ba71856036201eccbd007a025416e82930d1d02565c18137174e060c19b823101b100f65c1849513de282c01e8703022d00f650589ef170600f44f78b83066e08c404a828305ca0bf202dc103094e016a06cc09505060b8a04dc13d10c10226472803f8002234414d80010112237404d8851025e17c4448811f11c215f42eb868301b2000446888171416236c01f87c50e3a002409f863504be16f446682d110e22bb409c82690f3e269c6ef413f823e23842eb88dd01b2282c46d83f5025e17c4448809b10a2015c26688170002234401f8783084211cc17a86590c1618a456e88e70f761a5c731403f899a28dc01f8add040e182c06ac00905ea03541ea409b81b2026a097c0d90d19048e5b38008823f000455488d08227177426583f5134a28dc63c81128237015c2ee84cb07ea20cc2108783134a28dc63c805e8227017c24e40e585ea002206cc6df0002234202ac17700a903162a487b881870c9c2d2886881170c9c042c60110d101ee00588fe80cf06dc1d781130332152c0cf405f8cda120c15c800e80bb0c441814055826e0f6a028c2070d5d013e0d583d707aa0754025400980aa0024028888f00ba22bc02788cb071a0e5c48b82c710dd014602e88af010a014400488c91552349202ec05d111e2324028800900f6013c4658aa9118a017c45880c311660e3c02888c9010a04cc004807b00ba223c55488c500be22c418a8327092a031419782a30242055202fc08500ae022c1b0807317f6081c437833719420cbc07e83190f1101764d688c880a322fc02e88c8809f0024356805f1192022c042804f118a014445780e510de019c447825b146a0aec06c88bf02721e7c4d38ddf15ba081c3058af681b327bc081878880cf039443788c9009e2314356805f0116)) (q (ReplayFast.packedGroup 6 0x4bc048816702ca0b8c11c80290432036207bc163030d03d6049817481cf0c8c0b840d7800a2622053c18d04f202060b58080808702b40538043008902be0c0806f025d02961388163008d01d6098809080d3058c1be402f840a07a40178070805301a422d84510052078a031c1bb03e209f2027c0051321010e0fb812e801b051400280bb001a0404044400d8086039c0064043808601d40604043826a03cc021860b0a0a001409e898915ba0fd43df86fd094a035c0d18144808706ac22d80e300ea013c3268043087e150c052404388b6001452f80750182013c0e280e3032e03cc282800500c607fc2ea84f309ea068c07a8991015e010c1f0840d027a22ac4c484c301ae044c02b810f030903ce265813c815f00144c88947108604f4455898902260fd402b8a4a813300140dc404f8356013c04c80e50cb502660d5864f038101d60ea845b053a06d2027c04f00ea03e2027c00505aa013c05d4075815e060a031c00500c60264042807501ce23fc4ca892c813302640cb80f88133018c03a8005013206ac0c180af01e60b4c12940a581260f6a04cc09910d1018e03a8265000a002a006c1e50356116c071806307b6012c32780f703ca003427981b1014a150a03ac0050176001445581cb00ea0d64016808880c7079402783db00c6012a03ac00511fe048403a41cb800a21a400288ab000a07261b48361125a00ec47f40f38576053c114406381e6018c19b41c1846e0f6a0dcc94710862624455811b027906d60028a5e80c31b640304195832a0f6a004c6d9001106be0bf86c0830f062c110837882e3086400b8167070101464d28d6300a206e2082c171020901c60b880708123061c048418b831602420c4c189012106a60d78090834b072404841a3859202420d0c1cf012101ae035809080db01b404840f181e2024207fc0ff012103f607e8090833b0774048419583b202420c7c537012103b6076809081d703ac04840f381e60242037c06f0121060629a809082ff14e4048416782ce02420bec17f0121058e0b1809082f305e4048416582ca024209dc26d027505ce1ac828682d70eb42714159886a0932041c13f0105055634389da82a70d840d440178646005a0a4c181057d04b62c2812c828b00147374031864e00c203fc31700fd034600180d0813302640fd892c827b0014434413b840e09bc6a3833481cf0bec0d580e6826f38140484133831a09ca097c18f012102f671e88aa805b09ac5168157005902861cb8088807706ac15180a1009d00ae099802b0075007e0488089071a02f400f8916825b086c14040bd872e02441c680bd122d04660028118824f149404841258a460242090c005035602ea080c00501c62644000892d072e02440a486c481c705f407186a3054a1af207dc0050cba19640f9821681ef094407ac00512f500c600280c306ce00c2071c00501c602ea077c1d304a20b2a073c1e507b5038e0be8151000a35ac07d8a5e806300c430040df834e080a06dc005115502b60808090815701241bc40a98c2a07e2053c1c10121017e51b89a50a1e068c24e821300bd024e09b8090801303a40044091800a222a043c1ab0122013a041cc6304320c8c0ac8223036a07a203fc48901e901de09a825c8077001441f402b871a0014434891703b2096c03b8e5f00561f6c036818702ce00ec00881d5039500ae19281650056061c035806f0092020c52f407784b6397c59a81d680e70e3448b831d04aa07840464009838e1aec00086a1000a24b40048a8e80c30014071400f946e269463c80cd001d016e16c82db05ae139a026c103050219f412c403d863603bc12c400580b600f400080050dbe01340308003015200fc0a983971095016e0398001000a0134001803f0dbe016c03f8a0b16bd01ce0008005009a1b7c043405b80e6013403b80930002001436f805b07ea143c34b80db159a3244072879f0c16269c6ef820707b6029c1ea4077809a000400286df15520184054815300ee221a049c0550099024602481e702e9021e0a9807980c2245a03bc39700b501ce000829b000901360268073024e000400281c7041e194c35086a30012399a039c001000a0134554898a809b013400080050dbe01cc4d688ac80e7013400080050dbe069412f815116061a8c004836c809b0004002803d009a21ac0b9825e809b016c00080050dbe08446a0807f14160a6c0268883071602a4074897c809b000400286df02a609d448b80ad075601e201ec155155200040028b03012200f402689171c6e01861c6805b800600fa026c16d02a900f60aa80ab159625dc0aa807f159609fc0268003007e228c1088359045a024c039810f018e00f2026c09100020014565807511ed00f606f804d14ee220a018c061001500b63ed8003807a02440ab800301ee039c03b4003824200f40aa81570062312402d80c1018e000c425802d0fbe0c6c197820715a21e7c4d38ddf053500b601e815502ae00c4624811f005a28840434121806205540908aa910c904860488121007a0c6c0ab80f700ed04860188157007a0cbc11e811f10ca039c3cb40318122055434681210266055c02d80c1007a031c0018125065e19e40188acd0f3e0a6c072824b134e2b741ea860b014d00c6282850f0d7a00c2092c2070242016c04880c107ea055434680030992) (ReplayFast.packedGroup 6 0x14cc56040018002022400b800d0042013c35c80f90daa03a200ac01501110086000808901f200560038015001b0e5c00b400181f2001c00188ff0002003400ac0611321003600b81110006008412480d906c2003400b81bf062e133400a871b0e6a054c09d8034802b000c04f80f9002e003406b80210492039434b85d90afa1a1406c8361108626d43e187fb123a055431d8015040e084c10581610dd21f6c0c880cf0432025c0e88070802b015c1b0803b0e7a09da000c00311fe00044c880f90006001c0304001802e044400180d90042003400b897b0a2a0d840df809f0232133402b801502c2081c000871b0e6a1ea4669814304ee014c094401581f2039418b809f00061f6c09c80cf028e1aa40a240018ff603e40018017001a145406b80d91086039402b84cd0d2e1a141b081bf000e00ec3fb873d0f7e07b4358827704f6182c3078247048a033c3ed80b5002a1674000866f0e3a334c0544015801a035c1fc81930dd2321c06240018ff626d400b800d0a2a1a5c06b868506c206fc00080070b3a19bc05480d319a61bbc38f80650f5a0054040403b8ff6015c00684cd002e145434b80d70d0a0d840df8001000e1c8c3d8872519a631c406e8509138a03240218a37137a01040f68193061e05a200bc01701f1006600c83dc802f005c02a818f047500be103806b03c5005e027803b002e0174044800501b61b14072802f006201b40d0819d00be011c02481450336059c1bc406d81ca003c03681d5043e0814035817d015501b600780af003f049452f4017809e00ec0368327071a245c0028265003e060409280e5002d01b604480ad02c5017e0d0819d00960124023819b027a081200bca5f028a087c00b81e904ae01b411f40558d5a001c4b88db517120544083403b8182001e00280070195009e198833706360342003c00501f20154003897b072e0e3c0448917076604ac01d400780aa001c0448a8902ae052a003c02710d2387c0034055801a009c43484c91086251c003850f0002035c47f868506c2177402f8057023611dc3ac871d0e6e1ffc63880cd0102318405340438e6e1d641b08685001a014c0408132804f0004013892c800f1254003800c804f00b40158088801b010c00080bf001a25c40bb802712e62e240a880de804f010c006805512e10036002800d000202fc0138075013a2644061808f011501d603a80790172044203cc075004e0034005829f010901d60068027039221a2013c00d000202fc0f2802d0112009c4c88115054601ec05e4027805a02241cb802d0112009c00080bf0d8a079445582cf042a002c01783b5009203c4077806b00ea089a013c02d0112000405f81e5001a38f404686c4801b001400080bf0356000405f800d02da003401689170112394c00080bf01c2003401686b901110036000800d017e05dc05880f5001a01e4013405b81ee012a01dc0d117b1003600688ff000200ec05f400d800202fc0d58001017e02c404981750019003e097818900de01b40b2816714be005c3ed400d81320514006809b004e010c00080bf0162024c079805b08e6003a04cc001017e02c404980e507b2026c1328339004e03cc00784730cb2197404c81f3034a068c0a640998086016c16d80e30365003e434805701ae0fd408c82651086251c04c84210a2e1e2c3c18701001d038e00080bf01ca0b6c07d81fd0789026e00080bf0162024c70788aa804f026c00080bf013a02c404980d7004e05dc7078d41023a22b2070c11503522e7a058c0b10002021c05f40b991560e5c0cf80888163245c1c78001017e1ae404ec089000601fe35a899080cf047c07e8334808703e403380b9011201fc021402380062a240ab802280ff0444001807f013e02746eb80b100460a740ef8017003502e603380b7810e1b1200bc6a7002d02c60e681030292070c03f8219095604040fb82088087024c02140a18142264203dc1151c1d019e033811505fa069c5cf4067932205dc08b405d80060082018c0ed01fd00be07382350d521a9c0378a5e804f038c4c8400781b600144b8802f10d2043403d897b09921a142878001017e085434b800703fe00c404482bb016208ac0a58027037e041424780b905d2053c25e8c0305f100c6017886912e2035c01883f5021a25c428780d7005e21a4264807b060a03844218947071a1a5c1cb8059064e1a140058c91197e183430787990f461d54033810b041a164461c80b6800f00bc4bd800b01ae15f434582e9000e02240db8013065d001e06b897107ea01ec342810d0a1e00bc434800b1086251c34b832700b20c145668c910f321e8c306860f00ba1f743aa8481000e042a08ec151023a1a8c09081af06d9043600280ca820f05fc093402f805e00b40448001005602fa017c001017e00bc45588ad0daa0432065c001017e00244c8402f800a264400080bf042a071c11d86d9020e056409882531c1e0784065802e816f05bc0de872902be02da054c7fb01ae15fc2c081ad02d21bac05480c480c301844b84045815a0604200804482c70cdc4f780d080bf0fd402f413d82f20de207fc0ff0fb504c610a8194824f049c373410b811201ec0428059161503c6078810a824307ac146411d8d76093c35e407180e20662089c00511fd040608e8cd881b3000c01688688137026c435402980d6))) (q (q (ReplayFast.packedGroup 4 0x25c4263850f00760e5c01a8e6f14be017c03780510e3a1cdc0a0810f04c20d54121801f0042115401b828a803f007c00d85d51c0d00a61d9831d0462090403480a502ca012c0148063021100ce0f1803302ca042201ac31d076604da006c03501761ad4006899101121b1405d8035010d00e618d80eb008900de0b2818a8047005c0114035806e02ec0068089006a00ac4c8403591fe02244c8804111560d64008839700b20e344bd891705d2004401a801701ca017c01183d3040e0e6c01c8b0a8083005c02040238046014e01281e2802300140084037801202ea008c07d01f200444c88053007e00d401d8017003e00dc1c68397122e03b402f806c803b0c5401e4001803a0002031c06300010146028800080ab020c000405380ee0002026c04d0001013e0dd8000808f0254000404584b20002021c15b000101060598000807f04fc000403d847a000201dc1ef000100d60e280008047048c00040218806000200fc5af0001006e2da80008033161c0004017826a000200ac5ed00010046044800d84ce0002003c001015a05ec01e82590fb604b47048045003d000600380f9000224d44a3800d0daa005c62881510036004400c400d8002251c001803f001a252a000c0070182001400080f900460052000c0070002030200bc0f903d6) (ReplayFast.packedGroup 3 0x4426389910a1e022424a8397071a245c007805f002a0ecc18e80350466297c037802903c608141bb804f007e080404889b10fb5005600588691156015c02f8089092a016447f83d302e600bc024400f85f6003a008c061014225c44c880890d8a005c02f8055006201b2007c047002a008a006c0390cfa0064033828880170014005801d0019002e05d800901762644044800d00e600340448991014602244c8839713220044044800d00161b140498035046639bc52f81a500de062c02d8033001d002e05d89910112002c039800c8017022405d800d13220e3448b83b304660c74005886900ae0994061801100b2)) (q (ReplayFast.packedGroup 2 0xd84021800313de0134243800119321f6c00d8045043212a406389170e4a057438d4007800a000c021800d000e005c0728008801f003c008c02d0009003e00580050d16000c01e80270cfe003c1748d2712f5003e02e80048013014c00d4005800a002403f8089016e00260048991011200ac00580e5002e) (q (ReplayFast.packedGroup 1 0x40d58005002e010c06a40018022002c003800f000a1a2c00180430226005c072897b03d2078c00082e9004a004c00d80450cf6349a000c00501b2) (ReplayFast.packedGroup 0 0x7c8005003a)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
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
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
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
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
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
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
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
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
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
  intro h22 h30 h36 h43 h58 h60 h63 h64 h92 h100 h120 h122 h123
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478513 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3883,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u65 Z849 65),Z1756,(R u101 Z2738 101)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3971,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1002,(R u57 Z2070 57),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z485,Z4048,Z485,Z485⟩,Z1229,(R u101 Z2320 101),Z3339⟩,⟨⟨Z689,Z4148,Z689,Z689⟩,(R Z1498 u94 94),(R u57 Z2497 57),Z3652⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3908,(R u1 Z38 1),(R u1 Z38 1)⟩,Z897,(R u36 Z1844 36),(R u120 Z2790 120)⟩,⟨⟨(R u7 Z343 7),Z3990,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1105,(R Z2141 u58 58),(R u121 Z3136 121)⟩,⟨⟨Z526,Z4069,Z526,Z526⟩,(R u121 Z1277 121),Z2361,Z3436⟩,⟨(R u71 Z733 71),Z1559,(R Z2567 u58 58),Z3713⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3930,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z916,(R u101 (R Z1904 u69 69) 101),(R u120 Z2839 120)⟩,⟨⟨(R u65 Z424 65),(R (R Z4009 u22 22) u43 43),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u7 Z1145 7),(R Z2221 u123 123),(R (R Z3210 u94 94) u122 122)⟩,⟨⟨Z570,Z4091,Z570,Z570⟩,Z1365,Z2379,Z3519⟩,⟨Z772,(R Z1603 u127 127),Z2619,Z3783⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z3952 u43 43),(R Z189 u100 100),(R Z189 u100 100)⟩,Z966,Z1957,(R u57 Z2920 57)⟩,⟨⟨Z460,Z4028,Z460,Z460⟩,Z1209,Z2268,Z3309⟩,⟨⟨Z626,(R Z4126 u60 60),Z626,Z626⟩,Z1402,(R Z2458 u64 64),Z3579⟩,⟨Z801,(R u37 (R u1 Z1672 1) 37),Z2675,Z3837⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3896,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z866,(R Z1760 u100 100),Z2748⟩,⟨⟨(R u71 Z322 71),Z3975,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1019,(R u121 Z2096 121),Z3095⟩,⟨⟨Z490,Z4054,Z490,Z490⟩,(R u57 Z1244 57),Z2333,Z3386⟩,⟨⟨(R Z701 u94 94),(R Z4155 u60 60),(R Z701 u94 94),(R Z701 u94 94)⟩,(R u30 Z1504 30),(R u121 Z2525 121),Z3658⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3913,(R u65 Z64 65),(R u65 Z64 65)⟩,Z903,(R u37 Z1880 37),(R u120 Z2794 120)⟩,⟨⟨(R u71 Z364 71),Z3994,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1115,Z2158,(R u121 Z3150 121)⟩,⟨⟨Z535,Z4073,Z535,Z535⟩,(R u30 Z1293 30),Z2367,Z3446⟩,⟨(R u71 Z742 71),Z1564,Z2579,Z3758⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3936,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z926,(R u37 Z1908 37),(R u120 Z2894 120)⟩,⟨⟨Z441,(R (R Z4014 u22 22) u60 60),Z441,Z441⟩,(R u71 Z1161 71),Z2236,(R (R u63 Z3233 63) u64 64)⟩,⟨⟨Z577,(R Z4098 u60 60),Z577,Z577⟩,Z1384,(R u63 Z2385 63),Z3551⟩,⟨Z778,(R u30 Z1607 30),Z2636,Z3789⟩⟩,⟨⟨⟨Z285,(R Z3957 u60 60),Z285,Z285⟩,Z972,(R u37 (R u7 Z1974 7) 37),(R u57 Z2924 57)⟩,⟨⟨Z470,Z4034,Z470,Z470⟩,(R u120 Z1215 120),(R Z2274 u100 100),Z3319⟩,⟨⟨Z637,(R Z4132 u43 43),Z637,Z637⟩,Z1411,Z2471,Z3602⟩,⟨Z806,(R u101 (R u65 Z1698 65) 101),Z2682,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3900,(R u65 Z23 65),(R u65 Z23 65)⟩,Z879,(R Z1813 u100 100),(R (R Z2776 u22 22) u56 56)⟩,⟨⟨(R u71 Z331 71),Z3981,(R u71 Z331 71),(R u71 Z331 71)⟩,(R (R Z1046 u5 5) u22 22),(R u121 Z2109 121),(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨Z496,Z4058,Z496,Z496⟩,(R u57 Z1251 57),Z2342,Z3417⟩,⟨⟨Z705,(R Z4165 u60 60),Z705,Z705⟩,(R u30 Z1512 30),Z2548,Z3666⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3921,(R u65 Z68 65),(R u65 Z68 65)⟩,Z907,(R u101 Z1890 101),Z2798⟩,⟨⟨(R u71 Z369 71),(R Z4000 u22 22),(R u71 Z369 71),(R u71 Z369 71)⟩,(R Z1126 u94 94),(R Z2168 u122 122),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z545,Z4083,Z545,Z545⟩,(R (R (R Z1337 u92 92) u94 94) u122 122),Z2371,Z3488⟩,⟨(R u71 Z749 71),Z1574,(R Z2589 u122 122),Z3762⟩⟩,⟨⟨⟨(R u36 Z157 36),Z3942,(R u36 Z157 36),(R u36 Z157 36)⟩,Z940,(R u101 Z1933 101),(R u120 Z2902 120)⟩,⟨⟨Z450,Z4019,Z450,Z450⟩,(R u71 Z1171 71),Z2252,(R u120 Z3301 120)⟩,⟨⟨(R Z593 u92 92),Z4115,(R Z593 u92 92),(R Z593 u92 92)⟩,(R (R Z1391 u92 92) u123 123),(R Z2432 u127 127),Z3568⟩,⟨Z790,Z1642,(R Z2644 u123 123),Z3817⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3962,(R Z295 u69 69),(R Z295 u69 69)⟩,Z991,(R u101 (R u71 Z2000 71) 101),(R u57 Z2928 57)⟩,⟨⟨Z477,Z4039,Z477,Z477⟩,(R u120 Z1221 120),Z2299,Z3324⟩,⟨⟨Z652,(R Z4137 u60 60),Z652,Z652⟩,Z1488,Z2482,Z3614⟩,⟨Z810,(R u36 Z1723 36),(R u120 Z2691 120),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3904,(R u65 Z32 65),(R u65 Z32 65)⟩,Z891,(R u36 Z1839 36),(R u120 Z2783 120)⟩,⟨⟨(R u7 Z339 7),Z3985,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1058,Z2126,(R u57 Z3110 57)⟩,⟨⟨Z520,Z4063,Z520,Z520⟩,(R u121 Z1270 121),Z2348,Z3430⟩,⟨(R u7 Z716 7),(R u30 (R Z1525 u22 22) 30),(R Z2562 u58 58),Z3707⟩⟩,⟨⟨⟨Z87,Z3925,Z87,Z87⟩,Z911,(R u101 Z1896 101),(R u63 Z2821 63)⟩,⟨⟨(R u65 Z415 65),(R Z4004 u22 22),(R u65 Z415 65),(R u65 Z415 65)⟩,(R u7 Z1135 7),Z2211,(R Z3205 u122 122)⟩,⟨⟨Z560,(R Z4087 u43 43),Z560,Z560⟩,Z1341,Z2375,Z3510⟩,⟨Z768,Z1584,Z2594,Z3776⟩⟩,⟨⟨⟨Z178,Z3947,Z178,Z178⟩,Z952,(R u101 Z1938 101),(R u120 Z2909 120)⟩,⟨⟨Z455,Z4024,Z455,Z455⟩,Z1187,Z2259,(R u120 Z3305 120)⟩,⟨⟨(R Z598 u92 92),Z4119,(R Z598 u92 92),(R Z598 u92 92)⟩,Z1396,Z2439,Z3574⟩,⟨Z796,(R Z1656 u94 94),Z2651,Z3824⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3966,(R u7 Z306 7),(R u7 Z306 7)⟩,Z995,(R u120 Z2051 120),(R u121 Z2941 121)⟩,⟨⟨Z481,Z4043,Z481,Z481⟩,Z1225,(R u101 Z2311 101),Z3333⟩,⟨⟨Z680,(R Z4142 u43 43),Z680,Z680⟩,(R Z1494 u94 94),Z2487,Z3619⟩,⟨(R u65 Z840 65),(R u36 Z1728 36),(R u37 Z2712 37),Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3884,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u65 Z856 65),Z1757,(R u101 Z2740 101)⟩,⟨⟨(R u71 Z319 71),(R Z3972 u43 43),(R u71 Z319 71),(R u71 Z319 71)⟩,Z1006,(R u57 Z2074 57),(R u63 (R u57 Z3010 57) 63)⟩,⟨⟨Z486,Z4050,Z486,Z486⟩,Z1235,Z2325,Z3382⟩,⟨⟨Z691,(R Z4150 u60 60),Z691,Z691⟩,Z1499,(R u121 Z2516 121),Z3653⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3909,(R u1 Z39 1),(R u1 Z39 1)⟩,Z899,(R u37 Z1873 37),(R u120 Z2791 120)⟩,⟨⟨(R u7 Z344 7),(R Z3991 u43 43),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1108,(R Z2142 u58 58),(R u121 Z3137 121)⟩,⟨⟨Z529,Z4070,Z529,Z529⟩,(R u121 Z1279 121),Z2362,Z3437⟩,⟨(R u71 Z736 71),(R u63 Z1560 63),Z2568,Z3715⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3933 u60 60),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z917,Z1905,(R Z2858 u127 127)⟩,⟨⟨(R u65 Z430 65),(R Z4010 u22 22),(R u65 Z430 65),(R u65 Z430 65)⟩,(R u7 Z1146 7),(R Z2222 u123 123),(R u63 Z3225 63)⟩,⟨⟨Z571,Z4092,Z571,Z571⟩,Z1366,Z2380,Z3524⟩,⟨Z774,(R Z1604 u127 127),Z2624,Z3784⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3953,(R Z190 u100 100),(R Z190 u100 100)⟩,Z969,(R u37 (R u7 Z1962 7) 37),(R u57 Z2921 57)⟩,⟨⟨Z461,Z4029,Z461,Z461⟩,Z1210,(R Z2270 u100 100),(R u120 Z3310 120)⟩,⟨⟨Z628,(R Z4127 u60 60),Z628,Z628⟩,Z1405,(R Z2460 u64 64),Z3589⟩,⟨Z802,(R u37 (R u1 Z1677 1) 37),Z2677,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3897,(R u65 Z19 65),(R u65 Z19 65)⟩,Z868,(R Z1761 u100 100),Z2753⟩,⟨⟨(R u71 Z327 71),(R Z3977 u60 60),(R u71 Z327 71),(R u71 Z327 71)⟩,(R Z1020 u92 92),(R u121 Z2100 121),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z491,Z4055,Z491,Z491⟩,(R u57 Z1245 57),Z2335,Z3388⟩,⟨⟨(R Z702 u94 94),Z4156,(R Z702 u94 94),(R Z702 u94 94)⟩,(R u30 Z1506 30),(R u121 Z2529 121),Z3660⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3914,(R u65 Z65 65),(R u65 Z65 65)⟩,Z904,(R u37 Z1883 37),(R u120 Z2795 120)⟩,⟨⟨(R u71 Z365 71),(R Z3996 u60 60),(R u71 Z365 71),(R u71 Z365 71)⟩,Z1121,(R Z2164 u122 122),(R Z3155 u127 127)⟩,⟨⟨Z538,Z4074,Z538,Z538⟩,(R u30 Z1305 30),Z2368,Z3467⟩,⟨(R u71 Z745 71),(R u63 Z1566 63),Z2580,Z3759⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3939,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z928,(R u37 Z1911 37),(R u120 Z2896 120)⟩,⟨⟨Z443,(R Z4015 u22 22),Z443,Z443⟩,(R u71 Z1163 71),(R u36 Z2238 36),(R (R u63 Z3234 63) u64 64)⟩,⟨⟨Z579,Z4099,Z579,Z579⟩,(R Z1388 u92 92),(R u63 Z2392 63),Z3563⟩,⟨Z779,(R u30 Z1608 30),Z2639,Z3792⟩⟩,⟨⟨⟨Z287,Z3958,Z287,Z287⟩,Z976,(R u101 (R u71 Z1988 71) 101),(R u57 Z2925 57)⟩,⟨⟨Z472,Z4035,Z472,Z472⟩,(R u120 Z1217 120),(R Z2275 u100 100),Z3321⟩,⟨⟨Z644,Z4133,Z644,Z644⟩,Z1447,Z2474,Z3604⟩,⟨Z807,(R u101 (R u65 Z1703 65) 101),(R u120 Z2684 120),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3901 u22 22),(R u65 Z25 65),(R u65 Z25 65)⟩,Z880,(R Z1814 u100 100),(R (R Z2777 u22 22) u56 56)⟩,⟨⟨(R u71 Z332 71),Z3982,(R u71 Z332 71),(R u71 Z332 71)⟩,(R (R Z1047 u5 5) u22 22),Z2112,(R (R Z3104 u92 92) u122 122)⟩,⟨⟨Z499,Z4059,Z499,Z499⟩,(R u57 Z1253 57),Z2343,Z3424⟩,⟨(R u7 Z710 7),(R u30 Z1513 30),Z2551,Z3668⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3922,(R u65 Z69 65),(R u65 Z69 65)⟩,Z908,(R u101 Z1891 101),Z2799⟩,⟨⟨Z386,(R Z4001 u22 22),Z386,Z386⟩,(R Z1127 u94 94),(R Z2169 u122 122),Z3186⟩,⟨⟨Z546,Z4084,Z546,Z546⟩,(R (R Z1338 u92 92) u122 122),Z2372,Z3500⟩,⟨(R u71 Z751 71),Z1580,(R Z2591 u122 122),Z3763⟩⟩,⟨⟨⟨Z158,Z3943,Z158,Z158⟩,Z945,(R u101 Z1934 101),(R u120 Z2906 120)⟩,⟨⟨Z451,Z4020,Z451,Z451⟩,(R u71 Z1172 71),Z2253,Z3302⟩,⟨⟨(R Z595 u92 92),(R Z4116 u43 43),(R Z595 u92 92),(R Z595 u92 92)⟩,(R (R Z1392 u92 92) u123 123),(R Z2434 u127 127),Z3569⟩,⟨Z791,(R (R Z1653 u92 92) u94 94),(R Z2645 u123 123),Z3820⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3963,(R Z296 u69 69),(R Z296 u69 69)⟩,Z992,Z2011,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z478,Z4040,Z478,Z478⟩,Z1222,(R u101 Z2304 101),Z3327⟩,⟨⟨(R u30 Z664 30),Z4138,(R u30 Z664 30),(R u30 Z664 30)⟩,Z1489,Z2484,Z3615⟩,⟨Z811,(R u36 Z1724 36),(R Z2697 u100 100),Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3905,(R u65 Z33 65),(R u65 Z33 65)⟩,Z892,(R u36 Z1840 36),Z2784⟩,⟨⟨(R u7 Z340 7),Z3986,(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1072 u69 69),Z2135,(R u63 (R u57 Z3116 57) 63)⟩,⟨⟨Z522,Z4065,Z522,Z522⟩,(R u121 Z1271 121),Z2356,Z3432⟩,⟨(R u7 Z720 7),Z1553,(R Z2563 u58 58),Z3708⟩⟩,⟨⟨⟨Z88,Z3926,Z88,Z88⟩,Z912,(R u101 Z1898 101),(R u63 Z2824 63)⟩,⟨⟨(R u65 Z418 65),(R Z4006 u22 22),(R u65 Z418 65),(R u65 Z418 65)⟩,(R u7 Z1137 7),(R Z2217 u123 123),(R (R Z3206 u94 94) u122 122)⟩,⟨⟨Z563,(R Z4088 u43 43),Z563,Z563⟩,Z1362,Z2376,Z3512⟩,⟨Z769,Z1585,Z2615,Z3778⟩⟩,⟨⟨⟨Z179,Z3949,Z179,Z179⟩,Z958,(R u101 Z1939 101),(R u120 Z2910 120)⟩,⟨⟨Z456,Z4025,Z456,Z456⟩,Z1199,Z2261,Z3306⟩,⟨⟨(R Z620 u5 5),Z4120,(R Z620 u5 5),(R Z620 u5 5)⟩,Z1397,Z2444,Z3575⟩,⟨Z797,(R (R Z1658 u92 92) u94 94),(R u36 Z2657 36),Z3830⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3967,(R u7 Z314 7),(R u7 Z314 7)⟩,Z996,(R u120 Z2053 120),(R u121 Z2942 121)⟩,⟨⟨Z482,Z4044,Z482,Z482⟩,(R u120 Z1226 120),(R u101 Z2313 101),Z3335⟩,⟨⟨Z682,(R (R Z4144 u43 43) u60 60),Z682,Z682⟩,(R Z1495 u94 94),Z2488,Z3620⟩,⟨(R u65 Z843 65),Z1729,(R u37 Z2716 37),Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3885,(R u1 Z10 1),(R u1 Z10 1)⟩,Z859,Z1758,(R u101 Z2742 101)⟩,⟨⟨(R u71 Z320 71),Z3973,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1017 u92 92),(R Z2086 u43 43),(R u63 (R u57 Z3012 57) 63)⟩,⟨⟨Z488,Z4051,Z488,Z488⟩,(R u57 Z1239 57),Z2329,Z3384⟩,⟨⟨Z696,Z4151,Z696,Z696⟩,(R u30 Z1501 30),(R u121 Z2519 121),Z3654⟩⟩,⟨⟨⟨Z61,Z3910,Z61,Z61⟩,Z901,(R u37 Z1874 37),(R u120 Z2792 120)⟩,⟨⟨(R u71 Z361 71),Z3992,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1109,(R Z2143 u58 58),(R u121 Z3138 121)⟩,⟨⟨Z531,(R Z4071 u43 43),Z531,Z531⟩,(R u121 Z1280 121),Z2365,Z3439⟩,⟨(R u71 Z739 71),(R u63 Z1562 63),Z2570,Z3733⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3934 u60 60),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z919,(R u37 Z1906 37),(R u120 Z2887 120)⟩,⟨⟨Z436,(R Z4011 u22 22),Z436,Z436⟩,(R u7 Z1148 7),Z2223,(R u63 Z3230 63)⟩,⟨⟨Z572,Z4094,Z572,Z572⟩,Z1378,Z2381,Z3545⟩,⟨Z776,(R Z1605 u127 127),Z2630,Z3786⟩⟩,⟨⟨⟨Z258,Z3954,Z258,Z258⟩,Z970,(R u37 (R u7 Z1971 7) 37),(R u57 Z2922 57)⟩,⟨⟨Z467,(R Z4031 u60 60),Z467,Z467⟩,(R u120 Z1212 120),(R Z2271 u100 100),(R Z3313 u127 127)⟩,⟨⟨Z631,Z4128,Z631,Z631⟩,Z1406,(R Z2461 u64 64),Z3591⟩,⟨Z803,(R u37 (R u1 Z1678 1) 37),(R u120 Z2678 120),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3898,(R u65 Z21 65),(R u65 Z21 65)⟩,Z873,Z1765,Z2758⟩,⟨⟨(R u71 Z328 71),Z3978,(R u71 Z328 71),(R u71 Z328 71)⟩,(R Z1021 u92 92),(R u121 Z2102 121),(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨⟨Z492,Z4056,Z492,Z492⟩,(R u57 Z1248 57),Z2340,Z3390⟩,⟨⟨(R Z703 u94 94),(R Z4159 u60 60),(R Z703 u94 94),(R Z703 u94 94)⟩,(R u30 Z1507 30),(R u121 Z2532 121),Z3663⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3919,(R u65 Z66 65),(R u65 Z66 65)⟩,Z905,(R u37 (R Z1888 u5 5) 37),Z2796⟩,⟨⟨(R u71 Z366 71),Z3997,(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1123 u94 94),(R Z2166 u122 122),Z3158⟩,⟨⟨Z540,(R Z4076 u60 60),Z540,Z540⟩,(R Z1312 u58 58),Z2369,Z3469⟩,⟨(R u71 Z746 71),(R u63 Z1571 63),Z2583,Z3760⟩⟩,⟨⟨⟨Z141,Z3940,Z141,Z141⟩,Z932,(R u37 Z1915 37),(R u120 Z2898 120)⟩,⟨⟨Z444,Z4017,Z444,Z444⟩,(R u71 Z1167 71),(R u36 Z2241 36),(R (R u63 Z3235 63) u64 64)⟩,⟨⟨Z581,Z4100,Z581,Z581⟩,(R (R Z1389 u92 92) u123 123),Z2409,Z3564⟩,⟨Z785,(R Z1631 u64 64),(R Z2641 u123 123),Z3801⟩⟩,⟨⟨⟨Z290,Z3960,Z290,Z290⟩,Z981,(R u101 (R u71 Z1997 71) 101),(R u57 Z2926 57)⟩,⟨⟨Z473,Z4036,Z473,Z473⟩,Z1219,Z2276,Z3322⟩,⟨⟨(R Z647 u69 69),Z4134,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1473,Z2476,Z3610⟩,⟨Z808,(R u101 (R u65 Z1704 65) 101),(R u120 Z2686 120),Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3902 u22 22),(R u65 Z26 65),(R u65 Z26 65)⟩,Z884,(R u36 Z1822 36),(R u120 Z2780 120)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3983,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1051,Z2117,Z3105⟩,⟨⟨(R Z515 u43 43),Z4060,(R Z515 u43 43),(R Z515 u43 43)⟩,(R u121 Z1265 121),Z2345,Z3425⟩,⟨(R u7 Z713 7),(R u30 Z1516 30),Z2554,Z3670⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3923 u43 43),(R u65 Z70 65),(R u65 Z70 65)⟩,Z909,(R u101 Z1892 101),Z2806⟩,⟨⟨Z387,(R Z4002 u22 22),Z387,Z387⟩,(R Z1128 u94 94),Z2200,Z3187⟩,⟨⟨Z548,Z4085,Z548,Z548⟩,(R (R Z1339 u94 94) u122 122),Z2373,Z3508⟩,⟨Z758,Z1581,(R Z2592 u122 122),Z3764⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3944,(R u36 Z160 36),(R u36 Z160 36)⟩,Z947,(R u101 Z1936 101),(R u120 Z2907 120)⟩,⟨⟨Z452,Z4021,Z452,Z452⟩,(R u71 Z1175 71),Z2255,Z3303⟩,⟨⟨(R Z596 u92 92),(R Z4117 u43 43),(R Z596 u92 92),(R Z596 u92 92)⟩,(R Z1393 u123 123),Z2435,Z3570⟩,⟨Z794,(R (R Z1654 u92 92) u94 94),Z2647,Z3821⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3964,(R u7 Z304 7),(R u7 Z304 7)⟩,Z993,(R u36 Z2022 36),(R u121 Z2939 121)⟩,⟨⟨Z479,Z4041,Z479,Z479⟩,(R u120 Z1223 120),(R u101 Z2307 101),Z3328⟩,⟨⟨(R u30 Z671 30),(R Z4140 u43 43),(R u30 Z671 30),(R u30 Z671 30)⟩,Z1490,Z2485,Z3616⟩,⟨(R u1 Z814 1),(R u36 Z1726 36),Z2700,Z3877⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3906,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z894,(R u36 Z1842 36),Z2786⟩,⟨⟨(R u7 Z341 7),Z3988,(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z1075 u69 69),(R Z2138 u58 58),(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨Z523,Z4066,Z523,Z523⟩,(R u121 Z1274 121),Z2358,Z3433⟩,⟨(R u7 Z723 7),(R u63 Z1557 63),(R Z2565 u58 58),Z3710⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3927,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z913,(R u101 Z1899 101),(R Z2829 u56 56)⟩,⟨⟨(R u65 Z421 65),(R Z4007 u22 22),(R u65 Z421 65),(R u65 Z421 65)⟩,(R u7 Z1139 7),(R Z2219 u123 123),(R (R Z3207 u94 94) u122 122)⟩,⟨⟨Z568,Z4089,Z568,Z568⟩,Z1363,Z2377,Z3514⟩,⟨Z770,Z1590,Z2616,Z3780⟩⟩,⟨⟨⟨Z181,Z3950,Z181,Z181⟩,Z961,(R u101 Z1940 101),(R u120 Z2911 120)⟩,⟨⟨Z458,(R Z4026 u43 43),Z458,Z458⟩,(R (R Z1205 u22 22) u56 56),Z2262,(R u120 Z3307 120)⟩,⟨⟨(R Z621 u5 5),Z4121,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1399,Z2450,Z3577⟩,⟨Z798,Z1659,(R u36 Z2663 36),Z3833⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3969,(R u7 Z315 7),(R u7 Z315 7)⟩,Z999,(R Z2059 u100 100),(R u121 Z2943 121)⟩,⟨⟨Z483,Z4045,Z483,Z483⟩,(R u120 Z1227 120),(R u101 Z2316 101),Z3337⟩,⟨⟨Z685,(R Z4145 u43 43),Z685,Z685⟩,(R Z1496 u94 94),(R u57 Z2490 57),Z3647⟩,⟨(R u65 Z845 65),Z1732,Z2722,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3886,(R u1 Z17 1),(R u1 Z17 1)⟩,Z864,(R Z1759 u100 100),(R u101 Z2745 101)⟩,⟨⟨(R u71 Z321 71),Z3974,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1018 u92 92),(R u121 Z2093 121),(R u57 Z3014 57)⟩,⟨⟨Z489,Z4052,Z489,Z489⟩,(R u57 Z1242 57),Z2330,Z3385⟩,⟨⟨(R Z699 u94 94),Z4153,(R Z699 u94 94),(R Z699 u94 94)⟩,(R u30 Z1503 30),(R u121 Z2523 121),Z3656⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3912,(R u65 Z63 65),(R u65 Z63 65)⟩,Z902,(R u37 Z1879 37),(R u120 Z2793 120)⟩,⟨⟨(R u71 Z362 71),Z3993,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1114,Z2156,(R u121 Z3149 121)⟩,⟨⟨Z532,Z4072,Z532,Z532⟩,Z1288,Z2366,Z3443⟩,⟨(R u71 Z740 71),(R u63 Z1563 63),Z2571,Z3756⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3935,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z922,(R u37 Z1907 37),(R u120 Z2890 120)⟩,⟨⟨Z440,(R Z4012 u22 22),Z440,Z440⟩,(R u7 Z1149 7),(R u36 Z2234 36),(R (R u63 Z3232 63) u64 64)⟩,⟨⟨Z576,(R Z4097 u60 60),Z576,Z576⟩,Z1381,Z2382,Z3550⟩,⟨Z777,Z1606,Z2632,Z3787⟩⟩,⟨⟨⟨Z284,Z3955,Z284,Z284⟩,Z971,(R u37 (R u7 Z1973 7) 37),(R u57 Z2923 57)⟩,⟨⟨Z469,Z4032,Z469,Z469⟩,Z1213,(R Z2273 u100 100),Z3317⟩,⟨⟨Z635,Z4129,Z635,Z635⟩,Z1408,Z2465,Z3596⟩,⟨Z804,(R u101 (R u65 Z1692 65) 101),(R u120 Z2680 120),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3899,(R u65 Z22 65),(R u65 Z22 65)⟩,Z878,(R Z1791 u43 43),Z2770⟩,⟨⟨(R u71 Z330 71),(R Z3980 u22 22),(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1022 u92 92),(R u121 Z2106 121),(R (R (R Z3101 u92 92) u122 122) u123 123)⟩,⟨⟨Z493,(R Z4057 u43 43),Z493,Z493⟩,(R u57 Z1250 57),Z2341,Z3401⟩,⟨⟨(R Z704 u94 94),Z4160,(R Z704 u94 94),(R Z704 u94 94)⟩,(R u30 Z1510 30),Z2541,Z3665⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3920,(R u65 Z67 65),(R u65 Z67 65)⟩,Z906,(R u101 Z1889 101),Z2797⟩,⟨⟨(R u71 Z368 71),(R Z3999 u22 22),(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1124 u94 94),(R Z2167 u122 122),(R u30 Z3178 30)⟩,⟨⟨Z541,Z4077,Z541,Z541⟩,(R (R (R Z1336 u92 92) u94 94) u122 122),Z2370,Z3483⟩,⟨(R u71 Z748 71),(R u63 Z1572 63),(R Z2588 u122 122),Z3761⟩⟩,⟨⟨⟨Z155,(R Z3941 u22 22),Z155,Z155⟩,Z935,(R u101 Z1932 101),(R u120 Z2901 120)⟩,⟨⟨Z447,Z4018,Z447,Z447⟩,(R u71 Z1169 71),Z2250,(R (R u63 Z3236 63) u64 64)⟩,⟨⟨Z583,Z4114,Z583,Z583⟩,(R (R Z1390 u92 92) u123 123),Z2415,Z3566⟩,⟨Z787,Z1641,(R Z2642 u123 123),Z3816⟩⟩,⟨⟨⟨Z293,(R Z3961 u22 22),Z293,Z293⟩,Z982,(R u101 (R u71 Z1999 71) 101),(R u57 Z2927 57)⟩,⟨⟨Z476,Z4037,Z476,Z476⟩,Z1220,(R u37 Z2287 37),Z3323⟩,⟨⟨(R Z651 u69 69),Z4135,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1487,Z2477,Z3613⟩,⟨Z809,Z1712,Z2688,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3903,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z887 u22 22),(R u36 Z1831 36),(R u120 Z2781 120)⟩,⟨⟨Z334,Z3984,Z334,Z334⟩,Z1054,Z2124,(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨(R Z519 u43 43),(R Z4062 u60 60),(R Z519 u43 43),(R Z519 u43 43)⟩,(R u121 Z1268 121),Z2346,Z3427⟩,⟨(R u7 Z714 7),(R u30 Z1519 30),Z2560,Z3703⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3924 u43 43),(R u65 Z71 65),(R u65 Z71 65)⟩,Z910,(R u101 Z1895 101),(R u63 Z2817 63)⟩,⟨⟨Z410,(R Z4003 u22 22),Z410,Z410⟩,Z1129,Z2205,Z3198⟩,⟨⟨Z558,Z4086,Z558,Z558⟩,(R (R (R Z1340 u92 92) u94 94) u122 122),Z2374,Z3509⟩,⟨Z765,Z1582,(R Z2593 u122 122),Z3775⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3945,(R u36 Z161 36),(R u36 Z161 36)⟩,Z948,(R u101 Z1937 101),(R u120 Z2908 120)⟩,⟨⟨Z453,Z4023,Z453,Z453⟩,Z1182,Z2256,(R u120 Z3304 120)⟩,⟨⟨(R Z597 u92 92),Z4118,(R Z597 u92 92),(R Z597 u92 92)⟩,Z1395,Z2437,Z3572⟩,⟨Z795,(R (R Z1655 u92 92) u94 94),(R u36 Z2650 36),Z3823⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3965,(R u7 Z305 7),(R u7 Z305 7)⟩,Z994,(R u36 Z2029 36),(R u121 Z2940 121)⟩,⟨⟨Z480,(R Z4042 u43 43),Z480,Z480⟩,(R u120 Z1224 120),(R u101 Z2310 101),Z3330⟩,⟨⟨Z679,(R Z4141 u43 43),Z679,Z679⟩,Z1493,Z2486,Z3618⟩,⟨Z833,(R u36 Z1727 36),(R u37 Z2703 37),Z3878⟩⟩⟩,⟨⟨⟨⟨Z35,Z3907,Z35,Z35⟩,Z895,(R u36 Z1843 36),Z2788⟩,⟨⟨(R u7 Z342 7),Z3989,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1103,(R Z2140 u58 58),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨Z525,Z4068,Z525,Z525⟩,(R u121 Z1276 121),Z2359,Z3434⟩,⟨Z728,Z1558,(R Z2566 u58 58),Z3712⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3928,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z914,(R u101 Z1901 101),(R u120 Z2833 120)⟩,⟨⟨(R u65 Z422 65),(R Z4008 u22 22),(R u65 Z422 65),(R u65 Z422 65)⟩,(R u7 Z1143 7),(R Z2220 u123 123),(R (R Z3209 u94 94) u122 122)⟩,⟨⟨Z569,Z4090,Z569,Z569⟩,Z1364,Z2378,Z3515⟩,⟨Z771,Z1591,Z2618,Z3782⟩⟩,⟨⟨⟨Z184,Z3951,Z184,Z184⟩,Z964,(R u101 Z1941 101),(R u57 Z2919 57)⟩,⟨⟨Z459,Z4027,Z459,Z459⟩,(R (R Z1206 u22 22) u56 56),Z2265,(R u120 Z3308 120)⟩,⟨⟨(R Z623 u5 5),Z4123,(R Z623 u5 5),(R Z623 u5 5)⟩,Z1400,(R Z2456 u64 64),Z3578⟩,⟨Z800,(R u37 (R u1 Z1666 1) 37),(R u120 Z2674 120),Z3835⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3970,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1000,Z2064,(R u121 Z2944 121)⟩,⟨⟨Z484,(R Z4047 u60 60),Z484,Z484⟩,(R u120 Z1228 120),(R u101 Z2317 101),Z3338⟩,⟨⟨Z687,Z4147,Z687,Z687⟩,(R Z1497 u94 94),(R u57 Z2493 57),Z3651⟩,⟨(R u65 Z847 65),Z1755,(R u101 Z2732 101),Z3882⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478513 ok2478513)
