import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s2294223 : Store4 := (node (node (node (node (node (lf 286725) (lf 10920940892388331929636) (lf 123709622493385) (lf 3244363)) (node (lf 1433735) (lf 3959873587) (lf 13208364209916567371846) (lf 15435874311)) (node (lf 10330573015638421454856) (lf 105015911309487) (lf 1958121) (lf 126456722931776)) (node (lf 8265006124671624773784) (lf 6241755205) (lf 3449251) (lf 8265006124671624773784))) (node (node (lf 13221568645) (lf 129205167038635) (lf 53332555702301) (lf 3318163)) (node (lf 14161207443) (lf 1387137825643986964) (lf 15638257893) (lf 102265050841116)) (node (lf 10404368998033204142098) (lf 1614019) (lf 2056439) (lf 16913072200)) (node (lf 29140078338083) (lf 1827023) (lf 3375385) (lf 29140078338083))) (node (node (lf 40133852209157) (lf 8707709976289488486540) (lf 6510338079) (lf 3457383)) (node (lf 83417800140907063963435012) (lf 105015642742935) (lf 15638012073) (lf 16912810024)) (node (lf 121506572230805) (lf 117111747289221) (lf 2056315) (lf 16644882534)) (node (lf 125906229436579) (lf 14295916691) (lf 3391789) (lf 125906229436579))) (node (node (lf 7379454313395251101828) (lf 35737416622121) (lf 15772459235) (lf 3383707)) (node (lf 1237015) (lf 9224227824150620029082) (lf 15906676941) (lf 13087719478)) (node (lf 10805829783) (lf 57729796874249) (lf 25636585566) (lf 10805829783)) (node (lf 30239724216359) (lf 990909030104334484) (lf 3440955) (lf 30239724216359)))) (node (node (node (lf 1597573) (lf 92919941079177) (lf 136903761928345) (lf 3211601)) (node (lf 82209907429036952849055752) (lf 12550840499) (lf 131407143526599) (lf 2064391)) (node (lf 119307817394327) (lf 1581121) (lf 1941681) (lf 14227767363)) (node (lf 2885984291) (lf 14832738501) (lf 3178761) (lf 2885984291))) (node (node (lf 13221798021) (lf 1417261) (lf 139103053766813) (lf 3473761)) (node (lf 46730922074131) (lf 103366241173652) (lf 16712016103) (lf 116558702215196)) (node (lf 102814874558611) (lf 1613893) (lf 2056419) (lf 2031823)) (node (lf 55528357437477) (lf 53331750395921) (lf 3522841) (lf 55528357437477))) (node (node (lf 40134926082057) (lf 3288719399) (lf 12986944728738600517664) (lf 3285391)) (node (lf 117108257235091) (lf 1107989974220161190) (lf 7315742819) (lf 16912842796)) (node (lf 8117288054694580748428) (lf 8412634141899923931268) (lf 16980599019) (lf 8117288054694580748428)) (node (lf 99517145063557) (lf 51132995624981) (lf 3424565) (lf 99517145063557))) (node (node (lf 86321394720901) (lf 35737416572945) (lf 1876069) (lf 3506559)) (node (lf 2080579607) (lf 103916399665325) (lf 15906480301) (lf 16912924726)) (node (lf 1318945) (lf 8560226109437932765320) (lf 2072769) (lf 1318945)) (node (lf 127004935774371) (lf 1540279456575832086) (lf 3408193) (lf 127004935774371)))) (node (node (node (lf 1597587) (lf 1044928033423917192) (lf 14832853147) (lf 3490133)) (node (lf 14027071633) (lf 12282388643) (lf 9076843046387410583718) (lf 13087473688)) (node (lf 7969714099905612644488) (lf 175926222913568) (lf 1071986469257216176) (lf 2031683)) (node (lf 11476967587) (lf 14832738445) (lf 3293455) (lf 11476967587))) (node (node (lf 319495) (lf 11068532859376786243596) (lf 121510330736797) (lf 3375461)) (node (lf 46731190542357) (lf 1499191) (lf 128108608430249) (lf 16644276252)) (node (lf 981871590655615122) (lf 97926090784102505085681668) (lf 1859763) (lf 126458065109076)) (node (lf 29140078338053) (lf 14027399313) (lf 3326235) (lf 29140078338053))) (node (node (lf 92919001325701) (lf 12819243183) (lf 15101206689) (lf 3391859)) (node (lf 99516339658901) (lf 9076653868811560468630) (lf 1941613) (lf 116560312827956)) (node (lf 8117414157133615890572) (lf 98531217785703672605851654) (lf 16846119099) (lf 8117414157133615890572)) (node (lf 125906229502117) (lf 12544200349672429731860) (lf 3359031) (lf 125906229502117))) (node (node (lf 112711552966797) (lf 11879686313) (lf 13134568226422339960868) (lf 12080701492)) (node (lf 84022336846697872777953286) (lf 139100906021037) (lf 139104127393965) (lf 16644522042)) (node (lf 35736342732817) (lf 12175328519692063703106) (lf 3162371) (lf 35736342732817)) (node (lf 127005875364007) (lf 5973385289) (lf 3547567) (lf 127005875364007)))) (node (node (node (lf 1409392645) (lf 58827831877675) (lf 53332555817045) (lf 3424599)) (node (lf 1812111379) (lf 1482805) (lf 57731273498697) (lf 92369446043676)) (node (lf 972865490711117960) (lf 565315) (lf 811091) (lf 116561655005256)) (node (lf 1351717) (lf 647239) (lf 3277077) (lf 1351717))) (node (node (lf 1368199) (lf 130303739125925) (lf 1826911) (lf 3506533)) (node (lf 29139004465157) (lf 170427993604118) (lf 136904835899561) (lf 109962437656616)) (node (lf 10478164982626875817996) (lf 125908377215173) (lf 16712130743) (lf 16913268832)) (node (lf 99517145063587) (lf 5704933395) (lf 3375401) (lf 99517145063587))) (node (node (lf 110511187435657) (lf 16040452263) (lf 6778806307) (lf 3187075)) (node (lf 117110136316053) (lf 105015911211163) (lf 139104127639781) (lf 16644472884)) (node (lf 2080595991) (lf 44535120453701) (lf 16980353213) (lf 2080595991)) (node (lf 8412526037914533249156) (lf 121510599237781) (lf 3506487) (lf 8412526037914533249156))) (node (node (lf 9961593105864873607174) (lf 3691421747) (lf 1062975421309026468) (lf 13422878792)) (node (lf 711652314142883974) (lf 139100905971869) (lf 7449927727) (lf 12885549120)) (node (lf 53330676293657) (lf 1053962173398220994) (lf 3252619) (lf 53330676293657)) (node (lf 26940786663461) (lf 5973286937) (lf 3457353) (lf 26940786663461))))) (node (node (node (node (lf 9518817198302440767492) (lf 89464347790445215167578120) (lf 136903762026697) (lf 3293515)) (node (lf 927837191354318982) (lf 3691405347) (lf 13208364209916567371814) (lf 15436144742)) (node (lf 10330573015638421438472) (lf 105015911309471) (lf 1958065) (lf 16644571200)) (node (lf 8265006124671624773776) (lf 7315497029) (lf 3514795) (lf 8265006124671624773776))) (node (node (lf 11074117765) (lf 102816082649251) (lf 123709890978005) (lf 3375457)) (node (lf 7748434236364146507923) (lf 169328347742228) (lf 136904835916005) (lf 105563585773596)) (node (lf 10404369013426501148690) (lf 1630403) (lf 2023651) (lf 14227767375)) (node (lf 55528894275619) (lf 1958095) (lf 3408153) (lf 55528894275619))) (node (node (lf 40134925950981) (lf 8707709974640019669132) (lf 6510338079) (lf 3506535)) (node (lf 83418980732527781374738436) (lf 135802505322663) (lf 136904835670185) (lf 116559775957036)) (node (lf 103914654638229) (lf 125908377182341) (lf 1007723) (lf 16913317990)) (node (lf 99517413531813) (lf 14698569875) (lf 3309873) (lf 99517413531813))) (node (node (lf 1155085) (lf 35737416605737) (lf 15772475619) (lf 3408255)) (node (lf 30238247673875) (lf 9224227824150619963546) (lf 15906676909) (lf 109963377180726)) (node (lf 12819112095) (lf 99135754527523827993837576) (lf 25636487262) (lf 12819112095)) (node (lf 56628540153895) (lf 990910679573102740) (lf 3522875) (lf 56628540153895)))) (node (node (node (lf 1204359) (lf 128104447402121) (lf 1117015867454554312) (lf 3375445)) (node (lf 10805715081) (lf 12148170915) (lf 9076870068535266394310) (lf 2064519)) (node (lf 119307280507017) (lf 175926222913568) (lf 1908945) (lf 14228676692)) (node (lf 6644080675) (lf 15906480325) (lf 3162383) (lf 6644080675))) (node (node (lf 7231862348606289805445) (lf 11068262641749675245580) (lf 123709890928845) (lf 3490145)) (node (lf 29139004465171) (lf 99517749035156) (lf 15638257865) (lf 123155772080156)) (node (lf 120409073885339) (lf 46734412161093) (lf 2056403) (lf 2064463)) (node (lf 29139809902597) (lf 53331750363153) (lf 3195163) (lf 29139809902597))) (node (node (lf 79790579942186610048679940) (lf 7449485359) (lf 12986944728738600452128) (lf 3309935)) (node (lf 99516339626131) (lf 1107989974220161174) (lf 7449960491) (lf 105565196386356)) (node (lf 8117414157133615939732) (lf 8412670172895966150788) (lf 16980599003) (lf 8117414157133615939732)) (node (lf 125906229469349) (lf 46734814781461) (lf 3473717) (lf 125906229469349))) (node (node (lf 95117487743109) (lf 11215841098488869093392) (lf 13134568226422340206628) (lf 3539327)) (node (lf 3691192343) (lf 103916399665309) (lf 139104127590605) (lf 105565599039546)) (node (lf 53330676293663) (lf 8560262138234951729288) (lf 2040033) (lf 53330676293663)) (node (lf 100617059377319) (lf 1540282755513368598) (lf 3440961) (lf 100617059377319)))) (node (node (node (lf 1597603) (lf 1044931881915957384) (lf 14698569883) (lf 3539285)) (node (lf 7674638256168252833928) (lf 12282388627) (lf 9076870068535266164902) (lf 123155503644696)) (node (lf 972865490711134356) (lf 175926222913568) (lf 1007715) (lf 2031811)) (node (lf 15235063971) (lf 15906480269) (lf 3326223) (lf 15235063971))) (node (node (lf 581639) (lf 97318390292645) (lf 139103053717661) (lf 3391845)) (node (lf 29138736029701) (lf 170427993702438) (lf 16712016101) (lf 16912711708)) (node (lf 1286173) (lf 117111747322053) (lf 1728691) (lf 16644735060)) (node (lf 55528894341157) (lf 1728595) (lf 3391773) (lf 55528894341157))) (node (node (lf 110511187370117) (lf 11745452199) (lf 1859683) (lf 3424627)) (node (lf 117108525703317) (lf 1414197357163462698) (lf 59930565189677) (lf 123157382692916)) (node (lf 1302559) (lf 927851487757353094) (lf 1135045110511911098) (lf 1302559)) (node (lf 125905692565637) (lf 12544182333624451366932) (lf 3408183) (lf 125905692565637))) (node (node (lf 918820095555379332) (lf 11879686289) (lf 1062977070778040516) (lf 12214919222)) (node (lf 87421443301523) (lf 139100906021021) (lf 1957999) (lf 16912957498)) (node (lf 53328528777233) (lf 1794243) (lf 3187075) (lf 53328528777233)) (node (lf 6715398561535624495238) (lf 5973385241) (lf 3178821) (lf 6715398561535624495238)))) (node (node (node (lf 4630814725) (lf 10994736874783114616866) (lf 53332555816989) (lf 3473751)) (node (lf 1812127763) (lf 169328347856932) (lf 57731273498665) (lf 94568469331996)) (node (lf 1269787) (lf 581699) (lf 811059) (lf 125357748158536)) (node (lf 24741763391523) (lf 778319) (lf 3211543) (lf 24741763391523))) (node (node (lf 1630343) (lf 130303739076749) (lf 6510338139) (lf 3539301)) (node (lf 46731190509573) (lf 1396146124410372118) (lf 128108474212521) (lf 116559507521576)) (node (lf 10478164982626875768844) (lf 117111478853765) (lf 16577781943) (lf 126459138850916)) (node (lf 125905424130211) (lf 745555) (lf 3424553) (lf 125905424130211))) (node (node (lf 110512261177481) (lf 16040583343) (lf 7181492323) (lf 3219847)) (node (lf 99516339626117) (lf 138001260044443) (lf 130307900350637) (lf 16912908340)) (node (lf 6375596055) (lf 57729796874311) (lf 1139548160517701820) (lf 6375596055)) (node (lf 8412526040113556504708) (lf 990910679573217476) (lf 3522871) (lf 8412526040113556504708))) (node (node (lf 1302673) (lf 3959857203) (lf 1062977070777794724) (lf 1695879)) (node (lf 1253401) (lf 139100905906333) (lf 13503516619794991923246) (lf 116561118134336)) (node (lf 53330676293649) (lf 1679437) (lf 3260675) (lf 53330676293649)) (node (lf 22542605918217) (lf 53332287332425) (lf 3490121) (lf 22542605918217))))) (node (node (node (node (lf 1204357) (lf 10920940888539839889416) (lf 119311307448473) (lf 3342667)) (node (lf 1187857) (lf 3691405331) (lf 13208337187768711561254) (lf 2031623)) (node (lf 84122774184073) (lf 864796144299262110) (lf 1941737) (lf 16913006656)) (node (lf 8265006124671490523280) (lf 14027432133) (lf 3547567) (lf 8265006124671490523280))) (node (node (lf 11074183301) (lf 129205167055019) (lf 139103053766869) (lf 3408225)) (node (lf 1220629) (lf 103915996881045) (lf 128108608659657) (lf 13087506460)) (node (lf 87421711769747) (lf 1728707) (lf 2023635) (lf 15435874383)) (node (lf 29140078370853) (lf 1712209) (lf 3424537) (lf 29140078370853))) (node (node (lf 22541666230281) (lf 8707709976289488437388) (lf 123160269275294) (lf 3539303)) (node (lf 86321931657363) (lf 135801968320663) (lf 9150634525732254580904) (lf 125355869110316)) (node (lf 121508719763613) (lf 8412670172896167502018) (lf 1007707) (lf 2064632)) (node (lf 95119098552453) (lf 981901281160872082) (lf 3375413) (lf 95119098552453))) (node (node (lf 24740957921293) (lf 26941055115281) (lf 15504007331) (lf 3441023)) (node (lf 1677910035) (lf 9224218816401005428890) (lf 16980484301) (lf 116560447045686)) (node (lf 12819095707) (lf 99135754527527676485877768) (lf 2072825) (lf 12819095707)) (node (lf 88858040197222780681601030) (lf 1540282755513466950) (lf 3350935) (lf 88858040197222780681601030)))) (node (node (node (lf 1335431) (lf 792726454291169416) (lf 1117015867454455960) (lf 3391829)) (node (lf 11879456905) (lf 12148170899) (lf 9076870068535266394278) (lf 85772107743256)) (node (lf 119307817394313) (lf 21475369008) (lf 1908913) (lf 15435874371)) (node (lf 6644129827) (lf 13758931085) (lf 3211535) (lf 6644129827))) (node (node (lf 73735) (lf 11068532859376786292772) (lf 139103322218709) (lf 3514795)) (node (lf 46732801122323) (lf 846776247694688404) (lf 15638257833) (lf 125354795368476)) (node (lf 102815008776339) (lf 55531042054213) (lf 2056371) (lf 2064591)) (node (lf 55528894308389) (lf 12396576851988690042896) (lf 3244315) (lf 55528894308389))) (node (node (lf 84122371432581) (lf 7449468967) (lf 12986944728738332016672) (lf 3342703)) (node (lf 117110136283283) (lf 1107986125593821334) (lf 7181459499) (lf 13087703092)) (node (lf 8117414157133615939724) (lf 1630279) (lf 16980598971) (lf 8117414157133615939724)) (node (lf 125905424130181) (lf 51132995510293) (lf 3506485) (lf 125905424130181))) (node (node (lf 95118293082253) (lf 11879702701) (lf 13134550210374361710628) (lf 10201653272)) (node (lf 3691175955) (lf 139100906021045) (lf 139104127590573) (lf 116560715481146)) (node (lf 35736342732825) (lf 8560262142083443769480) (lf 2040001) (lf 35736342732825)) (node (lf 127005875314855) (lf 1777753) (lf 3506497) (lf 127005875314855)))) (node (node (node (lf 873787397950718084) (lf 1044931881915941000) (lf 9224371956933029675162) (lf 3359063)) (node (lf 1204243) (lf 12550824099) (lf 9076870067985174806694) (lf 16644243480)) (node (lf 972861642219094152) (lf 175926222913568) (lf 1007699) (lf 2064451)) (node (lf 11476983971) (lf 8707854109071898083468) (lf 3375377) (lf 11476983971))) (node (node (lf 1122439) (lf 103915460059301) (lf 139103053652125) (lf 3424613)) (node (lf 46730922074117) (lf 170427993702422) (lf 15638241481) (lf 98967321215016)) (node (lf 51129237069845) (lf 125907840344261) (lf 1126035161941164210) (lf 16913170516)) (node (lf 55528894275589) (lf 696403) (lf 3522847) (lf 55528894275589))) (node (node (lf 110512261111941) (lf 12819226795) (lf 6913040483) (lf 3252619)) (node (lf 99516071190661) (lf 1414197357163462682) (lf 16980484331) (lf 125356405981236)) (node (lf 2214846491) (lf 1035941177349128326) (lf 16980599021) (lf 2214846491)) (node (lf 125906229436549) (lf 12544200349672429617172) (lf 3424567) (lf 125906229436549))) (node (node (lf 918828891648401540) (lf 11879653521) (lf 1062977070778040484) (lf 12885426183)) (node (lf 100615582834835) (lf 103915996946589) (lf 7449960551) (lf 12885450816)) (node (lf 53330676293661) (lf 1925315) (lf 3195139) (lf 53330676293661)) (node (lf 8486285992611741450374) (lf 6510288969) (lf 3211591) (lf 8486285992611741450374)))) (node (node (node (lf 10000343173) (lf 102816082665643) (lf 53332555767885) (lf 3490135)) (node (lf 10134659219) (lf 169328347856916) (lf 57731273269289) (lf 98966515908636)) (node (lf 17044376608787) (lf 680003) (lf 679987) (lf 126457259802696)) (node (lf 29139809902627) (lf 909391) (lf 3277079) (lf 29139809902627))) (node (node (lf 1122313) (lf 6936768500368374268044) (lf 6510338139) (lf 3359079)) (node (lf 46732801187861) (lf 105015642841255) (lf 16712016073) (lf 126455112319016)) (node (lf 103914654638235) (lf 125907571875973) (lf 16712016089) (lf 16644866148)) (node (lf 99517413499043) (lf 679955) (lf 3522857) (lf 99517413499043))) (node (node (lf 110512261243017) (lf 1450033) (lf 6913024035) (lf 3416479)) (node (lf 117108525670533) (lf 7010609527555859234970) (lf 139104127639725) (lf 105565330604086)) (node (lf 10551960966121102983190) (lf 44535120453641) (lf 210014909087838) (lf 10551960966121102983190)) (node (lf 1368103) (lf 990910679573217428) (lf 3359035) (lf 1368103))) (node (node (lf 1433745) (lf 3557187619) (lf 1892455) (lf 14227767303)) (node (lf 84628054144109948558278664) (lf 106115691405487) (lf 16040943847) (lf 123158187999296)) (node (lf 88521357631641) (lf 5436448837) (lf 3326211) (lf 88521357631641)) (node (lf 57727112241189) (lf 53332287332377) (lf 3162443) (lf 57727112241189))))) (node (node (node (node (lf 1335429) (lf 10920940892388331913224) (lf 136903762026649) (lf 3178833)) (node (lf 5435957257) (lf 12282405043) (lf 13208364209366475784230) (lf 2031751)) (node (lf 119307280507029) (lf 864796144030826654) (lf 1941713) (lf 13423370312)) (node (lf 2617548835) (lf 14832771277) (lf 3383707) (lf 2617548835))) (node (node (lf 13221666949) (lf 1053937981860438178) (lf 121510733455517) (lf 3440993)) (node (lf 29138736029715) (lf 103366241173668) (lf 128108608659625) (lf 109961632350236)) (node (lf 102815008792731) (lf 1859779) (lf 2023603) (lf 2031695)) (node (lf 24741763391493) (lf 53331750395977) (lf 3490073) (lf 24741763391493))) (node (node (lf 40134926016521) (lf 3288719403) (lf 12986944728738600517712) (lf 3211631)) (node (lf 99516071190675) (lf 855784546461073558) (lf 1925227) (lf 16644407340)) (node (lf 6936696433977169445004) (lf 7822338331541218279556) (lf 1007675) (lf 6936696433977169445004)) (node (lf 125905692598437) (lf 1744981) (lf 3391797) (lf 125905692598437))) (node (node (lf 42333143965709) (lf 35737416605713) (lf 15772442787) (lf 3473791)) (node (lf 30238650343447) (lf 9224227823600260169882) (lf 16980484269) (lf 16644489270)) (node (lf 12819095703) (lf 119310502125705) (lf 2072801) (lf 12819095703)) (node (lf 100616656707747) (lf 1540282755513466902) (lf 3375425) (lf 100616656707747)))) (node (node (node (lf 1335443) (lf 1044931881915957412) (lf 14832853203) (lf 3424597)) (node (lf 11879587985) (lf 12550856883) (lf 8781695141208057757862) (lf 92369177608216)) (node (lf 720660063086346376) (lf 21475368992) (lf 1712305) (lf 15436636262)) (node (lf 11208532131) (lf 15906611405) (lf 3260687) (lf 11208532131))) (node (node (lf 188423) (lf 11068532859376786292748) (lf 139103053717709) (lf 3539297)) (node (lf 29139004497941) (lf 103366241058964) (lf 136904835915945) (lf 126454307012636)) (node (lf 120409073868947) (lf 55531042021381) (lf 1859795) (lf 125358553464916)) (node (lf 55528088969221) (lf 14027432137) (lf 3277083) (lf 55528088969221))) (node (node (lf 92918464454789) (lf 11879702699) (lf 12986944727638820388896) (lf 3482023)) (node (lf 86321931657349) (lf 1107989974220062870) (lf 9224444023324234498218) (lf 109963242962996)) (node (lf 8117414155484147122316) (lf 6912811079) (lf 16846250171) (lf 8117414155484147122316)) (node (lf 99517413499013) (lf 12544200349672429731908) (lf 3522869) (lf 99517413499013))) (node (node (lf 95118293049477) (lf 11879702697) (lf 13134568224772871192612) (lf 10470088732)) (node (lf 3691241495) (lf 103916399599773) (lf 130307497500845) (lf 126456320278586)) (node (lf 53328528777241) (lf 876635) (lf 138555109933248) (lf 53328528777241)) (node (lf 127005875298467) (lf 6510288981) (lf 3522881) (lf 127005875298467)))) (node (node (node (lf 1089541) (lf 1400875) (lf 1810525) (lf 3408215)) (node (lf 1543675923) (lf 12550824083) (lf 1908841) (lf 16912678936)) (node (lf 972865490711134344) (lf 12953575613) (lf 1007667) (lf 2064579)) (node (lf 8338730055520019054755) (lf 663631) (lf 3178773) (lf 8338730055520019054755))) (node (node (lf 1237127) (lf 95119232770189) (lf 9298167940976811344076) (lf 3457381)) (node (lf 46732801155093) (lf 1396146124410372118) (lf 15638241449) (lf 105564391079976)) (node (lf 10477894764999764770828) (lf 112713432342661) (lf 16712130791) (lf 16644833376)) (node (lf 95119098552483) (lf 6107603027) (lf 3309863) (lf 95119098552483))) (node (node (lf 92919001391241) (lf 12819226791) (lf 7181475939) (lf 3449251)) (node (lf 117108257235077) (lf 138001528627387) (lf 15906726061) (lf 126455917625396)) (node (lf 2214846487) (lf 1646665) (lf 16980484317) (lf 2214846487)) (node (lf 8412490009117514285188) (lf 121510599237829) (lf 3473719) (lf 8412490009117514285188))) (node (node (lf 385055) (lf 1466419) (lf 1044961022799544484) (lf 1597575)) (node (lf 100615985504407) (lf 139100905971885) (lf 7449960495) (lf 109964048269376)) (node (lf 53328528744465) (lf 1925339) (lf 3227907) (lf 53328528744465)) (node (lf 1384489) (lf 6510288921) (lf 3260743) (lf 1384489)))) (node (node (node (lf 11074084997) (lf 102815948431523) (lf 53332555767837) (lf 3539287)) (node (lf 10403094675) (lf 1387137825643986964) (lf 57731139051561) (lf 100066027552796)) (node (lf 32437673631771) (lf 811075) (lf 1666398938913718322) (lf 16644636744)) (node (lf 55528088969251) (lf 1695943) (lf 3326231) (lf 55528088969251))) (node (node (lf 22541666164741) (lf 8707709976289488486564) (lf 794719) (lf 3424615)) (node (lf 46732801122309) (lf 100617327796375) (lf 16712016041) (lf 16644374568)) (node (lf 121506840682651) (lf 125908377247941) (lf 136905708339416) (lf 16913301604)) (node (lf 125905692565667) (lf 14698586323) (lf 3309867) (lf 125905692565667))) (node (node (lf 7379382255801213173892) (lf 35737416622125) (lf 15504023779) (lf 3359103)) (node (lf 117110136348821) (lf 9224227824150620029098) (lf 16980484325) (lf 12214362166)) (node (lf 10805829787) (lf 44535120437257) (lf 25636585582) (lf 10805829787)) (node (lf 30239321546787) (lf 972894631594852500) (lf 3391803) (lf 30239321546787))) (node (node (lf 1302663) (lf 3557187603) (lf 61029808136231) (lf 14228185172)) (node (lf 10330573015638421454868) (lf 106115691405471) (lf 1958125) (lf 125357211287616)) (node (lf 88521223381137) (lf 6241787981) (lf 3350935) (lf 88521223381137)) (node (lf 10920688686960707141640) (lf 53332287234073) (lf 3195211) (lf 10920688686960707141640))))))
set_option maxRecDepth 524288 in
private def p2294223 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xc96192801486430c8400a4327864e00522bec5e50af916c62f285b08b3f17942cf43718c420dc203cc62100f1000e32480028be3196c3ef45758cb615d22bdc6590af505762f8815c8b7b17c42de451f8cae147a2c5c65d0b15177e32e85de8bf318b430e45b58c5a17ea2cac64f0c81164632785f88a3f194c28f458b8ca2147a1b8c60306e105762da815c8113165404440798b2201e22bdc58b00f1000e2bd80028afb15f4001458f87ea163a073c02f01cd1f7600488048f4b0a3c3f345ff873a17fa22dc31f08b50d2e3d2834a8f071e0c3cb466187e6198221dc4c108751f4e20287f4864713744044185864606123dfc28f0fb91ef614787d288a3024422847af85161efa3d0c2810569079601881e481e300bc07843ad872e0eb227dc39d09f50cc618c8330809700b4025435180660d423bdc5390ef5111614587bc878b0c8c3d7434786420d1a030c03500c1017e01a805e81f300dc07c41f5807207d20f9c03903e50e8619283c4868b0c841a2434986420d221aac3a108890d4e191835482830c8c1a9409f8282027a330c3b501d60f9a171c2e300f115d62ba80028bc717c42f145dd8cc21772047c08f0f4109b6139826d0105213e0568578909b087c16f47638a9e0b7a323c0590ec517fe1b884fb0bfe196c323484b851e153c11082de87970f2c1e7484983ba084a2c7c44706b20f92171c6490b1d0b76171852d05b90e3e1c78436908f09e4401476387621d8a2e7c5f104f2173c14e43cb8a320f2c23643a387460e7c24947cb85960b2407b87ca908b0e44051484389e6157a420c0390076124a41fc4b508e5165e02a8596907b073423a483b836e087c11e4619843e065a21dc27500b6084a1ddc3bb08760f922c0c06d02fe05422b8c6590ae2000a207c4490b0218621c8c14b028e103c1c8843690730a743b583d080e70e440394837881a0f8a302c60506e120d614482e9055920ce21983dc8f3f0eac1b2445d859a0b2c12b879e88b7116c22e8654906314541e8482f84f20a6a073c0e701c615e2416c1ad04f20a7a415c0eb056916a61a784848b4b195c2d245858b0a16a22c6c58d00f1168e2d181029053037c154482787c20ca41b148258bde0c42411c1ed0591208604e82a88b77195c2dd481f840e207618987598eb216ea300c60106e1206e0b6830e9033102429f481787fa05e407f481588da14641e9481387f60cb41ea481183ce0b220d3c1a7040d203e03882448b4f18b42d3480d81fe0c2e185880b8eb21692404c2f10442090a402c7fb039a2012403c28705992016108847508ee0e2c01083469007078c1594801805e00c415b47ff8936078c10047fd83c612741024615884a1ff2208c6610c29027e04f84110261165e0e682108187000c06185710cb2165a3fec3bf07c11fee0e6834308ed1fe60b4830e8cbf197c33085c484df09bc04147f788c211ca3fac05306760daa2fec33307b515ce2b985fd06e11fce21f85628fe309ec14d418586aa12c41a94181830201ec0c247ef876a0f9a3f6c54705a51fae28b85608fd31b640d6873c8c1f195c307445182c211423f3c7dd01061f96093830305c11f7610e87dc8fc70ce423947e182521e523efc5ff06e11f7618082de8fb7100c29f47d9850e0aa23d5c21f05c90bfe147812706061eaa17ec2fd05fd1f5e21f85608f8b0b8417281630f891f562f385470b0f10fc2c3865f0ac11f4e0f58301058d1f4629783dc8f9f115423647cd8426063c10a47cb83d6020a3e4c76b07a51f1e29c853e8f8b095404147c3837608423e0c45f08e51efe17b81bd05591ef60de87b08b6719742d947bb862a1ee63cd82a28f6f137c23a47b584e208523d9c1ed04211ec617b82a68bef19242fb478387da1e0a3d7c53706a91eb6291847488a311440c147ab8596148417047a983ce0a4416647a7802a1e96190832306d50bfe17f8082859f149c16747a383ce0a4416347a184a21e7e0b180828c67197431941db842a084c0c781da870b06e4153434b86da0dac1c2834a8b0316043134783876a0f4a2d5c59b0cb616aa2e0c65d0b8118363c1860c8f3b0a3406382a88f371d442f44799880a032408a470b8e1600523cbc409080a1cca3cac3c1014518d632b86348f27036420281148f231db4188478f8efa188a2dcc75b0b7117462e886610b411e3603c83710b1a196c2ff478b85920b340b380f88f1317442c385e7061d1e1e2f6862b8c5a18aa3c2c4070a7d1e0e32e86248f030a3406682a88edb1db432f463f8cae18fa2edc5850bb51dfe20f817508911df6330865e8ef70a1c1654779887e11223bbc6650bab195c2ea477587ce1dce33287718cae18623b7c3bf0a691db633085e68b8f16142e745a38b8e19742d1476b8b0617323b4c0df0559164e03682448aff01e42bf85928ecf069414d476582fe1d8e03680928ec3138c0e884748c2306b414d45838b0618423afc27b05391d761da83d087870f0c29a463d8cc218f23adc6610ba11d6632b85ea8af3000c03c85750cb616322bbc0030af215da31bc64f0c6d1d5e13c829c8bdf16142f747558cba18323a9c0a50559195600183710aee195430045c98b0217223a8c65d0b8d0b6617782d904811d3e25681ed04250dd61ba80148e9b146c159444181de11043a5c3e70a3a0ad23a4c41b087611223a3c33907b5) (ReplayFast.packedGroup 6 0x84c04e849300b622d204ec3670281016e25781ed050e0b3401b83a301ea0b2404e8887055213ac10981cb033202840b3853f07da0b5c18082ed0a6a020c229805b0282124c279856b0d660a1c16680e10d2e1ce439f872102de10fc2b186630cd218cc2fc862b07d611341ad835908d913ae14381ed05920b340b3826e859f183422342c7859e0b1a240c34f07ea10fc24085130a321f7a272c72909b213ac33f44d58e52139426a867e910701241ff81028ed315342a8887c84af095412b81968be70bd43b4457188ae220a198c5710be60cc20b0c11902c2045214ec0ab0539128625087c08ec312843b0480f886a13942ad46f1918a1bc228dc271101d120e40181e30a36120a465c5171055134e0f081df0af10ade24e80eb07f20d3c46583e90a3a146415b84d30909232e30f861b0bb6165415b851b090923262f7861e918f22342c648c58aca1bca2c2c1790fae04042c2866a8f1f15843c78448918309e42f785c70bb6230418648c381a60f8a460c2b303f20a6a45fc0af02da168e2d182a2917b05e445c48bb82f21de245cc5ef061d22de00e80250421124e2578492916b096c182483f907e18922c7c62b0b1e0f3a459c4a90a7d225e44b83ea9163156c294847490871df4421489f913e21ea450c5d90baa17e433288a08f63070c3d84775859a03843ba8562915f0ca4239460d8c1a0f3a455c543115522b61da83e4915715143c648a988c614d2010c0d707be008408a48a781d60fdc415851d07cd21460d68850914b0fdc43d85e7114710443be88a187ce14543eb47e7883210743f341fb893211540fd489f8f360a7244ec2790c2120fe3aa83d08c8702fc2bc463f82f20c4a0fdc6170c3618cc2c8859508da0d8c0fd848489031204321863f0bf219941f28515107d226e20f8899876a0f441f287550c2d225e2fc86428c531644314489588be1242322c34f0c891ede25b87b6912705ac1874891898614fa1d7c3af072906561298194853f06d414f484d852a21322ebc29702520b8213ac82b111219820cac195044d09be13a826e89a716542eb415b89a6056a447c29105260c82446c283050a15d2322c49d0c8a146c28c880311120f92322c1e3090a191432185db0bf2200c445c51d07c9096606c883483e714dc248848b04b207ca444c5f90bb1188634f80db0c41221e14382aa90130a34145862c87e70fcc3ae476188be1d820adc4571011055e0ab815b089105560aa830e84030934125820082ab055416a4885849617fa441c60108b215da440c11b029512ae255853b08ca07bc2464641851a19020d3c4f70abd066e0cd8577007e069a0cdc19b03be0802073c2b301ce0ad243fc06f005521f639680130012004400a487b82f20c3a362c4df0d8921e60ba830e90ef032c06d864090eb1064224402d805e00b4080487386fe0df41ea4871864a0c9c29a4397872e0e6c226438187a20e041e9486f84c20c32436c54710d7110c2b048698aca1afa433c51f0cc9219606d81cf055d1686075843f0b41218e05b885280c7018c34b86f30e8a15b4382856b0e7221860bc88578d9a1db63b6830e90430aa40c780250196005218bc28705920b343c58317104120fe21f855c80c7159437880630d2a1ccc36c80b70ad2159c38188570e6d0ede1db841907a10cd619a883e80c7018c2b4870290bf0cd4252847280c71bc434a87330ace1cdc031885d8d8e11163ea869080c70ff40bc872905ee139c2ad85490a9619fc22286b10162107c40d85e90bda16cc3aa862b02760f54227806306520e941ca485b9086123242cc54909b2156a117c217045d03a630280e90afd214e429875e90af1d7c42ac17910a71e6c18747bb834a1eea428c455093611aa427c3ad0ae6181a40ac2190f1920260d4846a81f30b241668167013a03e22d0c3b507fa205c1f384110b41201622f84a308e91fd614382a68fcf02b405f86548fbf15743b983e48afb15f43d2c419083a18123b1c17b033a06ac4274753893e0cb440a47178046054233fc0090cfd099621e84430f1905de0228177020508c6132806504611c4e2b387368e1f008c3164445888a0bdc38582a9055e0544296823b0ab51c2e06d80cb0c591c1e34885e90ea21d9a325c4cb00f2192c27d46e1851a032c15446cd8a8e1f5a352c1990ea51a46131830c81cf078407346838b5a048233fc013002218b2073c1df01cd19ee2b2856d0e0919e634b85650d2911de251845f071711dc23a838b068d19de0d48206847b0bbc036823c8ce714ac1ee459385de164a338c21f0ec6004a337c7510ba510562a884148cdb0a5c14a83728cbb01641d880928cb709f413f85768c9f154432782e0825b049c18182dc81e70a5c1e080f3025a028a32cc29505c9195e29983e08ca709e415a465184f20aca247c48f0a46124a327c12f06e50766120823d09ae138c009800903b1192617787a4802b1a2c00a46418cda1902316c6870c59188633986208c3b19c430e46038cfe1c2a2fdc6830c05179633785fa873f19e42f24185873e06121bcc67b06f10f161cf83c486a70e7c1a94141873e05021a8c39906360d421bcc67706f1004e0098378801300241bc401180220de200ac7170029190634880148c5b1c4c00a46218dc2005230ec6cd0029180e38780148bf71a9400a45e58e0e00521b9c3730029)) (q (ReplayFast.packedGroup 6 0x7ac041401386860cfc1bc801100260c8219ac33506c5037621880dc8b2f0a442cb44a5894a117c3f184e5077e10943a3423d806e00e4163423b847a08ea0f4c23d03d1003611e800c8ba308f42e844e9847a13a2046c23d011906de11e81b6829b08f40a647cb847a1fea137c23d04dd002611e8008802308f400841d9847a0762009c23d0025023e11e808e8f8b08f43e5426d847a09b222ec23d08b9192611e87c4868308f43244083847a020a06ec0dd06820f8a013c3db004e0f72270c425085e0d8a231c4630a9e138241ac5490a960d8a3fbc33d06411f761bb84e30d911f6e2a787430d921eae23184e08f3f1ccc35884330e890dfe224837f08991e262a6855a8ed71cd43598431084e21f2396c7450d8e1534394c4e70ab519b614782cc8cb712bc29b87848c3310fc45045f385f2154a26bc1c909ad053e037814e8b73196c151455381a21f62277c3c10649136e1da843f062d135e06a82ae89430cb41da843f069e07ec1f24467851219fa17ec2ed05510b760e88834852b05ec2bf4237846e0b9212bc2810565092e46483e4848717bc186423d8e5a1594394423b886a10a400941e982ce234c041419782d20c4a096c79b0ead0036177800d043e04b413682ef001a001c336821f052a11940f78197037a07a411d84e8840707bc16441bf849a092c10141b78476087c00680070cda0bbc12b81bf048609040cc818f032606f40db825d04da08f4093812d0a4215042a682dd0dd21d1436d86c1011e0bf40a38743014a12a4416848d108617121e9c3d30ed620b217ec7ff0b72211a12bc78909ad06fe177800d000e19b410f823b037e1cfc2a684e7047a06f4121423b801a001c33682ef00e208ec25041e983d218620dfc1bf05fa090a046c165011e0944041808d023108f614a821f05de0b7c172816504760034003866d04da08f20a6c2950be6087c00680070cda0bbc0a684a105ba01c4093826d107613a20a6c257001a08ec047814d02ca09b20a6c21f001a001c33682ef029a154c218801285fb136c277425784760a542f9821f001a001c33682ef047b08f4274423b843e0034003866d05de0a54038806d00260bf423385530a9e0594324830704ae096c11d84ce847b087c00680070cda0bbc14a81b7107608f4038801308ce154c12b816501051e2627884dd002513a612084e903b117ce0de85f289df13bc0094769867603741ef46fd88120272362c0470f3d1a9614482a88cb702e432d466d85de04ac2a8866d0f55188615782a705161882349c43f0f1d19661f0883709a712d426945538a9e196212ac1670592065c12a830486e721c41ba83730aa519fe06886fc8cef12f43ed4671835606742bb464f8dc20e1434980148c731fac4014619852a11940db86188ba30f7443583888b07127c33b41018202174415c451b8c2618ec1e986a508d9135e27484d710f9138611084d709fa133a20ac12b0829134e2978472825f002c097405b8a76016a253c03109a509961cd826486630c6419844a1852a19c222ec84108b9124e25387dc88a313a428d412f8aa204ba02ac4bb00a90fc629b849287d3117c42f433589c20cd21e2c4df09410e56068887686ef139c36243638e5219fa079c0c901e506162a78768807700ec0c2435380760f12170c03b06a500f61f8834f076a115424c832d08da18c431c84110b6a160c1f4836307a6038401e80a502290ade06a81c9055509d6318846c84730884172423580ba04641b68451022908ce3c486508127078c15b406b80d60014014801f046a08cc11c82e101260e5409f8130844f10fc13a412f825e0a5c007800506ee193c11382e48b2f0a4c316414183da14ec0a044a78976165a108c33909761fda0a0c4a71129027601d814080bf027402f821091a70a3c0f58301059123462328326919f0eac22645a9893211542d448cd8c6611b2452c43f0fae14541f24167859a059c164483f8372072419247fb8ff60d0c41f846110d710c4213800887130f7c1ee83890691210601b80390599032e14680cb055518d624c8455065a183c31a881308da02940cc82aa90230a44408483f8ff6037429783e09033159436d47df89f2157a02ac055039a08523c5c3b5062f05d420f83168c830abc15481b9039219021c2c28b07091a4e06d86928dfb0bac15446d385da2314355c7910d991a4e0e482ae8a07151c366828110cd13ae2b28738891313cc24744538aca1cd21d1c3dd07b60334190422784aa089a1b3c0350072084a1acc86b0b190c5e41f844885af107c3c742bb85020aea123c4c300ba08520c4c17b05a60624123857882df05e444140fd83de0b3200ec113003a045a04ec20f011a084202dc05b095e14fc07e81ed009e124401d809d02dd013e0f684af0912013c0b7c503042503f60f684af0926123442081410a6210243c5405b83da0a4c16482cd01ea059c070800b00b612bc29f83ed074615ac2b6856504de1d3c01e82d701fa1a4c37e86d3041e066445f40fd8db61a5c0b780af01fa16942f5816f061e1c1216bc68d0d561a8c050c43f1149013e01a81ed095e0e8c24984910a5214c423282cd059221c40b3825b009e020a02dc05b03da0a1c1668037095e14fc3c58819021605043d98491039206e4294887080b707b414382c9059a059c01b84af0a7e0e8c07a831709d6) (q (ReplayFast.packedGroup 6 0x1e5c2b2827385e6055420541f583ea102439387110d0a09cc378854704f60b62139c43f081209cc3dfc6430d8d09ce2a6868704e516062ba84430b1907d61e38565081502161da843f051e21041f681b70f7e0d040fa8085059a1dd4070810709f21fbc2c0861708221dc420b87550c4619942238449079e1f5c1be816b11550c6e18d831d087e0f9247ec4df0ab523ee357834f0d4d00ce017803307d52396290872884a70c04163825305bd213e189837f089a09a442748cf8852052a193c327115b096c01d469b85d20c34187826302ea1a6a3c4c28710820bb42a687d9018e0354438475d883e02f43ae4671812e030a0b9c173119d16e633885b88e4711241bf8709883217c2379c43f115913c627887888ddb1df4208831b114916e62dc829a8d431b34350467d8d9a1bca04cc6bb0e461c2433e86ed04f6151c18787f10ebe0b5418681ab0131210e3f8875f061a06ac47243cb865a18cc3aa81ad07951d8e3b1875e8fcf062418643cb88da01843a9845708b21f9a030c32d0c661d541e5881280b305ac224404f8a760164143806103da013c40381ef81ea041c46e82aa80c30164143853b07da018439b870310861ac40ba88fb0f2e10fc20f84490c4610443be87ef0d9a0384378880703de23e417e874491f7016403087370e06210c35881750d7e0a1c412873301b20aa43a286ab85ee0bb436386f104c61aaa47cc0c701aa18b2421c05900c2154a412c3c70815154e2a9876185f21d12030c0610aca1c142b287390dfa159420387610e6a10241f6860d887e0ed435987210e7e05d420f832d0c1a11223b0c4a90a76159422f8761091613cc21f85630d821acc364866b02ea098c412477b887e1b343b987ee80c3101c37e8409050e14ec1f6855301a20be417582f503e2221c46284a9108601840eb801f021e038439c806b887e1b3433485f90fde1cd2030c53b1086221c143884108be0754245837301ea1dec08788b500f6018202cc059009e1a1c381806b080a02740f6853b095a124429882cd02ce042c3a7406b809e1cdc1f6806b01fb1ac421f835480d7013c343840b00ba1d3c07b817d01fa043a027c1ed0a761bf4257804e80b3016440c806b086e13ac47bc3ed080e23d62b288f38e6a062c35948a983161ab21c3c6bb0d32062e21f818a80d7101c0358437103213ac1c7838710bf0bcc177879b91e21b22035c06b09d5163e2af85ff10de1d6410044e98f361fc2035c81900d610de2b2870487230ed433186690eaa17e42c7406b80d60e3e2b286c080d7101c0358387918a159416dc27b0a8e1c54344872b0e6a0b66366866b0bde171c2f1830f061a1d7c3f880ad017e06220f8c10911bd01ae20388f10aca01aa036c54d051e14ec0db834100da031442f406d80da05fc0db854d0b02051c214843502520e8443888a9001101ae21f853b051e21041f687350d9206dc1228391002a01ac2f384110fde03840f888df021e0bfc026808280d714ec1478841036e0914186830f04ba05a40354245818a033c00a406b836e0a3c1c8801500de05440a38127025610dc1c784e9070e091416c82db00d60d02478c43f0c87190c3484391851e03d409480a311be0e4202cc6d90e6e1c0c35f805911c61ac43a288810d8e0bc447848e391c61b6202cc737087e1b6438186bf07da01643588175110223b4478c6f111df1f5443c4881887e2202476c30f0bda18ac22484170e5922060ba8263062a190e2f385e90efa1d443f5876686ab1b64399818b876a235a02cc059020e03f202cc6d90e061cdc3a2805908660554378854704f61b3433585ef0bc60c3c16a816911010556219828f0a9a1f942ad806986aa13541df841480b31b6438186bf0e6e1a1438887270e660ed402c86f10a8e09ec366866b0cc617bc2e385e30b1621bc187875f053605540c5817b015a190a02cc40b0e6e1c0c35f843f0e661d142a680590d0e01a413986c680d31ccc21f83ed00d203843f7841111d501a600287450a9a0a3c343853b11be0b440348151068610a41d088a880b3090c02c86c684871a1c0db83410c5a05fc0368129028d01661f6826300b203843f782430c3d016614786870a76237c1688059021d23ae13185e706191f8614780f50fc103f629d80c5019e165c07e48e991c61ac40ba80bd10a61bc43a282f111cf1b1c3ddc2630f75238e3a282fb05e61b1c37881a511c52396056818891c71fc4470c79b0d210b460f887e5010507c629d81f106020b4207ec0fd0c59237e0bf845c91bb06e40e4862c91b70aac0e4838891b312a43e3425583da0a1c23281b904a9230e1c282a911860a9a454c5491151210e232884286d3007c014836891af02f418b40998132062246ac0cf009a05fc088427384e60d02461c0250c59080e2cb82030c590cde19b836290ff033c43f48a182fe020a44ac099018521de08780cf018a18b23a7c26f0e9d007634382cd058e00742cb486b90220b243168533116e0cec1ef46478866230a139c27302fe191a215c42b06c5217e0678870908707bc24847c383ce1f0a41dc07d030512560268494906f0fbc1fa87188ff7016424a418982d6062224ac17f02310076028801d022a023c012820c809f12442478531059a03d4027448983ba0d34244448d85f60de634886c68077125401d848c868710a421a8362867f) (ReplayFast.packedGroup 6 0x26c0f880510066057636b873103161aba019c09b010a006c29c87a9080e0fb4158810f03de088c165853104ee07c4462854702d2101c20483ed01f60634124815d08aa10fc36686630cd2162c2fc862b063a0ed401983970da21c6402586a8849312e423a85090429088e0b1883b060907be042810f0136006c29c87a9080e0fb414788410596023c0f781f18c3a180c0c585e483df063425f8214831b101c20483ed039a114c0bec5650c19057636a88a90e5d026e042801b0a721ea4203804f07da0574462854702fa1b5c340870d0e4a1cc42fd827b076a1dec21f86cd002e0b6c3358663083a10642f1858b05aa0b4c266818d013619520bec01b010a14e40ae88c50f52101c20483ed02fa0144301839f032b1b341a786690bf21bca0bec085003614e4084810f03e205f415e853d04a10576084828f0f7a065418188410105006e00d873680ab09bc02a4077821201da09ac77d0269006e381801b050e02140f7801b010a013c1f682230f2e101421f85530d621dfc311877d0d9a1bc40ae874484471d0414383ed0e3e102c21f834f01b20aa415588dd0f2a046c3a282ed0de21b342a3866b0cd2178c2fc888b05a90796359873f062e072c05282aa82bb0bb43ec8385014a031c06a85e50f16180a0acc77d0822088c390401b80361c0a09ac41107ca14542b0407782fa020a00dc08503ee013c1f6801b0db21c9c38886850e821e5c38f834f087e01dc07083eb0ee2199436686f1023a1ac41398744823b0d3c21f83eb0ee2199408e40778e8a1ccc02787410f2e1c7c1a786850e221c9c04283ed056203ec0ac82d900960004378404b82ea10fc1a785470d9a09ec3c7866b0cd2199c210841b0bde178c2fc862b0b2a0c4416a83eb07ca05cc08f809b0a3204d2000c175087e0d3c14787bd009619ac33486670bde171c2da85f90c5616541f583bb07ca05cc224844d06fe147428c83bd082e0e94188834f0d0e1a14388872703ee0ac407d825d026a01dc0a9808300ae057427984f5000105761a78481090e125c424413581e2166c2ce85f105c613d4124848680970a3c0fb80fb02ea10fc1a787110e4e0ac42b087eb0ac6229428985430a8a13cc27c861f0c3610442f785c70b221654311831102e61124226837f04ba105c1d2800186e215cc2e185b70b1209ac02584850002079405281a10541012e24b84990a22137c39e4001856212140ee81e5059a0004292804b104d04760ba843f069e0fac30f84110c461d240b9844906fe171c2f785610fd6158c188854309f20dc43c686010b86057408e826b026a0a840d081b10aed08360ba876d069e22940ba88b90c3d056621f808507da0ac407d8133041a1bc42a386cd04f619ac33485e30bf20b541f583bb0136056409085ab01e1065614781090f4608f416382bd059605f409382ff0a42043c17382ef00a20dd40ca420d81a604241064223869e2292106c4330f7a153417982ff0ab6020c284850506cd042602b817f021d006e3a283c7010a0fb4412805d0036038401b80f501ee041c084843f06aa1fbc35887710cca1b34378828f0a9a0bcc148808303d60c0416f8223049e0894316820d06861c5a148c05d098209bc32e87cd0e1e085200dc085104a01741e3804f07da0a4436c87270d0a1d0421f83b506aa1ac4161810f014a0314067862d067e1bc42a3827b0d9a1dec33586630b8e178c3aa858b05420b543c183b70702026c00d845a867f1e8c0f386870f7a0c0c21d808285871a1c02e817f02fa0af404182c3011e1ef410986f10976151c13d86cd0e7a198c22a858a85230214412805d078e013c1f687270d0a1d0421f83b506aa1ac419f827705260a4414785970de2005c06785470d9a1dec35c866b0cc6107420c85e30b160b5404d845a867f0b340f881e710ed0af611e833f058d094614782bd060a094410942658abe1f7c27a826485b71bbc16d85fa8d7318b437882db80a2151c08781690f1d02160fd82db010a13aa16dc737010b021402783ed0d861af435f85390812101c35c86bb087e0ed41a783e50ee2199436686f105b61b02361c085009e1b1429c840710be1f7439a85f305ee1aa4361817504c61b4a42fc40907da217c21f88690e861c84359840f869e05d420f840f0de521a6143867f0de21b3433487430e4217e41a786f290bf102429c83ed0be60b6c3788547087e1b3433485f90de623ec16bc17505ad1b1604286c50e8a17cc39982d901b205d435587d88fbb0a1c15482a7018e035406c81070c06063c40346c58e8a021414383ed0be61ac40ba843f076a1aac1548617814a0c5a16dc28705da0aa41538107100e063c3c44085810a07ee21b8702810b02140fac7390aca1cda042c08510321b6204cc32d03f502160278099010a1d142038734810b1b043a284090e8607d4042872083eb0f1c16d86f0810b0fb41da8539078e0d3c24e86f30902187c30b861b073a13d427c85ef0eaa164436288f111261c5434488f30d9215fc1e5885f0f4a1cfc04283cf0fba12cc29488ae813321a404c81f505b222042038452910305d41f6843f110223b442bc8570de123b636382f111d90b6635884070d5107d62b283ed03161ac204cc1f505b21bc42a3827b0d9a19ac2f785c70bc60c3c16a8169023623fc203809891ff1e5c099840b0f3e1234069814a85b3)))) (q (q (ReplayFast.packedGroup 6 0x34c21987cb07ba19cc3e8853307821edc42081bb10e1022e3a0883700db1c7c39981950de10136179804c80d712dc006404d896e0a3c469854d10821f94041826f00ae05fc3e68215022e073407a8870801b00340458738801b003429c8005009a0a1c3e388410116236425984bd00d6036415482ab013219ec036843f0d821d0c39086b30d920d3c1fa817504c603243c8856082bb03840ee817c819314541f288c90621026617481cf037a0e241e0837280db0a1c29c867f118a10fc36686690cce17e42ca87430e7e1c841a785a907ea0fac0ee80e1100d01ae33d8837050e01ac21f806d0e6a1d0c39f8721083e055431a862680db1a6435486af0d5a1a9c47d8099019101ae41b8539050e034433f88c500d60384036415587de1dfa064c6a911f61bca026c04d01161c12026c00d0a7200140648785011612cc33b850d0a161b0436d804d118a09ec366866b0b8e184439f404d887e013439f81ad02aa1aca026c539051e210406987e102ba1e6c0a68341009a1d920bec5a907ea0d3c44b415d8a56153c2e8404d851e0d04026887082ab05d4087c30f0bce17a43be87510fd60a6a064c005001a236404586c1000a003429c80c90a7d041e1d8836c8193003425e8005001a022c41b84b301921b5c36886d509421b3a064c4b30e6a1d0c39f8721035a00f2045c565001b003439b406d91be044a006c00d0e05003e06984e702b9003604587410d7e0034143800f01b20aa4064856e801f10fc39985530d6205d420f83ef0892188c3be86cd0de21d14143853b0f120bb42a682a7001e11940c8853505ca104c1d0400d81161d0435f8005001a01b435887450db205d418785ed0c5617a43a885e70efa1a1438880ab815610fc36c87110e4e1f5c3f585430a8a0a6c30087e906fe12941fa871e80db0f1c36c86850e2203ec099806d0de2151c13d86cd0cd6171c2f1829b0ebe0b540ce81ab112901b60928744801b1d1439986bf0db2022c3a086850e221c9c08786b100da029406780c50c5a041c363800d0de2151c13d88530ebe03c40b5817b0b8a172433585dd0bd6157c169886f0c9501b639986bf0db21a14388872702fa1afc36c808b0e8200142a682f3087e01b412187be80db1ccc1f7843f05e61534147868700da179c20887ef01c22354168406d85e61a1c348806d0d8d022e0458736815716e413f829c8117022c381409f86fe1d243c6408b8116027c35f86f10156034c085c8ef0d6103262f9818a815700141e381550e89027e04580ab01b2034c06b80c90d7e1ac43168175013e1d12055c745000a0a3c35f808b078e0bf409286b102ea0c3c2f485ed0ea218cc31580aa8117042c04580a50e661bc421f83ef0d9a19ac33485c70c561dfc35880d10ebe1b62085c74501160294399843f07de0ed408585f3062e1ac2085c73307de10fc35f86d906aa042c358418d85da0a9a045c74501161afc36c82870be60aa40c5c6b102ea1aaa045c08b0e4e1c4434286bf0e6605f604d86f081170a64045810f8e6610fc087408b8e660014147854d0d7e1a1c35882f30fca10fc1f7808b01c21fbc20888eb0d8e0d0424a824281170a3c08a811304a6022c041415d88660bec339855a82ab1bc447787330d621e7c33986cd0cd617bc348848d02a71ca4363409f8db202943dd86c7043e0a3c2a6830f05e217a442682e50ea20c0c04f82a311fa1fa2055c7330156127424d871f02aa1cf2055c7330db21a140a983f50e3e055439e87e908aa2144151829b08da02ac05c827d07060cc20aac3390c2a0f7c27284d282a705d421f820d08921c7c20b83e306520ce439e87e90f9d04961798154821f0fbc1aa410b814a033c062862d036e1b1c083c1a511c20a8a078c27b0bde171c2f18843061d03561aa86b081371b3433585ef0b8e0c3c43788930ec61fc2042c43d10e9013e28f85e0803713a4187400b81ee01741378213042a0b0415f836907621f12002c01b09d6006c042804f000a10dc21f800b0a720a1c420840707da031c06880d5020e1ea430188710bca150416b400b880e10241f688870396002c229840907da05f2005c5f310d21cd2002c01b080e102429c8085009e0fb400281070f52002c36587010dee1bec21f809b069e00cc351400b880e0fb400586d70e620ed421f88d70d5e033c06285fa8017101c20483ed013623d4005409b8aca0912002c01b009e00142b28742800b001408580f701ea00dc070801b080e102404283ed087e026c38c834f07d612fc137861b0f9a084c10a85950c0607740e685a90e5d026e21f810b01ee03d401b80e1081214e41f687ef0c361dc42ca86650d9a1bc4147809b10220b240ee84bf021e16a4078410f8aca1c82078c26f042a159400a81cd0e7d026e07b803702160b0429e809584de084a002c01b000a19ea019c0bd1135001600d8407010a013c1f68033000a0574002840708120fb447b800b8d9e1b4434e843f081d001629c829305960b340f5809500160014203840907da0ac407d810900ee020c087815306060494104820b118a028c2a3852f07660e2c04d86d70e1a1c94398871d04f61dec21f86cd01e219ac33183910b3e178c2c587a5099a0b4a04dc8c50812026c13d88188137151c1f6843f0d9a198c334858b0bf211541f2834f0e3500ce042801b0a721ea4203804f07da) (q (ReplayFast.packedGroup 6 0x116406ac4570af9020639a803d8db610fc13c80c70e2a1cac39080810e86001c39f84a90079001e29b84a3000d03262a087d7118219aa063c02f0c322002060c5650dd1003635f800d0e05026614482fc801b00340688761055e0aa414488090de2073c42e400d8e06003439987270e221a1436c88e3087e026c32187450de21b1c04ac54d0e521eac1a140918ac6150c2ff406182c60c1a001c32d0eaa018440983cf033e06bc1dc80030b320302006c3ed000200341ab808f8e6610fc37383b50e4e1c4434286d90e82211c00e85d50c32179c30586230cca03bc3eb85630a86151427c884f011705ec2bf88ab0f4a111c1be83ce801b1ccc00688e90db1003600086e7001a022c3a2400d8fd21d04006871e811711a436c874104f2211c2e9875b0baa177c2f386650d221b1c047837711fa10d41a1808b08c211d423981d3068d023e34287110a82152c2a4856106c60c3c1bd817b04c9022e26f88fd0a020d0c23084cf042e08843f686f0810704ac4674081869e211c44486f2807b127c1e585d30cc6194401e8562807700ec364400788be07cc2488007031e11da025c6f10502012a03fc1b70c5a01b4156404b876a10fc36685030cd6198c33484570eaa17e437983510bb6012c2fa841d0e1101b609480a3028e14ac11b40238ec21b9c342871108fa0a6436382ad0046075c232819100d61114378406b8e8a153417282df0256049c183807d04b601ac11d84d5099d01ae0a8855b072601d2025c3b5009a0cbc1e74023876a10fc09980170046054420b804b009a0a0c14287eb0006198c2cc875501820f42026c2b3056a077c0768575000617d42cc835101822262025c3b50ba6176430c87550bf203b41e886f301820d442fb8598808f0acc15a80ed094d00f627981dd091d00ee24f832d04c606a418685e70bd21df4319806102b611b420e84190a26163a01cc32f08d900de29580a2806b179c00ec75b0efa18e2006c49d0e4e1c4434287330e7a1b9c196845508da18c431d875b0c7a1df42de880309061ff414182850fd613e402180470b01001619e81d310fd0006002800d003a1c0c0008287001a001401b803500a2015c01d80390a7607b43e2880702ce07a407a808304aa0c9a01dc05d00a200d406c82ab0372072c27783888073003401b805700020a1c00280390a4a00ec06380f50146044c154815f027a060a01dc03b0e6d00e6006803700ae000414380050072031c07a845d022500e6006803700021cdc02e805700a200d414388370e8201b431681e703d100de0008287001a001401c803d01b2045415582b7006e06e441f832107bd00f6002800d00021cdc01c803b807610fc14388dd0e66154c35882ab076a185a01dc3ef0e6500e606380f50229008625f87b4800300140068001003b12fc3e3400b897e1e12000c7370e8a1c0c0058005001a000429d803903da1b6400e86b101ea10fc0ba807f00420fd438f805d096221ac3d982130332097404783110232179c2f480a50efa1d443f582a0804310fc29d81ed003a03d407080210c46112420b803b0592080c29980268077112420b853b03da007407b874f00ae041404187d11159008621f88a28017001400680010a7600e40f68133003a038407a80f700161ccc3cf80d300aa04943e88533007622d4164400b887e07b429d83b507de0f9c3b886650d9a1bc414781e90eea015c0bf84f3023200ec06788d080030034002800b0a4a0b8401e86870db21d04358843f00fe000438f802101ea03dc02e804c804301743cc8021022e18b43d181630192060a000c6850e221c9c0fb82b101f60fd4025811d00021bc2026c4c104de1f4c048403d80161494006800500aa01ac01e86d90e821ccc22a83b501021a1c02e85210a4e0bcc3f2804d058a130404a403d800a1b6441b87410e3e1ccc21f834f00da0cb401e83b5026a0bcc0d9860b0d8e0f3c20b88e480d70b8400680050116017403586870e7a12ec1b587c30fed022e002800b0a4a01542908523001a20dc3a0873d00da0bcc47e8557096e203c41e834708e501560698832809b148429387e5022e094c450400b800a003402a805d009a022c17080390d6205d404c80f501ee035437886cd0cd617bc188825d0982002a06ac03911a6020c064c4c1020d026602e87a9022a1e6406b862c8017002c048c7cd0f4d022e21f807f8e660fbc06a404d801a015402e804d08d200e4002807f01a610cc323800f0ff604641ee833b0a661f1404784c103b501fe36c805d00d61d043998455076a01fc040c6f10a8e09ec43386cc80ff0a3c469854d05e61f94041817f0521015600682b101f61b64040807f00a90206006804d000a1b6401c8081000a191c194800f0e821c7c363845507ea12641a7843f036604d413a40818db220dc3a0871f0e6601b401e828f11a61534179819903661f9413786c70106139c2c9404d801a00e4002804d01020b8439e805d09761f0c1b6836b067a1e9c44780f5022e024422e4081801a1b6402a82b101f601fe03f87270e221a143a0871f0de21ac41fa804a80ff07dc39387110d0a1d0438f86b107ea0474000c0e10001015641b80fc809b003401c8005009a1cf402e806b09761f0c3d380cf02c2015201cc037007201fc040823d0cda0c12035c0f5018a0452026c73d000a0034035804d0116) (ReplayFast.packedGroup 6 0x10fc02686b102ea1aac47786f1007a00d402686b102ea1aac06c843f0d0a1c4439380010a9a00f42f385ed0eb618ac023877d082e13843eb85630fd6112c2638545056a0acc07781e100a9011e02383dc80ab13ec2ff864d075215fa01ec54d0d220c4c363825d0e52139c01e404d85f20154219852b008f0efc064404385f210cc01d403d85ee13842a480d904b20a24110809b039e0b7c12080f300e601f418340318e8a1afc006800300021b9c14c803d02ea230418782330c5e19ac2f4803103c61d4438880ab0e8100f600086e704f21c1c358800f0d8d000e001804d0e09007e30c8652800b0fbc3ad84110efa0182001c003009a1b02001c003001a001402185650e6a00cc21f801d0c46007a011c1650261001600280030aca1aca002c04d0e6a10fc026804300060034002802300671d0c29b807a8047078c00388c508ce1b6a003c54704ae1ddc2b040058006000414c82790e0e1c54344872b0d92008c46283ef076a00cc3a187db000a1cfc0038357008e00f42e98751113900f613c86530ca203b407781df0079011e05f832f07a500f6023857504d205ec2fa831306a2092a003c3ef013a00f2002c537036e138c003845f000a0fa400a818510fa0a5c1e1403387de1914423801d0baa179c30586230cca00ca03dc8b30e85001e04e800680c3194437984890ac500462a682f3018a0a5c09485d705ca088410e8061028e052c0388429002101ae1cc839d0de61dcc2b1404d8aca000a025c297025208e40084043800600040604039877220e2011c5470ac203c433540038e06000c39988790bda18ac00fc43f02a9006639986d9002f02f4096830e80071ac435f87450e66000404580d1053200a407d87270e221a1421f83ef076a01ec39e801f0cd619a42ed85f90e9603b400182770512202415986f1002e077c28180d50099000e00083ef087e007c33585db0cd217e43a580ed0882199c2ca86630c6616f42f7877d01a201ec39e86850e221c9c17c829901f60ab40cc80390e82000c00c8095009500661f786c70046098c0cb40038c661d5424f832d00061d4c2368471083a1064264874d0be218142b881e10b1a02ec021801904d20eac044403989361154401848309f21ffc01c8269118d007e00080d107de01ec17c800d0d9a1f5c378854105120ab406b808f0c320384088801f00fe075c0c9819100d5023e17c86cd0de21f5c2a0828901ae10fc3f5800101a20fbc03d873d01f6200c3a0808f012a008a06bc68702fe1924095813f019313542ad407b887e1c4439382f900f619ac33485ef0bb617e431584410e9603b406482ad04ee14b440482b311fa005c20b84a702f61122026c66b0bb6200c1f78391009903260e8837880f710fc17c86cd0fae158c378854109e60a2416e88fd055a10d41a181c103aa118426c84cf0c5a089409485d7060e018403d8075028d026e3d781cf0c59023e196849f07f61d043b086850e4e15843f585630a2614542a3854305661bc40f08289012a146c36385ef04c60c4c27d80bb0c9900e60d7803881171afc01480010e4e1c4434287330db2022c471809b0de21d1404a873307de10fc3a08645011d024620e85fe81171b6436382790e0d014e067814e800b014c0024087810e113a019c5610ac614542a1854509f2213c0b5808a801b00cc20387370066101c3818033080e1afc01984070e8a00041f68033080e101400683c705b21b9c04880d90e3e0fb4048843f0c8a1d041f68175087e1c9c38886850d56032439e849f10f2179c2f585ed0eb610443be85bb0c56110445287d70fd6158c0b9844d06fe011c1ae88ab035e06fa064c03b07ae0f12048c71f0db210fc3228175118208cc30f862f0cd6078418d874906fe02443eb4033806613ac0198736810309a40b88312806700341f6800101021adc37d86a30e06102437e86f7087e00cc365843f083e19d437a86f90722032438286cd0fae158c30586130c1e1bac20885bd0c4e0a2417686f30fde111c0b982a702ae0e9c1ad835d033206fc45540338dee1bec35b86dd0eba02f40198613069e171c380882d000e1bfa064c705076a10fc20f83910d9a1bac3ae83d101921b2a040c00d07da020435d8699083e05d435f83870d6a10fc1da878f0d82151c18b88c50193029404c4081801a0fb400080810812159435980d70e6a05d420f87150e4210fc1da81550c8a1e3c311862f0c4a150c2a2877d0bde1d542b1831301920f3a06bc1750dbe1b94371841f087e0ed4224878f0c4618bc31285430a8a10443be85ef0eaa1bcc2b18313079e0d3c064c32b110902ee0b58294810300341f680290e4e1c4439986b1083e05d421f83b502aa1e3c311862f0a2e1d6c20885ef062e110418980bb04d2011a017c02f00620ae2014c0010dcd003600684070e6e00342038703001a00a420387448053003406984070052020435f402988660be441482af007614b4145865700521ca40eb40818002003420386e70866020417986f10faa1232040c6d9087e03243218152807723f442c852b0a96004c1f0400d801a13ac39b800d801a0e3c006800100761c142b2800c80771bf420483ed0182159404080d10e6a1c8421f86450e2a1d0c003873f01ae0bd401d40d78e561a2438a83b5087e1b8415482890516231433e80150ef6140c1c8801701da))) (q (ReplayFast.packedGroup 6 0x141e382d90006001420280170866034c02182f9055e003c1544017801a1b62007c1c90a5a195c4078348801b15940028029001a005c39387110d0a10fc1fa871f001e05d447788790466179c2f4875b0efa16cc3a886530fae158c07680ef0a861514126810f0eae061c05c85750aee16342d68601024610840338138801f0f1c358879f01a6191c0078673008e0ce436382f30e7a1bc40d98072802f00340148279000a000c06387270e2210fc00f80ef01c2005c0ba88790466179c2f684110efa18ac3eb88a50ac61d2422685430069005e1e386b10f3e034c323800f0ce6011c17986f10a8e1b3433585ef0bc60c3c16a8169023604440a4805100ae0182006c0fb000a0f1c01483ed04f2031c3938711080a1c7c00882d9003e03b400682f305f61bc436386cd00e606c40d0866b0186173a008c01f01de10fc015400d80520fb400283c7003e03b421f87110e4e09e406382d90f3e034c01d873d00ea1534396855b0366135400e810e800b00140068734800b00343828003005e003400280110986017420486db1122149c1a982b706da0d2c28381cb0f5900460068011005e0014001805d0812000437483ef003e23cc07081150286045a002c02f001a001441b803100061b6c1da843f0e421cac38a8017118a19f42a382810ef6140c335839101da03bc2f1841f08321fb416a84cd024216c43d24017876a10fc23382890c1a11a40f24005801a00440178031000620dc00c88f3013a231417780048023003438283ef00060034008800d006200840ba80168043003439586890e2a00bc0008003004200c43598019118a007c07080330d92013c3ad84110efa194437987f303ba0d34279847f07e21d0a019c68b036e091408a811300a201dc00a821d052e04a401b82e4806300043744021804205d437480170021008635986e90dfa10241f680110032007c00288c501c206dc122810900620084122810d00a2005414b8129108900c60db868b038a005414b812900da028c295864880231b6c1c284d70f3a0052002c6c9087e1cac3448715009e00440ac84b9000a1d0a017c00d0e8900ae0ba88790466179c2f6877d0c561f5c2b181730a86093404f401984f2031c00c400d8aca003200cc43f076a007c366806b0a0603b4335831f0bde171c2f1875f017e020a008c01f01de10fc03583b504f2031c3ad84110efa1bb432886f30fae158c0ee85430a8a13cc126847f07e2015438e873b065a0244167400d8e661c0c00180790db20044006800307de00ac17d80190d6100ae015841f0e4e1c4434286c70d620bcc37885470b0e013a015c2790072007c07780310d8d004636c800d005e000c00082790e4e1c4434280190d6210fc1f783b5003e03b407780e100621b1c01e873d00fe00cc2e285e70c16188c0298417083a1064008802b0de1014e1e883cf0892029419681690e3e01740884033800600f439e83b507de10fc34287110e4e0034000875b08221df432886f30ac2158c366847f0a86151412686f100aa014c008871f082e0cb4167403187de10fc34287110e4e00cc3ad84110efa00c432886f30ac611fc2568740809f17142f38757112602b4019402b8a8e15c40278082802300f402981b7002218b402881c5019e01bc01584f1068901fe05f832f0f9201fa02cc44300b1020e2a3830f0fce1fc201cc0ad007101fe05f829e805f1ccc017870280fb1bc42a3869280f70e1447c82af05520a3446e402f805e000c36c8079887e01e435888790f0e055203cc2f901a21b8446e82ae803b05a400e402f8e0600bc006827905320fb400180010816031c39387110032007c07686b1007a1cf402980758de2151c36680730cd606d42f785e3061a0624187405385f601740db80110c5a071403783230686014c09580cf066e00aa039c7f10cbe1b3201ec1c7007900660ba8018807b13b417d803d068611843db404b873a0e6c2b1403d896e22c2017c733001a000c363870304f20fb420580c70e4e1c4421f801f01de03b4019875b08221df401886510de6158c258802e806717142f38757105e0c3405f81a104ce097c2bc4031887e1d6c208877d000a19443798563005f11fc3a0401d85e6020a006c5650051002634f82f90dc21882003c6730e51000e00187390aca1cdc001c0030cf61c0c001c003007a1b02001c03d0062000c00680010012001c374802f0bce00cc21f801c805f1b6c35988ef01b2231434d86a4800f002401e8031001a000437486db006610fc23381e3000e2312004c001007a00243748279006200bc2f385e90eb61d4444e88470ece0a6c39f86c903321d0c2718804805f21e43594009800604cc01e8031078e003400080fb0dd200242f385e90eb61d4401786530ca2077c38a827905361d5c0d58670801309e409986910d121cac004843f118a19f42a3800710de0c3c18688930cd6077c0fc817b0b8e176c2f182a305c601e432982d305aa025c2d785bf02420dbc10d400980e60534177869101a604cc14c83c70d1610fc00483dd07be10c4213876b030a012c19087690e420fd432287da80131a2c0a682ef01a614cc29583bf07820c9406e806f0012088416f82e5011a0762039c6910d9101861c6807480470b7c01182e4807b1594018c74500621afa01ac24d08fe0152018c0290062000c00680010db2) (q (ReplayFast.packedGroup 6 0x664015403b8a720a1c16681dd061e1d64102403980121cd2017c0eb005d00ae000816d110e02940158102803b108c2154001861219e401c801d000100e633c83090ad6000201bc6d911ce1afa018c2ed051215340b88065006202941568199046208ac26882170ab60b9420b811b027100c62a6813b026e105c08d855b05ca1344117402f87ee1612016c31f0ae1005e178801680530a3c3f240058972072c02f8029000a124a015c80b103500a645b805e801315ac004401f8ace002200ec5670e89003e29d8822801307d4001c309078e002c00186d900060c241e3800b1031000e004800f0e8a007c0018199055e00240078745003e00a4004801d0d7e1ac41c2870a805300ec007401d801e00243a2801d003f0be401d86b0803b000c004800f03320abc052801d083a0ff4022817910f6179c2f585ed0efa16943158883007900761fe8045006e21ea007c00f0013000c0cc83090002010c462801f003a00ec014802b0fea012c004402b8006066402188c5003e0c24000801d005200ec017402980761b0401586b30196221c29c80a5006221ec3d485eb01c2169440b401d8d2e1a3c014801c803f010c4628003009a05e41fe803b009e014443d85eb0bda1694315802d003e0214017887b0bce1df443685eb0b7617743ad85470e2a1acc374803905ea0a043d082570d920b5407181fd03361a0a028c043009a013c01d800303320a9c157828d014a1684310403180621aca027c3fd000606641848001078e1fd444380a510f6011401b841700c6050c0c0404d808623140018199061200041e38697009a0a9c157828b072a0072026c2f903021564031404380060664184800105120134153869705d6010a026c2890319003e184800e8057012c374400386120f1c01580010d2e000c01ac03510f5000e18483c70056000c360800100161b6c34b8021008700ec359402185d6193a001c30900020f1c015800b0db61a5c001803b0d66010c36482f500420052021c691006b179c3be867c802b0bd415382a90dc200940de801480431b8414588650029000e18483c70056010c00586db00021a5c1fe81790e561c5434482890006107c20c841d0d660bac02686e1054e0aa401280a5002a01140db86c904c618fc406802101c21ba429c866c80070c241e3802b00021a5c01a8309078e00ac00080030d2d013614482eb10420a9a025c43f044e1984023c7730fd500861fe85e70bd600842d2801e807309a41308038803f02d400f40218efa1d6c07380390a2e0a14141855f0aee0082021c02b0e8900c606d80148057159439b8565005500be17c82ed02f20c3c2f3877d0d4100ae017803105da0be4015817907fa1ac420f807c8077107c058817907fa21e402180378bda18ac0bc83fd007600da01cc04b01ce00e428b8358808b05e40bb8269061500c62b28030808717ac2f685a50c56021c081403f893611c201dc44300b21e3c3128755106100de1fe844f010a179c2f485eb0efa1d542d283fd005a012c08183d510e60c6401b4039911a039a019c2870f6100c601583fd006600c4358403786be00da019c02b006622f43354033805e00cc01c841700761f5c2a085470ab61bc426a8289025e230a01dc1c30e52114441a4039805600d401c40338d7e00ac0198035917a18ba019c02b02f21a141fe802f072e021401985e70bd217ac2f7875b0efa18cc2d285bb0e2200d438f8039082e107401d873d007a09a40bb8045016a02a41e6820703fe15c424b849b03ba11bc3a084d10ab614a4290854110b500f6388843f072e11342b083ad0a861c8c304403b91fa2164294854b066900e6001802a806f0eb430486070be215ec2a181a6806b1c440bc83fd072e05bc05a843f089211343f58561082e0f241e683ab01ce150428986e711fa0a1c39e849f0a3500ce43d802a806302c426d402f8aca002c36c402b8aca003a014c2f90c820be41c28394803b23bc346400f80021a52005c00b0e0a002c2b287028017002c39a800b0e72002c007801c804313dc300401f807e040a00ec0010d2d0066075801e802f1374110823e801f05e405b830f113e179c28b8586801b12bc0f6820e801715943a280010d2a1cdc399817910c61bc42a6800b082e107c35882f311fa1cf400781b3001a1b1a007c737016e2154151400d8a9a0bcc394400b80021a5439b873307fa05e4005860f0c4e1de2005c0b707e5000e1fe88ba800300040018738800b14c415540038aca1cdc000c0010e0a15943818001800a000c006800101b21d14203865b05c2002c29385250552003c1ee805d098608d40a281188003003436d8005002e000c00680010cb60b84203874300320174261836d0a1e091c109819903ba20bc337865080331cac34487150e420fd4008801f02b21acc07085e701a61fe408940018002003437440178e8a00362b2800500060004006801701b21b9c04c87270e221a1402686b100f61bc421f817505ee151c14086cd0d8e19ac33485ef0bb6178c31583110fda0b5412e826704be086408f809f07ea1c7c02e87930982038410981dd0575003e15581cb11b500360068005000600041f684050dce10fc00781750db21c9c38886850e3e01ec17b82ed0d8e1bc42a382810d9a1e3c33586690842106c2f785e30c560c4416a87ed02e6097c08f8814801f) (ReplayFast.packedGroup 6 0xc0008569061219ec3a2400180021c0a001c56d03f6000600380030dce0004009803d0e6d000e008800f000e000c00580090d8e13b4002801709c2118425a87e2800b001c0058011001e000c00486c7000203ec006873705e20012004c007000203ec001800f0022002c006873702f20f1c11480090db2005400b842509c21e7c27280af042200da00ac00700121b6400080fb0006003c008800b001a08a439b81790672218437882f30d6202bc01b84bb09be11ec0cc80208013001c00080fb0006003c008800b001a1cdc0bc801500121afc13183150bda18ac0168017800e000407d8003001e0044005800d0e6e23f42a68004802b000407d8003000e003c008800b001a0ce426f84b508f61f8c152846109c21962006c339085a1004006874707c614cc29283c1077e139423c80250c5a063c07c400b801e00441e380070006002c358879f002a1b1c17d87290aaa20d41998071075d005600380130e6e00040bc800f00220f1c005879f0d621cf400b80150db206cc00d86f10a9a156c26a83bf082a10e400f4015800e1cf400586b10026005c39b800f00220f1c3cf8001000a153401480690029005e0038737000205e400782f905e61b6437881b30035002e003873d0022003c343800102da004c00586d9015e214c378801d00321b1c39684e110960c0c010826d0332005a00cc0070e7a004c00586d90032000200ec0070e7a004c00586d9000205b405788530de2003c17886c7003306cc010400b800e1cdc000816d0266003c0088003050e002c36382f700661afc00e8019082e10bc21284e1106a001436382870e6e118c11087410046115424d80cd07820f7c1568329033200ac466862480330064394401d800e003c36382f7000205b400887270d0a1c441f6843f11de1bc4396841709c20f6401584c708c60ab4311862f0c4a1d043c7819908221df42f785bd0c66115424d85150a8a158c040820108d611b41f3838301d1002e0038737000205b400780110006007400580090d7e098c0d483150bd217b4319862b004e00b620b802b87ee1de2013c0090d7e009c00c855a804f1a1c26884d509fe0efc01383db09560ca401f87408017001c39b800f0016000200ec00102da003c00880070e4e1c44001835707da10fc47786f105da002435f826303520c542f385e90bda1df42d985c10c5600c4226874906fe11241d684170c1200542f884d10a8608b4265855c803314ac2fe8834802b1534176855a8027159c0074011801e001c00c400f800e1d12006c4010a5e118400e8746800f1594003400b85da0012003c001000615ac01c8403097a1ce43e3803d0dd1001643086f080070054002800100061bc443087128007001c00a871f00020fe4002854d00561cdc0018179087e002c47e84170f3e112431785ef10f1002e00a802b0e6e00040bc80070e3e0fe404e87270d0a1c4400282ed05e20bcc36c86b1002202bc3738037028208343a04007802a0004015873702f2215c00a802b0e6e10fc000817900060c2400686d90016001c39e871f07f21c9c34280050026007c363872d04e213843cf80170332003a00fc1b3021d004e1fc87270d0a0bc417986c70d6206cc007400d800e005438f800107f20014015873700061ccc00682ed05f2042c378400d887e000400486e701d618644158047114d0026143800c800f005439e871f00020fe400286bf0092127c00f83c700561cdc0bc80070db21fa445f801b0d621e7c37882f300121cb2003c001002a00ac39b817901f61034002801f078e1c7c35f80490e7a1aac01686f111de004c358879f0d8e037c003402d802a1afc0158737000a00040bc86ab0e3e007c39e849f00920024363872d09ce1384231843f0e7a1c7c35f849f00920fe43438741098a024c1a784810dce010c27983a50a22212c181826c8057159c002401f802a001400cc01f0e6500562b280048027098c40e8582801f10fc05785a3054601042e685cb0b4e18ac31b80ff06fe1d2422680e5005a0d841af846c800b00143a2400d8f02230a004c1a900750016000800d0ad60024390873907fe03ec00786e9003203ac36d8619000a077415c400f8e72027439083ff0282004c3a140098d8200042b58739001a00d400487350e720274390804907fe05e400a87430a6e128c22f849103ba003c37480eb0201005639083ff002705642f3887a801f0a3c29c84a308be122c27f84fd0f82004c2a8876e801b000400a873f0e2a1a2401586c10ad61ce40bc800d0de2151c13d8853061e006c05780a70166179c0d185770bba1df42d682d50ac221b421e8120801b1c8439c83ff0e7e00bc390873907fe05e43458539051e10fc007830304de21ec08785e7033205640068742801f003c16582c902ba1d0a015c015000215ac015402f80321ba2015c739087e1cfc0d68179021d00860b680af0f720c3a00ac001002a1ba4075856b01421ce200ac6db002a1b0439080010ad61ce401586b3004200d2015c001087e0fe4099805b0e860d3c09a85e710f10056390800107f2012400a86e901d615ac39c802f0c32232a00ac73f0db600e42b58739000205e41438721093e012401586b301be005444386c9033200ee131881e805700040bc849f00920fe405080e1005600ea013c0270745010e226862906c900f607580a08057)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2294223 : (runProg 6 (evenMask 217) (s2294223,get4 s2294223 0) p2294223).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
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
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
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
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h30 h31 h43 h56 h58 h60 h62 h63 h64 h92 h120 h122 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u107 := (R u43 Z2170 43)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u63 (R u57 (R u43 Z3011 43) 57) 63)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2294223 := ⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z992 u28 28),Z2260,Z3665⟩,⟨(R u71 Z328 71),(R u57 Z1248 57),(R Z2615 u59 59),Z3929⟩,⟨(R Z571 u28 28),Z1590,(R u128 (R u120 Z2890 120) 128),Z4074⟩,⟨Z807,(R u37 Z1910 37),Z3333,Z807⟩⟩,⟨⟨(R u65 Z65 65),Z1058,Z2344,Z3756⟩,⟨(R u65 Z428 65),(R (R Z1313 u30 30) u58 58),(R u120 Z2674 120),Z3964⟩,⟨(R Z621 u5 5),(R u101 (R u65 Z1692 65) 101),(R u121 Z2935 121),(R Z4112 u62 62)⟩,⟨Z869,(R u101 (R u71 Z1999 71) 101),Z3432,Z869⟩⟩,⟨⟨Z156,Z1126,(R u43 Z2389 43),Z3789⟩,⟨Z461,Z1384,(R u120 Z2692 120),(R Z3997 u62 62)⟩,⟨Z685,Z1756,Z3105,(R Z4159 u60 60)⟩,⟨Z899,(R u121 Z2100 121),Z3528,Z899⟩⟩,⟨⟨Z190,Z1187,(R u121 Z2519 121),Z3881⟩,⟨Z493,Z1496,(R u120 Z2791 120),Z4037⟩,⟨(R u71 Z736 71),Z1837,(R (R u63 (R (R Z3234 u31 31) u59 59) 63) u64 64),(R u71 Z736 71)⟩,⟨Z922,(R Z2168 u122 122),Z3593,Z922⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z999,Z2269,Z3690⟩,⟨Z360,(R u121 Z1268 121),Z2632,(R Z3935 u62 62)⟩,⟨Z579,Z1606,(R u128 (R u120 Z2900 120) 128),Z4085⟩,⟨(R u1 Z817 1),(R u101 Z1936 101),Z3351,(R u1 Z817 1)⟩⟩,⟨⟨(R u65 Z71 65),Z1076,Z2365,Z3761⟩,⟨Z444,(R (R Z1337 u92 92) u122 122),(R u120 Z2678 120),Z3971⟩,⟨Z631,Z1712,(R u121 Z2939 121),(R Z4127 u60 60)⟩,⟨Z877,Z2026,Z3439,Z877⟩⟩,⟨⟨Z161,(R u7 Z1135 7),(R Z2458 u64 64),Z3823⟩,⟨Z470,(R Z1389 u92 92),(R u37 Z2706 37),(R Z4015 u62 62)⟩,⟨Z700,Z1761,(R u121 Z3136 121),Z700⟩,⟨Z904,Z2124,Z3566,Z904⟩⟩,⟨⟨Z284,Z1199,Z2541,Z3885⟩,⟨(R u43 Z500 43),Z1531,(R u120 Z2795 120),(R Z4048 u62 62)⟩,⟨Z758,Z1867,(R u128 (R u120 Z3305 120) 128),Z758⟩,⟨Z947,(R (R u43 Z2194 43) u59 59),Z3615,Z947⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1020 u92 92),(R u101 Z2311 101),Z3713⟩,⟨(R u71 Z369 71),(R u121 Z1276 121),Z2644,Z3947⟩,⟨Z594,(R (R (R Z1630 u30 30) u31 31) u64 64),(R u120 Z2908 120),(R Z4097 u60 60)⟩,⟨(R u65 Z843 65),(R u101 Z1940 101),Z3388,(R u65 Z843 65)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R Z1102 u30 30),Z2373,Z3775⟩,⟨Z453,Z1341,Z2683,(R Z3977 u60 60)⟩,⟨(R Z647 u69 69),Z1734,(R u121 Z2943 121),Z4135⟩,⟨Z881,(R u120 Z2056 120),Z3449,Z881⟩⟩,⟨⟨Z181,(R u71 Z1163 71),(R u128 Z2481 128),Z3835⟩,⟨Z478,Z1393,Z2753,Z4025⟩,⟨Z704,Z1788,(R u121 Z3150 121),Z704⟩,⟨Z908,(R Z2140 u58 58),Z3572,Z908⟩⟩,⟨⟨Z293,(R u120 Z1221 120),(R Z2567 u58 58),Z3904⟩,⟨Z514,Z1535,Z2799,(R Z4062 u60 60)⟩,⟨Z772,(R u37 (R Z1888 u5 5) 37),Z3317,Z772⟩,⟨Z961,(R u43 Z2225 43),Z3620,Z961⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z1032,Z2330,Z3719⟩,⟨(R u1 Z392 1),Z1288,Z2650,Z3960⟩,⟨(R Z598 u92 92),(R u37 (R u1 Z1666 1) 37),(R u57 Z2926 57),Z4105⟩,⟨Z864,(R u37 (R u7 Z1971 7) 37),Z3417,Z864⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1109,Z2382,Z3782⟩,⟨Z457,(R (R (R Z1366 u28 28) u31 31) u59 59),Z2688,Z3987⟩,⟨(R Z676 u30 30),Z1752,(R u121 Z3029 121),(R Z4151 u62 62)⟩,⟨Z892,(R u57 Z2074 57),Z3508,Z892⟩⟩,⟨⟨Z185,(R u71 Z1174 71),(R u57 Z2497 57),Z3866⟩,⟨Z482,Z1487,Z2784,(R Z4031 u60 60)⟩,⟨(R u7 Z716 7),Z1819,(R u128 Z3200 128),(R u7 Z716 7)⟩,⟨Z914,Z2156,Z3578,Z914⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u57 Z1239 57),(R Z2592 u122 122),Z3916⟩,⟨(R Z541 u107 107),Z1545,(R u63 Z2824 63),Z4068⟩,⟨Z777,(R u101 (R Z1904 u69 69) 101),Z3322,Z777⟩,⟨Z971,(R u43 Z2232 43),Z3656,Z971⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z993,Z2263,Z3668⟩,⟨(R u71 (R Z333 u69 69) 71),(R u57 Z1250 57),(R Z2616 u59 59),Z3930⟩,⟨(R Z572 u28 28),Z1591,(R u128 (R u120 Z2894 120) 128),(R Z4076 u60 60)⟩,⟨Z808,(R u37 Z1911 37),Z3337,Z808⟩⟩,⟨⟨(R u65 Z67 65),Z1060,Z2356,Z3758⟩,⟨Z436,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2675,Z3965⟩,⟨(R Z625 u5 5),(R u101 (R u65 Z1698 65) 101),(R u121 Z2936 121),Z4114⟩,⟨Z873,(R u101 (R u71 Z2000 71) 101),Z3433,Z873⟩⟩,⟨⟨Z157,Z1127,(R u63 Z2392 63),Z3791⟩,⟨Z462,Z1385,Z2693,Z4008⟩,⟨Z690,Z1758,(R u63 (R u57 Z3116 57) 63),(R Z4160 u62 62)⟩,⟨Z901,(R u121 Z2109 121),Z3550,Z901⟩⟩,⟨⟨Z247,Z1193,(R u121 Z2525 121),Z3882⟩,⟨Z496,Z1497,(R u120 Z2792 120),Z4038⟩,⟨(R u71 Z739 71),Z1842,(R (R u63 (R (R Z3236 u31 31) u59 59) 63) u64 64),(R u71 Z739 71)⟩,⟨Z926,(R Z2169 u122 122),Z3596,Z926⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1006,(R Z2270 u107 107),Z3707⟩,⟨(R u71 Z365 71),(R u121 Z1270 121),Z2641,(R Z3936 u62 62)⟩,⟨Z581,(R (R (R Z1627 u28 28) u30 30) u31 31),(R u128 (R u120 Z2902 120) 128),Z4086⟩,⟨(R u1 Z821 1),(R u101 Z1937 101),Z3382,(R u1 Z821 1)⟩⟩,⟨⟨Z87,(R Z1097 u30 30),Z2366,Z3762⟩,⟨Z446,(R (R Z1338 u92 92) u122 122),(R u120 Z2679 120),Z3973⟩,⟨Z635,Z1723,(R u121 Z2940 121),(R Z4128 u62 62)⟩,⟨Z878,Z2029,Z3443,Z878⟩⟩,⟨⟨Z162,(R u7 Z1139 7),(R Z2459 u64 64),Z3824⟩,⟨Z472,(R Z1390 u92 92),(R u37 Z2716 37),Z4019⟩,⟨Z701,Z1763,(R u121 Z3137 121),Z701⟩,⟨Z905,Z2126,Z3568,Z905⟩⟩,⟨⟨Z285,(R Z1205 u56 56),(R Z2563 u58 58),Z3886⟩,⟨(R u43 Z503 43),Z1532,Z2796,Z4050⟩,⟨Z768,Z1868,(R u128 (R u120 Z3307 120) 128),Z768⟩,⟨Z948,(R (R u43 Z2195 43) u59 59),Z3616,Z948⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z1021 u92 92),(R u101 Z2320 101),Z3715⟩,⟨Z386,(R u121 Z1277 121),Z2645,Z3953⟩,⟨(R Z595 u92 92),(R (R (R Z1631 u28 28) u31 31) u64 64),(R u57 Z2923 57),(R Z4098 u60 60)⟩,⟨(R u65 Z847 65),(R u101 Z1941 101),Z3390,(R u65 Z847 65)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1103,Z2374,Z3776⟩,⟨Z454,(R (R (R Z1363 u28 28) u31 31) u59 59),(R u120 Z2684 120),(R Z3978 u62 62)⟩,⟨Z652,Z1749,(R u121 Z2944 121),(R Z4137 u60 60)⟩,⟨Z882,Z2064,Z3452,Z882⟩⟩,⟨⟨Z182,(R u71 Z1167 71),Z2488,Z3837⟩,⟨Z479,(R (R Z1469 u30 30) u31 31),Z2760,Z4027⟩,⟨Z705,(R Z1813 u107 107),(R Z3155 u127 127),Z705⟩,⟨Z909,(R Z2141 u58 58),Z3574,Z909⟩⟩,⟨⟨(R Z295 u69 69),(R u120 Z1224 120),(R Z2588 u122 122),Z3906⟩,⟨Z520,Z1536,Z2806,(R Z4063 u62 62)⟩,⟨Z773,(R u101 Z1898 101),Z3318,Z773⟩,⟨Z964,(R u43 Z2227 43),Z3632,Z964⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z1046 u5 5),Z2333,Z3721⟩,⟨(R u1 Z398 1),(R (R (R Z1310 u28 28) u30 30) u58 58),Z2651,Z3961⟩,⟨Z599,(R u37 (R u1 Z1672 1) 37),(R u57 Z2927 57),Z4108⟩,⟨Z865,(R u37 (R u7 Z1973 7) 37),Z3424,Z865⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1121,(R u43 Z2383 43),Z3783⟩,⟨Z458,(R (R Z1367 u31 31) u59 59),Z2689,Z3990⟩,⟨(R Z678 u30 30),Z1753,(R u121 Z3040 121),Z4153⟩,⟨Z894,(R u57 (R u43 Z2076 43) 57),Z3510,Z894⟩⟩,⟨⟨Z186,(R u71 Z1175 71),(R u57 Z2499 57),Z3868⟩,⟨Z483,Z1493,Z2786,(R Z4032 u62 62)⟩,⟨(R u7 Z723 7),Z1824,(R Z3209 u122 122),(R u7 Z723 7)⟩,⟨Z915,(R Z2164 u122 122),Z3579,Z915⟩⟩,⟨⟨(R u71 Z320 71),(R u57 Z1242 57),(R Z2593 u122 122),Z3920⟩,⟨Z546,Z1546,(R Z2829 u56 56),Z4070⟩,⟨Z778,Z1905,Z3323,Z778⟩,⟨Z973,Z2234,Z3658,Z973⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z994 u28 28),Z2264,Z3670⟩,⟨Z334,(R u57 Z1251 57),(R Z2618 u59 59),(R Z3933 u60 60)⟩,⟨Z574,(R Z1603 u127 127),(R u128 (R u120 Z2896 120) 128),(R Z4077 u62 62)⟩,⟨Z810,(R u101 Z1932 101),Z3339,Z810⟩⟩,⟨⟨(R u65 Z69 65),Z1064,Z2361,Z3759⟩,⟨Z440,Z1331,Z2676,Z3967⟩,⟨Z626,(R u101 (R u65 Z1703 65) 101),(R u121 Z2937 121),Z4122⟩,⟨Z875,Z2011,Z3434,Z875⟩⟩,⟨⟨Z158,Z1128,(R (R Z2433 u107 107) u127 127),Z3792⟩,⟨Z467,Z1387,Z2697,Z4011⟩,⟨Z694,Z1759,(R u63 (R u57 Z3117 57) 63),(R (R Z4165 u60 60) u62 62)⟩,⟨Z902,(R Z2112 u107 107),Z3563,Z902⟩⟩,⟨⟨Z261,Z1194,(R u121 Z2529 121),Z3883⟩,⟨(R u43 Z497 43),Z1498,(R u120 Z2793 120),Z4041⟩,⟨(R u71 Z745 71),Z1843,(R u128 (R u120 Z3301 120) 128),(R u71 Z745 71)⟩,⟨Z938,(R (R u43 Z2191 43) u59 59),Z3613,Z938⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z1017 u92 92),(R Z2274 u107 107),Z3708⟩,⟨(R u71 Z366 71),(R u121 Z1271 121),Z2642,Z3939⟩,⟨Z590,(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R u128 (R u120 Z2903 120) 128),Z4093⟩,⟨(R u1 Z830 1),(R u101 Z1938 101),Z3384,(R u1 Z830 1)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R Z1098 u30 30),Z2367,Z3763⟩,⟨Z450,(R Z1339 u122 122),(R u120 Z2680 120),Z3974⟩,⟨Z637,Z1726,(R u121 Z2941 121),(R Z4129 u62 62)⟩,⟨Z879,(R Z2034 u56 56),Z3445,Z879⟩⟩,⟨⟨Z178,(R u7 Z1148 7),(R Z2460 u64 64),Z3825⟩,⟨Z476,(R Z1391 u92 92),(R u37 Z2719 37),Z4021⟩,⟨Z702,Z1765,(R u121 Z3138 121),Z702⟩,⟨Z906,Z2135,Z3569,Z906⟩⟩,⟨⟨Z287,(R u120 Z1212 120),(R Z2565 u58 58),Z3896⟩,⟨(R u43 Z509 43),Z1533,Z2797,Z4056⟩,⟨Z770,Z1869,(R u128 (R u120 Z3308 120) 128),Z770⟩,⟨Z952,Z2223,Z3618,Z952⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z1022 u92 92),Z2325,Z3716⟩,⟨Z387,(R u121 Z1279 121),Z2646,(R Z3957 u60 60)⟩,⟨(R Z596 u92 92),(R (R (R Z1632 u28 28) u30 30) u64 64),(R u57 Z2924 57),(R Z4099 u62 62)⟩,⟨(R u65 Z849 65),Z1957,Z3392,(R u65 Z849 65)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1107,Z2375,Z3778⟩,⟨Z455,(R (R (R Z1364 u28 28) u31 31) u59 59),(R u120 Z2685 120),Z3981⟩,⟨Z659,Z1750,(R (R u121 Z2945 121) u122 122),(R Z4138 u62 62)⟩,⟨Z884,(R u57 (R u43 Z2067 43) 57),Z3467,Z884⟩⟩,⟨⟨Z183,(R u71 Z1169 71),(R u57 Z2490 57),Z3854⟩,⟨Z480,(R (R Z1470 u30 30) u31 31),(R u120 Z2781 120),Z4028⟩,⟨(R u7 Z707 7),(R Z1817 u107 107),(R u128 Z3186 128),(R u7 Z707 7)⟩,⟨Z910,(R Z2143 u58 58),Z3575,Z910⟩⟩,⟨⟨(R Z296 u69 69),(R u120 Z1227 120),(R Z2589 u122 122),Z3909⟩,⟨Z522,Z1543,(R u63 Z2817 63),Z4065⟩,⟨Z774,(R u101 Z1899 101),Z3319,Z774⟩,⟨Z966,(R u43 Z2228 43),Z3644,Z966⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1051,Z2340,Z3722⟩,⟨(R u65 Z415 65),(R (R (R Z1311 u28 28) u30 30) u58 58),Z2657,Z3962⟩,⟨Z600,(R u37 (R u1 Z1677 1) 37),(R u57 Z2928 57),Z4109⟩,⟨Z866,(R u37 (R u7 Z1974 7) 37),Z3427,Z866⟩⟩,⟨⟨Z141,Z1123,(R u63 Z2385 63),Z3784⟩,⟨Z459,Z1378,(R u120 Z2690 120),Z3994⟩,⟨Z681,Z1754,(R u128 Z3095 128),(R Z4155 u60 60)⟩,⟨Z895,(R u57 (R u43 Z2080 43) 57),Z3515,Z895⟩⟩,⟨⟨Z187,Z1182,(R u57 Z2503 57),Z3875⟩,⟨Z484,Z1494,Z2788,Z4035⟩,⟨(R Z728 u31 31),Z1825,(R (R u63 (R Z3232 u59 59) 63) u64 64),(R Z728 u31 31)⟩,⟨Z917,(R Z2166 u122 122),Z3589,Z917⟩⟩,⟨⟨(R u71 Z321 71),(R u57 Z1244 57),Z2594,Z3921⟩,⟨Z568,Z1581,(R u120 Z2833 120),Z4072⟩,⟨Z785,(R u37 Z1906 37),Z3327,Z785⟩,⟨Z974,Z2236,Z3661,Z974⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z996 u28 28),Z2265,Z3689⟩,⟨(R u7 Z341 7),(R u121 Z1265 121),(R Z2620 u59 59),(R Z3934 u60 60)⟩,⟨Z576,(R Z1604 u127 127),(R u128 (R u120 Z2899 120) 128),Z4080⟩,⟨(R u1 Z814 1),(R u101 Z1933 101),Z3341,(R u1 Z814 1)⟩⟩,⟨⟨(R u65 Z70 65),(R Z1072 u69 69),Z2362,Z3760⟩,⟨Z443,(R (R Z1336 u92 92) u122 122),Z2677,Z3968⟩,⟨Z628,(R u101 (R u65 Z1704 65) 101),(R u121 Z2938 121),(R Z4126 u60 60)⟩,⟨Z876,Z2022,Z3437,Z876⟩⟩,⟨⟨Z160,(R u7 Z1132 7),(R Z2456 u64 64),Z3820⟩,⟨Z469,(R Z1388 u92 92),Z2700,(R Z4014 u60 60)⟩,⟨Z699,Z1760,(R u63 (R u57 Z3118 57) 63),Z699⟩,⟨Z903,Z2117,Z3564,Z903⟩⟩,⟨⟨Z262,Z1196,(R u121 Z2532 121),Z3884⟩,⟨Z499,Z1499,(R u120 Z2794 120),(R Z4047 u60 60)⟩,⟨(R u71 Z748 71),Z1853,(R u128 (R u120 Z3304 120) 128),(R u71 Z748 71)⟩,⟨Z945,(R (R u43 Z2193 43) u59 59),Z3614,Z945⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1018 u92 92),(R u101 Z2307 101),Z3710⟩,⟨(R u71 Z368 71),(R u121 Z1274 121),Z2643,Z3940⟩,⟨(R Z593 u92 92),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R u128 (R u120 Z2905 120) 128),Z4094⟩,⟨(R u65 Z840 65),(R u101 Z1939 101),Z3386,(R u65 Z840 65)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R Z1100 u30 30),Z2372,Z3764⟩,⟨Z452,(R (R Z1340 u92 92) u122 122),Z2682,Z3975⟩,⟨Z644,Z1732,(R u121 Z2942 121),Z4134⟩,⟨Z880,(R u120 Z2049 120),Z3446,Z880⟩⟩,⟨⟨Z179,(R u71 Z1158 71),(R Z2461 u64 64),Z3830⟩,⟨Z477,(R Z1392 u92 92),Z2748,Z4022⟩,⟨Z703,(R u43 Z1773 43),(R u121 Z3149 121),Z703⟩,⟨Z907,(R Z2138 u58 58),Z3570,Z907⟩⟩,⟨⟨Z290,(R u120 Z1215 120),(R Z2566 u58 58),Z3898⟩,⟨(R u43 Z512 43),Z1534,Z2798,Z4060⟩,⟨Z771,(R u37 Z1885 37),(R u128 (R Z3313 u127 127) 128),Z771⟩,⟨Z958,(R u43 Z2224 43),Z3619,Z958⟩⟩⟩,⟨⟨⟨Z35,Z1023,Z2329,Z3718⟩,⟨(R u1 Z389 1),(R u121 Z1280 121),Z2647,(R Z3958 u62 62)⟩,⟨(R Z597 u92 92),(R u128 Z1636 128),(R u57 Z2925 57),(R Z4100 u62 62)⟩,⟨Z859,(R u37 (R u7 Z1962 7) 37),Z3412,Z859⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1108,Z2376,Z3780⟩,⟨Z456,(R (R Z1365 u28 28) u59 59),(R u120 Z2686 120),Z3984⟩,⟨(R Z673 u30 30),Z1751,(R u121 Z3027 121),(R Z4150 u60 60)⟩,⟨Z891,(R u57 Z2070 57),Z3505,Z891⟩⟩,⟨⟨Z184,(R u71 Z1172 71),(R u57 Z2493 57),Z3861⟩,⟨Z481,Z1477,(R u120 Z2783 120),Z4029⟩,⟨(R u7 Z710 7),Z1818,(R u128 Z3198 128),(R u7 Z710 7)⟩,⟨Z913,Z2154,Z3577,Z913⟩⟩,⟨⟨(R u7 Z314 7),Z1235,(R Z2591 u122 122),Z3914⟩,⟨Z525,Z1544,(R u63 Z2821 63),Z4067⟩,⟨Z776,(R u101 Z1901 101),Z3321,Z776⟩,⟨Z970,(R u43 Z2230 43),Z3647,Z970⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1054,Z2342,Z3724⟩,⟨(R u65 Z418 65),(R (R Z1312 u28 28) u58 58),Z2663,Z3963⟩,⟨Z602,(R u37 (R u1 Z1678 1) 37),(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z4111 u60 60)⟩,⟨Z868,(R u101 (R u71 Z1997 71) 101),Z3430,Z868⟩⟩,⟨⟨Z155,Z1124,(R u63 (R u43 Z2388 43) 63),Z3787⟩,⟨Z460,Z1381,(R u120 Z2691 120),(R Z3996 u60 60)⟩,⟨Z682,Z1755,(R (R Z3102 u92 92) u122 122),(R Z4156 u62 62)⟩,⟨Z897,(R u121 Z2096 121),Z3524,Z897⟩⟩,⟨⟨Z189,Z1184,(R u121 Z2516 121),Z3880⟩,⟨Z485,Z1495,(R u120 Z2790 120),Z4036⟩,⟨(R u71 Z733 71),Z1831,(R (R u63 (R (R Z3233 u31 31) u59 59) 63) u64 64),(R u71 Z733 71)⟩,⟨Z919,(R Z2167 u122 122),Z3591,Z919⟩⟩,⟨⟨(R u71 Z327 71),(R u57 Z1245 57),Z2613,Z3922⟩,⟨(R Z569 u28 28),Z1582,(R u128 (R u120 Z2887 120) 128),Z4073⟩,⟨Z795,(R u37 Z1907 37),Z3328,Z795⟩,⟨(R Z991 u28 28),Z2241,Z3663,(R Z991 u28 28)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2294223 ok2294223)
