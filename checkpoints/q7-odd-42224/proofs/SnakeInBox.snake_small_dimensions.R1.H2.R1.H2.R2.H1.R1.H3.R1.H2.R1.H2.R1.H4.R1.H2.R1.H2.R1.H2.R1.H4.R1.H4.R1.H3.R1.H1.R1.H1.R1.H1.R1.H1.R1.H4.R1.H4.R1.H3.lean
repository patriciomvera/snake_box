import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s2478513 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3539297) (lf 155653) (lf 155653)) (lf 123708011454609) (lf 35738356244527) (lf 130307766132901)) (node (node (lf 253969) (lf 1695751) (lf 253969) (lf 253969)) (lf 100617059377319) (lf 15638077637) (lf 1007699)) (node (node (lf 117108257235091) (lf 13892943916) (lf 117108257235091) (lf 117108257235091)) (lf 11879702699) (lf 14295916691) (lf 141304224555201)) (node (node (lf 120407060603027) (lf 15301640271) (lf 120407060603027) (lf 120407060603027)) (lf 34638307680295) (lf 121510733455517) (lf 3522861))) (node (node (node (lf 4630585349) (lf 3195245) (lf 4630585349) (lf 4630585349)) (lf 29140078338083) (lf 106115691405495) (lf 7047258153)) (node (node (lf 3288473613) (lf 100065759117336) (lf 3288473613) (lf 3288473613)) (lf 97318121824421) (lf 1794253) (lf 1126035161941164210)) (node (node (lf 7822230220957885309074) (lf 16644472884) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 26941055115281) (lf 120960574849172) (lf 3514795)) (node (lf 14832345237) (lf 1107986125593821334) (lf 778271) (lf 3277113))) (node (node (node (lf 188423) (lf 3219847) (lf 188423) (lf 188423)) (lf 99517145063587) (lf 1441187618644951072) (lf 7315742765)) (node (node (lf 1204243) (lf 102265050841116) (lf 1204243) (lf 1204243)) (lf 10994520702001000833058) (lf 100344827939109294114897932) (lf 8255266875)) (node (node (lf 1253401) (lf 12482895930) (lf 1253401) (lf 1253401)) (lf 1466419) (lf 1549291054346960920) (lf 3490067)) (node (lf 1318945) (lf 11585104751532957909018) (lf 141302345490641) (lf 3227973))) (node (node (node (lf 92919001391241) (lf 10201653272) (lf 92919001391241) (lf 92919001391241)) (lf 8412526040113757855906) (lf 1613893) (lf 139104127590605)) (node (node (lf 46730922074131) (lf 11274838056) (lf 46730922074131) (lf 46730922074131)) (lf 26941055131685) (lf 1712209) (lf 17249050875)) (node (node (lf 720660063086346376) (lf 1695811) (lf 720660063086346376) (lf 720660063086346376)) (lf 12550824099) (lf 68725718605853) (lf 3522845)) (node (lf 53330676293649) (lf 16980123829) (lf 15772459235) (lf 3359063)))) (node (node (node (node (lf 1204357) (lf 3457381) (lf 1204357) (lf 1204357)) (lf 2885984291) (lf 35738356211743) (lf 1062977070778040484)) (node (node (lf 9961593105864873607174) (lf 15033171975) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1384489) (lf 114362498449544) (lf 679987)) (node (node (lf 86321931657349) (lf 16644407340) (lf 86321931657349) (lf 86321931657349)) (lf 12819226795) (lf 12544200349672429731908) (lf 141304157438144)) (node (node (lf 1286173) (lf 16912449615) (lf 1286173) (lf 1286173)) (lf 11437233557518980268054) (lf 139103322218701) (lf 3391797))) (node (node (node (lf 2483200005) (lf 3441009) (lf 2483200005) (lf 2483200005)) (lf 24741763391493) (lf 105015911309471) (lf 136904835899561)) (node (node (lf 3288604689) (lf 13087473688) (lf 3288604689) (lf 3288604689)) (lf 128104984289447) (lf 1794243) (lf 140754200477928)) (node (node (lf 17044108140563) (lf 12214362166) (lf 17044108140563) (lf 17044108140563)) (lf 3288702993) (lf 6376022087) (lf 3227913)) (node (lf 2214846487) (lf 31339772813353) (lf 1843297) (lf 3522875))) (node (node (node (lf 1237127) (lf 3441021) (lf 1237127) (lf 1237127)) (lf 125906229436579) (lf 141300197744817) (lf 8389501029)) (node (node (lf 5570256915) (lf 10469629980) (lf 5570256915) (lf 5570256915)) (lf 102816082665643) (lf 14832738501) (lf 16980598971)) (node (node (lf 31338296188951) (lf 125356808634426) (lf 31338296188951) (lf 31338296188951)) (lf 3557187603) (lf 6376087635) (lf 3424537)) (node (lf 35736342749209) (lf 12953542837) (lf 1153045214564942032) (lf 3260747))) (node (node (node (lf 6198790635083801870468) (lf 11275395112) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 8412526040113757855876) (lf 11953868503918561476612) (lf 1135037413930401964)) (node (node (lf 29139004497941) (lf 116559507521576) (lf 29139004497941) (lf 29139004497941)) (lf 11068532859376786292772) (lf 15101206733) (lf 141304224653533)) (node (node (lf 87971199107208) (lf 15033172035) (lf 87971199107208) (lf 87971199107208)) (lf 11363446580124630417428) (lf 68725987057741) (lf 3211559)) (node (lf 106113677910173) (lf 12148121757) (lf 57731139018789) (lf 3490135)))) (node (node (node (node (lf 1335431) (lf 3408231) (lf 1335431) (lf 1335431)) (lf 11476967587) (lf 34638576148527) (lf 7047012391)) (node (node (lf 1302663) (lf 2031623) (lf 1302663) (lf 1302663)) (lf 31339370061863) (lf 127557309071496) (lf 2023635)) (node (node (lf 117108257235077) (lf 105565196386356) (lf 117108257235077) (lf 117108257235077)) (lf 8781505959783715651750) (lf 12544200349672429617172) (lf 3227907)) (node (node (lf 51129505521685) (lf 16644735060) (lf 51129505521685) (lf 51129505521685)) (lf 100617327796375) (lf 9298167940976811278492) (lf 3522869))) (node (node (node (lf 13221568645) (lf 3539313) (lf 13221568645) (lf 13221568645)) (lf 55528088969221) (lf 35738356228129) (lf 7315742763)) (node (node (lf 9731940489) (lf 123155503644696) (lf 9731940489) (lf 9731940489)) (lf 1044931881915957384) (lf 5436448837) (lf 2056315)) (node (node (lf 3691192343) (lf 116560447045686) (lf 3691192343) (lf 3691192343)) (lf 4362477585) (lf 1540282755513466902) (lf 3162383)) (node (lf 6375596059) (lf 31339772715033) (lf 53332689952801) (lf 3375425))) (node (node (node (lf 22541666164741) (lf 3359103) (lf 22541666164741) (lf 22541666164741)) (lf 99517145063557) (lf 565315) (lf 8389500973)) (node (node (lf 12013707411) (lf 125354795368476) (lf 12013707411) (lf 12013707411)) (lf 102816082649251) (lf 1695823) (lf 2072701)) (node (node (lf 84628054144109948558278664) (lf 13087801408) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 3959840803) (lf 16846151899) (lf 3195163)) (node (lf 35736342732825) (lf 12550840493) (lf 1153045214564843680) (lf 3244369))) (node (node (node (lf 24740957888517) (lf 12080701492) (lf 24740957888517) (lf 24740957888517)) (lf 30239724216359) (lf 15369674949) (lf 7315529777)) (node (node (lf 46732801155093) (lf 138549740404776) (lf 46732801155093) (lf 46732801155093)) (lf 15906218149) (lf 1008921229322190992) (lf 1153060609606910172)) (node (node (lf 32437539397651) (lf 2031683) (lf 32437539397651) (lf 32437539397651)) (lf 1387137825643986964) (lf 51132995575837) (lf 3424553)) (node (lf 88521223381137) (lf 864793395117523100) (lf 13134550210374361710628) (lf 3490139)))) (node (node (node (node (lf 873787397950718084) (lf 3539303) (lf 873787397950718084) (lf 873787397950718084)) (lf 1351717) (lf 4228341791) (lf 196819561267238)) (node (node (lf 1695919) (lf 85772107743256) (lf 1695919) (lf 1695919)) (lf 89464347790445215167578120) (lf 876635) (lf 2056371)) (node (node (lf 117110136348821) (lf 13893009460) (lf 117110136348821) (lf 117110136348821)) (lf 35737416622121) (lf 120960574963908) (lf 3326211)) (node (node (lf 10478164982626875817996) (lf 138553498501216) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 135801968320663) (lf 794719) (lf 3473719))) (node (node (node (lf 13221666949) (lf 3539315) (lf 13221666949) (lf 13221666949)) (lf 55528894275589) (lf 1441187619047669808) (lf 9224444023324234498218)) (node (node (lf 11879587985) (lf 92369446043676) (lf 11879587985) (lf 11879587985)) (lf 32438613270563) (lf 6241755205) (lf 8389615675)) (node (node (lf 100615985504407) (lf 138550679928886) (lf 100615985504407) (lf 100615985504407)) (lf 106114751766697) (lf 6510288981) (lf 3293455)) (node (lf 12819112095) (lf 35737953443865) (lf 12986944728738600517664) (lf 3506497))) (node (node (node (lf 92918464454789) (lf 3473791) (lf 92918464454789) (lf 92918464454789)) (lf 125906229502117) (lf 1614019) (lf 110016824868412175078228012)) (node (node (lf 14161240211) (lf 98967321215016) (lf 14161240211) (lf 14161240211)) (lf 1053944579064430763) (lf 1712335) (lf 1711436586065690716)) (node (node (lf 84628054252200188107194376) (lf 123158187999296) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 12148170899) (lf 68725987057755) (lf 3375389)) (node (lf 53330676293661) (lf 16980074669) (lf 7181475939) (lf 3424597))) (node (node (node (lf 95117487743109) (lf 12483354682) (lf 95117487743109) (lf 95117487743109)) (lf 3691372583) (lf 125908377182341) (lf 202317387923504)) (node (node (lf 46732801122309) (lf 105564659515436) (lf 46732801122309) (lf 46732801122309)) (lf 4228259887) (lf 5704933395) (lf 25636356158)) (node (node (lf 10404369013426501148690) (lf 14227767375) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 1499191) (lf 105181121531399715726917660) (lf 3244331)) (node (lf 123708011454621) (lf 1135009372759752860) (lf 128108474425541) (lf 3408225))))) (node (node (node (node (node (lf 286725) (lf 3375461) (lf 286725) (lf 286725)) (lf 8265006124671624773776) (lf 35738356244511) (lf 128108474179749)) (node (node (lf 647185) (lf 1695879) (lf 647185) (lf 647185)) (lf 100617059360931) (lf 15637979273) (lf 1007667)) (node (node (lf 99516339626131) (lf 116559775957036) (lf 99516339626131) (lf 99516339626131)) (lf 11879702695) (lf 14698569875) (lf 141303956119745)) (node (node (lf 102815008776339) (lf 15302516836) (lf 102815008776339) (lf 102815008776339)) (lf 30239992635415) (lf 123709890928845) (lf 3522863))) (node (node (node (lf 1409392645) (lf 3285391) (lf 1409392645) (lf 1409392645)) (lf 55528357404707) (lf 106115691372719) (lf 860201)) (node (node (lf 2214731785) (lf 102264782405656) (lf 2214731785) (lf 2214731785)) (lf 92919941079177) (lf 1925325) (lf 16712130743)) (node (node (lf 7822230220957683957892) (lf 138550545711156) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 3288703017) (lf 5973368903) (lf 3547567)) (node (lf 8117288054694580748428) (lf 1107989974220062870) (lf 123710025195679) (lf 3326265))) (node (node (node (lf 319495) (lf 3375485) (lf 319495) (lf 319495)) (lf 125905424130211) (lf 12953575601) (lf 68726792478821)) (node (node (lf 1543675923) (lf 105563585773596) (lf 1543675923) (lf 1543675923)) (lf 10994736874783114616866) (lf 14027432133) (lf 8255135803)) (node (node (lf 18143619768341) (lf 13893058618) (lf 18143619768341) (lf 18143619768341)) (lf 3691421747) (lf 1794139) (lf 3178773)) (node (lf 18144022470681) (lf 11585104749883086422042) (lf 141302345474257) (lf 3162443))) (node (node (node (lf 10268844169) (lf 10469212167) (lf 10268844169) (lf 10268844169)) (lf 8412490009117514285188) (lf 55531042086981) (lf 139104127590573)) (node (node (lf 29139004465171) (lf 13087604776) (lf 29139004465171) (lf 29139004465171)) (lf 59926672416811) (lf 6510223437) (lf 139105067180253)) (node (node (lf 720660063086346376) (lf 1695939) (lf 720660063086346376) (lf 720660063086346376)) (lf 12550824083) (lf 53332555767885) (lf 3178785)) (node (lf 87045020344130017658339344) (lf 12953428125) (lf 15369789603) (lf 3408215)))) (node (node (node (node (lf 1335429) (lf 3506533) (lf 1335429) (lf 1335429)) (lf 2886000675) (lf 4362592311) (lf 1044961022799544484)) (node (node (lf 1187975) (lf 15033491552) (lf 1187975) (lf 1187975)) (lf 26940786663461) (lf 1044949476048404616) (lf 1666398938913718322)) (node (node (lf 99516339658901) (lf 138550008840236) (lf 99516339658901) (lf 99516339658901)) (lf 12819226791) (lf 12544200349672429731860) (lf 3162371)) (node (node (lf 51129505521691) (lf 16913129596) (lf 51129505521691) (lf 51129505521691)) (lf 11437260579666835849238) (lf 139103053717709) (lf 3424565))) (node (node (node (lf 4630814725) (lf 3457393) (lf 4630814725) (lf 4630814725)) (lf 55528357437477) (lf 864796144299262110) (lf 15638241449)) (node (node (lf 5436088337) (lf 10201194520) (lf 5436088337) (lf 5436088337)) (lf 792726454291169416) (lf 1925315) (lf 17181909238)) (node (node (lf 30238247673875) (lf 13087719478) (lf 30238247673875) (lf 30238247673875)) (lf 35737416572945) (lf 5570617367) (lf 3326217)) (node (lf 4228128799) (lf 31339772813337) (lf 53332690051153) (lf 3244351))) (node (node (node (lf 1368199) (lf 3473789) (lf 1368199) (lf 1368199)) (lf 99517413531813) (lf 17248559281) (lf 7315693645)) (node (node (lf 82814444134824463330082835) (lf 13892812828) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 102815948431523) (lf 15906480325) (lf 16846250171)) (node (node (lf 48929945346057) (lf 16644522042) (lf 48929945346057) (lf 48929945346057)) (lf 3959873587) (lf 6376087579) (lf 3473689)) (node (lf 53328528793625) (lf 12953542829) (lf 1013431976714698912) (lf 3342667))) (node (node (node (lf 1155085) (lf 11543085063) (lf 1155085) (lf 1155085)) (lf 1368103) (lf 11953940561512599404548) (lf 16040935630)) (node (node (lf 46731190542357) (lf 123156577386536) (lf 46731190542357) (lf 46731190542357)) (lf 11068532859376786243596) (lf 14027432081) (lf 17249050861)) (node (node (lf 87971199090824) (lf 15033983072) (lf 87971199090824) (lf 87971199090824)) (lf 1387139475112869924) (lf 53332555702301) (lf 3227943)) (node (lf 106113677910169) (lf 16980025517) (lf 59930162274341) (lf 3539287)))) (node (node (node (node (lf 1335443) (lf 3424615) (lf 1335443) (lf 1335443)) (lf 11476983971) (lf 34638576148511) (lf 196819561496646)) (node (node (lf 1433735) (lf 2031751) (lf 1433735) (lf 1433735)) (lf 26940786663433) (lf 647245) (lf 2023603)) (node (node (lf 117110136316053) (lf 12080144436) (lf 117110136316053) (lf 117110136316053)) (lf 1450033) (lf 121510330785989) (lf 3252619)) (node (node (lf 51129505521677) (lf 138552693194836) (lf 51129505521677) (lf 51129505521677)) (lf 105015642742935) (lf 1826911) (lf 3359031))) (node (node (node (lf 10000375941) (lf 3359091) (lf 10000375941) (lf 10000375941)) (lf 29140078338053) (lf 35738356162593) (lf 13355992207901063921706)) (node (node (lf 10805715081) (lf 125354526933016) (lf 10805715081) (lf 10805715081)) (lf 1044931881915941000) (lf 6241787981) (lf 1024123)) (node (node (lf 3691175955) (lf 123157516910646) (lf 3691175955) (lf 3691175955)) (lf 91880723694654925561987088) (lf 1540279456575832086) (lf 3211535)) (node (lf 4228112407) (lf 35737953542185) (lf 53332555735073) (lf 3408193))) (node (node (node (lf 22541666230281) (lf 3383707) (lf 22541666230281) (lf 22541666230281)) (lf 125906229469349) (lf 581699) (lf 7315497005)) (node (node (lf 14161191059) (lf 16644276252) (lf 14161191059) (lf 14161191059)) (lf 129205167022243) (lf 663631) (lf 1711436586065690716)) (node (node (lf 84628054252200188107210772) (lf 12885549120) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 12282405043) (lf 9224371956933029675162) (lf 3244315)) (node (lf 53328528777241) (lf 12550840477) (lf 1153045214430625952) (lf 3342673))) (node (node (node (lf 42334217805837) (lf 12214255623) (lf 42334217805837) (lf 42334217805837)) (lf 3154452519) (lf 14295801989) (lf 202317388120144)) (node (node (lf 29139004465157) (lf 98967589650476) (lf 29139004465157) (lf 29139004465157)) (lf 8707655931444491223180) (lf 1728595) (lf 25636585566)) (node (node (lf 50029725442067) (lf 2031811) (lf 50029725442067) (lf 50029725442067)) (lf 1387139475112755220) (lf 68725718556701) (lf 3457321)) (node (lf 106113677893785) (lf 1135012671697354924) (lf 13134568224772871192612) (lf 3277149)))) (node (node (node (node (lf 1089541) (lf 3359083) (lf 1089541) (lf 1089541)) (lf 24741763391523) (lf 4228309039) (lf 196819158614054)) (node (node (lf 927837191354318982) (lf 92369177608216) (lf 927837191354318982) (lf 927837191354318982)) (lf 89464347826474012186542088) (lf 12175328519692063703106) (lf 1859795)) (node (node (lf 117110136283269) (lf 116560312827956) (lf 117110136283269) (lf 117110136283269)) (lf 3288719401) (lf 120960574963860) (lf 3350935)) (node (node (lf 10478164982626875768844) (lf 16644866148) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 855784546461073558) (lf 6510338079) (lf 3506487))) (node (node (node (lf 13221798021) (lf 3252619) (lf 13221798021) (lf 13221798021)) (lf 88253503491431971867082756) (lf 1441187619047669792) (lf 1941613)) (node (node (lf 14027071633) (lf 94568469331996) (lf 14027071633) (lf 14027071633)) (lf 58826892337187) (lf 7315497029) (lf 1007723)) (node (node (lf 100615985488019) (lf 105565599039546) (lf 100615985488019) (lf 100615985488019)) (lf 97318390276241) (lf 5973385241) (lf 3326223)) (node (lf 10671579287) (lf 11511025036863824265240) (lf 12986944728738600452128) (lf 3522881))) (node (node (node (lf 92919001325701) (lf 3506559) (lf 92919001325701) (lf 92919001325701)) (lf 125905692565637) (lf 1630403) (lf 139104127639781)) (node (node (lf 7748434236364146507923) (lf 100066832859176) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1053944578930204834) (lf 1695943) (lf 1711436586065690716)) (node (node (lf 88520954929301) (lf 125357211287616) (lf 88520954929301) (lf 88520954929301)) (lf 12550856883) (lf 53332555816989) (lf 3391773)) (node (lf 35736342700049) (lf 16980074653) (lf 6778806307) (lf 3473749))) (node (node (node (lf 918820095555379332) (lf 12885426183) (lf 918820095555379332) (lf 918820095555379332)) (lf 88858040197222780681601030) (lf 8412670172895966150788) (lf 202317119488048)) (node (node (lf 83418980732527781374738436) (lf 11543273516) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 3154468903) (lf 745555) (lf 210014908956734)) (node (node (lf 87421711769747) (lf 14228774996) (lf 87421711769747) (lf 87421711769747)) (lf 31339772796967) (lf 123709890978005) (lf 3309867)) (node (lf 106113677861009) (lf 1135012671294636188) (lf 130307497681061) (lf 3440993))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3391845) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1335331) (lf 4362592315) (lf 130307497435301)) (node (node (lf 647199) (lf 14227767303) (lf 647199) (lf 647199)) (lf 783718705347707014) (lf 15638077577) (lf 811091)) (node (node (lf 117108525670547) (lf 123156845821996) (lf 117108525670547) (lf 117108525670547)) (lf 12819243183) (lf 1744981) (lf 141304157634784)) (node (node (lf 120407194820755) (lf 2031695) (lf 120407194820755) (lf 120407194820755)) (lf 11437260579666835947558) (lf 139103322218709) (lf 3178801))) (node (node (node (lf 2483134469) (lf 3375473) (lf 2483134469) (lf 2483134469)) (lf 55528894275619) (lf 106115691372703) (lf 7047258153)) (node (node (lf 3288473609) (lf 105563317338136) (lf 3288473609) (lf 3288473609)) (lf 128104447402149) (lf 1794255) (lf 141303956300009)) (node (node (lf 7822230220957885309060) (lf 102266795671606) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 35737416605713) (lf 6376071239) (lf 3383707)) (node (lf 1302559) (lf 9076653868811560468630) (lf 123160269275294) (lf 3359035))) (node (node (node (lf 581639) (lf 3391869) (lf 581639) (lf 581639)) (lf 99517413499043) (lf 12953575585) (lf 59930565189677)) (node (node (lf 3422724115) (lf 10469531676) (lf 3422724115) (lf 3422724115)) (lf 10994736881380318601250) (lf 14832771277) (lf 16980599019)) (node (node (lf 31337759301653) (lf 116560715481146) (lf 31337759301653) (lf 31337759301653)) (lf 3959857203) (lf 6376104027) (lf 3375385)) (node (lf 35736342749213) (lf 12819325099) (lf 141302345474209) (lf 3195211))) (node (node (node (lf 11342585993) (lf 10470088732) (lf 11342585993) (lf 11342585993)) (lf 8412526037914533249156) (lf 55530505150469) (lf 130307497500845)) (node (node (lf 46732801122323) (lf 11274936360) (lf 46732801122323) (lf 46732801122323)) (lf 59926672416805) (lf 6510223377) (lf 16980599021)) (node (node (lf 87971199107220) (lf 14227767363) (lf 87971199107220) (lf 87971199107220)) (lf 1482805) (lf 68725987057749) (lf 3178789)) (node (lf 87046200935750735069642768) (lf 16980123821) (lf 15772442787) (lf 3424599)))) (node (node (node (node (lf 1597573) (lf 3539301) (lf 1597573) (lf 1597573)) (lf 3422904355) (lf 4362592303) (lf 1062975421309026468)) (node (node (lf 1302673) (lf 15301640199) (lf 1302673) (lf 1302673)) (lf 31338833174565) (lf 127556637982856) (lf 2056439)) (node (node (lf 117108525703317) (lf 100067638165556) (lf 117108525703317) (lf 117108525703317)) (lf 16040452263) (lf 12544182333624451366932) (lf 3187075)) (node (node (lf 51129237069845) (lf 123159530176596) (lf 51129237069845) (lf 51129237069845)) (lf 11437260579116744491030) (lf 121510330736797) (lf 3473717))) (node (node (node (lf 10000343173) (lf 3482023) (lf 10000343173) (lf 10000343173)) (lf 29139809902597) (lf 1581121) (lf 16712016041)) (node (node (lf 5436219409) (lf 13892780056) (lf 5436219409) (lf 5436219409)) (lf 1044931881915957412) (lf 1053962173398220994) (lf 16712122600)) (node (node (lf 30238650343447) (lf 12214460470) (lf 30238650343447) (lf 30238650343447)) (lf 4362477609) (lf 6375923735) (lf 3195149)) (node (lf 6375612447) (lf 35737953558569) (lf 53332690051105) (lf 3277119))) (node (node (node (lf 1630343) (lf 3506557) (lf 1630343) (lf 1630343)) (lf 95119098552453) (lf 17248559265) (lf 7315693613)) (node (node (lf 10134659219) (lf 116558702215196) (lf 10134659219) (lf 10134659219)) (lf 129204227498147) (lf 13758931085) (lf 16846119099)) (node (node (lf 31338296188949) (lf 138550948364346) (lf 31338296188949) (lf 31338296188949)) (lf 3691405347) (lf 104576584825608357357961242) (lf 3490073)) (node (lf 53330676293663) (lf 12953542813) (lf 1153045214564941984) (lf 3391821))) (node (node (node (lf 24740957921293) (lf 11543830572) (lf 24740957921293) (lf 24740957921293)) (lf 30239321546787) (lf 14295867589) (lf 16040706222)) (node (node (lf 29138736029701) (lf 125355600674856) (lf 29138736029701) (lf 29138736029701)) (lf 11879686315) (lf 123709085556881) (lf 17249050845)) (node (node (lf 1269787) (lf 15301640259) (lf 1269787) (lf 1269787)) (lf 1387139475112869908) (lf 68725987057693) (lf 3375401)) (node (lf 123705863954585) (lf 16980025501) (lf 13134568226422340206660) (lf 3227993)))) (node (node (node (node (lf 1597587) (lf 3457383) (lf 1597587) (lf 1597587)) (lf 15235080355) (lf 4228341815) (lf 196819561496614)) (node (node (lf 1433759) (lf 16912449543) (lf 1433759) (lf 1433759)) (lf 31339370061861) (lf 745551) (lf 2056419)) (node (node (lf 99516339626117) (lf 13087703092) (lf 99516339626117) (lf 99516339626117)) (lf 35737416622125) (lf 121510330785941) (lf 3285391)) (node (node (lf 10477894764999764770828) (lf 125359358771296) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 135802505322663) (lf 6510338139) (lf 3408183))) (node (node (node (lf 13221601413) (lf 3391859) (lf 13221601413) (lf 13221601413)) (lf 55528894341157) (lf 35737953509409) (lf 16846266603)) (node (node (lf 11879456905) (lf 16644243480) (lf 11879456905) (lf 11879456905)) (lf 1400875) (lf 7315529805) (lf 8389615723)) (node (node (lf 3691241495) (lf 125356540198966) (lf 3691241495) (lf 3691241495)) (lf 97318524526761) (lf 1540282755513368598) (lf 3244303)) (node (lf 6375858207) (lf 35737953542169) (lf 53332287299617) (lf 3440961))) (node (node (node (lf 9739988966106397196292) (lf 3408255) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 125905424130181) (lf 680003) (lf 68726792429645)) (node (node (lf 10403111059) (lf 138548935098396) (lf 10403111059) (lf 10403111059)) (lf 837765199746654370) (lf 647239) (lf 208915598884972)) (node (node (lf 84628054252196339615170568) (lf 13893107776) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 12550840499) (lf 1810525) (lf 3277083)) (node (lf 35736342732817) (lf 16980074677) (lf 1859683) (lf 3375445))) (node (node (node (lf 9887797121270329483268) (lf 12214919222) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 3691323431) (lf 15369543813) (lf 202317388120112)) (node (node (lf 46731190509573) (lf 100067101294636) (lf 46731190509573) (lf 46731190509573)) (lf 3288719403) (lf 696403) (lf 25636585534)) (node (node (lf 50031738724379) (lf 16912449603) (lf 50031738724379) (lf 50031738724379)) (lf 12148056213) (lf 68725718491165) (lf 3522857)) (node (lf 123705863938201) (lf 1135012671697354908) (lf 13134568226422339960868) (lf 3318163)))) (node (node (node (node (lf 1409359877) (lf 3441003) (lf 1409359877) (lf 1409359877)) (lf 29139809902627) (lf 4228309023) (lf 1908841)) (node (node (lf 1187857) (lf 94568200896536) (lf 1187857) (lf 1187857)) (lf 89464347826477860678582280) (lf 1695949) (lf 1859763)) (node (node (lf 6641530511650192507012) (lf 123157382692916) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 4362477615) (lf 117112082825364) (lf 3449251)) (node (node (lf 10537361557) (lf 138553766936676) (lf 10537361557) (lf 10537361557)) (lf 1107989974220161190) (lf 6510338079) (lf 3522871))) (node (node (node (lf 7231862348606289805445) (lf 3449251) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 88255274378863047984037892) (lf 1441187619047604256) (lf 7315742821)) (node (node (lf 14027202705) (lf 98966515908636) (lf 14027202705) (lf 14027202705)) (lf 58827831877675) (lf 5167947789) (lf 1007707)) (node (node (lf 711652314142883974) (lf 12482797626) (lf 711652314142883974) (lf 711652314142883974)) (lf 106114751733905) (lf 6510288921) (lf 3457297)) (node (lf 12819095703) (lf 1531963) (lf 12986944728738332016672) (lf 3547567))) (node (node (node (lf 10268778629) (lf 3539327) (lf 10268778629) (lf 10268778629)) (lf 125906229436549) (lf 1728707) (lf 130307900350637)) (node (node (lf 1220629) (lf 102265856147496) (lf 1220629) (lf 1220629)) (lf 1053944579064422562) (lf 1827023) (lf 208915598770268)) (node (node (lf 84122774184073) (lf 16644571200) (lf 84122774184073) (lf 84122774184073)) (lf 12282388643) (lf 68725718605909) (lf 3440925)) (node (lf 53328528744465) (lf 12953493677) (lf 876643) (lf 3490133))) (node (node (node (lf 918828891648401540) (lf 12886007872) (lf 918828891648401540) (lf 918828891648401540)) (lf 96218610196643) (lf 1630279) (lf 1657384043480219696)) (node (node (lf 86321931657363) (lf 13087637548) (lf 86321931657363) (lf 86321931657363)) (lf 4228243495) (lf 679955) (lf 141304224751841)) (node (node (lf 102815008792731) (lf 15033172047) (lf 102815008792731) (lf 102815008792731)) (lf 34638441930791) (lf 139103322218715) (lf 3391789)) (node (lf 123705863905425) (lf 1564735) (lf 125909316706469) (lf 3490145))))) (node (node (node (node (node (lf 1106053) (lf 3424613) (lf 1106053) (lf 1106053)) (lf 2617548835) (lf 35738356211759) (lf 1062977070778040516)) (node (node (lf 647215) (lf 14228185172) (lf 647215) (lf 647215)) (lf 819750800901554310) (lf 127557309087940) (lf 811059)) (node (node (lf 117110136283283) (lf 125355869110316) (lf 117110136283283) (lf 117110136283283)) (lf 11745452199) (lf 51133264076821) (lf 141304157634752)) (node (node (lf 981871590655615122) (lf 2031823) (lf 981871590655615122) (lf 981871590655615122)) (lf 11437260579666835947542) (lf 123709890928797) (lf 3375413))) (node (node (node (lf 4630618117) (lf 3408241) (lf 4630618117) (lf 4630618117)) (lf 29140078370853) (lf 105015911309487) (lf 16712016101)) (node (node (lf 5435957257) (lf 10201096216) (lf 5435957257) (lf 5435957257)) (lf 97318121824393) (lf 1925327) (lf 140754200477928)) (node (node (lf 1237015) (lf 105565330604086) (lf 1237015) (lf 1237015)) (lf 4362477613) (lf 5973270551) (lf 3178761)) (node (lf 2214846491) (lf 35737953558581) (lf 122610177917086) (lf 3391803))) (node (node (node (lf 1122439) (lf 3416479) (lf 1122439) (lf 1122439)) (lf 125905692565667) (lf 17248559295) (lf 68726792478765)) (node (node (lf 3422773267) (lf 13087506460) (lf 3422773267) (lf 3422773267)) (lf 96218878664867) (lf 15906513101) (lf 16980599003)) (node (node (lf 18143619768329) (lf 123157785346106) (lf 18143619768329) (lf 18143619768329)) (lf 3557187619) (lf 6241869851) (lf 3408153)) (node (lf 53328528793629) (lf 9224227823600260169882) (lf 141302345375905) (lf 3244363))) (node (node (node (lf 11342651529) (lf 11274616839) (lf 11342651529) (lf 11342651529)) (lf 8412526040113556504708) (lf 55531042021381) (lf 1135037413930598604)) (node (node (lf 15944596496389) (lf 13892911144) (lf 15944596496389) (lf 15944596496389)) (lf 11068262641749675245580) (lf 12396644407632502292496) (lf 16980599005)) (node (node (lf 84122707067016) (lf 14228676692) (lf 84122707067016) (lf 84122707067016)) (lf 31339638464533) (lf 53332555767837) (lf 3309861)) (node (lf 88521357631641) (lf 16980123805) (lf 1876069) (lf 3473751)))) (node (node (node (node (lf 1204359) (lf 3359079) (lf 1204359) (lf 1204359)) (lf 11208532131) (lf 4362592287) (lf 1062977070777794724)) (node (node (lf 1433745) (lf 15301927012) (lf 1433745) (lf 1433745)) (lf 22542605918217) (lf 127557309087880) (lf 2023651)) (node (node (lf 99516071190661) (lf 102266661453876) (lf 99516071190661) (lf 99516071190661)) (lf 16040583343) (lf 12544200348022960848916) (lf 3195139)) (node (node (lf 18143888187405) (lf 125358553464916) (lf 18143888187405) (lf 18143888187405)) (lf 105015642841255) (lf 139103053717661) (lf 3506485))) (node (node (node (lf 11074084997) (lf 3506545) (lf 11074084997) (lf 11074084997)) (lf 55528894308389) (lf 35738356228145) (lf 136355080077480)) (node (node (lf 82209907429036952849055752) (lf 116558433779736) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1044928033423917192) (lf 1679437) (lf 17181909224)) (node (node (lf 2080579607) (lf 13893025846) (lf 2080579607) (lf 2080579607)) (lf 3288670225) (lf 1540282755513466950) (lf 3244301)) (node (lf 4228112411) (lf 35737953558553) (lf 53332690018385) (lf 3350935))) (node (node (node (lf 1122313) (lf 3539325) (lf 1122313) (lf 1122313)) (lf 125905692598437) (lf 1153027620231053472) (lf 8389501005)) (node (node (lf 10403094675) (lf 123155772080156) (lf 10403094675) (lf 10403094675)) (lf 129205167038635) (lf 15906611405) (lf 1135045110511911098)) (node (node (lf 84626873552489231146975240) (lf 12885450816) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 3691405331) (lf 14832853203) (lf 3522841)) (node (lf 18143888220177) (lf 16980123835) (lf 9445746397716005126304) (lf 3178833))) (node (node (node (lf 42334217707533) (lf 12080021511) (lf 42334217707533) (lf 42334217707533)) (lf 2751782947) (lf 15369609413) (lf 7315726385)) (node (node (lf 46730922074117) (lf 16644374568) (lf 46730922074117) (lf 46730922074117)) (lf 15906250925) (lf 15101206673) (lf 16980484317)) (node (node (lf 32437673631771) (lf 15302418532) (lf 32437673631771) (lf 32437673631771)) (lf 11363446580124630417428) (lf 68725718556749) (lf 3408169)) (node (lf 123708011454623) (lf 16979959965) (lf 13134568226422340206628) (lf 3359067)))) (node (node (node (node (lf 1597603) (lf 3506535) (lf 1597603) (lf 1597603)) (lf 8338730055520019054755) (lf 4228341807) (lf 1612345847780524070)) (node (node (lf 1695903) (lf 16912539772) (lf 1695903) (lf 1695903)) (lf 89464347826477860678582308) (lf 876623) (lf 2056403)) (node (node (lf 117108525670533) (lf 12080242740) (lf 117108525670533) (lf 117108525670533)) (lf 3288719405) (lf 117112149942421) (lf 3293443)) (node (node (lf 10478164982626875818004) (lf 16644833376) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 135802505322647) (lf 6510338139) (lf 3424567))) (node (node (node (lf 11074183301) (lf 3424627) (lf 11074183301) (lf 11074183301)) (lf 55528357404677) (lf 11806208975238511067168) (lf 15906726059)) (node (node (lf 14026940553) (lf 138548666662936) (lf 14026940553) (lf 14026940553)) (lf 32438747504683) (lf 5436448781) (lf 8389615707)) (node (node (lf 100615582834835) (lf 16644489270) (lf 100615582834835) (lf 100615582834835)) (lf 106114751783081) (lf 1540282755110715414) (lf 3260687)) (node (lf 10805829783) (lf 31339638497305) (lf 12986944728738600517712) (lf 3473729))) (node (node (node (lf 9740061023700435124228) (lf 3441023) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 99517413499013) (lf 811075) (lf 68726792429613)) (node (node (lf 14161207443) (lf 94569274638376) (lf 14161207443) (lf 14161207443)) (lf 1053937981860438178) (lf 778319) (lf 208915598884956)) (node (node (lf 84628054252200188107210760) (lf 116561118134336) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 12148170915) (lf 53332555817045) (lf 3326235)) (node (lf 53328528777233) (lf 12550774941) (lf 827491) (lf 3391829))) (node (node (node (lf 9887797121271134789636) (lf 12482723847) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 3691307043) (lf 125908377247941) (lf 1657384043480219696)) (node (node (lf 46732801187861) (lf 102266124582956) (lf 46732801187861) (lf 46732801187861)) (lf 3288719399) (lf 6107603027) (lf 210014908956734)) (node (node (lf 10404368998033204142098) (lf 16913031292) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 99517749035156) (lf 105180088500219139439820828) (lf 3195179)) (node (lf 106113677893777) (lf 1135012671697289372) (lf 130307766132963) (lf 3375457)))) (node (node (node (node (lf 2483101701) (lf 3457387) (lf 2483101701) (lf 2483101701)) (lf 55528088969251) (lf 96111964126363120197550110) (lf 860261)) (node (node (lf 2214731789) (lf 98966247473176) (lf 2214731789) (lf 2214731789)) (lf 89464347826477860678565896) (lf 1679555) (lf 1728691)) (node (node (lf 7822122132367603810436) (lf 125356405981236) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 35737416605737) (lf 990909030104334484) (lf 3482023)) (node (node (lf 14832378013) (lf 16913465468) (lf 14832378013) (lf 14832378013)) (lf 1107989974220161174) (lf 778331) (lf 3227961))) (node (node (node (lf 73735) (lf 3187075) (lf 73735) (lf 73735)) (lf 95119098552483) (lf 11806208975238511067168) (lf 8389501035)) (node (node (lf 7674638256168252833928) (lf 100066027552796) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 58827831861283) (lf 7315628109) (lf 1007675)) (node (node (lf 819742003734659206) (lf 13087752250) (lf 819742003734659206) (lf 819742003734659206)) (lf 864788446912544912) (lf 53332287332377) (lf 3358995)) (node (lf 14966579351) (lf 11585104751532957909034) (lf 12986944727638820388896) (lf 3178821))) (node (node (node (lf 11342520453) (lf 10200743943) (lf 11342520453) (lf 11342520453)) (lf 6641602578041397330052) (lf 1859779) (lf 139104127639725)) (node (node (lf 29138736029715) (lf 105564391079976) (lf 29138736029715) (lf 29138736029715)) (lf 1417261) (lf 1958095) (lf 141304224768237)) (node (node (lf 88520954929289) (lf 138551351017536) (lf 88520954929289) (lf 88520954929289)) (lf 12282388627) (lf 51133398294557) (lf 3490077)) (node (lf 53330676293657) (lf 12953493661) (lf 811043) (lf 3539285))) (node (node (node (lf 918828892453707908) (lf 1597575) (lf 918828892453707908) (lf 918828892453707908)) (lf 100616656707747) (lf 113263053914246) (lf 1007715)) (node (node (lf 99516071190675) (lf 11543371820) (lf 99516071190675) (lf 99516071190675)) (lf 11142112670088899674150) (lf 14698586323) (lf 141304224751809)) (node (node (lf 102814874558611) (lf 15034081376) (lf 102814874558611) (lf 102814874558611)) (lf 34638441930775) (lf 139103053766869) (lf 3457325)) (node (lf 123708011454617) (lf 35738356244535) (lf 130307766132933) (lf 3514795))))))
set_option maxRecDepth 524288 in
private def p2478513 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2db60e980eb0ace16fc28586710d0a17ba3b8c83d0ee11f1e3e3849a8faf074421d47478e8e1f5a5b5ca870edd2da631686ac96cf16b40a94b658a7e077c0a94b638bae19342f74b618be21a142864b5f87fa0e725aec68d16b7189c3534b5981e214325abc46f0c0d057e0af82aa96ab09fc1ce4b5388ee1832114c229053d1f263f9871589361c543e442dd860e084c16e474d8ffe1d325a8c4750c1527264e487488e3b1e2c3c6871d0e3e212440486db0cfe17ba5a7c34513d12d361a983a093db07b44f64b4b84ea0e125a4c61d0bae17b25a3c9d908712d1635985990aca1bdc5a1cadb0dad2d062f7867f0da92cfe3108275052d2cf63418a54939f0d0c4e74b3b8d420f1c27f81bb030d2ce60ef8a330da92cbe2bf8b2e966f161429047e181e20dca134c8530fc10986130800b04d12cd60fd833d089d2cce055829705fa1c3604487310e1a1f3c27347ad8e6e208c3d64b318c521d0e12a82ae81f7001407d870b107e1d0a597c4ff0a3d2cb612a84790c152cae20584389653278458b4b2789fe1462428c85110a61e1a592c5e10c0d2c8e088851c96430174239848c8f871c343e1849a963f166437c4b1d868a0daa58dc5d70bdd2c661c38385026609e413b89c6962f1acc36a4b15868a0dc44f086d4962720f442449af8816188c4d74b11814a028c21f4b0f89ea14c2586c26b1617175c30a4b098d7e0efa583c6830ded2c1633f86830be22c0e4e1836a96032484117899a95ff1a343564afd90921f6641e87d8955f06dc5574afb882a0e1a57cc6830dad2bde238860694c313dc2ae850e82ff05fc5304af58bc618223e2c657151d1d7e3e2849a8e431c843af4af384a60dda578c23f05552bbe2cc86f695db06741e34aeb8f622ba635f8ae78b321c9442886f695cb0a04213839a95c718b43574aa395462562173c2e705d618c41624ae188e2148256fc69b0a352b7627485d295b728544214a458562083c159480f948a203a56cc62d15992b5e140809a95ab175c54f4ad393ea1432568c9a1159f2284566c6a30d592b2e12782b2959307d40b44ac784860aba562ca7308812b0e026847e9583198c304475b908e1d6a55fc441157b29cc1b94abb899613243784ab995221234247846f09e12ade35986570da92ad62b98ab38d721b5a552caa514fd2ac63478608955f171c1014aad8ca22a3e1758a8f0da92aae416884a955311c43054aa784fe0d741d04aa5891e123423684f0954729ac4af4a95952a2022550ca8d00312a7e4e185f095330a0454c842307471a4c1d14a9d84fe0d741cd4305860a2a6e0dc809a9533108c1cd4a978486182a54ac37115271c7c3c64a9189b2136c24747618e461d82547c84b0eff20b43bf4a8d88b2116c2464a8b866e026a544c827150f211c4024a8585660ac4107826695070f844cf4a8189fe146a53fc48f091a130c23d4a7d8e3a1fea53dc56d033529e635986f494c71a6c2f18a630a3929de27a850c8ea321043a8477d908e1df2518ca310fad29d631386ac94e726c43d94a718202059a3bbc8410eed17ce2eb85f292cf259c00c4a6f8c5629aa536c62714d71bf43574a698c4e299e37f86ae94cb11c4303869b0a31298e080801894c3140406d4807907a201a49fc93f10f2006252fc8b7114a0f8444f4a5d83fe05a252dc91112461bfc4904a598226059a52bc62b04a60aba52aca230871294e35186aa94a318a43574a4f93f210f2526c6f3149728543fb4a498b3214c2523c9cb0ed9291642988249487105437b4a4182a61e4e3c988530e8928fe044849b0e6621043e24a3d873a0e840de813c94771a4c1bb4a398f261c943d8843a946f161c28d4a358b0a146a519c9d90881273e20589cf08711ff63ff87fc8c07180c28e48458b722114518c8470ff128be205843a945b187433a4a2b93ae209a514c71f105619d2513c6750de6289650a882494471bd44fcc9f910a128865098614902720f4409479d8e461e7250fc6290c1128762b381d90b71286e23c860c9433076421e4a179006285642988509427204c508c83d10ad283e1a9839e941b1b243504a0b8b3216e2504c1d10881281e2c986f2940b215c3cbc83d0f2d280e2988a0190ae27fe41e87e493fb13fc35046778c76138433b49fb84ea18524fcc8530f611e46391879093ef05543c4c7890e8f211c3a348338d161b5c4198853108527d63ee878e93e70404280851a93e315cc36b49ef84320aca4f6c1fd01351c9e419868a80af022402b8731107e1c9a39dc6150d0e0e2238dc0890e361cea4f5c56d0b7127a6113836a93cf08d41b549e584260a1a4f1c22f06d527864db88488fbb1c843ee49df868a0db24eec4f50a15276e21d89d98f66275e42388448a07140c35049d58bae08ac13a85ef0c2a274e40189d190a6203a4e7c385139b1ec44e5c8530f25272641e87b4938f0014044870f10821cca389c0050e231c4c38849c58bde270e3c689c1905a20224dfc34306d91eee39187ba937b211c3eb49bb800a126c388883b0f8d26e62c286f0936f1c743c549b58d721b524d9c793070d26c642387888f0b1cc441f8784895712ac00c49af84ea0eb430a8687070914ce098853d0a6526b613c8614935714c434483869353138c2b585be8b2b156c2ca85b8934f11c428c49a5864e10e24d1c3a7124126861d383af113d) (ReplayFast.packedGroup 6 0x10146014c058dfa24cc2b38a0a98071afc37b85930b3217344994bd984562d8a546cbe9151a2fa45ec853b11352f665ec853b11392f6618f853b17b2228a600c53911612fa61d683af11352a3654688bb1182226445c8b8d863e0d2c1ff8b6d971a10e2546ca8d11ba2db444d4a8d951a2274451831f17b30d2c1ff8b7396e610e25c9c9cb16952a3654688f716db0d2c599c3ff162b2e343eb4a8d83a203ac18f89cf88821ed43a4813102a525de15c8b0892e727240ac496f928a246c45788e9132624c4466890312de0f844ab496f83a20c7c5c7496b869609c41c249678376035409f49638d2e146a4a8c96912fa22244e3492b863a18fc51f491584d62f641c448fd86760cd45f442cb86b60b2c11f827f042e1a3c1d0839d0272109c04d806106760aaa471c34310820db4463c9b10f2922a62f086a0910f0d8c1b084a890ff0d1c1a4871290db192447648658d2e1472429c69f0a3d211e45c822f11a121061a18386907f0d0c1c24765802a20d203dc599176900d601a807a847b1c2c38987650f8e195411e483d83562cca41dcab9151920e61d389ce906f1ae458a445b89b6116a00cc88b003120b644b882c9057218441548219126208240fc875103d207643e881c903721c440d4835910e259a40ac86510291ffe44787fe8feb21a43fa47f190da1fc2256c883095919ae025866a88ff136c23f47af91061eba256c87f0959005e00b84ac801b00342564015802a12b200cc96b003120b64bb8018905722a400c482192e6006240fc92b003120764a880189037245400c4815918e00623ffc96f00311fd647180188fe323f400c47af92c60062254c4a90031117622e8018893f127c00c445988b2006222fc45f00311c663d787188f471ebc3d147578f5e1d5a395c7af0e5502263fa8088800b1fd400247ed90761fb23cfc83b0f3d1dae41d876a8ebf21043af470f90821c3a3dec84110411cb6420872c8e6320fc39842ff8f7a0bfa3bac7bd0ee91e063de87808f0720f43c14741908e1d02260c84709811e9e42387a68e731ffc39c47358ffe1cd23f4c7ff0fd11cf6416873c815f20b405747ef905a20aa3e6c82d10291cfe429873e8a9b214c2a640cb90a6032a345c8390d151e0e41b868a8e8320d43454633903a18ca39fc81b0c651cf640f86328a9b1fbc2a647398fe21532260c7cd09810bfe3c182fe81971cfc06547358e82032a057c73d015d022639c80888e631cc404447178e6a0222002c71700091c6638c80049667134c5994aa58a7e2db2546ca8d15492e1e0208b8695f7115c5c94a6388be298a53fca8d14fd275631089d480af00fc02b4ac38a76300222dc45b15852b961ad8ae4955f02ec5574a5786962bea507c06714ad09ee021827a88d71144235446988a211a202ac03f00a9139e26984e693cb1a8c5074069808e01a2278c4d909e104f6024813c827f012409f466b860e2792142c04b05090a1e025828689bf137c335466d89be19b22d3c4dd0b4d169626e85a488ff116c23f47a989ba13643d44c0189ea04c429847378e6e02225ddc57317752ffe1a48347045a1c4a5fec6f50cea0c6c3798675036a0cbc3d6c7ad083d1c3e387800497f702b4199405980b20aaa5fcc7a7108e21523d4c5cb12fd1e963de87a8860b214c3d240b981720c125fbc5e3042d2fd634385ee8e4f214c3934bf381ca271a5f8c2cd042d1c460bb80050e221d4a549ca9306d92fbe36b8bed93c20dca5f5cb7d0dad2fa6589809b06b60124025839a9627250c5894be780ce05aa5f2c89b045e22ca402c847100a17d25f1c5a10b3e28fa3b1c7630111078e04481e30ec71cc441f876297c3093c3074bbb81ee2eea5efc4dd09b217425eec2750c312f6e35986d697b3049c0b248238f861efa3d6c7ad01111cde411873697af18ec3694bd5845e241a5e9c34316952f4623084e108fa122a5e7c599128d2f363598343177511ee22c847a97970dbc3b9829695af0e7c1ce813915ad2f2623e8bc48f171acc3c544c980ce05a2262c4c9098a121a5e3c4250846026a5e2c461090d2f0e11a822711d92f061a189e895170cf45454bbf80c202fa5dec04f05351d0e02f874297771e2c1b64b1390f2026a3c5c78b16261b5a508c5930f1628443794bb980ca0ac25dbc34506e12ed635986f68e1720fc38580048f8320ec3e04a7d80ce0ac2394c83b0e511f9609881d30a6216e453e87e4976727444214bb193a21db25d7c36d175b27d428547cb8d7215b436b449b8f96126a5d3c53f01e22e9a5d5c7090d552ea61178625053d2dae2eb8621167e2dac2f74ba782b21e241b64ba586860e225d1c6910a312e862c7851a973f161c2904a9b87420e7c1858a9a973b0ddc34f851c97371a0c34386db173320242f74b978c5a2e56033848c972717742ef89ba972315942854b8f875e0ffc1a58437171b27345554b8b8d02142a5c4c34306d52e1e096812b138d2e161178b8386860dba5c0c3b506e52dfe1b78a938d12142a3b9ca930ee52df657e850a96f709ac14e4a3d84fe28f2555c131070d1e16314860a86670ccc3c2808890132aac404474f8c921b523a4c83d0e911c8e391874e8e671ccc0444b79868a08bc1db836916ef1e240ac4b758bae184a4d9c3fd089d1c96392813113652dce3da879716951c7e38f877296e31a345b7c6ff0d51)) (q (ReplayFast.packedGroup 6 0x27d447c8b4f174e1e1c3c7804f04d21f743fe852f16b22f442de49f5980a1bfc1db83ef11862e344fa8c588b63301435f86ff076e074c46183ef11f22d3c3c687ef0f0e2854311867b0b621bca631c6fd01e20edc1968c43128e077c63e84f518c532063d88c7f942a1be2631c1df07de318a63ec8f718f7089c55f4c79881a103c38b4c439886277a63bc5d718bb18842f74c578f861f3a607cc5d0102315c5298c0f1219315e62b8a53124931d6330865b186531ce20286f698db31b4638c7b1142a31be35f840515dd31b61dc8c41865a3102619c919186531ae11585ee98d30e741d081bd019a04f2633c1df03a2233a632c92f002e003400a881e98bb1bf437f80810526317449d890f128e0cb41dc81df0a7e2f3c1f6844111821ee42b387fd0b71318e22088c10f6626f462c4c6184d21d12185c30b18bf083c1424c5d8dfe02041498c57124e296c35f8c5c987f08ac3268c3e905f1ff44174c5d980a14fc37f84f50b32317c57783fd13ca049c2988c5d0fc5317e60284f50dfe215462ec9bd18b2316e1f688c298b314fc07585670a15315e627829298ab0c2c1424c53942a314635f86f4989f0cb461dc6bf080a1bd44fc83b908710a4e45188a1052630ec62688b317ca13d41a288ab10be229c3128c45114a0f9444e83230c9a175c2f78803101a2a1c39387810f22209c36086c305d60ba41b8867d096e0ae407280f9137531161d9832d188931363518b5a98971bcc500852e98930dc407b8c4787ce2262622cb1d188726c43d98c41880a10e252ac6bf080a29525f9c1e1043a08b45f94c3b8dfe22941d98c398d7e1014618c32d14a90a4e450889f05261a8c354861d0c4e22cc61885d7187230ec61fc5ef187b2a1c413867498630c8c6184c3b845630c261cc64d18630fac44e429391420d4c35188a30dfe1bf445288b10d7e101429c85990dee216c3f48b0f024e0e7c1d0830b050a004c005820f06ee0fb408f4081810222dc149894c96cf04c427a853f0f0e1e3c134874d0fba2b0c5b3850a98230f7c46a42938526302620a8c30852710540c9c6bf1725020604082931276252c4a288a307620f9460488f7068603c4113836f0f0e1e3c3c689cb0e9a1f743bf86ff07ca23dc1f3819311812d760068c108327064c31d864d0de22d744a4429381020a4c20a895d116a0ec44c883e1124230be0788c2a981700346054c2987ca2422546c5970b3a28fa1b4c05303ba0562149c081151a30a420a836883270ec429d813103260e240aa829305d5064e29d84f50262142c0c9815286d30da46174c35864201b4175436987620d2c61a83e51206089c1b48c378f2a2aaa1b4c9b106d20f9c07488cc986b0ec41a58a5f171930c61d88c1a984300346104c2f92ae03c41d88c2b8262238a614c41518620f84615834b0d7e30a4617891c9867005c00a800d103530c6614895918560d2c35f8c2f87622aac3cb88570dee164c2e64c278696309a616c017002a003440e4c2b87620d2c6138c0498530d2c1d88c278d7e2aac3cb885715dd09c613883851727281437a4a8d914a0f8444f83a9082a227c1f2889d069627a45c9878692d70fac4904511822a040c410408197d214441a18081132622dc4a680f107fe297c4ef408186862fa40408945114625ac47b8b8d063e28be4d887b3165525ae1a183ef171a23044d881d10f6628ba040c34317d20ffc4b58c27151a2e34442896512f2240c60c82270f620da44e58305142a03a40768080984f2274612cc1916db1ecc4d889e892d70d0c5f4896b07de2a345b68b8d81e20db2546c3ff14bf1c943c3496b87fe0d0c45783ef113203dc1b689b10f660cb421c451197d214444a68923151a242c5c688b68103295c095896b0102297a546c3ff069622dc5f483e9162a2352288c51107de2a32611c4e3147d2db61ff88cd0fae1afc5114a8d951a14462888b6d07da243a5b6cb6d07da227a5b6c3ff06962fa41f68b6d11e5308600a80170fe1307e35f8aee983b0cb421f4c1b86962aaa60cc31f0871305e50a86f496db0c7c5b6451186f21442523cb4b148e0a5a52fc41506960ec452f8a56951b2a3445b83eb113d2a36546894d182b0fac4874c138ffa2f3c2dc4c11802e005449f4a8d951a22f41f588d49807005c00a881494bf297c1c24765802e1d92599c3e111bd2a361a58be91665297e1388c10939f0f8448e496f81d607444e7496b86961afc58483c10dee0ae4388c54b0e2114464b78a8d14be25ac6018511121a24e4607c3e1124d14461d8853b0a21302e00b80151041301637f86fd12b1300e46c88df07c223c24b5c90b11e60f8447c45118a2225744cf83e1124116fe15b89c68a23302460185bf11aa25d44c4895f01d61c0c4cc856703a6301460785108b7f1bfc37e894f12a6230c4ac80eb0ace074c60285110c4e302c326895a8a2310540278511139625ac52b45118faa1fdc28885bf09231184270849092d7014c028834b13960e144b58c1184da2e1a601cc030d5e303e313899d181b19344ea4c038d561a343788c030c76200c357861d0c4e302c1f0891f04562c6a605c32312b608ac5b54c0582623012604c93b129a301e1f0890e980704c46014c0582aa1d14601c9cb14ad2a364b78a8d11ea24dc49c88db1142249445f853b07720c7c0e884410f721ff43d88a15180a) (ReplayFast.packedGroup 6 0x29da67bc35306ed28261968a0899eb0ec41dc892699e714ec4ee4cf182de070c0cb4cef8aca13d42cc8b910a62050c2dc4c27882a309a676c67505161852675c34b082a064c5a54a3394661b5a674c7d90a11337e4be8cde8bb313e428644038bb231aa0d3c403034e10ea209c4e70cf5069e0d383c0825b0d2c096841299cf09ac1ce4ce58c8e23da18cc319081a10e2671c5a1147d33863bb873299bf22244b48a3e8f930cac0ed84408397072c09681568aef1f242bb4cdd87be0f7445d4cdb919e040c08a801899b315bc32786d299af0d6440f4cd588aa114428447f38fe611aa669c7cf09cd33462698672843f176c10f4ccf930225b44468a3e999b0c9c46b421b84361c4c114c0510451086e10d826d052d332e0ed871688bf178c22f4cc98bc6183256ecadd0539104e2098386998f192c31e85eb09361c6427c80e10a1933160ef843a998713842e5476592f61d92190c321053d330602981cf02b132fe093839e997b0c8c19688f89977107420d8732997321fc3e3421f843e17ba65bc22d0e2631e2652c1d9087515e6652850b0e2a15e265ac90504b22652659c041007e055a62dc3e118b532c6269867a995f0fac1f688ba995b117422f86a09957134c26b85bc8fe70144015829e8ac7138c2b185b68e2b142c25c850c8af31c543f98578995300ac3878768994f1154228850c88030c642008438994b13dc2a2850a994703c44ef4ca18e621ccc3df870f09f2142c28684b908d5327e0d581ad0ded318e26b86f2985f115422b872697d31afc2ce8c6296671afc20b86f48103020446e88e911e223bc5998c9f11b60ffc5f4834b113630bc58a8c8a9913239c6444c2f91b60ffc5f4889b185e236264fc8dd1666236c46f83e1082a23a444d88d9193b0eac6174c9b8bae321c64cc78310ad325e1ff8c958876324e3d88c91942a321a61dc0f116c12cce46e8c3b11b2226c59983ed1172074461d88d9080a321c42e87bb191f10f4646c32707d6235a645c3ed117130ee4748c3b113532260068017002a1fd261dc29311be1a8c61d4c87880a314261dc0f118761aaa642c6bf0e4d30ee1da86fd190a23aa56acad506e10a4e37f8a52810302041498c3b133d310e0ef840513f331bc4fc843a987724e44a68c43132630ec529482f905e19ea61dcc3b06460cb448583dd12bd30ee45b8c871876257a643c8b70e06266429f84f5190e1f54608cc591821321e2cc8269142a2c3c60f812707fa2792641c3dd1215310e49c8c4314a5314e1a283b71719310e45b8993124603c41db894d18a6310c4af4c538e0626644a68923068a22dc4c980f1076e281e503836c96c713d43a04a078f0e2854358c6bf0a87166437942938526252c35888b51322248407883b70a86310c4ae454398a622d44c88c83190e265c35f8921068a03c41db83e507ce0db448488d30f0e28545b1899b0a86261c37886c50d8e302c2748a070b9d150e4c38985112225c431d86610cb604a42a18c0a96c70db43c689c1044e18945b14c87864630a2641c991116a14fc490834501e20edc6414c8583be2d82629c921068a22d44c880f1076e314c4ae8701132e14fc641c3e706da234c3c785670fba277263ec63d0bb217ba2abc4f70aae142a636c63d0ce9318e20c86f698a70edc621c32d18851ac635883e112b9313e2cc8a278c46289a616cc51181f289433a46b19296313c45a429381020a4c35889309807101460c4765801a1d925e8c4050fad20f61db8c388d63251445786b114a5208e41184688d631bfc37e895718da2632149c0810526303a2d8c5f1101a202c3c887dd06de1a245ac4129844e0edc3f0878d0efe1e3c61a82eb05d201cc03881288573294c47a429385260edc07885b1107a1ac45e889f506e61e344e082b913ea187452988f516c624d25e8c5b10d622f425eac3fd18a52f4631382b889230ff462842b9876e2f4411382b90fc21e3438f89c10fde0c8c11383b7169e24d4312864d175219f42fa804f09212e9e326867495bb09ac09383a485730ae439acadd0de10ae65e88323044e0edc31d86610cb61f843c7878d0efe0bac1748ba707ce2d3c4948873125a22fc6328c3500e601c42a18925025303c41a282b9056e0af43e3849b0e261c6c27c817102521cd25e8cb4f11e92b7634686a8954b255461646b18b620edc5e8861d0c4e0fbc1f289551276256c4618345045e2e343c3878f0f1a1f743fe871f13821fbc3588aa512b22f5431d86f10d8a1b1c56e8c2c97ab187458d46b1942a08bc1a28953129e21ec30e80f1076e2f2c5d4805100a6175c139826f0bde18ec325863d0de21ac4628867b0de61c9c20c84e10b262a3427c85cf12a12f461f28ba7969e249a5b0c9df13621ecc5a4c40508752b160068c0293eb089c5ea483d81e20edc1968b610c3a189c4fa81df03a22b1443b8949118208bc1f788f70fc219343c689b10e3e1dfc4e087ef0f660bac5a4867d087212f441e49f593ea25241178abe96c316c45628925169f1a8c3534ac5865a03c41db8c4293eb2b144ef45b18dfe318c49d86ff0b620c8c47c834509ea27d22d8c3450d7e301429f86ff12a6253c43d80f1076e16c430e862712b608bc1b78bcb0f0e1e3c3c68a150e9a1f744e0836916c2118c2eb82730bde1bcc31e8a8c8b630d14602853f0dfe0edc27a85990b62))) (q (q (ReplayFast.packedGroup 6 0x344c3564d87822609645ce4d1387062534313862d1292344c46e4d858b521c226c1c6491291356e3518d5b0d5936062aa86d69aff285c3794d7d90121b726bbc1190a3535862b68bda9abb2c5c20589da9ab70de41c1894d0c4e252432485d70c5a237430e8877128224ec6ad8803100e285441486b317f9356e1c1894d0eae17bc47b822f07ba243a520ca41108130fe6ae8cc4980f215c37c4a6d8f361e5c3f488571ac10e0e6ad8c07127629b443c8383187e1a8c23f86a51aee24945e783ad075e102c1d386f911ba228c487885900ce0fac3f7848f11ee1384193867a987f1ab430e8383180e24ec316862711ba252419683b30bae243c1f58c3f11ed28c651885b894070e741d083fd024e280c37c4d7b82d6033409f4d79865a10f26bbc61d0706356c603893b0d1e1a8c49283ad074e187c46e890f129235d612986eb0c1135ce19884409ae328542a14d6d94621422611c6bb1ad930561968440964713d429749ef8d7a150a2dacb0b129110ce206831d087d0e0e53689470b32301c49d8d5b14da0e0c356862d11ba0cb431389490bae2c8c206840f07fa27bc492861d0b6a251c43b893d128210cc60a8a210d7618f45134c158d7a1bcc42a88590f9a185427d826b0e820d041ce443394da251c603893b105e0cb4206840f10ee24f44a0867b0866209c3798a870d761af46118c14905f13944174d6f824e05a2417c1e1066220bc2de443390b621643fe87ef0b7a10cc33d4b239ab629b4603893b07061ab45918d569ad71bd437c86bb15192c8e603893b14da35ac5914d6d8d7a28fa6b5c32d10ba1eec21c4c238c9628fa591cbcf0df127be6ad8c071276102c53683830d5a18744f7862d11ba09d430a881910261e7442b8645169527be205867f0bae1bd44a4885d10b218a43ce87cd135e23722daca6d180e24ec6ad83830b6a1ab249fc1110a3a00c40b346118afe146a2dac61d128e21dc49e8941179e14e429e89451146189c316894911ba175c1968611124a16d41fe840f081a27bc42c85430d761af4510867b104a274430a826b073a1a7c1af835d127e2c862398b229443139461149ef8bae1f343f786150c2619ec636826b0a461394271839d147e0d0435e89ab99321bca2dacb1f10ba21643dd87ef087e16d433d4611881609d45108b1e8707251c4a188790d4611fc3528925179e102c58f885d10aa216c42c879d150e1fa43e689af11ba35a445183830a7225145cb806716421184238848f1076252405e861f0bae27bc2f84383928e2c7c42e879d10b61fa46b488a310b21fbc3e689ab07060e14308852f0d0a13d430989450c3e25242388b968c2309ac3088067091e0ac427083130cf50e0e34383430706243c30a861f1292019c129848f157202f41594d6982621a2629e8aab0d1214c26b3c9470d462f3c49281310816358a6b2ca4b0a8531de1178c769ac714f466287b104d228546b0c5310d022bba6adcd5b15c62372512ca25163d357e0ec80f708823576539836c9ab7356c68089489ab7301c49d8a53124a0eb46ad890f07d6346c47b4d5b980e24ec5298925145f0eb41968a2f13c70d0c4f14d5989fe269a6aac9bd0a15203e339880f0c25301e53386ff14a624946038d551aaf18b446e4d5594ce3554313894898d71a042a14c158bde31ac1178c1511ed355668d83e511ed301e37f8a53124a299c31688dd0752301a092c807105219ca090c121001204923c9c3890f2605526a3c9bd0fc529b66a38a670dfa351c1f288f714da252452989250c5a303446e4d538fba1e6a6a8ca731719353e07888e28b6303c42d84d4d8e4e1e1a6a5c6fd0d5535261968b2a9a8f1bf449d8a6b0c5a2374355832d0d46249420583ad167a2dce196840b16e5351631386069a8714c4630815281cf188c13a838901ce18526a0c357147934fe0e981529a7b102c49249cd9696273421f4c838c460cb46414d3b981e150a69ac6911a6934e631686ed0d5d34de3518d358dda1aaa697c24704b612aa5cec377173a0d641ab8d2e9a6711c428e4d318d3e146a697c47908b134b649286b91271102620481cd839a10ea695c7ef0f6d2df6075857316fa2ad2694c3270ca210f44ec86d49a4f0fa447c4d2598660ecc644497381da2afc220801f12e50b5e18382d68e5b08e41b74021803e00843964cfd955633f45614d23874e03dc69142d784260b5a691c40b11c50e1e1a1840b070d320e13a840b087e18543e687b695a7193464145b1876e08bc2d886870d0a1cb6569836e835f164c0e085cc80eb065c0cd81af00ea1cb43994b5f84d62d7a2d8c22f0b6134862b381d30a7e282c2b380eb0ff226f46794d1f8b0e043428d40e78f9a1e62028c05101ce0562322c6830de9100e322840285a70b4c10b4d1d86ba0d7c22c4d1b84560c8c3268b6a9a3311c4305869b0a39345e1ef88c09a2b1bcc512867299db175c36988431092212c4e888070fde33b42f74d13865a1874688c6491a1f2c5c514ca29109534363ab86571a17270442586d49a131b5451586729a0f19241178d058daa27841b54d038762309a629cc5313c22aca3abc65718d51d1e3a381548c630efc1e0863102ee1d5c24d4d018c4e1aba67fc627159933f63f4879a949b29342db4cfb8a7615943698cef9086212442682690fb21ff46774cf9920a0f8c4674a778a76) (ReplayFast.packedGroup 6 0xac4135883f121e1d1e129824b10f1051e6898925070625343598143009e1e4c46e89150daa210c4e5874706260ac41358ce51276102c6ae8147071533961c1894d03961acc36a88430e06251c1c1894d18271acc6b84747870625340e586b30daa213c3dd8843142a344c4928b2b1b6624ea35ac20706d51a2635a86470da916ce0ef84408287344c4928383129a050c49d87470816379421c41438f2623740a18d831b32251c6a78383129a1acc48a8d13124a21dc49e8941179e04c4344841d083635c43a287f71086055c6ce86d703ba23042ac856907c6339451f41438286251c38181cb9aae1aba0a1c383129a1acc36a884f0e46245468989251a9e072c6a78383129a1acc36a884f0f22210c4e58d13124a245443b893d128216cc60981dd03a623041ef83e3121e23dc1a1836d06d603b40a182211082106c6e84c138b52304c42645b39a9e0e0c4a686b30daa212c3f7884f0e461d1c48a8d13124a38042d986789acf187c6074d4f8a7a245269ec649162d345e2b2853f175921e647b865712911d1e6b389151a262494098853b1a7a24ec4fb890f10f21d1c43c89150706253467985731a2d21e643c891493ef14ec098834301e227dc5c64d3d9ace245429d8d13124a04c419388f71a7a353c48783e9118207446d24d67928a359c6bbc9471aae3664356893b0d2235da6abc7931aad35de6898925122a25141c1894d0d66102c6de890f182e24541c1894d0f62210c21d86d703a215546bb88c09b7b0d0c3598b931555359e3c988dd1ace24ec1c1894d0c5a1abc6d98adb1b79384e4ff8e1190ae150a707c79316d223726b3c5a90f26237448a8d6716d1382e198892b8c9e24aa6eecd17127537562d08bb49b331c0c357428f851e05526c4c36d1baa1b5a43cc0eb1a2d1e4e3118793121e21e431389491a2624946ee893b122a0ec468d8d9890f3377449d8d890d5d1e4e6898925068609d448a83b10706253443c847f02620e243ca89bd150e2c6c4a486271c16251427a80f10a7614343c98e0d88c2013c2464db3870625343818db29c17344c492834304ea24541d883890f2a275c1c18dbd129938262808a369c0f077c29f85650b711a261c1894d0d66344c49289150262251c5e78aef10ba216c3ce87e90d113816391885c94971bdc52585b89c07046451b4e018262055a077c855150e17b2070c0e101de1c3a6f1c55d147d303e60786f4922b378c49d8d13124a24546ed88dc96e70eb41a18b729bc30d0c1d687bb0f221e746f084389bff04342904df993ae1dba6f1c91511ba344c4928383129a1acc6f1861d0c4e252432482750bae185440889d70da9378e35686af0e06251c689892507062534359891511ba21dc49e89410d1e2f3c13a86230a86217442a88590f221e744eb87cd0c2a1a1c2eb85dd1292362448783a9107e106c20e8de30c76182410c836a9bc71acc3698d150ab228826c4c703070625343598bcf1b360f74513832311ed24561c1894d15c637e44a38d89122a1acc6f18d9b1bfb36ac3694de387061c2248ac9151b120e0c4a686b30da6210c50a8383129a1acc6fc8543128d24566c48383129a1acc36b88a3121e344c4928843109e28543dd8de312760e9c48a4d899bf2251c31688a3070625342b289451b121a443564df991462b8c3168d13124a0e0c4a68dfd0e0624ec2058df91bca24526fccae31a262494381893b08160e0c4a686b30c5a37e26fecd13124a0e0c4a686af0e0624ec35983a70816243c6fcc6ad0d1e37e46ca4dfb8d6629326fcc63b0ca2192447b89491be3092c3044d838706360c4a64de38706253435986f31be21abc6c1c6291b0524564878d13124a0e0c4a686b3081610e421d89150c5225246c7cd8f0de924560e0831306861acc6f1878706d60db410c80dd055a2e4c48a4df784d608641564df58c521ab26f9c38314f225326f8c703179d37be359840b0de937b62b286d69a7b344c69e4deb8d2214726f4c6b70dad379e36b86d5097e15643e34de58f62378e50a8a789bc30e14145836a8b5b1acc1a18de1070a0a2c1b58787136e285442485ac9bc31acc3ca879713ae215c2d6c6d70b5a2ed26efc6b30c920cb436a89d91655377668989251bb7102c1d68b73065a2cf26ecc8490fb233ca6ebc40f1ba12dde1da80e903a22ddc5c04dd581ba155428d4dd397020dac076887e9ba31ccc38b870f1b9f21fc06f836c963719241178b1a9b9b1a8c6e5c6290d512eb60788bad109e21243c887d915252eb60788af90dae2e343408bac8c87190c3e34dc9900e37126e3c4e1090d37164248b16960b0ecc11785f5160a342a6e1c625045e0a5a6e0c733045a08741a4870e9b7f03741b94dbd8d661b5c58b85550c76192453289489b7710342078a3e9b6f18fc6db4db9863a24ac51f8db78d6a1b526dac4710c1d36ce5e78db18d661bca6d7cda7162d36b61b98bff06d936ae2cc8da79b4e210a6d4c4f501e22e42422c8450dad369e50a86f299f71acc67d4da5887627240ab4da3805a00dc1574da18d66150a6cfc629049e0ab26cec1d313d5366e1c1894d0ca236661ee88f69b2f187c2f74d95962e364e60b88429b23190c58b4d559aaa1fe26c7c6491b1536364eb8b169b172b6c58b4bb397662c5a6c4c5550ada146c08688c096eb187c5ba4d5b8c3e2c2a689cd5b0d46)) (q (ReplayFast.packedGroup 6 0x210c50a8e449c8f05445718ad91142390c45b8e3f114a1c0c45885650d66086432886d31086213c50a87911c8e227c1a1837101ee226437a8415079a050a6cbc5d71b2d391e31682531c8b38a41be86f49c871bfc720c8a51c7f2684193824b113935566aa85b89c7b29141434e238b3209a450a8b0f06fe2bba0a8c62d02a21aba567c857163d1b664d088a084fb1acc2cc827c886b1acc2cc856504fb150c42a885b13ae1ff436986710b6d05460a888a710be22ac13e83130c5a0ab41358e23114a10d41938acf113a227c5b48acd07a21a3c34988a102860fac1bb88b707d203743598c871132217442a88590f3a1d844eb87cd071a356c09a88b30db22aa42b988ae9c4710b437f8703116e22c4359862d1c521ab42a1868f10aa2aa430589bd115e11847114e278c921acc7134e3b931a264c46685990ada292a66dccdb19ed38e62cc8567149538de64c86f482a305445b44e358ca223d22b0c35f0ac1389e71986d28ac32f1c2b04d2d99f624ac4934cfb876a389a2b0c56101350546351869304fa18b418982b3009e0ab41358cfb086a0ed41d78e2706ee0374351892910e624b4347862d064e23d41e883eb07d2050c6968939117e321c42e885510b21c8c3b089d70f9a05446ad812f126a1b645548573126138c620a8a4a9c5715b40e9884499f71a8c349868f04fa0c4c31682ad04d633ec493892b06ee04c406e8e350b522a8c5358e3112b6182c3048aa908c218ec4ab84f51c5538d63478959102e256c30486af0dd61c2267dc27d0c5a0c4c156826b19f538664ca891d1ab60f841ee8811133224144eb8ab699f71a8c349868f0c5a36645338c6b0c16182455484610c7633ec1d58e19133224744c6837709ea0374715cb1715fa143270cc5991c32248c4c984f507be23543f2c5670fc938662cc86b31ae21f543fb8d9d1c32388e27a85650a11386648d83df119933ee499893919f624c2635ca670d4631ac49989391c4624d2635ca67075638646358e2f133131ae09888178b32356c40b88130fd2215c63585309c33267448f89950d66150c1ee83df13d6234213ec3130c5a0ab4135827d1c321ab43478aa91c5238ac4ad8d990a7a2652715ce2d1c6236647158e33908627446ad438d869610541c64e3192be38be3248bb39766356a716c6af0a7a3012715c53d1a7a2662714c8a51166366453388b1116e388e35985431426356a70cc62d1a5330046cc89570a762292600cc010a7614f44c64c01980222ba495c911075622923f6cd9909e1158609d839e8a8322844938d990a7a24ca13ec62d0d5e0c4c159805f055a012c70c842f086a2b3c69486ad0d261a8c713837701ba388c0a18541075e14f44968931125e21cc49489330d7e046408386fd117e207c49c827d06621bd404d885d10aa06943b089d70db215842ba8db88db30cc40cb86d902ea24aa2a0c62d0d5e0c4c159805f055a012c70c88ab10be22b44578107105609f404d81a51c5210b4198831d0e121c5c2d487ed0a8138a61f58e209c4f26844864e238d5a1a8c71183af121a0f44712c32711e9388e44f83d11c430c9c44e4d298c5a10bc56784350d5e14e429d88b1113e1bf445b83271a52227470fc3d1028534a635c853b113e34a444e83e90dea226442a89d715692b3e31683b5074e2b3a70ec62d1c37019c1594e198c5a385e03282b29c2b1cfc5104e0f87aa0f844a5840512b938060dd813c8b5f212c3f78843142a187c33985af0de50b4616882169be7059401681689bd31acc58b8d0f108610bc60b4bf5900e2fd41b84de59bca237c1da889a9bcb0ecc1db88a49b67369446f83a711b536961d983a9124d366e474853911d5360e2b98cf29aef169c2e542658012004c13240b5855a02d41574d6d81ee03a44574d5783b21664359856d1089353e1da843a93d71acc42a885b13ae1ff44f58ab70dae15b448249eb916626540e9859913d52b164658ac49a2735b42db43a3865a0ecc21c439b87460e6a297c81310ae205c3f4852f19cb1a043794cc78ace2b0c45f4bcf930e196c3308c0a95970054006811c851f0a3c1c445eb8bd6331c27b850c953f2e6455b47bf8ac237a2321c37306d6038c0798683068e2be438986d50ac215d4321470b8e161efc234493d827205a248ac16b036e059a460c51b0a3203742308a9f06e521e63b5871690ef066c2a381788f270bdc30a4747844a08e443f870f0b6b038c1b64383845e17d20e5c1431295029e05380a30b79051e5a582750d0e18520a1cd13124a050c0e5837d0f2623740a388110706187431485b48707344c492891502860ebc49d81470ff20e0c4a686af0e06251c6a783ab121e0f7c4608bcf1b39072e6898925122a050c1d5890f075e24ec1c1894d0396366c58b41cb908628546f941478706253435989d70daa344c492891502860eac48783af1b3624ea0a1c1cb02861a9470741438286013c3c988dd070625340a387471276194432488f712920ce45654747828e0e0c4a686b302862454689892510ee24f44a0840b0e8e1ec44218b2b198a2c4421d86d71aee072425f855d1b711d1e68989250816051c0a1804f0f2623744e5887906262cac3d989b119ca09ac15782190e8e2e2448747478f2623741c18747129933966898925122a04c41c548799a2624940a1804f0f2623741c1894d0566) (q (ReplayFast.packedGroup 6 0x2b0a722c05f08ea122a720c64d1a75052629f81489c77194458b4e2d89c2013c2454e0181aa3802714ce451235388e56c892b028a18b47258d991a59311e324861f1a5219d41fe882515a30e744d0c9d104d6356a495c1450c5a24ac4588d9915a22292495cad9028a22844d0892b188e22cc0a88ae30dfe22dc70cc6b31bdb192469dc61f1a7536be3a088550a8531262cc86b30ca236ba623c145113e21845b4868f0d221a8c23f88a1134224ac70c8c470fda22ba623c34309ea14e471187870faa210c6f688b71892159c6234c498a160d9c6244e198d661afc45b83cf028538461ed88989bdb1acc6f64dc980be359e12a82b286ff131c2784145828a0544316837f116e29ac6b388b09aab07642b38d549acf0f844528d6587da31640ec889886ff05140a8862d0d660dfc4588d99159a2da445288a10d1e102c37a885513ae34a445982530c1234e631d8b169a531acc3248d66968b094c554437f828a1acc368886102a218b42d4837f115e2da43578acd08fe1a3c348870911421fb421688b30c3e38a4324837d181d0dfe2cc853918d627fc5878127168a0ff41bf89e5114131ae3598e1095471ae40a141458c5a2b340a249eb8b721afc6b2414d89ea35d20a2c14502a218b40a689eb124e21d46a38541126605244988b6908fe1a3c34887ed142f289449a49eb829a1acc368814506ca05443168a17154627ac1e48143082a351c6948b690d5e1a3c554844b055a09ac635853d1c3134a669483df1a71351e3168d989a7323344c681d31c7527ae31683df0792050c20a824b04a608646cc8e4119de3144468853d13d52a8e31689570d5a1a3c551821904a62b4e677895a95472aa44ad8a258c3e344250bc14d0d66051431685051a52285c27a8a251aea230a512c3d302860fa420a8c511a8e23e250bc62d028a14146948d990d66052427a8d751b9105360a68b688fcb13d43f2414d828a34e40a8814d15a60f8456983eb0c5a38b447c81310d5e2a8c50b895b0c3e205c326837d144a19d2569c6910d1e18b44c9895f112e04c423f86af1b321fb4727899d0a7a187c40b837d163e21643f78ad30ce905360a28d390c5a05344af8e491b322662724c59915860f244ff814310ae38fe20a8c1e829b18b40a285051a5234e43578c05026213d42cc85310fc626f40a64d398c5a249c5338938828b054431683af028a2da434786930d221a8c49886af1a722aa41bb89350232187c45f81d11a2224e437e8c59126534e643a8219048209441298e51126a34e467789389aeb03ac2b98bea828b05146ba8b689c4b1afc2028df1944610f26bac3af0c5a1a3c34986a3126629ac49c8d750c76194432488f51be224d26bac6b3075e1b546f488490c3e1f6449a825306ee182c06e846114ed05163168acd028931661ea814318de101452741458b3238940ef853b075e051449c4a178d1e35d20a2c1450ace10d61f688be829b13d462c8c5a8293166427a8a17029a052421a8b909c6310c44224e2583be285e29e8565028b16e43fb87f904d226f4587814519e5280e27a8599142e09ac5014dd992ae0c9c4814dc987be233a6c5c95b064e241a0a8cad902a1351e3288d8a99df19246e48e46982315cc6ec86d6942f356c40b8813024e215c1cf83fd163d20261af882c886b351c587415195c638fc0a88219101233ec69687031c96304421a8255142e05446088435049a095471f880915c634b437f821919dd304671f880915c634b437f81510432090c11f8c1119df0eac49c893519de23d2608c151048638fc4048ae31a5a1c0c7258cfb0432285e52d891f0c921acc6cb8a170a8510d671f880915c633ec608843514b5304671f880915c634b437f83ab127210d671f880915c634b43818e4b1822393429f8434982338fc4048ae31a5a1c0c725862d062639245b486910a7a09f42aa856d0a36146422c8105117e0eac45e47ed8c5a11c457b89a7091a121c26780650fd9202671f81510496389460881510496094c128824115c618b41898e491c7e08644048e311c87255c37f89929c6318b435686911ca2155469c893912be1c0c1ef83c91c9e23540a1853d0b32074c35f8e309013390c381881d12b623e44ab85010cae39442aa86dd1012391a721c6ad0d22390429e8e5312ae0f7c7214e539ca215547294e55882a3142729c53d04f9394628d8519020e1162720c905132a33be723880710922ada608c1510496094c5718e3f043218b42828e251a5230447288cef1266094c10c84f519de39044ca4e519b32249c4ad84f51c831acc2eb8e4710062744393837b1ab530462828d29182216a46cc8aa2982314147278c1109ea1bfc49385991c821f944614e4f980a2662677c5650d6633bc36b4e25875e3892726c9310756246a725c91d075624ca724c04700960ac2722c3b512ad390e4668e2b8d6616647154e4187da34b2608c993133224e427a8599075e0eac561895f12461f8c4de8c109c7f05443168ae315b2228472188b70d6638fc42a8543116236647204e3f9c7e22bc5b4868f0c5a218423f815115c62b644508e43116e086454389d71c8a229472388b308e22bdc243848d098e02dc3f64e478c92365a722c9a104a6092c4598ab7113938fe3168ae302a22b644508e43116e1acc71f88a50e0622c42b28e47113a093c45986490da6) (ReplayFast.packedGroup 6 0x19b2771ce69046a2c0a41cc3d307ae248c1e6895f12160c9c61e899d0bc6090c31486090c16132c33482d304d609fc41c8938987b1934734861f1879287e1218a1e9dc339a440388290c3e3b7e32683270ce93b761a183a706d53b6e6968a8901353b6621c89d9156d3b5e0d981529dab247c3248ed3987a365a768ca73137d3b3e13a8bca96831e344db89c110922d02766c6b314460e8a765c3a9126d2dfe07885650a7e1b4c42788490f221f645bf47898f12054a764c8490d0e201c2f74da59b4a24441d6890c9d8f1a8c73b4cd599aa03943874cd381e222d23e1c7c319a53b164cd8649133d3b0e13a8e269d83285403d4ebf88b6122275ec32d11b12d4e123866516a53aee19688ea9ce739cc44f4eb78cba3ada75cc34315553ade33280169d6b2bbc4994eb391da33bc4784eb1923e24d45b9895a9d5f188c30f88ec9b8b1f646e24ead81d2074455f4eab882a0e1257cc9b113ae2be41b64ea981e621fa753c78906e517ae078872d0bd60dba285c0f10a153a962cc8a4a9d4708cc43f4ea196520dca74fc65704562a3a66bc35719ad3a7620589348ab31acc6c88b170dae19542ac8a3e9d3734b41ce8217061210aa367ccad095612a43674e998e06294a3b1c22d043a1c4a0f2c76303c93a5e122825710593a565838b4a994f1b2c31b83c6940714e45014579994e15e264bc3af192d338e2298ce299070eb46414d4180223502620c3b318810b2e00882ca93c70ea44f14e93876a328a169c5e505a53a462b28e8f8d663a366d586d697fb318c5fe4db9866236e2650cca7194119c626986708b5b0ea42d6457989ae15e2147c3b1051d338e26b8ce284370ec410d4c3f876a30fa6b1c5991ac51f9629f87e49443134c5104a4187562902010c0f9004125ce1da897297c7135c5f149cd875a2732546c4d7151920ee548883a8ac3003c2b04b1b8c462c6a385c4510e1535060098d4098770ed461d40818512020254dccc7153528f60088a3c968b18ac5a249f7875627da6d4c53f1b512e161d48b848f930ee43e4405986760162722c62b1c8937263158dc885a70d841694e6d9cda23ba610c90118412d764a18b5c9817261c6054035899a00d2745c21305093a26311832d052d1a2e555879d0d153a0609380dd1d013a1e06681689d0b019c53f4e83824e3a060e081649cbf049c02780dd02cd2cc602d8e5f166139fe53f8e7d821e09441bb4e758d1e399e3138aa895db1a343498aec955f019c0b5848f155e059a70ac1310a7a34fa51cca39107d02360468061027e05a26a9c57b0b06005a68fc6911a3d19c63388e14960b354c5554a098aca2eb24a5c3b9141111fe3248b0486ff166467e42959cce0a547398e8112960ed44ae8e6d11de39d44cd88930b52166423f837f10aa36c41e7899e86ff18ac21089bd1cfe3a0c121825510423a1473e868f1ce20dfc2434e85867a019424580bb089e0f3c3824e81852a39cc7338e6d11de39d44cd8893076a25742d486bf0b3218ac23f86f310aa26f44eb8e7f1d063a04032848c9d030954121882111260ed44ae847f0c5616a473e868f1ce23a0427884869d0711842388e83132139fe31588930282385c73f8e85147a39f44104e858d1e2aa4305899108c23a0e0788a769cfb224c4c38bc71cfa0a042b04e818c76198458b899e9cff18ac23a8e4506fe183a73ec743073a39ee1af88209c2f0cf470b4e79822e208273bc42106b60e7202cc24d00b139d61da895d0b3239d43fb88031cd2242429e83e307ca234c6ce899e9ceb28543798db10d7e267c1e7894a9ce70a5449047438c561d0a738c62b0c0d39be32683170ce92c96238862b164939b61db89208bd708942f541258c9a04947344a8986b60a04213839c852b39ac7338e6d11b20ee435186ad0d5618743138a5b123e19245448d5b1022274454388251c8e0a5433a4a898c920a4414686751512391a736c3b70d4639b453a88ec9cdb0edc0a08de51cda28546d0829311e139b62f383b70282379440188431cd2235c1f288f110da2c5a735c141028939a611a864d1b2d399e0a08e639cc60514732c921075624da731ce63121a0ec446c4e6387560edc46d4e6191da247c1d489349cbf0acc72ec303050d396e20a86b30daa396656d8c509caf19246f44e53880a39361ea8142947b004c51e4e4b84a233dc01682b29c93255445683af125d34b61d081bd07391b6669686d91149388e4e9861295470f4c5514633857a18ca54ac64d046a2a546cb4e1386be04f26f6c5011afa1a7c1bb4d7d8482094422e47ed965a11e43f685e10b1a16040064aa395461b52685c9d70aaa1b7267dc51d0a3611842aa8d7d0bd9331e024804b0741040e1ac810306ed02d615680b5067d2d563248d0b1c8d28f61ae8a3c92570d745aa47ed965a045c34d851e8a831404066851e82a303341cf4149923a0ed44ac4145925605140a486b30d7e050c0a8892315b20f3c696415192560eac56c81490d7e050c359892b028a34b41e78938829324ac0a281510c5a388c56c8cfb1a5a384c1d58541075616643f68e4d029203c449c854309ea215442d89bd0fd2142c1f38cc68fdb21d43168b6908fe299c347869112721fb46f689349c2724ac0a28ad91a5a33ec71181510c5a21c4709891b16d211fc357868f0d22296c3f68ded123d384e48685991c26))))) (q (q (q (ReplayFast.packedGroup 6 0x1eec21d423b800a262c37f8f04830f2a1c73441158ed631e2064c1e11ae500160028986816b10745fd40978c3e17b2002c743000a255404b89830c5202d458b8843142a1acc2a18d9912fd02d63a18097130618a431d86511202093c5588df4812f02d448c861f0bae19240028097110213443598b1719de34444218d09046a274450a80ad0f261bcc37a81b5066502d600289550192260c05a86a3125e04541e48942816b02d410c80c919de260a05ac7430c5a02d208ac6b90c922c5c20a8d92816b1d0c00289550792250c06489830c922c5c4218a15016a3bd41a982ad125e0c4c20a8d28816b00144aa86a90e0625fc1e489430d720ddc05a8aee81931d0c00289550c521acc06484a51b9602d437a885513ae1b54328818681931d0c129800512aa1b44253849d15620f7433440b58e8600144aa83c912861b4444183fd082a24bc4f2892b06a603342258e4b0d9d02663a1862d1ded00160028901064e02645128982800b045449787a907a2250c1ff86b9069602644c186490daa210c18283bf0782212440382df06ca025c4b088810bae187c72385ed0e4e00ac10480c9000a1d9c11d4099930e1d0c3d48253022a24bc05a842d0da218a451d8ab10d66102c37a809910ba21541e883e905de1e744eb89431196367c55a834b04d625ec1c281131c9102d63a18df5130d02663a186290132129c24e8669016a287c1434743812e239a252c09711ce094c1bb835706b23bd43a187ae822b3bbc08a861d1e1d04563d484a7094a127408a8b5d07a22404176c3270e99045677786d1085a1ea41de8f0713060bb44568353012e239c129837709b6129425384d9093a045413f8b45158a304472287ae9823037435987a9020e30444bd4b4582063ba208ac42d05da0d4c04b88e704a60ddc04c84a7074203345a283e9022a0b645fb87ae968b0d4c04b88e704a60ddc5a28f0d1b452d161a9809711ce094c1bb87af023e178c5a242ed86a6025c473825306ee043c08580ff07ee1ebc13f85e3042e0e84176815d05553c1e35986490daa339e64888428f53339c4a18405190e1ea47834ce79e160ff4205892f06b63c444c18649162e210c4c389d10d46339c6ad4f11812e239c77989869e1f1ab44c34f0d8c52261a785c6b30f521bd4783c6b31232025c473885d10aa1eec4eb843b0daa0e9c3248987125e3bcc4c147a983821acc7838f090dae15543d44f098d66364a783c42d0da216a438489871e0b025c57188e69e07081c4e34f018c9e1b7204bc097130d15d632785750db93b1e32886d49d5309d46ad4e019c020e6a5c9c599161d2b3e75483728e331d8c43f80e506d913765c98ef8812f13744aa8acf0e32246404b892f075233ac2cbc3cd0395137626e80978d462b3c38c8919012e3b1c4c586fd0dfe1ab44bf89550c3a189c4c18597080a0f6c0e54ec78d461c6448c86ad0c4e260c641c22f19dd2b3e567898b012e320c4aa849d094a129c562870312fe3a3e2b68e8e9827304c4214c838e3224641d98c8313062dcc67f892e99071c6448c849d094a129c5628acf1316258444084d10c4a08bc3248b410c863b241b54acf812e1bfc4aa849d094a129c562871912321bf44bf81d9065a0ecc22087b70fde1ec450a89611102188c33d8b1f0a86103420786bb0d7a288238cc097094a129c24e8acf12aa0cb438c898b07da1bf41ea8ac512fe250c0ec8e248c07044c3568b9d0c06092412e850108b91c6664189830e3229d2641c623159e25541968d1097bf14ec0a64acf812e1bfc4c581871523188c3cdc3230e9b19446874719812e136c26c86a30d4a24bc13a871912aa1bfc381898b12fe1acc2a18859090e1f346ad898308e23a444bd47198d46137204bc09712aa294c26ecddb125d025e529892f012e246426e8ceb0792072a26ec71912fe136426e8d010d5617444c186a30382175c4978c8307623c044aa4719812e2464529892f075a25543578627130609d46ad85991026215c6d883e1131507e657e86d2830f0f744804097812e0ea438c409794a6061c4aa8097125e10540e586af0c4e260c68d83cb1201025e04b897f0e3207e477c471994a624ba142c3cf039507e63cb8ace812f061c4aa84a5094e136426e849d17be22b404b8a53125e2aac09887950f3626c43a685d1038207e456280e9170a053c4c1804f0c4e2a4204bc2890132025c1a083450686072c4978ec708421a8c1cf813d00260a120c3c187065a1c644808ecd13160ecc52a8b6d87b2072a38cc3b3167a2db421c41879bb624bc351828901320ff420281cb06b61c644c581871d160e7238cc623065a34444c18ddb189a24ba2f7c6b3104a209c50a89d70de6151436b459787660cb421c87b70fde1ed43b887b3150e26c43d88a1512c22204268822f175231b41b583730d0e2c1c1a38349003a17bc2cb87190c96126a780cbdf11592ffe5ff87e09dff089c1b94efd80aa1ca438b4eab86963aaa5efc1ff17bd061e1ad86c9094a026404b83c707b6061c06a8013050a0e925b5c3a916d53bee11783a905353be61d48bd29def019c5484ef581320d4c1ab82869de71a8c6fa4ef1874e0d0c20583849ddf1a8c4c34eed93b22c5a5e0c3a917813bae1a7812b07113ba608a87ae9dcf08bc63b89c316392c0e1178b0318ed20e61ed8838943f178c50f4ee5861e) (ReplayFast.packedGroup 6 0xcb46234f779d2226727bac6a317553db61ec88f29ecf280c4684f419872050a4b0c57f12c10ad615a82169e7b06cc2984f258f66275c7b94a4f8766358442787798f761e4452742e78ef226c43be83b3063e089c79189e9081a31e41a3806d05cd37061eb89088007089c18f83b31e92078439987770006213c71d400380061e443c08f6706e5369e1d98227157a30626d0cc6f121d2fce1e8890a897712ec4cb4a4f949e16d679e83490b69293e18c8f3f08763d0422044bb92ba2fcc25d88ef039610145278113021a248446983b31e35293e0e5840518de217442a87bb13ae3c941a98377149e267c6d0890907d21f2c4694da1863e2adc21e899b038209741248165026e208225dcbf309760374089810d130a25c444888ef1242234c1d981d91eda267c2b68d6115f2213c3d9879108820c640e68dc089772fcc2cc84bb133e36841e983d111a624242b68da71ee7194436e4da78d66369a3abc5d70c421d5a7b4c8d31b4e35826d0c8ef1ed2368225dc8ef17e614141ea83db1242234c1d981d9182a1ec43d98a1513622a1c25d4bf397e63dc6798899097e72fcc4778f19949e24825f9cf19130a25c444888ef1322072c1d98bf29e330d947b789910b323c627b7c3db11a53c960e58f25124137061b9836d065637027b6c92101ba31ec7b5c3d912113da642a8a8713ae2f6c2aa852108c211c44cd8b010bae18842f84f6780460b9a385c6cd001912ee2cc8991124212ec3108f67133512ee2cc8991124222447b3899b1602175c63b837306d617c407180f3068e12ec3854f6788e21484597851d179e144c10c836b0d061bca79cc3ef1e713c6629c8f189ecb3c644694bf398de21743dd879116920c640e68bf316393d8e7948b489ec308fc15583350676026a101c27f047e0b2c1558335085506e60dc820308553d7e120825100313d76387876904f503ee01480fa95970904128881c85af383c4cf417f821e0dda0bec10d1eb62b940bf817d0852026a0f3c10d0b3231bc5da81cb07fa05fc0bec35b1eb62a744bf839b15960e7c0f3817d0d1a05841e383d700b612ac16b4f5b80c207c40b04f5990aa175c3a04acb92fe2b2c1cd4b4d8cfe1852185c9e506162d32527c3ed11a607645274d5581ba355271bc5dd1c6d3d5e1ec890498ab0d6c04c8c55073d3d5654987f914152a4e4d889bd15253c8e18f8f229d170c1c7454f53814607927a8c6bf068a2d2420081a703ca101405484389e9f010402285349c97011c7254f4d8cc633227a5cb9313253d2618f84409e8f0f447a2c43908760c7c0ec88ba9e5b3cb447849dd8ace03dc4ee4f43818603ea7a0c32b18f13cfe0e281d50e2d3cf63b18ace839b103c0e64b238b322c8a567cacf06d53cee637894c9e7331bc47b4f21821a3c825f9cbf313bd3cde1ea899e949f383c1f583d51212072c18f8a4f18dd3cd607f810f10413cce1f68f319d22267a797c599183e28045874f2d9d2223a2795c09d01353ca65398b1c9e4f050c792cc6f10ba1eec6204f2388721ec43d98a1513622c1c4f44f2181fa042441a4f1f844e0c7c1d983190872110420781e10e2e21fc1b589b7109238ea78bc92113223a4478b4f1d880a3c6e6388ca49e3324844c88f0d89ea3c325e3cbc710b905fe1ad813702fd31ee18f8c7a9e2f267c1f783db1212072c78ac2271e29031635985650dae213c3c88843142a0dac1b980c5068e03e438787130e6631e42ce8bb49e2b0ecc58e8a7318053c4e120825110413c46083811b19593c3e02d82aa9e1b03dc6aa4f0b92160f8c46a4e7b801a005c73d4f078c76198c65e867c9e0b19743064ef78ca601cc1754ef588f23bbe12d860c83d707ec0f5809a9dd302f404d4edb84aa090c4104ac1849e2b0275bc6650cba302a73dc0151055101e203831d087137ce08480fd10412bc644983a1073637cc4c1405980b20cec57888209bff163c6ff4e798b06302a724c60d0cca1974605857b164d2b1e13f8ac68407023c101406380c63922725c063013539260f8816a9c0b28a436a4df380b637cc0b380b9006e0aaa0c5c18b0781354e20281ca991315542b6851b021a234a608c9d717b52fee0ec8b60978f1eec1d14b5d84320c4c1564b45820a39e256bc65b0c192b162c58ac495970a0404d4ac5802a003400b80189537003412f447788f211dc545c4ad002a005c22c4a6d87ce234a4fac4770cca183a4f6c0dd02a927162c0858d1815262e5a0836a930f11cc290498386ba39ea4bfc04900960e6a32fc65f191125ee19385b292c3162c5524955978627d446b45138d36144c30649438bfe1bc2497c69b0c761822002c0051db524660028a8a9203001475b48fd800a354a473c0051595158600285608fdb00143f6400d800a003200ac0050029232e00288fc859700141654017800a005a456c005178d02e600280b89107001456b4881800a2a6a3d7c00513d9026e002809a8f5327141b5479381e20ed45b2478b8a3200e428d47678afe162c6054743816e02f415846598f160daa26dc6c50d8e302a26cc0390911134623a845889672d7c1d144a78b7212cc2de44a58cb219d204cc35b074100164c3809912fe12940028a6b131512963168742847716645364099847625543a184db09b218b404c88ad028a077c29e848f159a013c49781310816055c7028b1e893b)) (q (ReplayFast.packedGroup 6 0x2f4c3cb8c0699ab02e449888bf0b32335238cc6b30aca1b5c42787bb06321e4438b87190189335605c8cd51b4a0fb449c85650a721acc7188f8c99ab14e405c8f23154e35f466a83d31219335649c85650d661034207892d125221cc36b8845109207843ec8c790e66031410e822d0ec621fc66a8f8f89f22eba791cf23127215947c6cbb51f17304442a4f2387da243479183ef11e93c5e78b895c961709d45854f6584ea3aaa78bc8ef1e2e02e468e8f3908163d944c84f898ffa28762cc8a1c9f0f26444908f8581ee3dc6768843a9e2f234c7b883ed1e2d3e0e35f8f7f87aa072a64cca7f00761232118c23119313c5e78b88ee958b15fc5624f7d93962f4a7b4c6bf1c993d960ec85991eca287260ec1d918393d9640087bb1839276e4ed8bda9eb70104021838a9e7302e449b4adf84922b7a799c31f1db13b161f688d89d2b3a4449c4d7d87b62a9a6aac8ef1a3b25741d6893699cb27a447c4c9988ce17c25d0c9cb142a3a525afc25d04921fd256fc25d103d2a9e2058405124929c612e82491041082e11a83728173082c56c80b88a630d4c03381b90a6102e605c895c8a4722040b240b98416019c05c8353041606e429185318226059c1bb8e7d009209046be84590a39148e10580b9132e06e4184859906a63c4c4c88f3311a60ddc27a8d54878b06e42468a7f141e2b1c23a804b08b10c2629c8990857f274450a86150cfe1bca0f3c27f1256178c74d83c5042d06e607f813702cd02e61058ad90172265a0becce50a6102e64ae80b90416267c359845b0b323da44cf8e9113221acc0be81370372019c18782f51d8a16bc58b41b9933e3a444c8810d0b321acc0dc8691191221140e08be68373267c7488991021a2f9c4cf817d02723a444c8810d0b321acc44981c103e2211404d8555151214840e58c6f10aa275c58b84711d8905f67488991112606e40f3817d0d2221540e58c8913ae2aca0dcc10d02ce05947ad805b11021a7c68e851c8173257410580b90d220afc2918893124216641848067037204dc09c83991642208449fcf610ad506e60338a71127e05a44108a9d03720b2c2b5cee11211148e15f845b0416266c2cc830909a3019c187c4710c56123215fc0b90d220afc18789211322175c27a83db19310c3e22d820b00ce3d5c17ac893133618ac2468ac709a10afe0868ba0817324841058f7d00ce02e4187809911a6175c5538127026e04e415f82f503961afc1a28c6f10aa21643a087cd0a462dd217ac35b16be200c7348f6a857f07642cc85d7112225c44c28adf03961afc202834518de292c42e885510b615ac2ad87bb0f221e943a087fd087a0f0458484fd0b7a05bc0c682f5015a28fc1b88733057e08e43874adf86b62a2404d881716be09ac40180591cd22422553c067154e059c5388a8582222082187c5990613264429c8f648173082c0338f7d0bce02647ab8f7f021a163c6ff83ef00c624540b5851b12c62b7c239846d0136070434f84ff195a0a045448883002e3a6c1fe80b906120c3c10c8a850c72187431d8dff08c217d4401880d142a1eec79c8f81864e10f27bfc9211322175c27a8a031933072c35f8345193231ba501c35b14053df6105809908b6266c215c0670c562b1c247848d08ea2a8468e813702d202ec44040998092012c048809312fe02642154f57826e03f40b34f51963a1e1c4db83050f6a3d4225dc6b3063e2adc32b8a8f1db2213c207840d0f76110404f81e48417082c7ba84ba8ef30ecc3bc420b8416256447584bb0d461ab47ab83ed119e0f544a384050d7e0cb430e888912fa321c607885d10b21eec3e687ef087a19ec0ea81c5096a189c27389950f9e356c13987309eaf082c475895909761a8c19686ad123a0ecc3138995187230f47ab89468f531a0c33f87a89ecf2ec430c42fb8bc218e2105c4bb0d461aac38484bb0d46082c56683531a6e3d9c17d89569a6f0fb43518353198e2b340898d3707aa0ddc290851b0076140422e820f073a06e4241816a9ecf12ec351820b07da2b341a983d502861afc20286270b322bbc42e885b0f761ff47b381d9087a287419688e8943b14e450e4f679ece2332105c4bb04163dd27bdc95f1a1b343447c476992be3a444ab420b841612ec3b485990d461ab430e891111be189c4ad822f0bae3dec49d86bf068a1bcc42e88550f222a1c3a085f109e6118428e80dd06e13dee1ad8b5f100639a46d7c3d911f11da625d820b1222255c3b4893b0d7e0d1435186ad0c4e256c50cc5d709ea36ba3b4c20b09760d6c4ab86a30d5a0bee501862712b5082e25d8a530e1212ec50c88d910ce238435186ad0c3a0de431388ed0bae3dec0a186bf080a0d1460f885d10aa21643d28a870e821f341df8e6909fa356c17d820b04f61da43bb870f058608e463e4f7b89761a8c356862711da0d6c5af88031cd23c9e1ec88d69433286425d4a2787de23ca50cc6a30d5a3c9c75e85990c4e247c7bd81431b421afc202885d144e1eec32688f307de286445e4f7b8d461ab4313891f1d7a18741ad8b5f104a19d43268f6c96bf274450a8d5b16be2c7a793cf270d461ab4313861d07b60d6c35183b31ef608bc7be83fd073a09ac7448bb11ab53df65e38b1e9ef70cb41d98981111a25b446881d908821ec43d987b7142a26c43f78b1f0b6a19ec2728c789ef3) (ReplayFast.packedGroup 6 0x237c05c89270b7601f40bbc51d08c234cc4ad822f0c42175c2f881e11005051e6d988df028e249a03ec6910d3e000c2dd80fb0172249c03e891102260f54356817706ee24ec30e895b07d634d410c8415183e23e429088550c9a1184402407d8b76000c2cc80fb11be02e44938db3039a09b428a851708b609d403e895b0c460afc412862714ca371c783426d924e36cc46f817712b601f620a893b068601f40f0c62113a22c2a0bbc6910d362d6c238862702ee2bda0e6c0b91b66000c46f8b4b124d05de374852080fb1e1c03e40fb8006257203ec3d919c9000e2dd8003017203ec6d988d90226236c03e81770ed1068e34f850116be0dda0bbc8f1081601ec42a89d70d661b5c2aa851b02671a445d540fb8172000c46d840b00fa23c407d8a39117103ee05c800311b6102c03e88f10ed216ec2828141031201ec42e87bb0f221e7407d83d30286295c21d8127038235f207dc86711c2236406bc34306d60e1c77889bf040e04cc07d400380fa16ec3b480b900060eb46d289390226035c45f8177075a369455383d111ea24e46b08849100e2eac348851d08e21d5c74e41778ada1acc5a18eb481af02e449c86b307a62a9c75a885d10aa1eec4eb80d707d223d206bc3d3154e1acc0898875063e2adc21e893503822e746be8adf01ae058e6c0851a800701f43b485bb0172000c0b1817708162d3420581a3194a22f4089807b1e8e21740a1879d14ae3a0c21d41a39246235478d8f47028505de49c890d117e07642b68a39154e0f4447a831f1e4a11020b1c00300fa16ec3b480b902c6102c0bb81a31d821ec20d1c76900fa000c05c85bb02c6102c60c81a30286102c60a41a387a60f5c4794177924616641e982751f26050a0b1c873125224b443a8939121a1acc1e98aa71d6a217442a87bb13ae306421c81cd063223d41958d870ab224d2001c07d0172000c0b1840b017201f4001816302ee3df43d84177994a0b9c46a416390e624a44968939149e22fa001c07d0172058c2058405081e103455389390d660f5c47a80030f66275c7634003925a24a443988f500063c7a0b1c5bb031201f43b48505017205040d1834302c61ec43d989cb13623d6c1c38ef104da05dc1a1836b137e08b47a1417792ea1acc61741638686062460c82e7112a26240b1859902863cec35f8f9308022d2421c81cd10ba09b414581e10f221e743d283730e6e02241c383bf0782030c3aa877b02ee126416142e7887216b421d416387ae058a0d1c939178e01ea0b1cc19087210ec2d6890a80fb1da405c82e711b6102c03e8db311b20f540a18c6f10ba1eec1f688b903b2323a03ec0b905ce236c20585bb0ed201f446c83d502863c6c645407d8b32236c205807d117202c66408ca480fb236c1a1840b021a37fc2c783db02861afc637885d0f761e743d28b49070e0f040e0812702da058c0d1803101620fbc266807c85cf1da405c82e7075a36941ea8143154e0fb463788bf10ba07643dd8d7885cf1da405c82e71742050c5538a2718063c6c1f588bc980731bc78d885d11761eec6014a2782860fb46d0885d0f76300c5134c1584ea16647c94ba187aa24342cc840b07b6320461242e78ed20b9c5d08143081637847c64ba187b60f642058f45169b1ec42cc8ba085cf1da405c8599169a2a9c1ed88bf03b230543d989b1154e1014496892910e616d41738d4987b223d25a6cb4d1e8133563d88a151d692d362cc8b4d03b20f6c45f4c25917a076475e843e9793217437a4a0d8c4e2bda1b0c36114191da605c876911de347449b899f081601ec42e87bb1a911da647787691e3128e60ec8cd48ed302e43b488ef126e267c2cc8f908ed323bc05c8db3017224dc205876903b209d451c4769817224dc1a1840b184a234c1f789088b7716ec3b485bb12ae2f2405c8927082a24ec1ea89111abe237a62dcc5b1275357e29c859904ea188c15f87d513ba316e1ed88c2980f11d43074bc98b76255c5e4895f0aca1acc78b85990a7213d403d8c6b10aa216c3ec89ff13ae1ff42848b230da616dc230847d0c9213844ad8627090d2f2678b85bb12ae237c60385990172249c29c8567163e216c42c87fd0f9a3aa44ad86271791051e58f8623028d301e2dd8c0718b62442603c599017236cc2dd88df180e249a4d7c23b108116ee78b80b90b76236c474840b135e07646af88d91e5a1664474840b1b36292e2b381d91ed2292a6afcdb31f0926be2dd8f2d0b3226ba60ecc230de926be2dd88b91d8a16ec4d788b8979313d42db84e10df2215442d89bd0fd214245e48b22893b127440049af8b7602e446d840b0df221743dd8db3134a0fbc46b403d80ba00f22ddc9af183a16ea66ac43b0f6632de4eb8d60983b16641d6840b183a2e843d845bb935e02e4498859901723a542dd890d196e0f545534cb78df23e2442d4b4d865a320421f45bb8ace24b4494887303b236cc07b8779100221742dd832d09ca357c55f8347069232dc5834b4b969a33543418b4a935f16644d74cd58c461bd40a3cb4d1426051a4d7c9af19a93e562708bc8978b13845e24f938d7e3aac50286f68a070d8c2814f918816378442e8bb49f1b21746374b4d8f2e215c3cc87cd04ea188c5a686f49e470fb45134e318dee21743ce834b169535f60858164935f102c37c885d10b21e743e689ae980f))) (q (q (ReplayFast.packedGroup 6 0x2eca3f0c88912d225f41da88eb1d761e4e1b4821d045a1d2c58b884f0f761e443e48dd08e9703c41da864f0c7e1c643d987c91ba228fc4db855d10922f6a38cc9b115f20db42ae8cb886d31acc07883b50fc22afc4db81db10922f6c66c8db71bc503261b488f11b9a26741cf80c907390da60ef83b5065a16cc55f89730f661ed410e89b10e920da46e840c9824e09ac3c98d5b0f9a1d2a062c70900c622ac453885f116222dc450856506b62f6c42787bb15ce226c6f280c90e320312573c6a31b9a22cc1ce826b1c4d1c6611687189527073441f8063149e284c0318a4f01e20ed438489990d663b344758a9312662b5e4df8ab9982e1e1a549c6b31b9a363c4ca4a4f916227e674888b6839b07344c68063115e20fc5278143131a101445781df06ca38a44fc4a4f86ca38a41ec83db149e240c6ec88cd08163ab44988235044e1a8c4c78df511d1293e46680e906ca38a44668ca50f6626c43d88a150c8a0db2502c7b313622cf41b649af826226ba0e6c83f00c607344588a4f07b20fbc4a384051409293e07883b5120a0c9c527814307b6233c6338a051d5a31ec205823511d624cc7798994949f0ed47498405136e1ed44d24a4b971a3a8c3f04a05876a319c6a787b10f6628544d886451719073641f8a0503be30ec0a18a4b07b20f6c20583fd076a293c3d9897b039a22ea527c53f01e20ed44d88a93171a159c1a088bf117625ec3da87490d4632fc5b24a4b940a284e0ef80f11a9e30fc3d8868315cd281641f8063142610140a183db1409284e41f8063142628e60a28de4944f2e2c37a4a139426018c1f783d91132228c6b68bfa942720fc031889d039a22641ed88a31e2a226c0a28aeb134928160e68898938f1784304483f932220fc0318997116a0ed468b899e922b1ec450a8b06907f018c45a8991132e077c61d81cb107e159c7b7483f80c622d44cb89910a7e077c41f87d90ff6282a41fc0f119e515e634086bb0af11d5643f836a897312e425f85f488bf189c307860908ea117a061c0291082030c3aa48058222298a3b4c2751d111d561d38439087620fc05482f71e05067e28d845b033d1d1e32b8d5c8e871acc308451580161452374c3131c39141e3c38843137e141c5ed46118816305a136c1c50811018e05c800304da018a058c6bf190e295442e8331063a1eec3c887a508760db40d380b08bb30d6407f83768b770c9c52a45158c522cc221ac5e115ad018e0318996816303dc0f2406380c6000c05c84350161035e27f8610816325740318003017202c406b81130a2a116c5d586910a36067e57180670c5a2abc0cf816a8a2b24dc28a899e8b5b094c5ce45158816044c4498ded00f632247c540d78006035c57180b10e11035e0588063017224842828141126e102c1d389711122267c51c807b10ba1e443ce80d68163018c00180b9086a02e4058893708160f541f688d3039607641f58c6f121221743dd8f80816324840318003017202c421ac45b017b019c3168b97091e11b405e40b180c63ce420583a70b3202c44698dff07de11c448483db1336072c11a843488131ccc38b8747159d018e00180630a2a10244c845158006145403184088a2b018c79844098e122b8a200c95707b60fbc0a18dd914a9018e0018063017209b622d80670c5a2e5c24784c3017b13c404780bd1c7a1d0a128c64d181d018e4c8895d00c609441f688d307aa072c29c86bf0ace07642058ea484a324840318539081609441f789a30802234a128c9a3081609442b3898512e2224448488d307b6072c35f8ae7081109461a189a3081614544d78135121222444b889850816094413644098f0e1ec44df840901ca09b228ac0e51f1d13360e586bf1d49126607285d8886b2c744288c6e880307647c3426d874e1e1c3d889bf1dba10e407c8221064a0c544e342518b32102c63f41f184d62d72031c0b9124e3ce4031890d07aa10d40a18aa703e20c9c120c3eb11e907c635f81d919aa10f20bbc5991495018e79c80030172249c498817711ea0c9c0e688bf00c630f449a40638c52116c0338ab903e2018c07e808c826709540994177817224c44938177117e07362cc85391e1905de05c80031e7205dc49a8931124e1b440e68241103e20e40a18aa70d7e0d1475a84f51eb1090602d8109122a04fc0b341e1849a08fc40f41cd8172000c49383db01fa050c55385391e5e049c033816682ef37d43148663049e2ac20a3c24104a2207a099c243103d03ee1d68dde80fb37845e440038006256447580b91bb624ca001c00300fa257c2dd80fb11be02e449381471222044c099851d08c205dc4ad86210bae073403d8855150e17c45d58219147507364af86b3082a24ec1e88d0c82ef044c0998d32828f000c46f80b9124e01f42dd80fb1b66051c0bb895f021a07342b688c2839b03745e6414792be02e44938691028e07840e6895a83c3105449d895f0d6621ec4a78953045e18842eb81e11ef61e1c42183d70c86230a0e6c70916b5051e03d8a0517a501f62dd800311be01f40a389110172249c1ea893b082a044c28e847112b62c7c5098ea8828f000c05c89270b7603ec03e8147082a24ec6d988df08b609d40e680dd0202044440e826d06c32e14173c1e10f0d09b64ad85e306c2166431182bf08e2189c73a876d091a08645de41cd8006) (ReplayFast.packedGroup 6 0x5b40cb819901ea01cc0368c790e26177c393820d05d2191c5f1854d147d087e4c28353073e0e7409b826b041e208412e899b1d3e195c0368625043d0b161a982df0d460e747638acd0c3a1a8c355820f04d60a2410c884f0eea0a64027816b0b8e33fc131c26300763afa0b9c40503960f4c16288d306a6006c096843102e507f64bf888300c207f40b5417386ee1acc2b986d7109e1d844c2889112e2103c20680dd1e6a066c0cb80c7840a01c4039806d18f21c6c38984f902e6031c24d85dd10650b160968acd0c3a151a10fc22b0806087c14c82e9058a00fc670401b916a1ac420288a3025a0f4c44c83550816228421783fd0d460e74135820f0d12102c45082df0512006c67f82628037086435985730dae213c3ba840b114222ac42f801b04ba22cc74f806d18f21ca4566861d00aa0a62358c6b3080a228c09683d3113215cc36b8849100e213c3c08761116a15cc20588a11156217c1b2842f0862103c206840519ee03740cd806d18f21ccc3cf8777077633fc459822b0cae0ba4566861d0806087c16245478ca237a2096c405025a0b8c4a683eb11ed0b8e1ea8bf283cf102c0bbcaa707aa24e2096c40b080a04b40bb8aa707a223d20bbc405039610bc1fe812b07a20f4c45d89090d6625fc1a986a313ca0e7409b817719ee083c3f8825d188e241a0bbc4f5027204dc2b986d710921f6406e810f02ba143c3f8846105063afc277809a825b228c1e8889c825705dc2168505018a2474095899900c61ac447589c9143a265a095c177025624cc0f38996825705dc2168505018a247403188b10d6223ac4e48a0914260f4c4a381890d6625a44be834b05c61ec43d989cb060a275c52b812d07821b5c36a812b0a8e15bc31842e382ee10b428280c5123a018c45886b111d627245048a1307a6251c1a587f9120a10e461b86b30f4e275c58482e30da9079e0bb86b111d610b428280c5123a018c45889c91412284c0c487f9120a0d4c3518a270f66275c55b899504a6079c66d4a27885a14140628177123a018c45886b111d6272450487f9134a2412504c405128e0f541e98999119e1acc5ef47f987a21fe42028946939305144cb46b182ee265c0bb842d00c622c428280c5123a0ee435887f9120a0a244e4899907da282446749c9885a14140628177123a018c45883b90d621fe4482831f142610e43d989d70ca22a8a41fc1db0e651fe61f583e9142626623f0c24915e91ac6216806302ee22c41dc8505018a2474202894707aa0f441e98999120a233c63386b3063e15cc51944cd9e6e072a1bfc3d711a505de216850502ee1fe403188b7099a031441f89c90d620d541a98aa706fe24e2358c42d0a0a05dc3fc8063099a272445b86b1028610145138cc48d6310b428281770ff2018c26680c5107e272445b83d311aa1ac43fc842d0a0a05dc06284cd107e018c4e488b70a7e0ff420589390d460e7c09383d311aa03ac3f08b64944f1ec450a8f3a93f30f4c46a49c9916e0ee40a288f08ff310b428289f90ff227220a8c3fd1d3a1ffc35181508ff3159460887f886ff16641bf8ac31403280458349f982ee018c4fc483f907e018c44f84050286102c486835b0d460ff429f839f024e289c3fb82691725289e49189c98b32381a41fc9230aca1acc031889f03be14fc75244cd82ee3cc224ec3d1039505de0bb849d099a20fc4e481d11ca60fac4828327087a1ec450a8c511c9928761f58905064e29547264a0987aa251c35f81d111d60c7c51184369393133424e83ed119d20fe4cb84cd893a05dc29f81df07aa13340a186bf080a38e41ea8143080a1afc0ef8caf064e37c2266c49d07aa0fb40bb81df0a7e234c2b38e0f09991ac62b380eb0d611cae73588da8d6332943d887b3142a26f429f8a2682af2c440ab449d82ee031448e86b1093a0ff42058405121a050c351835b07b60f641cf88bd11e6049c0758327052a2d944e485b2893b077c39588bd052a127450e472b87b63c8c14a872b12f51cbe314866317c11cae3d88a151b411ac6062892082ef018c6008063116a031444f8e5302ee22c2344c145113505de1f68177113115667108438818b03144ab855900c622944ac853f015e28244af456985fa18522acc063018a25642b480af114a255c49d8ca30f0e28542ac456992b202bc45289570a7e03c41ed88c303a6159c7aa45598d6224ea0e6c72b0fa502be45283650529029e053815680ef1acc0ef8dd306e61cbc63c80ed0f920cac02987b10f661edc50a89d717b6379c2b4868900ee1bcc2d580ae818b031441f81cd00c622bc4c683651c52264c527840b126210140a1835b0d460ff4359897912ca22143848559152623a46e6839d15ce263a549c32d045a16cc59c87b30c7e26c44eb8de71b9e1d8a2acc40b1262103420786b312f225944428a93065a0cc44748c791b9a374c4c789b710921562549c5b316721ecc31f89b113ae374c6f34a4f8d66288c6624a13919e319c4edc57313b51f863a282691e95032627c8726818b073441f8063018a050c35f8405149e30ec7498a1303b607243c389b712fa25a44448999142a21245998cd9183903160e68709107e2a4c1fe840b081e103406283b501e21f8468b853f12ea22544c489390d460d6c06447e1818a1c244cc89330d460d6c3f08dcd132a0e74573c64904d6)) (q (ReplayFast.packedGroup 6 0x21746078653028e09cc15b82fe82db188407a415d8212006c35986f510aa275c4f8815c82cf187c72b416191a20fa4483415d8d661bd442a89d71c7604b648483e911a504263518b6902561a8c6a5801b021204b40adccff133904b6359801b02562b3430e836506f216a437a885d10aa21643dd89d70f9a1fbc66c812d181e32c433d863f02a21b5c21e855d01561f0a0a8c45308ae184a096ccd9065a1b5c6db88e111ca0eec2ae87a3093504260958acd0c3a1a8c6a583530b52042444a8975131223c419680f512160fa446a832d085a1a8c04c812d1ab609ac1468273073a34b4769863d0c96051c62886f902862f8c2138f2a828f217442c87bb0fde10f433d81c503aa1c32096c81913a2204c3dd882510ae10f433a867b18da1bd40ea864b09ce1af462b4109959a187472b4027916a10b40138a39113d009e0a2802681fb157436b40279136009c45b812b007b1a8c6a540278d66006c19686f50c46009c6878855114619444eb8ab5113a0fa444c40278c4637a41e886511139006e095842d0816006c013803d121a24e46d9893700eb18b4535403d804e101400d81cb085e0ff41ad812d007a00cc03a839b026e116c07e806705ea01e461e890880f30e6c09b803303960b2c03c824d104103f620281cb07fa0d6c01e892081ab19ec2c98555198501d61fe840503960d6c01e803312fe04ac13f828108b601ae3d7803300ce24f40b581690136033427784d9104100f609586a3073e352c09b8923076623c449581fd105a116c01c8b96804f101400d81cb085e102c095842d0da2009c36c890d10ea36cc49b803d00d601d403382b102d61ebc0fa833507f501d603a86d1142e033e099824f01fa0fea03ac06b00ce0aba01ec40b021221d436883fd085a00f415282a315fe01d40b581670f5e07d418383c701aa07841fd4075841e00dc40f866b019e0f1a01ec40b007a01d2084c6931bea285a03ac06710ea05ac3d78303056601ae3148a16807b019c36883fd085a19ac5128e9d0c5237d455882b315da0bbc1fd40278da2101400d81cb07fa04ac282842d028e0d6c013803300d600f41ce839b026e01d408488210596019c1fd81f502d5042610c80330d6609545aa899a80eb00dc091882104222bb201ec06b0036051c013840503960ff4019835b12fe10bc095820f05020a8c3d7803d02c201d41cc882104aa311c4cd403d92fe00f2035c01b028e009c20281cb07fa00cc4bf812b00d6042413f82810f5e01d4410805b02d5042601981cb06b625fc1ce839b0d1e04dc09c80790212016c030882105a2026a084c033055e18742a3890880f30e6c09c81370066072c16588cb1e1e208203ac35b12fe04dc1cf81610d22018406d8183013501ae0e5835b00d5009e20281cb06b60ff44bf86d1085e04ac21686a3004e0e7c1ce8219026e083c03a8037005e07f40b581f507f6096c0a88eb280eb1a8c255849f095234946fa8c470ffd01ae019897f0da210b401e839d073604e40ad815d0556232c1fd870703422bb42e983011dd100f601982810f5e00f409b84c8807b00cc14087af04fe2084084802d007a24f404d403d80661b44282842d07f6048c19d807909de2efa019c8ef07662482013c40502860d6c1fe86a3073e04e409b839d025625fc359842f086210340bb803303fa054446b88d910ce23941eb84f5117215cc07b86d7109e21243b087d90336143c0358461004e12f403a809d01360a0c01e87f482a30d6c35183b302a229d448f41518d46311a019c3fd080a050c1ad86a3073a0e7c09c8137025625fc35986d1085e10c4282842d01ba05740a883fb024600cc01c819902da232c70e416d917215cc36b884f1d7e1d8427484ef032e026c0b682c9078e1b2c38541999d7e13bc04d830305920bcc31d86231a1d05de351842f0d5a18743a6415183ea10140a1835b07fa1a8c1cf8139026e0e742178109033a06840bb892b1bea311c0a8417792fe06641d9835b0fea084c14183c701361b2c36681771a4906661ad881b04260a0c1e3809b0d961b3461981778b4e13b42e54147803604b6216889f1bca031e0a288b48037102c00d8177003604b416f840507fa04ac0a380c705ae0d4c35189e5073a1aac6a58137159a083c152882d021e0974017816b0b8e098a0a3c01b025a10bc20283fd018e0b5c1a981430d46279467b83d5073a1ab409b810f0c3a20b413f88f119fe267407ac22b0c9a3b4a063c8a307aa22da00dc12d085e102c359801b01ea2a9c439892d1252066446d80c70432094c0a3893501822adc32b884f151e1e04174820d043f0f4c45f420d8d66103c206857300e201cc0368c790e26176c15d820d147e13dc41940c788622a9c1aa80c706ed066632886231bd1031e359840b154e0f4c45f85730dae213c3b08929125a21cc207840d01ba043c07f81970336031c40f41739e2623ba07ac01b0d6604b4217840f081a102c20283fd025605cc1ba80f5033208641b281cb11de0eec1e98891130a234c12987a113361cdc03687c4833308641a9836502861a8c4f283d3077604dc0fe87a11172219c4728b5f0e6e21b40368a8e81eb0dd410c83530d6610bc218840f081a10141fe812b03960f4c16289711122261446985730dae210c42788490ec21e043ba8807043e1a4427a8757133629c4060813701b6) (q (ReplayFast.packedGroup 6 0x21fc6e884f90f0e1e3439387ef0bba1292183c37313620c1a160ccd90aba0c740e482c085af1acc202840d081e0b5c1988c7906f60da4160ce0b06621ccc3bb83271b721d7c421884f0bba1cfc3c882c1068e2e321bdc0f10aba0dec5f742d785ae0da62b7853b17590b5e078836903b611043d982d70a7625ca1b4c40f081a0da43598c790e361f4c1bd8dbb0c7e36dc42587ef09ce19e21bdc0f10aba1b5c42788490f221f645c68a61005621fa19dc441157e1ecc1168718866b0cb4206840f0f250c06311832d1d120a7c1398300860f1dbc413829f0cf60c06029870c81ab011401f80431ece0a7203cc07901aa0aee47882639bb624e206ac079000a1acc06a88db10ce2384472840b0dea217442a87bb0f221e744eb8e3b13e222e40ad88d91dba210421d89bf040706a4061415b87d2235a06ac07902b60cb46ed862310e624b4494890d1d9a343c206840f0602376c496887312520a1c45f8623065a1acc09588a103ea080c3d887b30f6e28544eb87ef0de6035436b4203865a343c327863f050e001409585a908820aec05580a30cf620c441385ef0eea1f1c14f822d0ec6039416b415b800a376c31182ed040623d203cc0050d46098c0ad88f100f229d446c88f10d66239447088671d5e21b44768eb31a1e2c5c11c822506620c74421884f142a1e446eb86f480f31acc351835300f21b5442189d1142a1bd41fe839d04d6356c67f88ec85af275c6db8718858b07444ed415b84c61a8c002832d14aa050c16b815b124603c453a832d14aa050c1ad86a3058a26720adc2e302da056a16bc6a314ea0b5a180c369045a08743a542d78c460bb435982d7065a0d6c62388d107ae241a17fc3d107a622ea174c3d311a10b5e4a589d913e102c61a2840501610b461eb88d485770cb418c83a30882103c0f2426399fe098c1bc82bb11b2219c47288f111da3acc359886d144a089458b8331063a210c4e88a151ab61bd408ac11504f50aee131842d0d460264002812b057622dc491899d045e0cb4622814306b60b240a38427073a09ac165cd5b1762370a164c35b01ba0b1611783730f0e26dc4e887b50966356a15dceaf04c61a8c002832d14aa050c1ad8c47123e22344b689811a1e1944483828705470f5c46842878d661de442789f084c733fc1438cf70432098c759428799fe0d4c351837904c6226c43388e511e223b4085810f01fe1acc62388b90fea27c4198831d0ae608144218e2704f628543b58c790de9098e757800504c6267419680f514aa387c4854263800a0cb45128c391a1e050c328824187a2241a101cc391c3d01ae45b8f7911650016002820300d60ed449083eb12120c9c36884cd07da234c0e88e2482f700b41554167827605ec06d406b800a080c4cf83b911de059c31583af126e0ed44908353077223bc129837701ba1acc03586d51086212450a87d9190e072c1e98d8311a501ae359863b0ca21f84484851107a201aa0b3c203133e059c4cd406b839601ac4694203800a0ee41da81410406051446c4203800a0ee409583af0e561a8c6a5800502820514063c3b911e20ee41d7872b00f237a467f8eae80f31acc32888d707d20f4445c814300d7339c4f8405988f6122200dc42d1aa90016002801b00b201ac0638079134624da03cc42d112604ac0338079141e094c31582b306061ebc14380130fc20bbc046833e80f301e44cf899b0c3e0fac48483270c9a3e0c60740c7800a016403580c7025610b410186291bea1abc57f869108b6019c5cb848f08ea13bc2e385c30b8205a40b5804912ce033409f8aa10aa6025450f8a4512020cfa101c12b03fa059c03a81e083fb247c1d3893483c3248c1d38938818f04ac2168183018d06863168b6900ce1a4c22d8e7e8307094c3148df51c3a2ac422d8067141e0c0c24782ef021313bc19f40c796d21a4c73e850508b618b474240798d661bd442a89d702ce27c471d816080d7031c02cc005003610b403080591aa901866d98da511b1016603584f502561bd442a89d700c2189c535805913e238ec084807880c31bd442c87ef0f9a21540308eaf0bae059c6ad8edf0e8201641bd824082130fa447a83ad11ad01e645f83ad117101ae35986bf1c9a0162030c935075a23b202cc8f1075a24e2013c06102d500160c18109004e006c0958505034224840fe899f000a1a3c22d84f500d6016435f81cb1dc23daa02cc6f510aa21643e6805880d7019c449842d13360bd43158013026e3d5c560806b15ca0fc202cca8700ce224c490842d0bae187c7348b0d0e8224241a2807903960e5c214820315ca01aa002c0670256224c49081e1026e04e422d82f509ea001435f81cb151201ac13f893e800b187c2eb88930dea215442c8a870e821f347348341068a2c3448481cb00b200120fec0670d6607f456488d3041b364c4f841fd80ce04dc22d816705e907864498af102d20a043d741a1885a1a8c04c845b1de618b40338b97193229fc70e82af00720c0c0a34183821200cc351812b1a96057453a8183076606660b388ec8307059c48f415d92460ecc47841478f5e05940b581391c950426013801b02561414084815d06a6267c1f58909028e019c73e832708b606e41e283d505ea18740e581778c9a30b20a3c8ef1f060fac48483ed11a616a418f898511220f540e586f50c46) (ReplayFast.packedGroup 6 0x1104193813387a22422070c05501c204cc0dc41c5864e2d1c71d41b99e1206e471d89088373234c1f4892082671acc10640e1813e102c1448055124222d449b811500ce116c0dc82f4813f01544cf80e100aa027c76688ee813f01544778055000a027c4b88891130a0cd204fc32d081e103420286b300aa001409585a912e222444c281cb050e234c09981e5013e0f5c4848227155904ce19686b308821ecc4eb8db717b6336419d855d01f203943e38763045900fe01f8f5281c301544cf805511de0154002862305da248448483d11872072a06acd11065a0452067cafd16b10156095805501aa18a453580cf01c2015406a8629000a04ac22d80f10b522b6410f840b05a6126c0e286f4819f04ac02a80d501c20d94314845b019e00142d485050266080c44a8989116e02c45718067172e050c24784750b8e05a40b580cd105a20e40914203800a1acc10186110f62210c21c866f162d04ce1b2862908b6033c56c88a112722b8c03386b3091e1bd42e3885d02d205ac3dd80cd087204cc37440cf95b218a421683fd08162a9c4508ae300ce2e5c53a8aff091e11d434985c702d205ac4b380cf019a0f1c1578213103d0b4e20586b315ad087e49c892d10e624a41c34203800a1acc37a885d10b228543dd87910f3a1f34283843b137e3b744208f5b02a20eec10140e180aa04ac03a812b00aa035456c8629000a116c16984f50a76087c23f891310de245c491890d0d6604c437a885d10b61eec391879d0fd22aac1c58ac3069a09e42d080e10937217439181310a76126c706815488ff015406a82530c52001423f8a750d1e28ec30580dd08c2126c37a8683160a29da24dc855137a29da23fc49b1271087e56c840b154e24e448686b31aea087a169c45b15b218a4216847f081612ac491889f0d662b8c53a8067172e1bd457f8691091e11bc23a885d10aa17042e185c70f3a275c0b4816b1c76049c4b380cd11e6295c1c585531036093c0a1826b05a630ca255c629085a094c0c188b709371acc53a86f51562215431d8d8c88ff22840c1890c82af3b846a440e181c211fc0ab873281ab04ac02a807501a90e1e16b82c18d661294160436990a2328a0e2c3430816126c67e40d581aa001409581c502861afc2028369123e0e1c252cab919450e1e4c0888d0b5202c21b4c005070e0da44918ca3093f32443c34387800a04ac2d48369112a26240588922838b0354002812b077a07144ce888d12da260448f8387093e0b0607886b30dea217442a87bb13ae2be421c82c10875127e4c0896d111a16a416b43878d6626044468055000a04ac2d4849f0dea217442a87bb0f3a275c21c843b13e20cc418e81e503520e1c56c8934893f015456c8e9c89370d0c078853b02622aac6918795137a15e223fc1c9107d10a61a18b8c878b21fc6e8837b1ae507160028369112a25d44c489231dc2242c1e283d711aa03dc13687df10ba1bd434186810d761af41b689b70f6a10e421d8331063a071451f84630ae2143a136c7bb0f2210e421d8331063a09b21e2c05508162b6449c436980aa081e14481158c3e19243598b1719de2894684884306620c7426989d1142a356c37a8043040e102c08a42e98ed609ea06ac0d500aa00141748143078a267420282c5085a29541b48d8a878b00140a186bf190e187c42e885510b21eec4eb87ef17a23b7c3a7890b07d22352174c42d07a20f144ce89071b1638ec42787bb0882074417443c587a20f4c3168acd078a242c46a8939064e14ec4b743c58c3e1acc1768bdf1175035602a80d502861afc02a8505190e21544eb842903420f12214c99d1c762ad40b043c58e9e22da06ac50507a2068445b88b3113a01e61938a2480ab0154095800500f2035421488d908fe1bf462683c488ff10a446c88e510ce1bf42d48a5311b6102c058814307b60f6445c88d701ee3b444d2442987aa050c6468a54829f0f6c1ec88b911ae25541938eac81ab015409580790dfa294c46d840b11da001406a814300aa04ac03c86fd14a6236c1a586bf09ea326a06ac6fd14a6236c1ed88b907aa23641a180f706da26dc3da83d9134a235a02ac12b00f21bf468080051e8201e421480551d5e0cb41ed86d1000a376c06a847f093625b44c0814f1269126e196822f1d5a11ea23fc32d044e05b475688d0885301e42148143000a30e202ac07902561bf4680805481eb376c486405580f204ac0028f411d5e0f6c214842f01ea015423dc3d91175015611780f706e626dc3da878d0fde270438f832d17522afc6588319007e075479f872900aa175c11840f5863e03d2228c37308631e344e08e68885f1bf45298ddb12690736115831f080a18943268c190f661ed43db877d0ee21fbc61a82eb053e19f403884b700aa0734273442987aa0f6448f8ebd02da23ca0a7c6a306b6053a201cddb11410f1646d840b19390eee27a83ba860f135c18343bb89aa135c6254397835a07921bdc1c919950da61f488d0860f3e44496422d9362275c1b58db719710876228896d0c4a11fa0a7c32d000a053c21c8b3d1aa1053e0788623065a00141fe840d081e053c63c822d0f1a1fbc33a867b096a308c10e422d97fe2e320a7c1db0f92014c3da87490ee22b740a7421d825616a4002832d0c4603c4206840f060e0874116822f044e31e439987bd0ec6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x146c28e85550dba1944483824b06ee28ec1ab83590d56060c3ff422d822a3a720bbc0b1017201ac216828902ee000c08982630317352c3488a3483071714018816a82ef02c405c806b02ee060c3598ddb065a188c43a8c0f1b0e38d20c1c06b1bb60cb4694893482ef044c553840b06aa0ddc196862307a2289447a89350ca22b7c33a89f31a16209a05cc005016201ac21689310816018c05c88e90306263c30f811513260f541f581cb120637640bb40b99bb624c2058c06b000a22bc45a8403113602c445b83ed07aa226445180751162051478e40b18806226c08a88b3011f37d41298e7480d70014035808f0162264429888ee8163023c0358005085a02c405c853111e200f469b40b98d46264c6a580b881630d4c3518cc7000a023c03580b10c0614c408a88ec816323a47798115131d023e03588b515b2226a035c35306ca001403580b1011e26444cf8113050e0ddc1ea8e0f03961afc18f842d00c616144f98a7113361884128408f800a01ac05883530d46331c21680631a96264c089860306ee26740a3808f0a4604dc74b812d82da242a058c06b116a22dc196803d1aca22c204fc4bf0c6101ae216806b00c60014096809f0d46264468f88d2813f04b4216806b00c60d4c002809f01620ddc124825904ba2a4445d87f11c12240a096c06b000a04b434886a31322188c19681131a221474238899a825b062403586d105120d4c002842d198e027c05883770492096412e83f718aa04dc656845910ca20d2058c00500d6027c1a98cc70da20a247578a910162072c1968d111c4a241c0e08cf704ae059412281370d9d02c61448eaf065a3444120409f86a6044c4c8832d188e2b34036c627131d01ae00288af116a01ac44c83e915222272035c6a30d661b441a9842d00d6188c19682ed113a09641e88cf71146046c083840518a23894415885d10aa21642f1835d0f4a275c3e6826b0c2a1a1c0c586d6807f00fc14f4045808a010c30b4005813e01b400280b103963a4c35f8ab8813f04b4266406d9aa6001616b80b101d604b400284cd045a1ec43d98a1513620db434186f5025a13340588005045a1ecc4d8875b00aa26144b88891013e0ef47b5840f041a03ac0e88a4b0ea631e403681950336157c0bc44cd80aa2482116c0b103a200142208055045a027a23dc92111de1334484443f83a2252c666844085df0ee41da88d88583272c50a8645155504b602a809f07da234c00280b1013e015409683eb12120c9c0e8843f0f6228546288f7e825b10147bf412b87da234a084c3eb121102c608480b105de04ac3d887b3060a28544d8812d000a083402a81cb112225c435f834513be2c7437b83bf078203e410482c0825b027c02a88d307da2482095c005021204b417780b1025616a402a843906620c740d3c43b039622444c281a6825b02c40848055000a10e4193812c872f0f6c23d41e5887210ec1d18331063a239443388dd034f07941cb86bf068a1bdc5fc81a6858306c438840b1858202c43d88a15190e072a058c09f058200140848439064e04ac2d48055039622444c2890907d602c44904397887610e4054839689f30eac6de430189a60c020b6c32302d913b635d8e3689b3095428a44cd876631ea25ec3b51d590f1632083c4896f14e44ee44b58a722c8a1b3c2471e99030e1b380c286030ee418044b39eb62c621aec35d1d3512ae1da8dd2893701146714271883609c223fc4151f25104e1d98ee6878b1b0431941258c3e04921d6c3ad0ed10eee1d98f48871700447b04387845e2daa0b3c35f02cd0dfe67a872a869b189c532433b8bc62d4a19ac58515890bd61a98cd685df0b0416bc09f00aa3dba160c09f0212015400282c0858b0f547b642c187aa0f64490890901ee26941938a04850f25ac484420d81ca06e61a4836c8213101404f8055116a072c0dc8f6f00aa23bc20281cb081624dc22d809f1c1e24844488971081a0014095842d01ee0a1c3d887b313a228544d889bd06e60db410c86830de6083430e806707b20abc24782b305020422143c055080a072c20589371c1e2484002828683ab0754220428788b6019c1ec8909064e3b8422082f5038204dc0b4422d864e3daa10fc7910ec22b3c1b68195004a21fa0dcc055080a072c7b78055080a072c7078921000a03dc10f80551122261419680051c1e248422081d512e21de43118055130a2244207840d0e621f3c418832d0cea06e425a867a843f1ecc4d88373044e3daa0dcc831065a04ac2d486230825027e02a809f133d038631d8674813f01540028891130a027c070897105820154002809f038a24244c2889101c204ac2d48f09045a02c40e5409f81c2027c02a842d0e0e001409585a912e222444c281b905ae22d2109c347078906e620281cb00aa102c49b889112e2224c2068289000a04ac22d8115133606e4484824f042608b410f861d00ce10ac15982ef156108b635989f106fd087e3598843109e21244e88a150f221f6410686f2842703dc1bf420d89ea0db41b98687068e0d2430986150a4a09ec654850c83731acc1938e3b0ca2210c427884b142a1eec3f786f3088219e42c981c109c21742070c00501c206e416281c500aa04b6096892081df1bd42eb80ee8373038420286b300aa001449081cb0372080e1e988d2837307444f8884f0f76) (ReplayFast.packedGroup 6 0x16144f988ef0222260c410803308e2269c2f18dff06ce1484348869709fe242406e8bcf1b4e18341fe81d507e100ce019802311de0cb400d892107461eec0f040338036008c490899b006623bc21688b500c616a44c2889112e20cb4312803f03c10446088898683c320c440c880d11de266c312862f0bae2dd433d8f950be106b623c81e08187006c0118921133e1acc061893708160792061c0c3035a008c45a81a9013106b6011899f040e266a061c01b004624844cf8099085a22d403185a9130a224447780330186234c7a8810d03962e7c238899b09763702061c01b004600cc477899f0d66248445a8099130a22444b881890ef2213c42e8b170dae1efc31d84bf0aaa06b44cd80c308e2269c1fe840513e6148434d869f0d221a5c0e581110c1a20840eac20f04222cec1d241ad9b22190c4db87b5063207546dd8a3f176a06b421d41d5865607520f2cab91db907860888520839b1a4428d40c38d661de45e4403b8076116201fc40d081e1eec3ba8779007e110204cc02300fb00144c84023804601f404c80c30353116c26840c3804601f404c842d00c6030c04bc5850dfa025c5ad41838f2236fa061c099018623c467f82628187006c0118099018610b403185a9030633fc46d806108161d0c3c387b110863b744df8b2b08762c5c5ed82e50322235c45c83d703c9060e00d802300fa02640618cff085a018c1968ddb0c46343c1208182833f13fc23b85210222117419d801682bb14642fc86a0828f1a5c36586cd01eb11dc28c40c391b2376c67f890c813310b40118063018602644ce80f500ea23b207ac023013210b403180c3085e267204cc0c30036008c03e80f5085a018c04c8ad900ea078456c8939085a018c0ae814715c5057668f8b68828f10b4205889512ea262446a826d103221745ba86f908fa14b4471862d01ba2aba06bc5850dfa035c59b89631576197c4dc4099803610b401180f50186026403080630b523b840a388e510ce238447888db11ae102c1ec81cb190e21743dd826d03c9051e770822f1bb6311449c8b6d11e9026621680630d46294c04c86fd02ba23c4117832d188a0b2c4a6826b06b60b241ce8427028d030e00d802301ea1acc0cf8289039a22344b6898115b224d411681fd05a61bd442e87bb0f221e7421d8edd108206a406141cd840e067e00d802300fa03d42168063039a23b41d988ed111e1acc2168eb10d463abc61c8c3103960bb41fe835b120e0e7c1ce8139026e3a2c0cf8b210ffe085414186a10f5e026c36586cd09de23f46bb424190e624a418386b30aaa161c36b80fb117d073675780d4833f1a6c34b83d7167503d6216891f00c6067c4918075033e248c21680630dfa294c07a88d8833f081c0c7cebd144901f62168023031e018c02a819f1262073403e899314de376c474407d874e102c02a86b300fa23a43148df5038a1bd44818855049e275c69c8ab080fb1acc205807c839b0154216819f1262018c4c781cd132628bc03a88e8839b01540cf893116e604520cfc0550d46067c53a898e833f015421686a300c6352c4c9820700aa1a8c21680631a96264c47480b9845e02e20c7c01b00d7001448d4023803610b4035889b031e22dc56c86d900462b64450840b033e22c402a88af163e217423887bb0e5e15620cfc62900aa22bc37e85850d4e025e34889a68047006c216889f00d6226c0c78ad90db222cc45b8ad9114222ac453885f012e22c42cc85d70686102c30f8b1f10ba215442c87910f3a2a1c3e6884116ea26b409a85270a5620bc276874109661af461182390e5a008c510864b0972119426040978bae01544578ad911421bf42c2862d0d4e1a443468a350a321bc406e84610c7626fc3c689c1012d063e035889b113e0154457842d031e22cc3148acd0db222843a183430d661e1c4218edd1b122c5c10c892e831f0454035c89f00d622dc2018055115e067c0c7858b0afe39ec0d1c65b0bc228320c7c19f031e22c41d98055115e0cb43118c391146068c41887bb0882076470841a3830619d20cfc8b305122f947708c45113a0f64451418f8d460ecc02a88af0dfa1614353861d031e30e4451835b0d921bc42fb86610cb627f473d418f80aa22bc37e858511660a245f283b31156229c42f85d711821a5c378863b18ee104c40688a30f761e443c083db07b20dcc44c889d0b6a0c7c61a82eb18f2063c21b41838c760d3207dc779109d02e635983b30c4a341c324868717322c5a035c89f00d62dcc450406b913e1acc1d98c310d46227c35683fd080a228c1ad839d04d601ac058c627116501ae19683b30c92370c6fc8b1680370014216806b016202e44c888930226018c2d480fb133e0fb42c283d511a627cc28d81cb0d3e37b41bb83eb11de006c5388909039a266a07dc0b1000a02e44c88113112603ec47785ad02ef04544cd40fb8162001405c89910d6610b403589370816224c68e80fb1336361c4848a23183103ee05c806b01f624da05cc0b100d610b405c81770306018c089818b112e23c46f6819f0a36019c0d186aa830710b40c18062834717140b5419f82261a440cf418382261acc0c182410496364c0d1424b9bea094c51d41a3822621a40d18d870a36235c2aa8f7284832a9c205835515e6236a0c1c22d02261acc08a86f511da223c42a8ded13ae)) (q (ReplayFast.packedGroup 6 0x103c198840880d7087405c888d130201ac4278b171c76193c48380790545025e02a80971325044632a8240812f00f402a801b0b52025c4748ad90221025e359896512f2221400d806b109e217458b8e3b17b636dc327890300f223342bb83d70a8a31cc0e540799b6e252c3df87b3063a1f1a035c7bb06560e8a01ec06b00f200f404b891f0b0a006c0a0861f02b6051456c890d081606bc16081cb104a3b7c162415b80360bbc46c8c3903960f641ed82c5117a3b7c695843e807b01e400d8075007a0f541f583590233072c063cc39199a295203cc06b00f2248c359801b0282031c0a28ad9121a102c37a838b10ba072c3ce8c1a818f01ac03c80c70c4e248c35985a9003610b417788d902b6161c08c89a7069a0fcc34d82f11551056e75e88d908e2248c359886f003622f44a587b1142a1bd420787b70fde1ed43b886230cea19ec31d864f0c1e08641804119867611c43138587173e269c08b819d020a1a6c34f881b155208441e383fd1861031e491891f040e063c48f407980f211c406383751bd629d2063ce7514e901e608c80790396006c063815b12160fa421788d482b7006c0ad828916d21a447018c9317a20454468415b8d7e10140bb815b065a10e43d989d70e9e05820bbc42f0035046603c81cb080a10b416f83f70232380c5cf869108c22da4063832708721ecc54389d71c762674478864d0c4a08ac2fa407987a605dc17f88d100f223520bbc3d10036031c0e8819905c6241c32481771aba235c56c88f48333006c063832708821ec43d98a1513ae066456c81db03ce0b0449c41db8d662adc74e86f48333031c19384410f6e1fbc3d989d71c76267447886251dbd031e00d8141077205140cc88f080d7006c0ed81cb00d6031c01e83eb06b201542dd8902818f006c03581db03961014063805509ee33fc498834b0327064c55544f7818e076c0e58405003613dc02a8993119a0fa40e2890289ef1afc02a8bd11326263c3d984ed93ae1d3a0edc1db07aa02620edc1db00d60f4402a890286ff0bfc1bf41db89ee076c063801b03a233fc02a89931262102c21d87b1142a37bc49841db818e006c0ed80551326246c4c783d30e8e074446641db83b613b427bc09907a6015446644ed80362da402a899311d205dc4c741db8d46076a063c01b0282051406344cd91a610be35f8405085d12ee20282351e52269211dc23b155628046b4449f8292127c09889af0976233a24fc149121a24cc24f88be89830f6c4674149828210b41da8e73029106be37e8c1b0d7e272c3cb87b110ae1bdc0d78b4882af24340ab8934897707440748a4081eb1a5c36286c701e912e61178b1c81af2d847b180dd01ae2552259c0551319127e2cc80e9194a245461f447984320dca232c327046a12f221bc11b020e2082169c23304420b4a217ca230fad109e36588a88827157427b8bea862b2f44469420383a2080a165c3b5156e08d476c8843062a0b2c50a8dd4880f08f41164403846a00fa1f8c40d081e0ed455b8235109e0b2c3dd8791088212ac1bd431d93620c7204fc3a7068a1acc3d88c2f013d0c761da831c80ef29cc03b43b389f222fa1d3c3b503a203a45b0409f868a10141da86b30f621ecc1828a151362275c1e08bb513be2c5c55981b10a96037c04f438b88161acc37a885d0f762cac21d832703a20dfe47983d71179056e0ad88b886bb30e446c4359885a0ebc1bf433b8d961b340a3858318650cae1da87bb0f221f2463c831d89561d8c06f8dac8633015447441db80aa24c2063c3b905de031c47441c9992e07240ed83190f0e272c50a884116662e1a18cc405112a25d44c483b51ba2101c16087b0860f03a447142d185a20bb61da81d101d23dc20eac01b076a07541da82ed1272102c1a18a5f1db90bb61da86a306b63b8448583d711aa03a4116837307fa2b443c342e5880a0b5e1eb81ca85a70ed4207840d1ba10b2e55b8325109e1c5c3c884aa847b089411c8235076a0744074843b0f6626c44eb836d162e36443df834904790b263598d8e850f2c5c764898a84db24d474e84f884c70ed45274251996631847a74241897a1de4195884f0f7e36ea116c3b503a203a455e843a83fb161c51b85190f16041422c41ed921a24740f2c40b0262358a0f0c1d11171069e08c8ded1c0505de3248eed1295044649880fb881613e204cc055123500fe32b8a9e806715ec73c402382022a1200dc01b0046248445a809901f600cc21680630b0a04444f9882102ee23bc449821903c2266c01f8235121224dc20589a307b2072c2d48985112225c46438a5510ba0cc418e87bb04da069a0bbc9211602089c2388367121103ee0198219004622d404c8893133e03ec477817703c311c43158aa9100a346207dc0330432008c45a801b124210b4031809911262c0411380fb08e224240d68a631c9103ee00d80231242267c04c842d116a018c4c2889112e215542c38bdb01f6234a061c115133d00ce00d8023124200cc49b89a3018607560e5849f1639030e061801b0046248401989371346102c76e89b70f6a26947b54033804622d404c842d00c6030c2c289f3006604440338821007e266c3158ac6807f008c45a80670132006c490842d00c616144f98111104209fc01f838b0ad500fe0f6893c8067008c45a80990036248421680630186) (ReplayFast.packedGroup 6 0x1e6000807d013200cc2388893003601e405c89091c92096c1238219104208b428081fd11a502e603c800100360ed40e2899e80f3000403e8099006611c405c8079121223bc1278e48818700044cf809900fa1acc449801b06a6014406188ef077230c2019c69b0bc200cc4d34079800202e448482e511a6267c4c2889112e2006c195884f162e2f6c25f80788173000403e809908e226144488971003602e442787bb0f220cac477862b01aa234c2c38b9f134e035e5a2869b152d035600d83b500022614448897103a203a42208b81064a0b4a061c40503960d6c000899f013201f4449801b01860f4c48488d303a2014447783b9063e1104063c7b30f6e275c3f786510dba15544d3869b0a0229c45168aa88173000471d899e80a311c431582530c163464347869500a10266000899b133e0b24000801b12e222444c2899b133e026449080a1121210140e583d711a602e4000801b12e222444c2815b11a502e6000892113362614448897100362c04195884f017102861f882ca813300044cd80a11212026400d80c703960fa426640c78002028409940c3880a1272050c001133e2adc42787bb013201f4449801b01423ccc21d88ef03a2069c46940a18002267c55b884f0f76026400d84050396045418f820308810266000801b0772030a03ec00100f901c6206840f03be0282034c1310a7a166411d40518bc63c4201ec627004900be3c5851908da2a2a012c471091a121c05b8069005e00b468c4001807a009400d814100a20a240a280c701ae02640f680d501c2077c621853d0b3207940e58251126a24b41ec83db11ea127c45f8235081e10340748b77097a0dcc052878f00ae1ccc39087fd000201c43a8859502f20652070c933132a102c09880e1118e210206ac62d01a9038676e89bf046a03a448283ef119d035e00d814100a2051401e83d50396310c00d8025007a0fb463383d503960fac0638933120a0c9c5c740c795b2014601e80c700a2189c06ac6af013f1bac376834c80a3014406b80e101aa00f400d809f11da310c7708f270395027e00d806b07b20f6c04f4051818e035c070801b03be0354282803d11b2247c48b8913188614f42cc81cb07b60b1445e822b063e11043d987b50f6e1ee454387490fde1ff40288595094e18943268c6d104617d2070c03d004a006c4758995123a08bc75d8c45097a13040e540d781aa00f41ea83eb0231035601e802500360ee417788eb07d6077c46b832718b1031e0128319018e026621680c50131031e01284b300360ee401e83d500d502866b080e9012e213c11c82250f761e443b08dd10b66028453d40979ac203a45f6406b9886072a01ec025085a1c24680803d0c5a009421687090d5d00f600d806b004a006c01e8097039603541ae83e9018d03562028c671929025e757809703120f4c1bf8923123e236475e822b1da9025e757842d0e12319c04b83d114a6035421d87b10f6628544eb82bb03b634f448340d588163a7406a8938812f3abc49180d5123d00f62168f7506b1009601286fd1a02009437e801b007a0ed404b858501ae18b456c86a70d221a3451a851913720374230863b01c2072c55386bf035e24d430f80ee81c30ed41b28157081630aa06bc097004a006c01e83b501c2072c06383ef107a078406b40e1876a0f641ed814f013f255419684bd072e3b844684097804a00f402a801b076a10b44c784011dc2233448183a716d9009601e8365085a025c012809f01c218b41f983f5049e161c554869b134d0386070842d012e00f41b28025013e225c56c89390816006c07d82d107f503ee238862d0b0e1fb45cf8839134e041422e40e18d66025c04f812d1086285437a803d0d66025c04f812d10862854631884f0f221eec0128ad90c5a006c205840d10e624a40b080e1049e27d4554869b0bc2269c2bd8c64813f027c4ce803d004a075411a890b044a08e456c8939081625d44c4801b076a0b440e481ca813f009456c8289003600f404f8aa7059209b204fc111076a027c0e280fa82231acc631898109da215207dc0e107ae0ecc176822d126a24a4439823c81c303ec47a409f88163a7449688731252056c1f888bf07ae23d2012c09f0c4e025c01e8365085a009447880e10b0e269c1a6869b1552044417883f28223161c4d386910d3e11c45cf80dd112e0f5c4858da707fa0442070c32d08e2006c46a894b097a1edc10c86230fde0384307411188e2189c2c38b9f134e051c08b819d020a1a6c1e38cad04222aa2012c097013e04b44218a1514f210140e583bd007a025c00d809f08e204b442786b310862854631811111c2219c3b087910f760ed4207840d02c2235c1eb88b903a203a4220837306da0cc41a4821318f21ccc012821f0ea221da0b0c627076a0d9421682df064e0fec220858706f6269c255869b04322aa2088c7bb00360ed408883a31882252c0e58161065621ac1eb886282c323141eb88fa825b2c5c5ed863b0aaa0d32088c365085a0b7c71d822707f6213c0c18b9e81732c5c6c88110813f006c01e806b80d62674478822f065a311425e81cb11aa0f5c096406b80361acc03581cb080a027c6c788ec813f02e46208981013d01ae1da806b11ca219c47088ed02b622e41eb88d707e207120adc6b30e9e213c3c887bb076a074420384410866))) (q (q (ReplayFast.packedGroup 6 0x76a0efc1df118506ae7358cf511bd062e1e988c281ff249c6138d031cd6237a03bc0770316256a03bc0ff12be1acc03b8957022621f46c3824b11f2237c32883230c4638120c5c0ff12be062c493807712ae044c43e8d3d0c92210c0f089d10d5a18742eb8ea919f637b446f418b81fe257c03b8957022621f43518cf70c06086456940ff80ee255c089818b00c501de03181ab12be03fc03b8d4a835703fc0d5807714e906ae748895882170cbc18d8a3e81ff14144ad81a111be03fc4af8cef144a042669e828b1c6503fe28281a111be256c0318d4b03562044543810907d623e203bc4f50d261a3c2d48d010c4e30144af807706ee092c12c88df11f2188c65e874c80ef037408580ff021e230c40e857304922f6c305884908c201da0f0c6910d262c5c424880702260ddc28e821908c211c42f9895a83bf04543ec81db909235820eac7c10fa107262cc85348363189470241af86961e943ce8385077e09ac15a419d88320f040d886f6825b0d144f340b98c522f8204fc6fd0189000e4ae81c912b6069c01b8003013e0404086881d048e0fea04fc1c912b602e40e840038392256c05c81d1013e07244ad80b9000606bc3028601033a1a9a04fc1c912b602e40d38037013e0404086881d048e0fec37e8002813f03740d38911043202e46f28373136e21240e4895b013e04b44af41d188b600f20e4c0b911be069c488803701ba08642f3826104ca0bc40e48063035e257c31281d0835f16a42c28c05035e1bc20e8c6b30c921d3c5a08bf51091072648880dd1bca04741b983ef136e257c068c8491a7902e610c80b90486256c068895d00ea034e677895e81a3256403180b9047e23e4121895b034e244406e8219015e114205cc1a7006e2074066810101a202e436c895d0d460e841528acc817300dc40e8105034e244406e821906e626dc42480b912be0fec1278d3d12b502e64ae8037103a034c17883d9127603740d3891104320dcc3c88105118618b405c8735020222946028ad9038b309c49340d381ba069c488821906e61e4401b881d020a230c0698267134e02e62c280b8832b1a8c4938131032906be3468d4b00c506ae3518ea9124d069e10c81a7006e041c40e8249048a23e446f8cbd12b619343128ed2814321343fe80a0834f041c565419d8d22161428c40fb864603ea0ccc58513721a5c28c419593a2272c31182750e75063e1a18bba83071bcc37c82f9184502e64ac8063114a074c40080b882f3006c48486ff11f105de0db813c82c3033428e415b8d3a0d7c59684a882af19744e3414f956627844ef4149899e19a2099c7eb0fce1e743e683890d0e186a06bc0d7137d04ae369867f18b904662a885a681fb155407e411581d6360a088c343068a2492084c62317b103f61a28bae81f71894115829681df06ac76b40e192e222444c28c0b095e28fa06bc1310f11035675b8908818f0ebc1ac8936818715bc78040998d6e03f203ecc630d66262203cc35112ed01de3ec850e80d708cc1b94033801e001c415401b800201ac49b8071006624241f589210686102c00d83af07b2072c55589cb0f620fbc18a403380fa000404c899b08e201ac49b840b00360ebc03880330afe1d9c2c2858f179e10d45928c67043223bc21d87b50ee20eb2019c07d000202644cd847100d624dc20580710186265c01989a70a4201e427f80dd12422f3c6d380768187000403589370816006c1d780688133000403c892100d624dc205801b018e0bb44694079800201ac49b807107aa072c1a583ed11a6102c00d83af162901ae000809900fa01c403c890907d6006c0a080c30292265c1ec806a80f3000403c892100360504038807d0132030c0a482df132e077c29e85991886072c1ed88d301d211ec31580e903be11c44bd87b50f721d243fe81590b7a116c716407980360504000807100fa026406183ed00f2234a061c4710b0a00cc4d385210d3e1a4428084ff179e183401b8821041e31a204cc0010132234c4cd80c31242031e00d83b500e200041ed83ef039612ec48440c3800201c404c812a81731554050c53d141501e6000899700e201e400d81d100e2000470783d5087a31c40e54099800201c400d81d11336026449083b501d211945b08b6d12110266038801b03a2000403c83d51c4a072a03cc327021101c6000801b00f2265c038809880ef39c447740718002267c00d8079132e030c49082630186000403e807108e2267c00d8079132e077c35984050396028446983d7121201dc477862b0a7a16644228555134e035c2904077803600044cf8079132e248405c82630292077c4c2889112e20eec1138076818701f40388001133e01e44cb889300360d4c02888ef0772031c52740a1800201e44cb899f0172006a038c01b000201e44cb899f1336030c49082630002006c4b88891130a267c06189210142242403c89970292101403882d711a5030e06a80c30002242403c8997133e1acc1e883e90396234c6c987ca8187000406a8909133e006c03c8997080a072c1eb80c281ab00044cf8079132e2adc4218a1500f6031e000801b133e01e44cb840503960f4c061c8d3017314f46ab4099926e0ebc0f2407980fa000404c8471006601e449080b91212096472440b98036000403c8921018624dc1d7807d0132267c19380c71655) (ReplayFast.packedGroup 6 0xeac02a865106860394594836a81cb22c41d580550ca20d0c10c8b17109e1e441b68b8d01ba06e44c6406f932e0154482865100de23ac5948bc080df05fc205890502fe256412e899500aa1acc3288b1710862854379859f109e1e043c88849083610741a180fb06e20bb402a865112fa222427a80f901ca1e0c57d85df12a20ca403782ea81f70864314837909b2116c07d42ed817a263212ec23519de01520bfc90500aa1acc3288d94821f1c9442140fb80ce385c41d405d8e3a0dc200cc2ef11620064009805d11d63d7c02a86d11c3a2b8c225870880bb0bb402a862305e1006617788b104ba176400c817f06aa050c0878cf712661a4c356805d0c5a1aac0b588eb038211344ac8ebb01f5097612e899500aa0bfe10c8cee84bb0bbc45880550bce094c12e8cb511d6006417f893300c60f240a18307882a0c0635986230ca20c8c60742ff8d4604dc18542ef85de263400d895907ba241402a83df119e1acc32881f98ae607e408a42f58d463502177c2ef132a006c4ac82f502da0f7448242f580aa192400d89590d6622244be83c907ba289458b8b550286241419483171086088c4e88a151ab61bd472a86f304f606d443c42f187ba241432883231a1e0152177c141011f116c047803c80ab0154176c01b12b101564cc89cf00aa265a172c65b164901e603c821e85c71bb4227404b8d221a7c0f581fb0846012a103c323040d0b5e22482bb02720e6a0d1c139008d01560d1898d00aa068c4cc8959131a0b5c4ca83e5120a13d41e781430bae08b44018e6885af29a44ac42cb88de35120d1c9990036393c0d1833505961aac35780f512862e8a165c99505962b8c47542d3886204b2165c01b12b20f3c0a183e5120a0d14165864d16050b2e52983a91265068e00d895907ca241452989330346265416588eb05a318b453342cb8752346a0c3c1871021029613a83a906860e2477c81b3167e3bec17c80a51df9078607481e0800f001c301403b800e00ea0adc00702b501460038050833f001c0cf42c9800e117a162c007085507ae00381ea8583001c78842bb800e246215ac0070d9d0a960038e508547001c697423b800e32b204dc007110d02460038aa08117001c22e404d800e22b2025c007110501260038a62808f001c04d40338b3a327c2dc401181d234fa007c0e9137d001e00388930c5a012c0238091011613c4026848e800f004400780070036207402580190b32224c01987f501160134023827500921bfc416883b1b62189c42c87ff00b31f346ad4049800e004400787f5006609d402c889300960064026804700920a8c40d8a5904750a8e0038011001e1fd4019827511260ea415186af0c3a189c3ff8ea903db08bc0f642a38066001c008800f0fea09d402c889300960064026823b905600f4098853d102e1ffa07dc34b07fe273202cc0910096022c2788893009a011c003883b0c4e0162025c011000e003c152804b1a8e224a025c04b000e004400787f5047603ec3ff423b9126012c3818d0081f700cc008800f000e01240238a5d10560ec407d4093826209d440b4091800e024c04888691126022c02680470c5a20ea049c09110d2224c00d8d4710f902460088007001e0a9415180331126024c048808b008e00440038049001e09d415d886114ba0064313888f1ab6204c2cc8857047636c415a42bb912600cc1d880fb0c4e223a15acb13079e225a151c04d0066011c00380490546223c07d83a9076221c44308a5914fd03ee01982751ab620643ba879d012602440458011000e003c07d8eab0fe20f2c58942a3809a011c237848c851f09642f08f04814f077405340ed81da1cb2019c875051e00ca0b1c6ff0d5500ce43a804b00660a4c449407b8d7e1292025c011001e001c1524033912e006c43e82b510ea0044003800f05761a7c4498033009620d47488e991115012e43e88750092012c1cd83fd05461ae40088007001e3a6400c8aef10aa275c0b1403390fa21d4024804b07360ff415188710d720044003800f01ba3a6400c8aef00f621740198791052a277a03dc011000e003c748807b1e42205215dccc710e90ad643a800705ea331a151c87501260244045804b0022001c024800f16260d6c15183a508420a9600d881c854721d4147c6a3112509b635c8ec6817b116c05e412b909a202c09542658fba2e2a131ca6700c5060e0c1867484c31adc209425198d61f646d441db83b60daa02dc05b1acd092e10c865884830d141e1423d864608a211dc6bf148506e63138d1883632404664406192be1acc1448365064619440dc806119fe06c44ad41b992be194435986d5109e1e441138b8902da054e4938cff12b5037e06f81b881df18ac60340a38d7e0af439e401f826203c41a187d50fbe272c3c887231d720e241b7815502a603bc17e828f003e028c02b422d868a3212115c2750c46185a10fc6bf07822c240b781710b7d01ee03d8cb710a902f656c80bc843b39940988306842712b400b800d002a116422e851882fb09a450a817c8423189c108869b0bc225844d3421188e22bdc554865b00062584290420f8cca19745524207844e0a5a101c5a90e12018c0628a5103a107f60748e1483db20641a187910f3a1dd45c183891cbe0a6a0f3c36b06e60d140748c5a83cb175c3108e2318ed07864df81db936e)) (q (ReplayFast.packedGroup 6 0x47609986950dca0472099c6c70d2a2f3c09984da82ab296c6e58920826711bc306411d8c4e182207ac6c50d8e11dc34a811d0c4e136c2c580f4823b181c37180f48153062408e408f802e2a6a043c3e900f902163ba872300a605540ac812701522dec1d0407d803623e2038c071130901d60f7804680e301d44bc83271312135c269807d00e215943598539149901f6196861d0c4e0cac4c04075930a01d448b807d1156020c4c0808503321ab2042c327131201d448b807d1156044c26b86910a361acc6d885551685020e08984711bd6001a03ec98500ea245c24b84950926021c0428083028201f40478cce80fb04cc29e832709ae1354197892d026201f429a432f930a2b340ccc61d065504ce0998071864e26140c8807082670c9c4c4813313020cb430e8198865b1abc4c24133930a0cb419384d514a62944099892c865b0cb430f8980865b188c4c28a5111c90cae193898903331354269819880e301c44a9432780ea245c00d83e112a50c960ff82ec830733440c1401f8756007a10ec365043904ae324812a833b1afc0ce40d78756035a18fc0431eb907f61d581fc863b0eac214431b8b521c1218cc5a90b210c562d484f0861716a42d240198ba20062179c5cf00310bc62e6801885df172400c42ed8ba60062100c201003107be0f7801885cf15f400c42dd8af600620ffc1ff0031098e2e1801884bb171c00c422b89de0062112c5c10031086e2d180188407160c00c41f58b1200620f6c4e9003107962c3801883b307d400c41af8b0a00620c8c7030031063637e8018817b1c0400c40af8cb62bda031cb6f0d521bf4031407d93fe01f203ac18d00ea260426a8b751022204c54388571cd223fc26b8db107ca262203ac075130a0d9405788ab076e0ed41d588e512a624b46e68703052a0062057c18d00ea261405788e507520642057c9850c5202f405a898880eb261403a80af035e23940ec89810c52006c4a980bd89ae13546cc80191b62216c3f480bd096a25e20ecc07509aa134c2eb86490c3e203a0e4c2e713c506be03a898509ae13546d8885510b22a1c3e68623163618644c08275032329d4351892c815f01d445580af035e00644c281c9032225e20e4c8ab0a7a135c26a845b007a26042978b74835f00644c284d709aa2b644968db10a7a04c442d87e90391064626b84d30a7e06420ccc6490bae203a0c8c5651bf502be05789850e060632057c985031a294c4968343015d04ce47282750c32204c03ec85700f902be6a388ab0262135c26a88e504ea04cc1c485370f321a143e6822a80eb26144c484d500ea02d4472819104c6187431389810bae079411780af0c9a206447f879107b22c744a04191930a262403a80b511ca135437e8a53125a09d40c8861d0c4e18640f6898083232614533818d8036254a03ac985131222ac03a8a6b130a1bf426a861d0c5a189c47289810bae079411780af0c76193440c881111fe1e4454383d90be22504230834503320dbc078897880eb01d429e8018816b18b4535826280231d140084075931202d400c898509ae006c4a983cf1d322504496847f04ea01d447240b5931216a40c687f7142a02d20c6c989195606440c6834503960f6c1e788c903b2254a0c8c787142a26242d480b580c6318c1e780b4831b135c26985b71956064446483e7031906460c8836c831b16a403140c58ee6081a05ac6bf128102be26a861280c7006c00c895d018a018c101895a80c703144af801900c602bc01a80c512be257432486b30032018c05788a511be03fc56c8927003221ec4a9861f0b3201a469d8d15083602d207fc23519dd031600c895d00c603140c681cb035e229407f821112b60fbc47c816d15b2237a0d7c8c3114a02bc0748345140d06361ed88c31b5e018c452801912ba02bc062821112b605b446f853d01d2074c06b815f95b2249a07cc6a301fd039620a81ae809311c402440e38026002c08e40198032097202ac55517ad00d63248625045e0a1a00cc01b12b2006417789468033015400c80e3006a23ac35c83451a0e265407289b710921b5c36a85550c760d344cb40e5806a23ac02a80e3163a08644ef80dd0d720d146838995003206e44cb406f9b5a1d8c07c8754803300644a3898d00de00141e589588033265c4c6800512b2015435c80e300de0b7c00c891d068a2eec67c405d97360172071c9970032247401a88eb075224cc35180e500aa006448e8035190623aa01ac03500c6015403780e30432093c677899481c701bc19c89971c3a00d205cc1eb0502057c54c403593920bb4467805505e2251c14489691112086c48e80351086213c17989d10f22105420b89df163a24cc07980e3017226541128f5d1ab502e67798996806b015417688cf05e2251c037801b12b20ce455989b50f7e15d46db8d3d0c762654127818d0832105c66f809d132e02e43148d9f006a055c16e418d868a1ae4628885d0f221e944ef818d07810bce35c8d9285e3006c4ac82ef879601ba176c06f00360f8c4ac40d1936e0342175c11306ed0b7616e82f280df01bc12ec91d043700644cb41d584360a74029871682ff12c423481d509cd03ee3158b50804f07ec013406f932e01bc49986a301ca097448240e594ea2652037c34300aa2414328806f11620eac4cb80e5132a2ca44f340e59162) (q (ReplayFast.packedGroup 6 0x3fc49040db91de075406d810384a6266c10c8cef1505036e0ea835311de033c0f582ab01b60ddc1ba8511005a047c19d80cd1532019402340db83aa0f841a988ef03d6004c0058d410d1e085c1ee837707920f7c08f80db05b2025409e8a9881b7081400980cf11de0754155863701b62a74032804c81b72424347899f019e23bc15582ad03d60de4448813d034a120c306899b055e2e8c19483170aaa05641748e26819f075418981eb11de0ce415d8337067a2424067810304fe0a9c15082a907c2248461e899b05ae06ec410856102761a3c3488ab1069a2f3c0c280db07ce04820ddc42505ae000423a80ef01f6116c2458661179e1a3c34d831504360e7c17381bb0aa5040e47781eb019e0aec212833912120c4c19d839b037e06ec1f08921187a266c31582d700023b6c696869115622f3c3778552819f267c15d842506720c4c45a86b306f60e6c15082a90206033c4cd4103944a267a067c425153a24244cf865105ae0e7c347834d01f6182c4c8882108c214ec27a81f911a60f3408181cb1242033c136437b933e0ce4484865105761094189813b0376116c157827f05420e441cc8821188e266c72280ef09c219e441389d7098e19a4653826d03950abe09d899f144a266c76d862b05ae0abc696805f0d1e2ac4410860b17ee11bc31b866886eb10dc67b436d9306214c01b817a8637109402682bb17710b5e34e80fb130500e601c816a83d723bc02581d4802b198432d8014834705d40b7822882e73a4446a4137868a2a5205cc1ff02d5012e56c804b03e602e40868be68173012c14480b9026e05cc4908edb1336175c4c884f503d637cc11f89091cd2200c0d18421045a072a0d1c289017204dc0b989211db6266c025899103d637cc11f89091cd2200c13484f5153a068c0938309149107ae025806703e605aa025c289017204dc0b989211db6266c2eb821911a607ac0e5804b132213d407b8bb7045a1e1a025c289017204dc0b98921068a3b6c4cd8505009603741b6823f152a2422025c0b9026e3b6c4cd828902e624845f381ff00962c84410823f0b32242435f8d7f1cd1068e03381ff034507ae05c81371db6266c10c83cf19de267a09bc137153207ac26442c583221aaa0d1c0b902d600dc09b821905ae02f40c8899f104233bc121899a817302e40d1831b089e0b1402643598b320afa18dc0b9057604e4221839b054e24f205cc35901710b5e1ba844e858b019c0d181fb067a2cd4155839302d1068e16b826b04fe0a040d181eb08b60c6c0c880bd06da37cc4cf88d30ae6389c4cd8067058a0e640b4431b85ae09fc14081a303d6166418d83e10dfe2484011836d1be60c2446984b70faa019c6b7817c86370b5c14081eb0636019c70e8375927a0aea0d1c1eb004e068c0b242d785ae019c155436d804626420c3c1871ab50d763158d188117140404541e38a0211cc04540ab8156078c2dc418b9bba0f240c54359866e07aa07dc25501f502ae05585b886ab0f541f0893a850f246c44f88d909a2247a055c0ab0b6d099632b828683df07bc227412b876e14fc2b280f1045e1924095826516fd0d461db8d16850f08d4143434d8c562aa21a4c1af0de10c1e24784c309190bbe24082ec85971bcc339859309c20bba0aac0af059624c40aa8903069223a41e4894507c20c1c4c9434995c62642165c9910036255c1658b4f02aa240c6e688e9064618741f0874d13250cee212813b073507d60fa86f08597006c4ab82cb07c2264a165c98f02aa240c32686b30596251413688431092285440385d70c3e33bc68786f30bda342411b83290b3205fa19ac64d0646189468742cb80360f244ab417182e205d41994249837e0bc20aac01b07ba255a08ec1ef0167080402340af8036255a047c53d01ad00ee0598046802f13fc16e89a6800b11c40578b2f00290006368868d023a005c000800504a618a40318154800b047401d8249000900ee047811d048e001600b8005023a1b1c36286950c4e0b2c30380150075023e08e86c70d8a023c165c017000a1a541654017802e075600d895c80e301c40ea407980e201e2052c0710149007e038801e821701c4085433380e226ea198c07118450cbe03887ac83c701c40f1432d80e217aa195c07106650c9e0388d6a860701c46e842f380e2328212fc071197504a60388128845301c451f421f80e21cca044c0710111066603887c682b301c438b411980e22bea02bc07100ad03d66698990802f005c07a83e1023a086436483e70396264449088d3068a03dc1b88787139604647658f65126d046607a83e112421b240e58345023a08641f388d3132203dc1b8878f0fba1b14363801705120f9404786e70dc2056408c8c5f08460c0c22784b703fd046634686991a5a0e7408c804d088a12dc27582f282b303d41f089210d92072c1a2811d04320f9c469899101ee0dc43c6871f0f0e0c141f289090d8a1b1c00b8289011e001434686990d2a22d403883b7068a22444b8846f0c0e1874191820704520a7c135826f00a60e741fe821e802f005c47741338012004c12f401789b6001434a846f1ce100361a5841504ea0ec452340058d8a1b1c08e86010cc20054006801701ea1d94002881d026631d45b88a708267047434686c70d8a198400680170cc61b7c1b2825f1b962f3a04fc6ff013d) (ReplayFast.packedGroup 6 0x242401880071206004c00d88f914a61abc47a803b0c4e241a01dc61d11ae21ac2eb8ea9103220443ce8775150e08c401d807987c223ca01dc5e712aa0292018c03b120e242c44e801311ae24240188075857201ce13a86490c4a1acc7548e2713a2204c2aa882510ae0b2a01dcd01121100c64848031002b241c313801480632274485800712061594485801311ae24245298ec311e9001e44e80070062242c01d807c80d7196c2ff8c2100b315fc593403b9212294c47a801311ae0f8447983a919d60a12018c89d000e00544848a5311ea004c46b801b11f21acc13a80310a86189c42c8059120d00c635581ff0c4e241c713855505de2e8a00ac6af1211001e44e802b002a242400988d7003623e40c8803111e600ec3528007120e01363598dab0e9d00ee0c88cdd0ada1ab45668deb11ea11c413a8e27120d00c60c886b311ae35c44018b1b120e189c35684711bd500ae0bc890a802b043445d8909003623e47478190802724243168909002605e457140138026242c00a86b308b6166403386490c3e3454270848e802b241c484890b0026166422d81a900ce2e5c481848f08c2159427a853909c2344a009c9090d5e00460c8807c8013002446b8909113a006c47c83cf07ce23dc45d80e900221a8c47a8415075630aa008c62d16dd002648386eb0c7631dc4068791120e278c47a8a531211001647781d50012040c0ea88ef000a002413f81eb116a0f844cf86b306ea264429d84f507be00c2004c8ef03d6033c0ea8005001209fc140826b0026267c1f2826b050209fc0048013133e19b44c88921116a2424008806b07ce24240048991124209fc45a88d301d20f3c0e58015026e1a6c28084ff1336208476d8bcf14350056484892111a622d407482950012264413f828103960b5435f8137133600ec0008009132209fc1408015089a18ac01586f105f61d9a015c001179e056c015403b8d1e1664379885d0f2211e41a6402b8d420e7c2fd81b700760aca00ac00100122644171844f0dd618ac00a868f15ed00566da8edb06be1a841cf85fd0a81004614080bd035e00441f383cf072a0e3c02688d3039603a409b8065133600043788bcf09fe1a842fb85fb0565004e4c886b300261084717899b0796242432886d510862854379862b1b9211c4410850108b6166408e844f134e098c24340138da2264449088b5039638bc4cd801311a603a400a884f0f222edc4ef8219052a0fe431589f502ae005c4738d18802b38bc4cd86b313221b54136863b1212093c3158db4802738bc4cd8991168a24841a2862b1b9211c4410850102ce147c023855503ca385c14a824a8013248445a8009133e14ec078889112e2098400988d307c624242cb865101e204dc13688371092212c11982210fb233cc2b7801503320ccc3e0846b093100562ee80a280271acc0a64009850a24841a288b501e209fc14088910d7e00241fe80110a7e0a540098821018213d42a1885d10aa1e444de874106de155c38a8a7700560462009c0f11b92266c09b8c28801322d41408008802302f40718075089d00264908009009a011c00a80bd03dd002649080f10026266c3158dc90d7e0d1404e80651c2e08641278909002a0dc4100822b0f0e0f9c05f830511a601fc1e08b090942128c0ba816f056e0af4070400583aa033c0f588ef01b62484002899101ea004400483fd0842072c009899b0c560c6a00ac29500f5004e35f8921068a175c6288b6310a9002645a853b09ea00241e581cb07ca267c1f18b7d11a500261ce84f5116a14ec1cd81271c02248444889711212005400480130382155428583e7079e1f543ef88d3039608b43c887610bbe17745db819b032e08cc0398170806335d44694015933e1acc49088b5121213d429d8d7511a619441e681cb026e20dc4cd82190c560ab2009c68d0d220e6c0938921116a00240db8177079e113437881cb0026242409b899b002a196c2a982db09be0c2c18880b28023036c002892103d603d447780cf13060d6c0e582d700be266c155824d026e2422002c0db11de075406781eb116a00c44cf8079000a260c1af839b02ee0b8c239836c800b0e6c09388b5001200140bb40099242113c05e83e70b3214f414a88d302fa0042002c39d0d220e6c0668005055a0aac241851c800b0e6c066801300120e74347811f07ca099c57b86610009047e31583e504cd038e10080bd089d01e64cf892101c601ae49084210396267c14a849110ba1e443d28c290842072c026809d07fa267c448897114da0d14074806b00f1038e21081cb009a02f41f383e511a62424074806505560ac409b899b000218041a4403181b623bc0ea80cf03d6047c01883fd009a10840a480e30402111c11582ec81c72424071856d027905262aa842103962acc5ea884281c7072c5598ae9108500c608f890901c60e7434f8983049a0aac01680310a3904f61f188d281c7248408f89090796072c1a2839b116a1a441f188d301d2038c28e8461027a120c23882ad05fe266a09ec2ab05620864127861d15aa266a071c0e3019a2084126817a824314f4715411f8da20b7c08f899b024210841ad8e7707363804347862b15ee0d342388ca71db605242a04121839604841fe813b9cb209b2090c11f13360e6c090868f0d220d3423881611db5048616b839c823f))))) (q (q (q (ReplayFast.packedGroup 6 0xb3400341ef8cba001a0f5c3ef000d078e19c800683c30b7c19f41dd8cc6001a0edc24d000d075611f8006839f091400341c384ae001a0ddc25b000d06de1eb800683630fa400340d787ba001a02bc0530641008627a80eb06960de406b821d13ee073c0e184110042015a0d2c5e517e1065e07483ab11c505861e8800682ab159c2cc8160818b0f940cb80c5000d03360b480cd02d5012634d8b210091007613a8ea9045e20643c8879d0eea00745c240a582aa246a00ec01d0149066e0d88006832f0f944f480068057275c015418587d6001a09bc323174d02c645a80b100362292058c3e707c20f3c1f28899113e228c003816314ce1a440c281370161061606e8d6d030706bc28d417b84b2001a0bcc28f000d022604482290ef6156c0ba86c3032e1d643ae8305136e09041b98209058505de315824f1c35052631184e509c609a450a8599057e1be437982730d020524198416f8036256a0b3c4150796072a080c34303b503b661381ca814f1944682408d848e001a034c1fd01d23a9a00fc45b15b224e44ba88950322166400f8027116e051409880390a7a05f44c9874516d20c3c2388691009e27b428e403980d2106c20e81310b3214e4561817d13fe1d143fb88570ac6029c1988542804f18b45cb806708de123c18a81fb011a3a1c013401f8c5a26740768993003e019c01c848f060e0c5200fcad9127222dc0a2801f184e050a076cad9020222dc0a280ec820318b45cb806708da123c18a81fb011a04040134161946212da081c5d71355007e2cc8975112a058449c8ac30fca007c4fc810282c31a8c501401f81e2166427a853f00d204c45618343003e2d9c20e8d430fce27fc1b7850d0e2a0cb40ee87ef10ae17a40c140ed8c5a26744ba889515b21abc49c81910a7a309c03481310b32072c20e841b102e05f413b83810e8a1e1c3fb80a7079201cc076830282b7093c00340758c9201d20acc077114905362ee83c48293166c79e413d80e62482018c5df0061047e7778006823b1afc20a8e30823315943694103803624443f189bd0206248c08a81188207006c1e7891081eb0f2c003407380e6006c48840e58c9a02ee1ec80068073123c53f848d017600e2038c62304ea194419183010cea106c20e88251062272c3ba8eeb00e1038e387825e80e701cc2168a5b0d660644071890d0b32150c08e845b10ba215442d8859121e1e744de87e90f9a105407286ad0d1e1a4407a88d9007e040c44f81451ad10476039842d14b61acc0c880e3121a150c22d885510b621644de8a870ffa1f3407286ad0d1e1a4407a88d9023a19247238d5b03e234ea08ec1910b3210b452d8103113e14f46ce8119879a22f2081c8d902822e5c143846109ea159429c850881eb1acc2a188590f9a039442d87fd0fd221544eb89bd08b616641448ea90c4627ec48f868501ea015448d85650a722e445878e810b7101564d3805515ed03d644f803d1586246a072c62d0c4e2364754891e80e7038c48686af0c5a189c46c891f00e6248c07286bf05090396357862d11b2189c48f807312463aa4409885710321e7413a8543079e243c20a8c09071a1bec44f81270b2607fc0b48485003101ce754881310ae1acc2a1807281c72b34316862711b2247c52986a302c6248c32481910d6634ec2a1885510b22a1c3e68e470516356a01fc6490d7210b414485d70c3e00fc3a788431096274450a87ef0dea2ccc022841900f902b61f18006807f187c2eb86490d72100c09d803f144a38bc684886f05fa105420c8223015a00a413d40e183222b8a06fc64d019d036e16888d4819f0f9400340c985fa09ea060c6bf01c900261218008817f0d9473688b48167399445a40a3800a24da050c5ab0ce502762f689c3137d00a63b58158803b0074014829a80fb19d403e867281270d3c064408f97fa19d433982f900fb02b41954079936a2ff2015c5750f7e16d46db8198802b037c18f83470d6900460f185208013178c1a640078056005400880091b0a337403c80070012074c008890b0ada028203cc00900223584485402b805623d4008890b0012001c47983ab00fa01e40f088ba80ff188c5ee407991e600ac47a8007075600ac47a8009000e309c2cb403b84ea2c6c4e98d5a8057005400880091b0a2424351801112160024003803b07be23cc14a86ad16d2189c01588d68077242435180111216002445d856d1212004448586ad16d2187431388d7120e3444677828b1c4d0056484803b002901d6359827d1a7501ae32486b303f100ee01d88d70012001c484853d14a6024c47a403b95c62422018c26f0c2900ae01a8906802709d45d2401180fa01e448486d100560ae401d800701d200240e9808e8013242403e819114a623d4018868d00d6004c008890b00fa001c0a083e1001223ca009c07d12120044485819114a623d4018868d00d6001c1e783e111ee23cc20a8c9d1206004c533406b8022242c484807d0322001c1a483cf120623dc1f08415193a23ca018c07d058a2422009c66100d50046484807d03221abc316862711ae241c0c88074800f24240188011006200ac00389031212004c483856500f618ec2b28a750c4e1a3c30384f50a7231ac2308ce880f71acc6fe4013806200ac359889d000e240c2b2801311ae19243128cec80770f9c45d4031913a) (ReplayFast.packedGroup 6 0x60a020c89510f60a4c439401d8bae0ea41a180e70082007203dc01f000e006c0a088851326390c4ab80a514ce189c529898f126200761d4801c803f001c00f8993016a23a200fc0070036007c4af80b511bd00ae73481871dc60494401827906fa13942718a15064d007e003802b003e1bfc53380cf079e294c0e586bf016a236c20a862711da175c734880313a228541168b750a521bea00fc00711e22b8c003801e80db2b8c478402b80360504039815902260f84478806702d6113457140078da2006c003806d00ee255c488802b03ca04344f9851b0a422a0469889630d22118403d816f035a11dc6fa808b11be01841078209034a0304186866c80f7006c03b89110d66192469e88431092212c4e88a15100e1fbc03d8625070500ae00d807712221acc015895b0c9234f442188491096274450a88070fde2c6c03dc01b00ee244443d85d70c3e1bcc37a8e690ad201d60da807c8057006c01581a911bd00ae00d802b127601dc48886b319fe078c493402b803601dc48886d100c200ac6d286a306b61ab403a820305ba2a9410785e1084e0884289808d011501d61ad86a3003627cc0a381ad02ba207427f819f011a05cc107866d018100ae00d80771222015443d894f0d6600ac3ca881110aa006c03b89110de601d467f892680eb004c296807e80db001c0c886af0c3a07fc3598a5300da121417680190aaa164c7c586f280db07fc0668169027e06fc0de82f10032113c2aa84e106262f6c515867a809b06443578073014a1aac08980b9090637aa003c007009a01d4357862700f605ba026c0070d5e013403640078da2361400381cb1826358405bc3cd00a9001e05b86d11b0a1acc0038073010e19440f888e90646313a0f8c08700960f7c49880551caa15b456d8f72800f02dc3688d8503e20d940258931082a00fc09d8007131d07c605b86b311d201344c78a750d4624c40f1c41509b902de368807b1b09028605b831480f7078c050807a83c715540f181f10ada01520f8c10d03e605ac28d869109061ab2050c6b30ca23a342b681ce80eb1acc32485d70c3e01d42f68803100e285442488290de6028436940758c921acc23081e30da616bc03a41e38aaa15b429081df821a01520e7c0ad00a907161ed8054836318a403141a783ca0152053c3450d72029a0cdc9d700dd05ce141820117ed01762b980f700b900ae4d8802a826b0c8c1138ef681b712e40e5405580aa234a061c0bd06910266045851c800f078c003406f841a02640618db700de066202ac05511aa006c46180db117204d45338a53117e05cc31388d082e709d46ad80df10222754543808718ee01ca09ac05511aa1bfc0d3405580aa04d40cd88d080ab015403980870ca2036c45c83230d66313a09ac05500e6021c06d8335117102ae1db803480ab1acc02a88d101b6211c5aa40558d66006c0b9814101b622e4311886314ea1a3c34886a3117e0ea41a1827504e2066c2cc854306b2189c42e88590fee210c3ce87cd00aa004c03f88cd0a4e04d42b280aa8337006c0cd88c282e7069c0b9819b8c4e064e0c886ae82e7036c0b981d1119905ce06d88b906a2226206dc1a701c205cc46880db0c9218b43598e190a860c4c42a8859150e1f346cb8df71ab505ce31481a701c2066c0c981731199064e0c98e7516d105ce36881728327064c0d3c01b1185064e31481930337299c46a419382b6006c46186b30ca22c5c4218a150de616640c88a50830b2674748898e82f703d40e5417782da03d20b0c08d0335041e0438072803b188400e40c18bca07c431c408781ae006c04380c102b2041c4ab410f8c4e2d42083c1850362077c4af4087830a035c083817b003603040ac895f02de043c2b68086821f14f403a410782c2035c0e5810f003603040ac81cb020e0d4c0e181c4820f05640e580f9020e0dda087c01b01820d5c17580d712be056407c810f16d2237a087c10f009a05ba087c28903a1041e08d810705690046008851a81a713d434540c18182006c06b81610396034c0e1892719d6042657188de81a7294c060c2310036034c0c8818d00ee05644af80c1124e349c4618109156a21243ec811482131a8c1a98191031a02bc0bb81070236042411d86a1042a31a2060c18d0322257c35980d306f210540e1810f032602bc083811b034e20743a7835702de178c060885d18a1064e55a8087810e230a087c19106f2070c20a834b021e0562069c1910036064c10c817b01a605ba0c9c1930322073c67b821902f605bc00d80d38322063406941cf8322006c0e1c1ab02b1064e0c88cf700360564493834b082a064a084c69f0212073c04581c306ed073e34f81cf06ed042627f869f03220b0428b81cf033605bc0b081cb047e006c34f815903560bd408488de847f1ae4324869f047e1b5463489a1108508fe0e781910d721b54427801b0d3e1a6c0608926842f085c30441778322006c4ab819100361a5c5b488df02ee18d41198aa5002e199a119c4cb099e14620bbc01b02b21a640bb816f0212249c67a8ceb046305840e54109988e042467741778d2a2832003c177000d059e0b3800684433bd4003413385be04ca107c20f000d06960d2800682af055c003419f833e001a10dc367000d085e480800684130a8c003420585be32f2100c2c7000d07ee167800683e3)) (q (ReplayFast.packedGroup 6 0x564043807111be2b645718927031a257c32886b303f201b40c5407182b2021c4a7887b02d206344af816d00e2054a0b4c623010e08140ac8a53124e031c13a8c0d12b6189c5ad845b032a1db44128297053a08640278ab10cee123a0b1c74d12bd05860c4831882470624091405583d2015208bc11700a905760fb805482ab163c02a414787da0152082c10500a905062c68054827f060402a40218a760082038c3b100e101061d480408277006c0f3413786f20872034c3ab00d1049629c8154801f0eac007411f8c4a04da08ec08d042d0466366850281ff0edc07f41158d4606c2009c3a90025044e04582a4815b178405640ef84aa03ba063c0c7022503ae04380ea822706ac4ae410d8c4624dc4c8813d01ee0432088c9b1033504361a18ecb044e0c8c7674103800e266a07fc0e91dfd03ce09e89371cca26fa075c01b01ae257206fc6511d410326026899e8183007c09e40b5938a0152056c1ef044102862c08054813f11d408f40918bae024204ac0eb01d2246a047c3bf07820adc0d1403f92720e1c4784029804e23bc043803f11d20f841e488f10396001c35c886708b600f44768b551c5e2894111806d0276032417e8329083200a2036c41502750186238801702c100fe4778087007e23c4328801b11be0f7c1e48055039615cc35c86db10921f640038115113500fe1f080278036237a003c03f003605040478007004e00fc030806d039602540c680cf00361aac35189270392042204ac5d71cd2200c048c4f5045901b601f8061031a001c013801b077a039405d8091101a1e440368073079e0f6c02a80f704162b8c5298db280db006c0a0806c8123365c11a835500e50186013801b000e00fc03086bf0396024403986bb0d7a02ec30f8e69030e30f4092880300860c5c19484e304d2274450a8b7502a2126c5108327036614e4587409182820f3c0ac406180360504030808f80e601b61f0815880c3150c42a89bd150e39a425b805d83d6015201fc027000e006c0308073007e017435986490232210c424884b13a2285440387ef0bae187c7348b1b008a1bcc37a86730cea16742b484e506550176003802700ba0184039818702da30f413588f1062618b453e405d8036257c0bd8007004e00fc03080730d7e0d1450c403f800e009c0308073003601b401f895f01ea072c02e88f1045e0d1435f85d71e1603dc27a8d4d176d017600d803f01c2257a01fc06d000e009c0308073011e03d40e5803f032203d40e58345004e19244da8843060a28540ce8b3310961fbc3578007039e1874324801b00ba08bc433807c811f001c013806d00c201cc00d887b1a7a210c42587ef0122285401386490d66001c00d85d70c3e1bcc37a84f5045a16840474091804e34f44278791000e006c1a189e311be18b4033809f043207540ed8371012203dc04a80cc813f38741898a2480db009c036800700c203fc039409583b20152036c01b12be0644013864d0d561a8c03640618036050404381590c9a01840ff819114a60254036c93913aa01b204ac1910d5e187404383c91a22072c18989b30275020e170859d0ce1018604385e70a0a3a440d0816d11e101361f38054804f001c282801b004e05bc313804d1a02361453a8aff0d221a8c22d806111be1364033848f04c60974112822b0992033409f8967103a02542a98a1f148a078410740618036249c0038505009a257c35980771222018426e8da5082a063c49d807f836e0152037c787108601ba026c62700ee2444018c09f0d5d009e003802703221abc571861d0c4e23b4018899d14a624d413a83e1079e01cc7308111018900c60c886af0c4e2b8c476861d0d6600c403984f50f3603d405681cb00aa0d1455a80f70ae62eec421884f17d6274450a87910de62edc292828d0c3100c63cd8086804f001c0188073010e013453a86270d46116c1ef8a67004e01542b38e91127223c429c859904ea0c8c31182bf0eda1fdc41285b70cea138431d848f1562013c10c8298809b021c28281a111da01341f0899c809b0c8c3598651189d00c60038031009a058c7bb404d800e00c44b6888d0d4624d402681cb016e01ee2cc8539096e05540eb87d50fb2071c50a87fb0a862c7c2b1841b066101363518935000e141435f8185082a137405a88ec806329d431386a308b6299c0138031127223c42cc82750752188c08e82bf03961f5425b80b6806315943598c6b09ea14e42cc87d9149a2f14284401f87be015200ec59700a9001e00d8141000e007c03d801d00e6056402683e10062020c4ce40318282006c0ac808706460f240e586bf1c81007603d801f000e0074018807f133a11c453a862700922834348845b0d5e08cc243848d0142064203fc6ff14ce294c30e862706ca0a2449a8e61019e010613a82070ede26c45e040318036257c108816e803b006c0038141003e01ec00e80410bce0a24757822f0062257c4938a53031a05b403f80a5817624ea03fc5990bae1afc1a285430206217442a84f30f222a1c2f88461176e037428e40318bce007c1448eaf045e01ec003807f12ea24e4529819102da166407a81cb015a1afc1a280550a86040c42e885510b213ec27e8791150e1f345db8c7718fa00c4079864b066501fe11781630d22037c6cb8803101a28543c8817703961afc5db854301ba) (ReplayFast.packedGroup 6 0xc03b8079009a030400d800301c2003447883230036000c0c8864d14a600fa03bc01b0006007c03b4079803603240014077801a04f411a801b000619346cb8803142a150c35f801c80eb38fc0e54019803204e42d34071822e2082009c0130f321f34754404780aa011a035c39d1c260e6a032c0671af6132202dc0b1116d00c600d800380062572006c99b00ca00344ce805b133605bc01880518d460b12018c99b00d624d40328051123e001c0388031116501ae49a816f00ca014448f899b02ce001c4598131032d004e098801280cb01d4476806b00a2247c4cd83b700c901ae035807580ea2b644cd406b80d6014448f8bc302de01ac028891f001a267405380b7129101d603a800d133a1acc0358dab00e101d649a806b020622cc03a81a700a2247c00d895b075601c44278791137e03744cd8191039a1aaa03ac051123e040c459806b126a0eac1a1898f171a26dc4248071801a38ec4ce406b839e05ba006c16f001a1bfc4cd400d801a2b8c4cd400d933601ac47680cf0646040c4598051123e2f0c1e789491d5e0032035ca531269019600388b280a301444cd404782ba011a02dc007024222ca028c08700b62674028895b0792007c4a48007116604840c88a5300da24d202dc05107c2256a028c42d02dd013e003899e8017002c6d18e5d00b500ee4df8eff014500c64278791001d000e0278003006202bc01d85210a3a13fc552806b028100ee01d895b006211c4057404f800e013c01d895b00620744057404f800e00ec4ad800300a2244401880af0c522b3449386d90686013c427879106d608640dc404f806202bc027895f0076256c2f0862900ca000c36e855515c1019631d865102b61822001c0030076256c01880af00e202846ac4003806202bc001803b12b601942f08e6680cb00c4057803b12b611dc032806b807601c44ad4065806202bc001803b12b6077c0828117103a178c22d87850079018e246848700ca0c5201dc61f00a22444027895f0076001c0a2826515b2249c14486490bae21ec359806300d3210c42589d1142a1fbc4d686f300ea1bd2031c04f162e257a01dc04f12be192430f8051122221ec46f8c771006201c50a884910521acc01d807880a3018c46f8b6900c6237c01880af0d2601a4028895a80d3018c46f804f12be28947178cef062609ac10c862d0559018e3118087040a058c027c077122201a40318031015e084403b891112b6013c31688de80d300c4057821100d601dc488895b000e22940428069046a03e4052406b80ee244401880af035e0634108895b010a187c2eb806b0d221a343518ba30a360d24493846101ba18ec04e4077806202bc1088091031a256c0ac808700ee05b446f8ad9028a026c493409192b6294c49385d702b204c4048409b984e0d52048ca530386249c1ea893b0696039c0844085800e22941b280c70d460a54035c18d0d5501a602788df00d23b8c1a1815e80d3013c46f8007114a2b64493806900b9013e144806b045e175c042804f13622a1c06d80e518b902160428c77101a1e4402e81c5025a24ea042c64d00b9013e413876f102208bc14485d70c3e184c23e8007114a3794042867b17521384027848908c2034c2f840858512204475480071bca175c30f8615010a192c31e885501ca175c4a7887b1276036c1a286bf18a21e1c39386f3083215240854085800e2294074882710aa08bc30f887b18ee19d440682910f222c741b7868317f901fe0be874480e300c4057821108e2189c038807f141a2aa400185210a3a153c267816080ff00c4057821100e21a3c6c28b5a80e3189c01880af08e201c422d848680e300c405780170c4e11c40f68aa50bc22aa400185211bd6098c5ad4031810a256c018868f14e901ae0038de4806301ac46f807f00622a444af4031810a256c313807112221414018407f80fe24ec03588df00e202444938da519d50246351808514ea256a03fc08512b6189c03f809106c602ec4af81150232083c08786cb03f61a8431c80d91dca0f1a048c071122201fc07b808512b6037c3138091103a1b3404d808d0c161824230863b03ba257c2b981150d4213cc6e2850e822b01ac46f807112221a8c35989271b4a063a087c20f16ae2a9206fc1bb021d0246107811d013e2072042c14700d6237c0388911045e03c41db80850c92257c072893b068a0dbc0488786810b01c4488806b11be08bc042895f18ee0edc069c80d0f2204ea042c06b11be01c4488812b076e03c41178625129e21ec29d85b108ce118c0698b8506de249c1a0868710fe1a8c62e87d1101a201c042882909ce19ca069c78d138231da035c0df12b601c4488800715b222940a2892701e20d0c069811500fe01ac05d895e822b01c4488823508620dba069c5d7127601c448883430d7e105406940df822a054c0b480711222001c45280f101be18a43598bdb162e15542b9863b0ca2183c30481570d2a1a6c0a282c908de2b645528927027e26fc508855282d301c44888007114a18a44278791063a2b344934115800e04544af88a500e209444884115800e22940388911129e21ec08a89271cc600e206fc14716d21a8c493815b043201c4488894f10f603c4063803901be054e4af818d15c5051e00388a480e30564038853f0b323a444af814706aa159c0e989ea80e3))) (q (q (ReplayFast.packedGroup 6 0x2400e857313210026016845b000e002400f80250c3a005c00d80110aaa080c01c865100790046003802d001200445488060805b002400f88ee8013116c003800905120074359802d0aaa04f405f802f01d222d2016c0170036022403a8501015200b424481ed04262a44050400988b6007435980450aaa1b5c477884f0f22002402d805f0116021c06e8026808b022403a869b0a0202a403e88ee807b3dcc1918a2880730244605402f8dae053c42787911dfe05ea013c8b5000a03ca003c027000e007401c88b7005e34844c9402f805e009a01cc01d004e0194017c45b007a006c009806316d213145d14027933e3a3c00e401f804e002400f868f0d2a1a741608376803f009c041401d803a001c00e80130326007c00e8073039e01bc44a8975116e0a5422d802f0a7a16644c980f1007213d449c86a300fe01140e0815d00aa011c6a1806b024e09ac140888111e20d0411383230c462f2a022c01d00de22dc039829508b600bc4c98975112a00e449c807f09ea03c429e804511e202dc039814301fa0202022c01d12ea22dc44a845b005e264c01c89390d46166429e8a3d009e0114404806880ff0a5403983fd08422c7c1b4814280d31a8c05b8143073e328c093817d0f0d013e19b833d0ac220b4034804f098e0c52037cc49039d00be009801b007a016c031800900be12842518141005d00764cf81cf1522028c036801c801b0edc4ef89b710921e3c3ee83450c46314c03781110aba15bc1828a150ede06746db810b03321f040068a7680e3002403880b5003601fc28f8501010900ce000803303e900d60668122801700d410940038016000a050c0ad0005027e04f800280c30184001409d8376000a04dc2e5000501260248002812f035400140938442000a046c08d000502460bc80028113269c00140879a66000a042cedb000500260048002800300040014017802e000a041c34d000501fe1ae800280fb03ec00140778352000a03acae1000501a60778002804b0094001403d807a000a02dc30f0005014e10d800280a32f3c001404f9c8a000a022cdc90005003600687f28087003417940358cb6000a019c661000500ae303800280531834001402784a6000a00dc4710005005631580028027189c001400d8bce000e0148031019e000c4b88007114e00a4043807312ea020c0228014800701dc018800d0052000c06b813d002a08bc009800d19de013a009c0030062005401480d7027a004c02288950a7a03d40018015001a189400980290062035c09e83b7005603a40e9822f01b6072c3c3878f0f1a2de450a87fd1382014c5998be9135231f404440158052006c0158013001a0014351861f00ee0054359856d1ac2289471786491086212c426804305ee16bc50a87ef0ffa00cc03e401596d223c2001c013001a009c09e800300a20a5403b8939006a003401580131ac2005404b4003804e04f401880290006001c02d80cf00560ea4009800d045e040445b80e906c1016e0188029019e003430f80130bae006c015802900ea013c02d86b31ac219240344075802600ac01fc53d0b3207f4098807e800700a4018803f0056004c6b08843142a000c03a40838052021c03989290686229c009845708aa114c4ba86b30e821f8c29940159c5e2894427823905ee1e4400a405b9122001c42f4051926e001c450404f809e22da022c0ab0019000e014801b01ea000a015c01b0055009e01480ea8027004c01840118226046c00840138026001c0138029007e00a406b8007160233bc006402f811600ba009c029002603ac09e4013804e0034312800d004e08bc00982890c922d0401a89e3017e0edc02888a0802700a401f8107005200fc028804500b6009c009800c808b033c49c40278122009c04880450122226c01480cf11e223bc04180d700e6236c04281ce812300c4014800d01c2028c01f864901ea396c0e54085801a03440074071820a01c2041c051000901e60e9812480ef006c0018029019d011600388ee807f033c4cf402b8006073c014c045007e00ac00d8003000e003403b819101c2016c52988f10052398c1e7813d05a6072a03bc01b000600ac0038077005218b40a28a6715b20f2445b80ed127101de006861f0056001c326813d046a39a44018a150a861ea40a28295113501967488121115d0116359800d0e9e212c3f78849100e210c50a89d10056006c001864d0bae187c3ab8b55144a1bcc0228e691a12054473785ed06520b8409e84b10e7a00a454680e08057003401586b30e9e212c3f7811f00ca141401580770d6600343a78849100e19342eb861f16aa289468485ed046e0ca40bf4077814600ac359800d0e9e22444b8807680cb00ac359800d0e9e212c3f7811f00562644448897101461acc006874f108628542eb8b55144a1bd40498223046e0ca4071403f82da0032015c01b0006267c1f0802b0646003461e813c8057267c00d800307c201e400280a311de267c01f801b000604f401580bd079e06bc0e58415026e016c0ff84c904920192015c9711122028c09e83430056003203cc99f0036000c1f08991014600fc006813d046a0d0c07b843106e100fe01f801b0006007c359800d027a08d45aa407790961fbc4248807108628544e886b3001a19342eb861f1c8e1bcc4d686750ce627bc041403f8036) (ReplayFast.packedGroup 4 0x188c1918eff018a1e1c3c7878d136e09cc13787210fba1c7c3bf814d047a015c14f813509ea05c400b8cf10aaa157c378863b0251005e021821f0296032c3874015827a001c00483cf03960134067800b132202c40598937021a0082005c007017a00cc0008017035e002c061400980120f8400340098012003445a813d00f22642008c149064619ea006c04d000d0026003842d001200341bc889112e222d409e80050b3214f4736804d03a603a400885bd0292033c3c380fe8023188c29e85990fee200450a835902fa1c8c58f854304e604bc66086bf065d00360048007116a04f449b88ef04ea188c020835900ba1d140fe4009800e026c14488b5027a028c01f8070800f001c0048013032500264cf800d0011003e0118098800700540014009800e002400e86b3027a003c4c8857301ee2f6c421884f1092274450a87910fb21bcc008845b09ea143c5f584610a4a007c47786230c261864343828d06e1007e00a8b94802303dc2b9803b029e05ea007c01b00ee005c02488ef1522018404b8023013e0262001c06717ce000c01a40098012003606b8a9101460f2403681ca8013002400e842d0d6600444488971116a04f44c8809517b6210c42789d1142a1e4437a86f3004e003c0da8623076e00345dd85b50d0e1eac2b4841e8023)) (q (ReplayFast.packedGroup 3 0x340ff800b000e000c026400d800e0f8400680050c4604f44b88891000e003c4c880150612013425b87d500221f6a00ac0cf000d003e00680050c4604f44b888910012001c00d8015079e072c2cc83450d7e150c42e885b10b21e943c087ef001e0c8c09a86750cf61904272808f0832105c114855b02ea13ec39c400f8036016402880490126014c007400d827a24dc00b899112e2224403d800c802f0024003801b00ee012447780590c4601440148041013a023400740118fde004200ac1df02aa1482004c00707c200240058007017a013406780b1000202544488971027a26441e781cb068a005400283b7044e) (q (ReplayFast.packedGroup 2 0xc0258005044e13d45db87870f1e08b43ee85d50002155417386ef0a1e1184014802b0266003c05c8165090a0062007c0370245000609e8007001a0134005899101ee02f41e781cb019e000c0028227176e1e343f786230646002400083250cee1bc2001c007001a002c02680cf0006043447740038012) (ReplayFast.packedGroup 1 0x6200040098a67000d000600383e1001200340ff800b000e02f402680cf027a26441e780f70396)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1.H3 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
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
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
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
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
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
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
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
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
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
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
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
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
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
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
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
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  intro h43 h51 h56 h58 h60 h63 h64 h92 h94 h100 h108 h122
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u107 := (R u43 Z2170 43)
  have u115 := (R u51 Z2594 51)
  have u55 := (R u63 (R u56 (R u51 Z2811 51) 56) 63)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u63 (R u57 (R u51 Z3010 51) 57) 63)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478513 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3764,(R u1 Z5 1),(R u1 Z5 1)⟩,Z804,Z1555,Z2580⟩,⟨⟨(R u7 Z304 7),Z3918,(R u7 Z304 7),(R u7 Z304 7)⟩,Z948,(R u100 Z1856 100),(R u57 Z2924 57)⟩,⟨⟨Z470,Z4007,Z470,Z470⟩,(R u71 Z1158 71),(R u121 Z2100 121),Z3306⟩,⟨⟨Z632,Z4120,Z632,Z632⟩,Z1352,Z2362,Z3534⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3811,(R u1 Z39 1),(R u1 Z39 1)⟩,Z869,Z1580,(R u51 Z2651 51)⟩,⟨⟨(R u7 Z337 7),Z3943,(R u7 Z337 7),(R u7 Z337 7)⟩,Z997,(R u101 Z1891 101),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z489,(R Z4031 u60 60),Z489,Z489⟩,Z1194,(R (R Z2169 u108 108) u122 122),Z3337⟩,⟨(R u94 Z697 94),(R Z1391 u92 92),(R u63 (R u43 Z2401 43) 63),Z3585⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3868,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z892,(R (R Z1632 u30 30) u64 64),(R u56 Z2757 56)⟩,⟨⟨Z387,Z3964,Z387,Z387⟩,(R Z1044 u5 5),Z1931,(R u57 Z3123 57)⟩,⟨⟨Z546,Z4054,Z546,Z546⟩,Z1235,(R (R Z2249 u36 36) u60 60),Z3408⟩,⟨Z758,(R Z1470 u30 30),Z2469,Z3635⟩⟩,⟨⟨⟨Z184,Z3896,Z184,Z184⟩,Z912,Z1712,Z2796⟩,⟨⟨Z444,Z3985,Z444,Z444⟩,Z1077,Z2011,(R u94 Z3188 94)⟩,⟨⟨(R Z593 u92 92),Z4082,(R Z593 u92 92),(R Z593 u92 92)⟩,(R u121 Z1279 121),Z2339,Z3458⟩,⟨Z778,(R u94 Z1539 94),(R u121 Z2519 121),Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3780,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u1 Z817 1),Z1559,(R Z2589 u122 122)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3925,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z970,(R (R u100 Z1866 100) u108 108),(R u57 Z2928 57)⟩,⟨⟨Z477,(R Z4014 u60 60),Z477,Z477⟩,(R u71 Z1169 71),(R Z2138 u58 58),(R (R Z3314 u120 120) u127 127)⟩,⟨⟨Z652,Z4128,Z652,Z652⟩,(R Z1365 u59 59),Z2369,Z3564⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3828,(R u1 Z43 1),(R u1 Z43 1)⟩,Z876,Z1591,Z2688⟩,⟨⟨(R u7 Z342 7),Z3947,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1003,(R u101 Z1898 101),(R (R Z3100 u92 92) u122 122)⟩,⟨⟨Z494,Z4036,Z494,Z494⟩,(R u56 Z1198 56),(R u43 Z2181 43),Z3353⟩,⟨(R u7 Z710 7),Z1396,Z2435,Z3596⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3876,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z899,Z1641,(R u56 Z2764 56)⟩,⟨⟨(R u1 Z405 1),Z3969,(R u1 Z405 1),(R u1 Z405 1)⟩,Z1051,(R u101 Z1936 101),(R u121 Z3138 121)⟩,⟨⟨Z552,Z4059,Z552,Z552⟩,(R u57 Z1245 57),(R u37 Z2287 37),Z3434⟩,⟨Z764,(R u94 Z1527 94),(R Z2482 u108 108),Z3666⟩⟩,⟨⟨⟨Z188,Z3900,Z188,Z188⟩,Z916,(R Z1734 u36 36),(R Z2803 u120 120)⟩,⟨⟨Z452,Z3990,Z452,Z452⟩,(R Z1098 u30 30),(R u100 Z2048 100),Z3198⟩,⟨⟨(R (R Z597 u92 92) u108 108),Z4089,(R (R Z597 u92 92) u108 108),(R (R Z597 u92 92) u108 108)⟩,(R Z1309 u30 30),Z2343,Z3500⟩,⟨Z787,(R u94 Z1543 94),Z2557,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3786,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u65 Z843 65),Z1564,(R u51 Z2604 51)⟩,⟨⟨(R u71 Z327 71),(R Z3933 u60 60),(R u71 Z327 71),(R u71 Z327 71)⟩,Z975,(R (R u100 Z1870 100) u108 108),(R u121 Z2937 121)⟩,⟨⟨Z481,Z4019,Z481,Z481⟩,Z1177,(R Z2143 u58 58),Z3321⟩,⟨⟨Z665,(R Z4137 u60 60),Z665,Z665⟩,Z1381,Z2379,Z3570⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3832,(R u65 Z65 65),(R u65 Z65 65)⟩,Z880,Z1612,(R u37 Z2710 37)⟩,⟨⟨(R u71 Z361 71),Z3953,(R u71 Z361 71),(R u71 Z361 71)⟩,(R Z1021 u92 92),(R u37 Z1906 37),Z3105⟩,⟨⟨(R u43 Z503 43),Z4041,(R u43 Z503 43),(R u43 Z503 43)⟩,(R u56 Z1202 56),(R (R u43 Z2193 43) u59 59),Z3382⟩,⟨(R u7 Z720 7),Z1402,Z2444,Z3614⟩⟩,⟨⟨⟨Z155,Z3880,Z155,Z155⟩,Z904,(R u37 (R u1 Z1666 1) 37),(R u56 Z2768 56)⟩,⟨⟨(R u65 Z421 65),Z3974,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1060,Z1958,Z3158⟩,⟨⟨Z568,Z4066,Z568,Z568⟩,(R u57 Z1253 57),(R u101 Z2316 101),Z3443⟩,⟨Z770,(R u94 Z1531 94),(R Z2486 u108 108),Z3691⟩⟩,⟨⟨⟨Z264,Z3904,Z264,Z264⟩,Z922,(R u100 Z1752 100),(R u56 Z2875 56)⟩,⟨⟨Z456,Z3997,Z456,Z456⟩,(R u94 Z1120 94),(R Z2061 u120 120),(R Z3205 u122 122)⟩,⟨⟨Z605,(R Z4097 u60 60),Z605,Z605⟩,(R (R Z1313 u30 30) u58 58),Z2347,Z3510⟩,⟨Z795,(R u94 Z1547 94),(R Z2565 u58 58),Z3739⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3792,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z864,(R u63 Z1569 63),(R (R (R u51 Z2619 51) u55 55) u59 59)⟩,⟨⟨(R u71 Z332 71),Z3939,(R u71 Z332 71),(R u71 Z332 71)⟩,Z993,(R u37 Z1885 37),(R u121 Z2941 121)⟩,⟨⟨Z485,Z4024,Z485,Z485⟩,Z1187,(R (R Z2164 u108 108) u122 122),Z3327⟩,⟨⟨(R Z676 u30 30),Z4151,(R Z676 u30 30),(R Z676 u30 30)⟩,Z1387,(R u63 (R u43 Z2388 43) 63),Z3577⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3841,(R u65 Z70 65),(R u65 Z70 65)⟩,Z884,(R (R Z1628 u30 30) u64 64),Z2748⟩,⟨⟨(R u71 Z368 71),Z3960,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1028,(R u37 Z1910 37),(R u57 Z3112 57)⟩,⟨⟨Z525,Z4048,Z525,Z525⟩,Z1219,(R u43 Z2224 43),Z3388⟩,⟨(R u71 Z739 71),Z1411,(R Z2458 u64 64),Z3618⟩⟩,⟨⟨⟨Z179,Z3884,Z179,Z179⟩,Z908,(R u101 (R u65 Z1692 65) 101),Z2778⟩,⟨⟨(R u65 Z431 65),Z3981,(R u65 Z431 65),(R u65 Z431 65)⟩,(R Z1073 u69 69),(R u101 (R u71 Z1988 71) 101),(R (R Z3182 u30 30) u64 64)⟩,⟨⟨Z572,Z4072,Z572,Z572⟩,(R u121 Z1271 121),Z2332,Z3451⟩,⟨Z774,(R u94 Z1535 94),(R u57 Z2493 57),Z3710⟩⟩,⟨⟨⟨Z285,Z3908,Z285,Z285⟩,(R u51 Z935 51),Z1758,(R (R u56 (R Z2883 u55 55) 56) u64 64)⟩,⟨⟨Z460,Z4002,Z460,Z460⟩,(R u7 Z1137 7),(R u57 Z2074 57),(R (R u63 (R (R Z3236 u55 55) u59 59) 63) u64 64)⟩,⟨⟨(R Z625 u5 5),Z4114,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1341,Z2353,Z3521⟩,⟨Z800,(R u94 Z1551 94),Z2570,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3775,(R u1 Z6 1),(R u1 Z6 1)⟩,Z808,Z1556,Z2583⟩,⟨⟨(R u7 Z306 7),Z3920,(R u7 Z306 7),(R u7 Z306 7)⟩,Z954,(R u100 Z1860 100),(R u57 Z2925 57)⟩,⟨⟨Z472,Z4008,Z472,Z472⟩,(R u71 Z1161 71),(R u121 Z2109 121),Z3309⟩,⟨⟨Z637,Z4121,Z637,Z637⟩,Z1355,Z2366,Z3543⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3823,(R u1 Z40 1),(R u1 Z40 1)⟩,Z871,Z1584,(R u56 (R u51 Z2654 51) 56)⟩,⟨⟨(R u7 Z339 7),Z3944,(R u7 Z339 7),(R u7 Z339 7)⟩,Z999,(R u101 Z1892 101),(R u121 Z3029 121)⟩,⟨⟨Z491,Z4032,Z491,Z491⟩,(R u56 Z1195 56),(R u43 Z2172 43),Z3339⟩,⟨Z700,(R Z1392 u92 92),Z2412,Z3587⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3873,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z894,(R u94 Z1634 94),Z2758⟩,⟨⟨(R u1 Z389 1),Z3965,(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1046 u5 5),(R u101 Z1932 101),(R u57 Z3124 57)⟩,⟨⟨Z547,Z4055,Z547,Z547⟩,(R u57 Z1239 57),Z2276,Z3412⟩,⟨Z759,(R Z1472 u30 30),Z2475,Z3661⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3897,(R u100 Z185 100),(R u100 Z185 100)⟩,Z913,Z1729,Z2797⟩,⟨⟨Z446,Z3986,Z446,Z446⟩,Z1080,(R u56 Z2025 56),Z3192⟩,⟨⟨(R Z594 u108 108),Z4084,(R Z594 u108 108),(R Z594 u108 108)⟩,(R u121 Z1280 121),Z2340,Z3469⟩,⟨Z779,(R u94 Z1540 94),(R u121 Z2523 121),Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3782,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u1 Z823 1),(R u63 Z1560 63),(R Z2591 u122 122)⟩,⟨⟨(R u71 Z319 71),Z3926,(R u71 Z319 71),(R u71 Z319 71)⟩,Z971,(R u100 Z1867 100),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z478,Z4015,Z478,Z478⟩,(R u71 Z1172 71),(R Z2140 u58 58),Z3317⟩,⟨⟨Z656,Z4129,Z656,Z656⟩,(R Z1366 u59 59),Z2372,Z3566⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3829,(R u1 Z45 1),(R u1 Z45 1)⟩,Z877,(R Z1603 u127 127),(R u100 Z2689 100)⟩,⟨⟨(R u7 Z343 7),Z3949,(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z1017 u92 92),(R u101 Z1899 101),(R (R (R Z3101 u92 92) u108 108) u122 122)⟩,⟨⟨Z496,Z4037,Z496,Z496⟩,Z1199,(R u43 Z2185 43),Z3359⟩,⟨(R u7 Z713 7),Z1397,Z2437,Z3609⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3877,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z901,(R u94 Z1647 94),(R u56 Z2765 56)⟩,⟨⟨Z410,Z3970,Z410,Z410⟩,Z1054,(R u101 Z1937 101),(R u121 Z3149 121)⟩,⟨⟨Z555,(R Z4062 u60 60),Z555,Z555⟩,(R u57 Z1248 57),(R u37 Z2291 37),Z3436⟩,⟨Z765,(R u94 Z1528 94),(R Z2483 u108 108),Z3670⟩⟩,⟨⟨⟨Z247,Z3901,Z247,Z247⟩,Z917,(R Z1735 u36 36),(R (R (R Z2853 u115 115) u120 120) u127 127)⟩,⟨⟨Z453,Z3992,Z453,Z453⟩,(R Z1102 u30 30),(R u100 Z2050 100),(R u94 Z3199 94)⟩,⟨⟨(R (R Z598 u92 92) u108 108),Z4090,(R (R Z598 u92 92) u108 108),(R (R Z598 u92 92) u108 108)⟩,(R (R Z1310 u30 30) u58 58),Z2344,Z3501⟩,⟨Z790,(R u94 Z1544 94),Z2560,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3787,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u65 Z849 65),Z1565,(R (R (R u51 Z2615 51) u55 55) u59 59)⟩,⟨⟨(R u71 Z328 71),(R Z3934 u60 60),(R u71 Z328 71),(R u71 Z328 71)⟩,Z976,(R u37 Z1873 37),(R u121 Z2938 121)⟩,⟨⟨Z482,Z4020,Z482,Z482⟩,Z1182,Z2148,Z3322⟩,⟨⟨Z667,Z4138,Z667,Z667⟩,Z1384,Z2382,Z3572⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3833,(R u65 Z66 65),(R u65 Z66 65)⟩,Z881,Z1614,(R Z2722 u55 55)⟩,⟨⟨(R u71 Z365 71),Z3954,(R u71 Z365 71),(R u71 Z365 71)⟩,(R Z1022 u92 92),(R u37 Z1907 37),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨(R u43 Z509 43),Z4043,(R u43 Z509 43),(R u43 Z509 43)⟩,Z1203,(R (R u43 Z2194 43) u59 59),Z3384⟩,⟨(R u7 Z722 7),Z1405,Z2450,Z3615⟩⟩,⟨⟨⟨Z158,Z3881,Z158,Z158⟩,Z905,(R u37 (R u1 Z1672 1) 37),(R u56 Z2769 56)⟩,⟨⟨(R u65 Z422 65),(R Z3977 u60 60),(R u65 Z422 65),(R u65 Z422 65)⟩,Z1067,(R u37 (R u7 Z1962 7) 37),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z569,Z4068,Z569,Z569⟩,(R u121 Z1265 121),Z2325,Z3445⟩,⟨Z771,(R u94 Z1532 94),(R Z2487 u108 108),Z3696⟩⟩,⟨⟨⟨Z267,Z3905,Z267,Z267⟩,(R u51 Z924 51),(R u100 Z1753 100),(R (R u56 (R Z2880 u55 55) 56) u64 64)⟩,⟨⟨Z457,Z3999,Z457,Z457⟩,Z1125,Z2064,(R (R u63 (R (R Z3232 u55 55) u59 59) 63) u64 64)⟩,⟨⟨Z606,(R Z4098 u60 60),Z606,Z606⟩,(R (R Z1314 u30 30) u58 58),Z2348,Z3512⟩,⟨Z796,(R u94 Z1548 94),(R Z2566 u58 58),Z3746⟩⟩⟩,⟨⟨⟨⟨Z35,Z3801,Z35,Z35⟩,Z865,(R u63 Z1571 63),(R (R (R u51 Z2620 51) u55 55) u59 59)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3940,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z994,(R u37 (R Z1888 u5 5) 37),(R u121 Z2942 121)⟩,⟨⟨Z486,Z4025,Z486,Z486⟩,(R u56 Z1189 56),(R (R Z2166 u108 108) u122 122),Z3328⟩,⟨⟨(R Z678 u30 30),(R Z4155 u60 60),(R Z678 u30 30),(R Z678 u30 30)⟩,(R Z1388 u92 92),(R u43 Z2389 43),Z3578⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3854,(R u65 Z71 65),(R u65 Z71 65)⟩,Z885,(R (R Z1629 u30 30) u64 64),Z2753⟩,⟨⟨(R u71 Z369 71),Z3961,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1030,(R u37 Z1911 37),(R u63 (R u57 Z3116 57) 63)⟩,⟨⟨Z531,Z4050,Z531,Z531⟩,Z1220,(R u43 Z2227 43),Z3390⟩,⟨(R u71 Z742 71),(R Z1418 u60 60),(R Z2459 u64 64),Z3619⟩⟩,⟨⟨⟨Z181,Z3885,Z181,Z181⟩,Z909,(R u101 (R u65 Z1698 65) 101),Z2784⟩,⟨⟨Z436,Z3982,Z436,Z436⟩,(R Z1074 u69 69),(R u101 (R u71 Z1997 71) 101),(R (R Z3183 u30 30) u58 58)⟩,⟨⟨Z573,Z4073,Z573,Z573⟩,(R u121 Z1274 121),Z2333,Z3452⟩,⟨Z775,(R u94 Z1536 94),(R u57 Z2497 57),Z3712⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3909,(R Z295 u69 69),(R Z295 u69 69)⟩,Z938,Z1763,(R (R u56 (R Z2884 u55 55) 56) u64 64)⟩,⟨⟨Z462,Z4003,Z462,Z462⟩,(R u7 Z1141 7),(R u57 (R u43 Z2076 43) 57),(R u63 (R (R Z3237 u55 55) u59 59) 63)⟩,⟨⟨Z626,Z4115,Z626,Z626⟩,Z1343,Z2356,Z3524⟩,⟨Z801,(R u94 Z1552 94),Z2574,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3776,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z811,(R u63 Z1557 63),Z2586⟩,⟨⟨(R u7 Z315 7),Z3921,(R u7 Z315 7),(R u7 Z315 7)⟩,(R Z966 u115 115),(R u100 Z1863 100),(R u57 Z2926 57)⟩,⟨⟨Z473,Z4010,Z473,Z473⟩,(R u71 Z1163 71),Z2117,(R (R Z3311 u120 120) u127 127)⟩,⟨⟨Z638,(R Z4126 u60 60),Z638,Z638⟩,(R Z1363 u59 59),Z2367,Z3545⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3826,(R u1 Z41 1),(R u1 Z41 1)⟩,Z873,Z1585,(R u56 Z2660 56)⟩,⟨⟨(R u7 Z340 7),Z3945,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1000,(R u101 Z1895 101),Z3083⟩,⟨⟨Z492,Z4034,Z492,Z492⟩,Z1196,(R u43 Z2175 43),Z3341⟩,⟨Z705,Z1393,(R (R Z2433 u107 107) u127 127),Z3589⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3874,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z895,(R u94 Z1635 94),Z2760⟩,⟨⟨(R u1 Z395 1),Z3966,(R u1 Z395 1),(R u1 Z395 1)⟩,(R Z1049 u5 5),(R u101 Z1933 101),(R u121 Z3136 121)⟩,⟨⟨Z549,Z4056,Z549,Z549⟩,(R u57 Z1242 57),(R u37 Z2278 37),Z3432⟩,⟨Z761,(R u94 Z1475 94),Z2477,Z3663⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3898,(R u100 Z186 100),(R u100 Z186 100)⟩,Z914,Z1731,Z2798⟩,⟨⟨Z450,Z3988,Z450,Z450⟩,Z1089,(R u56 Z2031 56),(R u94 Z3193 94)⟩,⟨⟨(R (R Z595 u92 92) u108 108),Z4085,(R (R Z595 u92 92) u108 108),(R (R Z595 u92 92) u108 108)⟩,Z1288,Z2341,Z3488⟩,⟨Z780,(R u94 Z1541 94),(R u121 Z2532 121),Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3783,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u1 Z828 1),(R u63 Z1562 63),(R Z2592 u122 122)⟩,⟨⟨(R u71 Z320 71),Z3927,(R u71 Z320 71),(R u71 Z320 71)⟩,Z972,(R (R u100 Z1868 100) u108 108),(R u121 Z2935 121)⟩,⟨⟨Z479,Z4017,Z479,Z479⟩,(R u71 Z1174 71),(R Z2141 u58 58),Z3318⟩,⟨⟨Z659,Z4133,Z659,Z659⟩,(R Z1367 u59 59),Z2373,Z3568⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3830,(R u65 Z63 65),(R u65 Z63 65)⟩,Z878,Z1606,(R u100 Z2693 100)⟩,⟨⟨(R u7 Z344 7),Z3950,(R u7 Z344 7),(R u7 Z344 7)⟩,(R Z1018 u92 92),(R u101 (R Z1904 u69 69) 101),(R (R (R Z3102 u92 92) u108 108) u122 122)⟩,⟨⟨Z499,Z4039,Z499,Z499⟩,(R u56 Z1200 56),(R u43 Z2188 43),Z3373⟩,⟨(R u7 Z714 7),Z1399,Z2439,Z3610⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3878,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z902,(R u94 Z1648 94),(R u56 Z2766 56)⟩,⟨⟨(R u65 Z415 65),Z3971,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1056,(R u101 Z1938 101),(R u121 Z3150 121)⟩,⟨⟨Z558,Z4063,Z558,Z558⟩,(R u57 Z1250 57),Z2299,Z3437⟩,⟨Z768,(R u94 Z1529 94),(R Z2484 u108 108),Z3672⟩⟩,⟨⟨⟨Z261,Z3902,Z261,Z261⟩,Z919,(R u100 Z1749 100),(R (R (R Z2857 u115 115) u120 120) u127 127)⟩,⟨⟨Z454,Z3993,Z454,Z454⟩,(R u94 Z1104 94),Z2052,(R u94 Z3200 94)⟩,⟨⟨Z599,Z4091,Z599,Z599⟩,(R (R Z1311 u30 30) u58 58),Z2345,Z3508⟩,⟨Z791,(R u94 Z1545 94),(R Z2562 u58 58),Z3727⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3789,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u65 Z853 65),(R u63 Z1566 63),(R (R (R u51 Z2616 51) u55 55) u59 59)⟩,⟨⟨(R u71 Z330 71),Z3935,(R u71 Z330 71),(R u71 Z330 71)⟩,Z981,(R u37 Z1879 37),(R u121 Z2939 121)⟩,⟨⟨Z483,Z4021,Z483,Z483⟩,Z1184,Z2150,Z3324⟩,⟨⟨(R Z673 u30 30),Z4147,(R Z673 u30 30),(R Z673 u30 30)⟩,Z1385,(R u43 Z2383 43),Z3574⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3835,(R u65 Z68 65),(R u65 Z68 65)⟩,Z882,Z1623,(R u101 Z2734 101)⟩,⟨⟨(R u71 Z366 71),(R Z3957 u60 60),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1023,(R u37 Z1908 37),(R u57 Z3110 57)⟩,⟨⟨(R u43 Z512 43),Z4044,(R u43 Z512 43),(R u43 Z512 43)⟩,Z1209,(R (R u43 Z2195 43) u59 59),Z3385⟩,⟨(R u7 Z725 7),Z1406,Z2453,Z3616⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3882,(R Z163 u36 36),(R Z163 u36 36)⟩,Z906,(R u37 (R u1 Z1677 1) 37),Z2770⟩,⟨⟨(R u65 Z424 65),Z3978,(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1070 u69 69),(R u37 (R u7 Z1971 7) 37),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨Z570,Z4069,Z570,Z570⟩,(R u121 Z1268 121),Z2329,Z3446⟩,⟨Z772,(R u94 Z1533 94),Z2488,Z3707⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3906,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u51 Z926 51),(R u100 Z1754 100),(R (R u56 (R Z2881 u55 55) 56) u64 64)⟩,⟨⟨Z458,Z4000,Z458,Z458⟩,(R u7 Z1132 7),(R u57 (R u43 Z2067 43) 57),(R (R u63 (R (R Z3233 u55 55) u59 59) 63) u64 64)⟩,⟨⟨Z609,Z4099,Z609,Z609⟩,(R u94 Z1331 94),Z2349,Z3515⟩,⟨Z797,(R u94 Z1549 94),(R Z2567 u58 58),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3805,(R u1 Z37 1),(R u1 Z37 1)⟩,Z866,(R u63 Z1572 63),Z2647⟩,⟨⟨Z334,Z3941,Z334,Z334⟩,Z995,(R u101 Z1889 101),(R u121 Z2943 121)⟩,⟨⟨Z487,Z4027,Z487,Z487⟩,(R u56 Z1191 56),(R (R Z2167 u108 108) u122 122),Z3333⟩,⟨⟨(R u94 Z684 94),Z4156,(R u94 Z684 94),(R u94 Z684 94)⟩,(R Z1389 u92 92),(R u63 Z2392 63),Z3579⟩⟩,⟨⟨⟨Z87,Z3861,Z87,Z87⟩,Z887,(R (R Z1630 u30 30) u64 64),(R u56 Z2754 56)⟩,⟨⟨(R u71 Z370 71),Z3962,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1032,(R u37 Z1912 37),(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨(R Z541 u107 107),Z4051,(R Z541 u107 107),(R Z541 u107 107)⟩,Z1225,(R u43 Z2230 43),Z3395⟩,⟨(R u71 Z748 71),Z1447,(R Z2460 u64 64),Z3620⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3886,(R u100 Z182 100),(R u100 Z182 100)⟩,Z910,(R u101 (R u65 Z1703 65) 101),Z2786⟩,⟨⟨Z440,Z3983,Z440,Z440⟩,(R Z1075 u69 69),(R u101 (R u71 Z1999 71) 101),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨Z574,(R Z4076 u60 60),Z574,Z574⟩,(R u121 Z1276 121),Z2335,Z3454⟩,⟨Z776,(R u94 Z1537 94),(R u57 (R u51 Z2499 51) 57),Z3713⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3910,(R Z296 u69 69),(R Z296 u69 69)⟩,Z944,Z1765,(R (R u56 Z2885 56) u64 64)⟩,⟨⟨Z467,Z4004,Z467,Z467⟩,(R u7 Z1146 7),(R u57 (R u43 Z2080 43) 57),Z3302⟩,⟨⟨Z628,Z4118,Z628,Z628⟩,Z1346,Z2358,Z3528⟩,⟨Z802,Z1553,Z2577,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3778,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u1 Z814 1),Z1558,(R Z2588 u122 122)⟩,⟨⟨(R u7 Z316 7),Z3922,(R u7 Z316 7),(R u7 Z316 7)⟩,(R Z969 u115 115),(R (R u100 Z1865 100) u108 108),(R u57 Z2927 57)⟩,⟨⟨Z476,Z4011,Z476,Z476⟩,(R u71 Z1167 71),Z2130,(R (R Z3312 u120 120) u127 127)⟩,⟨⟨(R Z647 u69 69),(R Z4127 u60 60),(R Z647 u69 69),(R Z647 u69 69)⟩,(R Z1364 u59 59),Z2368,Z3563⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3827,(R u1 Z42 1),(R u1 Z42 1)⟩,Z875,Z1590,(R u100 Z2687 100)⟩,⟨⟨(R u7 Z341 7),Z3946,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1002,(R u101 Z1896 101),(R (R Z3099 u108 108) u122 122)⟩,⟨⟨Z493,Z4035,Z493,Z493⟩,(R u56 Z1197 56),(R u43 Z2179 43),Z3351⟩,⟨(R u7 Z707 7),Z1395,(R (R Z2434 u107 107) u127 127),Z3591⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3875,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z897,(R u94 Z1636 94),Z2762⟩,⟨⟨(R u1 Z404 1),Z3967,(R u1 Z404 1),(R u1 Z404 1)⟩,Z1050,(R u101 Z1934 101),(R u121 Z3137 121)⟩,⟨⟨Z551,Z4058,Z551,Z551⟩,(R u57 Z1244 57),(R u37 Z2285 37),Z3433⟩,⟨Z762,Z1499,Z2481,Z3665⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3899,(R u100 Z187 100),(R u100 Z187 100)⟩,Z915,Z1732,(R Z2800 u120 120)⟩,⟨⟨Z451,Z3989,Z451,Z451⟩,(R Z1097 u30 30),(R Z2033 u36 36),(R u94 Z3194 94)⟩,⟨⟨(R (R Z596 u92 92) u108 108),Z4086,(R (R Z596 u92 92) u108 108),(R (R Z596 u92 92) u108 108)⟩,Z1302,Z2342,Z3495⟩,⟨Z785,(R u94 Z1542 94),Z2541,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3784,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u65 Z840 65),(R u63 Z1563 63),(R Z2593 u122 122)⟩,⟨⟨(R u71 Z321 71),Z3928,(R u71 Z321 71),(R u71 Z321 71)⟩,Z973,(R (R u100 Z1869 100) u108 108),(R u121 Z2936 121)⟩,⟨⟨Z480,Z4018,Z480,Z480⟩,(R u71 Z1175 71),(R Z2142 u58 58),Z3319⟩,⟨⟨Z663,Z4134,Z663,Z663⟩,Z1378,Z2374,Z3569⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3831,(R u65 Z64 65),(R u65 Z64 65)⟩,Z879,Z1611,(R (R Z2695 u115 115) u120 120)⟩,⟨⟨Z360,Z3951,Z360,Z360⟩,(R Z1020 u92 92),Z1905,(R (R (R Z3104 u92 92) u108 108) u122 122)⟩,⟨⟨(R u43 Z500 43),Z4040,(R u43 Z500 43),(R u43 Z500 43)⟩,(R u56 Z1201 56),(R (R u43 Z2191 43) u59 59),Z3375⟩,⟨(R u7 Z719 7),Z1400,Z2440,Z3613⟩⟩,⟨⟨⟨Z141,Z3879,Z141,Z141⟩,Z903,(R Z1657 u92 92),(R u56 Z2767 56)⟩,⟨⟨(R u65 Z418 65),Z3973,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1058,(R u101 Z1939 101),(R Z3155 u127 127)⟩,⟨⟨Z567,Z4065,Z567,Z567⟩,(R u57 Z1251 57),(R u101 Z2307 101),Z3439⟩,⟨Z769,(R u94 Z1530 94),Z2485,Z3689⟩⟩,⟨⟨⟨Z263,Z3903,Z263,Z263⟩,(R u51 Z921 51),(R u100 Z1750 100),(R u56 Z2872 56)⟩,⟨⟨Z455,(R Z3996 u60 60),Z455,Z455⟩,(R u94 Z1117 94),(R u100 Z2055 100),(R u94 Z3204 94)⟩,⟨⟨Z602,Z4092,Z602,Z602⟩,(R Z1312 u58 58),Z2346,Z3509⟩,⟨Z794,(R u94 Z1546 94),(R Z2563 u58 58),Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3791,(R u65 Z33 65),(R u65 Z33 65)⟩,Z859,(R u63 Z1568 63),(R (R u51 Z2618 51) u59 59)⟩,⟨⟨(R u71 Z331 71),Z3936,(R u71 Z331 71),(R u71 Z331 71)⟩,Z992,(R u37 Z1880 37),(R u121 Z2940 121)⟩,⟨⟨Z484,Z4023,Z484,Z484⟩,(R u56 Z1186 56),Z2152,Z3325⟩,⟨⟨(R Z675 u30 30),(R Z4150 u60 60),(R Z675 u30 30),(R Z675 u30 30)⟩,Z1386,(R u63 Z2385 63),Z3575⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3837,(R u65 Z69 65),(R u65 Z69 65)⟩,Z883,(R Z1627 u30 30),(R u101 Z2736 101)⟩,⟨⟨(R u71 Z367 71),Z3958,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1025,(R u37 Z1909 37),(R u57 Z3111 57)⟩,⟨⟨Z522,(R Z4047 u60 60),Z522,Z522⟩,Z1213,(R (R u43 Z2196 43) u59 59),Z3386⟩,⟨(R u71 Z736 71),Z1408,(R Z2456 u64 64),Z3617⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3883,(R Z164 u36 36),(R Z164 u36 36)⟩,Z907,(R u37 (R u1 Z1678 1) 37),Z2771⟩,⟨⟨(R u65 Z428 65),Z3980,(R u65 Z428 65),(R u65 Z428 65)⟩,(R Z1072 u69 69),(R u37 (R u7 Z1973 7) 37),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨Z571,Z4070,Z571,Z571⟩,(R u121 Z1270 121),Z2330,Z3449⟩,⟨Z773,(R u94 Z1534 94),(R u57 (R u51 Z2490 51) 57),Z3708⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3907,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u51 Z932 51),Z1755,(R u56 (R Z2882 u55 55) 56)⟩,⟨⟨Z459,Z4001,Z459,Z459⟩,(R u7 Z1135 7),(R u57 Z2070 57),(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨⟨(R Z621 u5 5),Z4100,(R Z621 u5 5),(R Z621 u5 5)⟩,(R (R Z1338 u92 92) u122 122),Z2351,Z3519⟩,⟨Z798,(R u94 Z1550 94),Z2568,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3806,(R u1 Z38 1),(R u1 Z38 1)⟩,Z868,Z1574,(R u56 (R u51 Z2648 51) 56)⟩,⟨⟨(R u7 Z336 7),Z3942,(R u7 Z336 7),(R u7 Z336 7)⟩,Z996,(R u101 Z1890 101),(R u121 Z2944 121)⟩,⟨⟨Z488,Z4028,Z488,Z488⟩,Z1193,(R Z2168 u122 122),Z3335⟩,⟨⟨(R u94 Z694 94),(R Z4165 u60 60),(R u94 Z694 94),(R u94 Z694 94)⟩,(R Z1390 u92 92),(R u63 (R u43 Z2394 43) 63),Z3583⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3866,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z891,(R Z1631 u64 64),(R u56 Z2755 56)⟩,⟨⟨Z386,Z3963,Z386,Z386⟩,Z1041,(R u37 Z1913 37),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨(R Z545 u107 107),Z4052,(R Z545 u107 107),(R Z545 u107 107)⟩,(R Z1232 u120 120),Z2236,Z3401⟩,⟨(R u71 Z749 71),(R Z1469 u30 30),(R Z2461 u64 64),Z3632⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3895,(R u100 Z183 100),(R u100 Z183 100)⟩,Z911,(R u101 (R u65 Z1704 65) 101),Z2788⟩,⟨⟨Z443,Z3984,Z443,Z443⟩,Z1076,(R u101 (R u71 Z2000 71) 101),Z3186⟩,⟨⟨Z577,Z4077,Z577,Z577⟩,(R u121 Z1277 121),Z2336,Z3456⟩,⟨Z777,(R u94 Z1538 94),(R u57 (R u51 Z2503 51) 57),Z3715⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3914,(R Z298 u69 69),(R Z298 u69 69)⟩,Z945,(R (R Z1817 u107 107) u115 115),(R u57 Z2923 57)⟩,⟨⟨Z469,Z4006,Z469,Z469⟩,(R Z1151 u55 55),(R u121 Z2096 121),Z3303⟩,⟨⟨Z631,Z4119,Z631,Z631⟩,Z1347,Z2361,Z3531⟩,⟨Z803,Z1554,Z2579,Z3763⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478513 ok2478513)
