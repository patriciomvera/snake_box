import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s2425680 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473751) (lf 57349) (lf 57349)) (lf 15100813457) (lf 876635) (lf 8255299691)) (node (node (lf 95118293082253) (lf 12482723847) (lf 95118293082253) (lf 95118293082253)) (lf 1384489) (lf 12544200348022960848916) (lf 13651140118577370775602)) (node (node (lf 83418980732527781374738436) (lf 116559507521576) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 417827) (lf 68725987057749) (lf 139104127525053)) (node (node (lf 102814874558611) (lf 17047249022) (lf 102814874558611) (lf 102814874558611)) (lf 16980091053) (lf 6913024035) (lf 3359011))) (node (node (node (lf 872488965) (lf 3457381) (lf 872488965) (lf 872488965)) (lf 1351717) (lf 14027432133) (lf 15906726117)) (node (node (lf 1302663) (lf 15301927012) (lf 1302663) (lf 1302663)) (lf 1400875) (lf 9003002017000365523092) (lf 9224480056518695862450)) (node (node (lf 30238650343447) (lf 123156845821996) (lf 30238650343447) (lf 30238650343447)) (lf 1387141673934684180) (lf 123709890863261) (lf 1148555360443678942)) (node (node (lf 86322065875085) (lf 15301640271) (lf 86322065875085) (lf 86322065875085)) (lf 1144016572148727966) (lf 130307766132933) (lf 3457325))) (node (node (node (lf 13221798021) (lf 3359091) (lf 13221798021) (lf 13221798021)) (lf 95119098552483) (lf 1695943) (lf 9298226494919463764140)) (node (node (lf 14026940553) (lf 13892780056) (lf 14026940553) (lf 14026940553)) (lf 1417261) (lf 9076770979996205891734) (lf 17114783959)) (node (node (lf 118209782145171) (lf 138550679928886) (lf 118209782145171) (lf 118209782145171)) (lf 12416524441) (lf 69825498701855) (lf 3416479)) (node (node (lf 2214846487) (lf 126458199326806) (lf 2214846487) (lf 2214846487)) (lf 46734412161093) (lf 108203214782563847118569510) (lf 3359035))) (node (node (node (lf 40133852209157) (lf 3441021) (lf 40133852209157) (lf 40133852209157)) (lf 30239724199971) (lf 5839151123) (lf 130857723298000)) (node (node (lf 15944596496403) (lf 13892812828) (lf 15944596496403) (lf 15944596496403)) (lf 1433647) (lf 104576584825608357357961242) (lf 17114833147)) (node (node (lf 6789122479188201341064) (lf 647235) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 8389107771) (lf 1843297) (lf 3211543)) (node (lf 53328528777241) (lf 1026932878448541828) (lf 7047274569) (lf 3539273)))) (node (node (node (node (lf 9518817198302440767492) (lf 3244381) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 2886000675) (lf 1794253) (lf 16846266603)) (node (node (lf 112711552966797) (lf 589831) (lf 112711552966797) (lf 112711552966797)) (lf 10920940892388331913224) (lf 121510330785941) (lf 2007251)) (node (node (lf 86321931657349) (lf 126455112319016) (lf 86321931657349) (lf 86321931657349)) (lf 3959840803) (lf 68725718556701) (lf 1139548160517701820)) (node (node (lf 120409073868947) (lf 14362001480) (lf 120409073868947) (lf 120409073868947)) (lf 1532087) (lf 15369789603) (lf 3211559))) (node (node (node (lf 2483200005) (lf 3408231) (lf 2483200005) (lf 2483200005)) (lf 55528357404707) (lf 14832738501) (lf 130307900350637)) (node (node (lf 927837191354318982) (lf 16912539772) (lf 927837191354318982) (lf 927837191354318982)) (lf 58827831877675) (lf 12618104422856248672326) (lf 138554908639444)) (node (node (lf 47832447049751) (lf 139649520484396) (lf 47832447049751) (lf 47832447049751)) (lf 1396146124410372118) (lf 139103053717661) (lf 1024097)) (node (node (lf 121506840682645) (lf 16912449615) (lf 121506840682645) (lf 121506840682645)) (lf 12685090977) (lf 130307497435301) (lf 3375413))) (node (node (node (lf 188423) (lf 3375481) (lf 188423) (lf 188423)) (lf 125905692598437) (lf 53331750395977) (lf 16040943847)) (node (node (lf 1543675923) (lf 125354526933016) (lf 1543675923) (lf 1543675923)) (lf 59926403915789) (lf 119311441764505) (lf 16577650871)) (node (node (lf 7896026205551422750854) (lf 12482838586) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 11584825526706189451290) (lf 105785658228184424664121374) (lf 3547567)) (node (node (lf 10805829783) (lf 126458870415456) (lf 10805829783) (lf 10805829783)) (lf 55530236715013) (lf 135805726941351) (lf 3522875))) (node (node (node (lf 79790579942186610048679940) (lf 3383707) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 88859811084653856798556166) (lf 14295916691) (lf 15973810384)) (node (node (lf 46731190509587) (lf 125354795368476) (lf 46731190509587) (lf 46731190509587)) (lf 11745452199) (lf 14832853147) (lf 17114816747)) (node (node (lf 7969822190145161576584) (lf 14227767363) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 4094009373) (lf 123709890961617) (lf 3375385)) (node (lf 123705863954589) (lf 963883583311200390) (lf 7047258153) (lf 3260747)))) (node (node (node (node (lf 1597573) (lf 3293535) (lf 1597573) (lf 1597573)) (lf 12013838499) (lf 1794243) (lf 1941613)) (node (node (lf 253969) (lf 1105999) (lf 253969) (lf 253969)) (lf 101716168319113) (lf 119311307415701) (lf 2023635)) (node (node (lf 702645114753925252) (lf 102266124582956) (lf 702645114753925252) (lf 702645114753925252)) (lf 12550824099) (lf 123709890977949) (lf 8523735135)) (node (node (lf 1286173) (lf 16912449608) (lf 1286173) (lf 1286173)) (lf 1499311) (lf 1876069) (lf 3326247))) (node (node (node (lf 10000343173) (lf 3539307) (lf 10000343173) (lf 10000343173)) (lf 2751766533) (lf 14832738445) (lf 15906676909)) (node (node (lf 3288473609) (lf 92369177608216) (lf 3288473609) (lf 3288473609)) (lf 102815948431523) (lf 119311441748167) (lf 974935)) (node (node (lf 87421443301523) (lf 12214403126) (lf 87421443301523) (lf 87421443301523)) (lf 1396180759362191382) (lf 9298167940976811344028) (lf 3219847)) (node (node (lf 121508719730829) (lf 117661971955796) (lf 121508719730829) (lf 121508719730829)) (lf 581699) (lf 9003056068993060733092) (lf 3506485))) (node (node (node (lf 1237127) (lf 3473785) (lf 1237127) (lf 1237127)) (lf 1026915284316102818) (lf 14027432081) (lf 16040911023)) (node (node (lf 10403094675) (lf 92369446043676) (lf 10403094675) (lf 10403094675)) (lf 103915460010125) (lf 119311374647448) (lf 2056315)) (node (node (lf 1261025489527685140) (lf 117660227125306) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 11585104749883086422042) (lf 140202833862871) (lf 3227913)) (node (node (lf 1302683) (lf 138553766936676) (lf 1302683) (lf 1302683)) (lf 55531042021381) (lf 8781695141208057757862) (lf 3178821))) (node (node (node (lf 92919001325701) (lf 10469212167) (lf 92919001325701) (lf 92919001325701)) (lf 127004935774371) (lf 8043744303020015894674) (lf 974931)) (node (node (lf 46731190542357) (lf 94569274638376) (lf 46731190542357) (lf 46731190542357)) (lf 16040452263) (lf 14698569883) (lf 16846119099)) (node (node (lf 32437539397651) (lf 15033983072) (lf 32437539397651) (lf 32437539397651)) (lf 11658900734477227884572) (lf 1013431976714698912) (lf 3195163)) (node (lf 10805813401) (lf 57729259970569) (lf 128108608659625) (lf 3391829)))) (node (node (node (node (lf 1597587) (lf 3342691) (lf 1597587) (lf 1597587)) (lf 15235080355) (lf 1679437) (lf 68726792429613)) (node (node (lf 1187975) (lf 14362402902) (lf 1187975) (lf 1187975)) (lf 1044936279962468516) (lf 9003002018649834406084) (lf 2056371)) (node (node (lf 954848893111279748) (lf 11543371820) (lf 954848893111279748) (lf 954848893111279748)) (lf 1387141673934684180) (lf 123709890928845) (lf 17114816735)) (node (node (lf 85835946946058649289785356) (lf 14362001487) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 2089119) (lf 13134568226422340206628) (lf 3244331))) (node (node (node (lf 11074117765) (lf 3285391) (lf 11074117765) (lf 11074117765)) (lf 6778363941) (lf 647239) (lf 139104127590605)) (node (node (lf 9731940489) (lf 10201096216) (lf 9731940489) (lf 9731940489)) (lf 837765199746654370) (lf 122609976533143) (lf 7986798679)) (node (node (lf 118208171548823) (lf 117659958689846) (lf 118208171548823) (lf 118208171548823)) (lf 9076626847213796245654) (lf 53332690034775) (lf 3285391)) (node (node (lf 8117414157133615939724) (lf 138552693194836) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 1630403) (lf 61029942616103) (lf 3424567))) (node (node (node (lf 13745036271621) (lf 3219847) (lf 13745036271621) (lf 13745036271621)) (lf 1368103) (lf 5839167571) (lf 16040960233)) (node (node (lf 14161207443) (lf 10469531676) (lf 14161207443) (lf 14161207443)) (lf 1062944631225090188) (lf 6376104027) (lf 8523833435)) (node (node (lf 119307280507029) (lf 138550948364346) (lf 119307280507029) (lf 119307280507029)) (lf 9224218816401005428890) (lf 140202699612319) (lf 3293455)) (node (node (lf 1826975) (lf 139654889193596) (lf 1826975) (lf 1826975)) (lf 117111747289221) (lf 1908841) (lf 3375433))) (node (node (node (lf 756688309476966532) (lf 11543085063) (lf 756688309476966532) (lf 756688309476966532)) (lf 127005338427555) (lf 51132995510293) (lf 1007667)) (node (node (lf 1946329093) (lf 13087604776) (lf 1946329093) (lf 1946329093)) (lf 1369121227842879504) (lf 53332555817045) (lf 68726792364093)) (node (node (lf 10404368998033204142098) (lf 15436636262) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 103916399599773) (lf 6913040483) (lf 3490077)) (node (lf 15100813469) (lf 12101532530700077006856) (lf 1925227) (lf 3539285))))) (node (node (node (node (node (lf 155653) (lf 3490135) (lf 155653) (lf 155653)) (lf 1335331) (lf 12175328519692063703106) (lf 7181459499)) (node (node (lf 112710479126669) (lf 12483354682) (lf 112710479126669) (lf 112710479126669)) (lf 22542605918217) (lf 1531274456545656852) (lf 2023669)) (node (node (lf 86321931657363) (lf 117659019165736) (lf 86321931657363) (lf 86321931657363)) (lf 417811) (lf 53332555767837) (lf 1139548161054703836)) (node (node (lf 120407060603027) (lf 647240) (lf 120407060603027) (lf 120407060603027)) (lf 16980091037) (lf 106993846205060452603936802) (lf 3457315))) (node (node (node (lf 1409359877) (lf 3506533) (lf 1409359877) (lf 1409359877)) (lf 2751766563) (lf 14832771277) (lf 16980484331)) (node (node (lf 1433735) (lf 15435874311) (lf 1433735) (lf 1433735)) (lf 25841543503907) (lf 9003002018649834291348) (lf 16980549861)) (node (node (lf 47830836387863) (lf 125355869110316) (lf 47830836387863) (lf 47830836387863)) (lf 169328817504276) (lf 139103322218653) (lf 1040509)) (node (node (lf 121506572230805) (lf 15302516836) (lf 121506572230805) (lf 121506572230805)) (lf 1548473) (lf 130307766132901) (lf 3522861))) (node (node (node (lf 7231862348606289805445) (lf 3391859) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 125905424130211) (lf 1827023) (lf 1957999)) (node (node (lf 14027071633) (lf 116558433779736) (lf 14027071633) (lf 14027071633)) (lf 59926403964965) (lf 9076798002144061472918) (lf 17114783927)) (node (node (lf 118209782210711) (lf 139650191573046) (lf 118209782210711) (lf 118209782210711)) (lf 101717040758936) (lf 69825364451415) (lf 3449251)) (node (node (lf 6375612447) (lf 138552827412566) (lf 6375612447) (lf 6375612447)) (lf 55530505183301) (lf 131407277777063) (lf 3391803))) (node (node (node (lf 40134925950981) (lf 3473789) (lf 40134925950981) (lf 40134925950981)) (lf 56628540137507) (lf 102157552558725185994768402) (lf 15973843176)) (node (node (lf 1677893651) (lf 116558702215196) (lf 1677893651) (lf 1677893651)) (lf 3288719399) (lf 14967087323) (lf 16980599019)) (node (node (lf 7969714099905612644488) (lf 1695811) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 33539064438813) (lf 6510321745) (lf 3227927)) (node (lf 10625756950164884652048) (lf 1630279) (lf 7047274537) (lf 3162443)))) (node (node (node (node (lf 1106053) (lf 3211615) (lf 1106053) (lf 1106053)) (lf 87650737709102135901454371) (lf 1925325) (lf 15906726059)) (node (node (lf 918820095555379332) (lf 1105992) (lf 918820095555379332) (lf 918820095555379332)) (lf 101716168335525) (lf 121510599237829) (lf 2007219)) (node (node (lf 117108525703317) (lf 138549740404776) (lf 117108525703317) (lf 117108525703317)) (lf 12550856883) (lf 105181121531399715726917660) (lf 9335178535360133824700)) (node (node (lf 837756402579759250) (lf 15033172040) (lf 837756402579759250) (lf 837756402579759250)) (lf 1532079) (lf 15772475619) (lf 3227943))) (node (node (node (lf 4630683653) (lf 3424615) (lf 4630683653) (lf 4630683653)) (lf 6778298403) (lf 15906480325) (lf 139104127639725)) (node (node (lf 1187857) (lf 17046683655) (lf 1187857) (lf 1187857)) (lf 10994736874783114616866) (lf 12618104422856248672278) (lf 2023543)) (node (node (lf 84022336846697872777953286) (lf 102266795671606) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 1396180759362289702) (lf 139103053652125) (lf 3162371)) (node (node (lf 103914386137229) (lf 16913129596) (lf 103914386137229) (lf 103914386137229)) (lf 12617973920) (lf 9003074085041039229124) (lf 3391797))) (node (node (node (lf 319495) (lf 3408249) (lf 319495) (lf 319495)) (lf 125905424130181) (lf 53331750363153) (lf 17114718443)) (node (node (lf 1812111379) (lf 126454038577176) (lf 1812111379) (lf 1812111379)) (lf 90671650296583557193433100) (lf 123709622509721) (lf 1144050110474928310)) (node (node (lf 1253401) (lf 12482895930) (lf 1253401) (lf 1253401)) (lf 11585104750433446281258) (lf 123710025195735) (lf 3383707)) (node (node (lf 1319071) (lf 138553498501216) (lf 1319071) (lf 1319071)) (lf 55531042086981) (lf 131407143297191) (lf 3244349))) (node (node (node (lf 79791760605864921497911300) (lf 3441023) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 88859811120685952352403462) (lf 14698602707) (lf 15839592656)) (node (node (lf 5704425491) (lf 126454307012636) (lf 5704425491) (lf 5704425491)) (lf 1433771) (lf 14967070931) (lf 17114816731)) (node (node (lf 7969822190145161560200) (lf 14228676692) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 8389107757) (lf 123709890896033) (lf 3408153)) (node (lf 10805829785) (lf 1035941177349128326) (lf 57731139051561) (lf 3342667)))) (node (node (node (node (lf 1204359) (lf 3318163) (lf 1204359) (lf 1204359)) (lf 15235063971) (lf 1925315) (lf 59930565189677)) (node (node (lf 385041) (lf 1695879) (lf 385041) (lf 385041)) (lf 128105521160357) (lf 134704738771093) (lf 2023603)) (node (node (lf 954848893111279762) (lf 11543273516) (lf 954848893111279762) (lf 954848893111279762)) (lf 12550824083) (lf 139103053766869) (lf 14093884496544902529118)) (node (node (lf 15944730714125) (lf 17046683720) (lf 15944730714125) (lf 15944730714125)) (lf 1499295) (lf 57731139264581) (lf 3457321))) (node (node (node (lf 11074084997) (lf 3178861) (lf 11074084997) (lf 11074084997)) (lf 6778331173) (lf 15906480269) (lf 16980484301)) (node (node (lf 5435957257) (lf 94568200896536) (lf 5435957257) (lf 5435957257)) (lf 129204227498147) (lf 122610110881991) (lf 974903)) (node (node (lf 100615582834835) (lf 12214460470) (lf 100615582834835) (lf 100615582834835)) (lf 12282388631) (lf 9298154428528259072156) (lf 3227907)) (node (node (lf 6936696433977169445004) (lf 123159530176596) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 680003) (lf 9003074083391570215076) (lf 3522869))) (node (node (node (lf 1368199) (lf 3506553) (lf 1368199) (lf 1368199)) (lf 1026913085091496068) (lf 15101206673) (lf 17114718383)) (node (node (lf 12013707411) (lf 94568469331996) (lf 12013707411) (lf 12013707411)) (lf 130304812884109) (lf 123159866687640) (lf 8389615723)) (node (node (lf 1261021641035644936) (lf 123157785346106) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 12685107371) (lf 123710025162911) (lf 3162383)) (node (node (lf 14966579355) (lf 139653278580836) (lf 14966579355) (lf 14966579355)) (lf 97926090784102505085681668) (lf 9076843046387410583718) (lf 3342661))) (node (node (node (lf 92919001391241) (lf 10470088732) (lf 92919001391241) (lf 92919001391241)) (lf 100617059377319) (lf 1744981) (lf 974899)) (node (node (lf 1677893637) (lf 100066832859176) (lf 1677893637) (lf 1677893637)) (lf 1958063) (lf 16846119067) (lf 2072701)) (node (node (lf 50031738724379) (lf 15301640259) (lf 50031738724379) (lf 50031738724379)) (lf 12685107373) (lf 1013431976446263456) (lf 3244315)) (node (lf 123705863938201) (lf 12101532530700077023300) (lf 15638257833) (lf 3424597)))) (node (node (node (node (lf 1597603) (lf 3375461) (lf 1597603) (lf 1597603)) (lf 12013887651) (lf 6241755205) (lf 59930162339885)) (node (node (lf 1302673) (lf 15033171975) (lf 1302673) (lf 1302673)) (lf 1044928033423917192) (lf 8117540287063797563540) (lf 1859795)) (node (node (lf 1237015) (lf 13892943916) (lf 1237015) (lf 1237015)) (lf 169328817618980) (lf 139103322218709) (lf 17114783983)) (node (node (lf 85837127663781805736280084) (lf 14362992726) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 17114292407) (lf 13134550210374361710628) (lf 3260715))) (node (node (node (lf 13221601413) (lf 3309935) (lf 13221601413) (lf 13221601413)) (lf 55528357404677) (lf 778319) (lf 139104127590573)) (node (node (lf 10805715085) (lf 13087473688) (lf 10805715085) (lf 10805715085)) (lf 1053937981860438178) (lf 9076798002144061571270) (lf 7986798647)) (node (node (lf 118209782161559) (lf 123157516910646) (lf 118209782161559) (lf 118209782161559)) (lf 12416639145) (lf 69825498701915) (lf 3293443)) (node (node (lf 8117414155484147122316) (lf 139652204838996) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 1728707) (lf 108203214782563847118798918) (lf 3473719))) (node (node (node (lf 22541129293829) (lf 3375485) (lf 22541129293829) (lf 22541129293829)) (lf 30239321546787) (lf 6107603027) (lf 16040960209)) (node (node (lf 12013756563) (lf 13087506460) (lf 12013756563) (lf 12013756563)) (lf 1062952877763674252) (lf 6241869851) (lf 8523833403)) (node (node (lf 119307280490633) (lf 139650460008506) (lf 119307280490633) (lf 119307280490633)) (lf 1548349) (lf 8265145767599913156766) (lf 3326223)) (node (lf 1318945) (lf 125907840311429) (lf 7047274597) (lf 3408201))) (node (node (node (lf 1155085) (lf 11543830572) (lf 1155085) (lf 1155085)) (lf 127005875298467) (lf 1531274456545771588) (lf 811091)) (node (node (lf 46731190509573) (lf 11274879016) (lf 46731190509573) (lf 46731190509573)) (lf 1466419) (lf 68725718605909) (lf 14020088513050138345532)) (node (node (lf 10404369013426501148690) (lf 16912449603) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 139100906021037) (lf 7181475939) (lf 3522845)) (node (lf 10805780625) (lf 647245) (lf 7449976939) (lf 3359063))))) (node (node (node (node (node (lf 286725) (lf 3539287) (lf 286725) (lf 286725)) (lf 2617548835) (lf 1695949) (lf 109412288176133265261609002)) (node (node (lf 112711552868493) (lf 1105987) (lf 112711552868493) (lf 112711552868493)) (lf 10920940892388331929636) (lf 121510599237843) (lf 2056437)) (node (node (lf 117108257235091) (lf 123156577386536) (lf 117108257235091) (lf 117108257235091)) (lf 3959873587) (lf 68725718556749) (lf 1139548161054703804)) (node (node (lf 120409073885339) (lf 1695816) (lf 120409073885339) (lf 120409073885339)) (lf 139100905906333) (lf 15504023779) (lf 3178789))) (node (node (node (lf 2483101701) (lf 3539301) (lf 2483101701) (lf 2483101701)) (lf 55528088969251) (lf 15906513101) (lf 15906726061)) (node (node (lf 1433759) (lf 15436144742) (lf 1433759) (lf 1433759)) (lf 32438747504683) (lf 1761367) (lf 16980549845)) (node (node (lf 47832447000599) (lf 126455380754476) (lf 47832447000599) (lf 47832447000599)) (lf 1499191) (lf 139103053717709) (lf 8523849825)) (node (node (lf 121506572230797) (lf 15435874383) (lf 121506572230797) (lf 121506572230797)) (lf 1548449) (lf 128108474179749) (lf 3244337))) (node (node (node (lf 1105927) (lf 3506547) (lf 1105927) (lf 1105927)) (lf 125905692565667) (lf 1958095) (lf 13503516619794991923246)) (node (node (lf 936836693155217544) (lf 117657945423896) (lf 936836693155217544) (lf 936836693155217544)) (lf 59927477755949) (lf 9076798001593970114710) (lf 16577781975)) (node (node (lf 6715326495144419672198) (lf 12482797626) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1531963) (lf 69825364418591) (lf 3482023)) (node (node (lf 2080595991) (lf 139652339056726) (lf 2080595991) (lf 2080595991)) (lf 55531042054213) (lf 135805324288167) (lf 3440955))) (node (node (node (lf 40133852274697) (lf 3539325) (lf 40133852274697) (lf 40133852274697)) (lf 56628540203047) (lf 14430150867) (lf 130857723298000)) (node (node (lf 46730922074131) (lf 117658213859356) (lf 46730922074131) (lf 46730922074131)) (lf 3154468903) (lf 14832853203) (lf 16980599003)) (node (node (lf 7969822190145161576596) (lf 1597519) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 68723570860077) (lf 123710025212113) (lf 3277079)) (node (lf 88521357631641) (lf 56630687899719) (lf 57731273269289) (lf 3195211)))) (node (node (node (node (lf 1204357) (lf 3244383) (lf 1204357) (lf 1204357)) (lf 11208532131) (lf 1794255) (lf 16040943787)) (node (node (lf 918828891648401540) (lf 647175) (lf 918828891648401540) (lf 918828891648401540)) (lf 128104447402149) (lf 134705007239381) (lf 2056439)) (node (node (lf 117108257235077) (lf 139649252048936) (lf 117108257235077) (lf 117108257235077)) (lf 12282388643) (lf 123709890978005) (lf 1139544861982818492)) (node (node (lf 981886983952629915) (lf 15301640264) (lf 981886983952629915) (lf 981886983952629915)) (lf 1532063) (lf 15504007331) (lf 3260711))) (node (node (node (lf 4630814725) (lf 3457383) (lf 4630814725) (lf 4630814725)) (lf 3020234789) (lf 13758931085) (lf 16980484325)) (node (node (lf 1140957193) (lf 17046757502) (lf 1140957193) (lf 1140957193)) (lf 10994736881380318601250) (lf 12618104419007622332438) (lf 1040503)) (node (node (lf 84023517438318590189256710) (lf 12214362166) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1396180759362289686) (lf 9298167940976811344076) (lf 3187075)) (node (node (lf 121506572181645) (lf 17046683727) (lf 121506572181645) (lf 121506572181645)) (lf 1597507) (lf 9003074085041039229092) (lf 3424565))) (node (node (node (lf 581639) (lf 3424633) (lf 581639) (lf 581639)) (lf 125905692565637) (lf 15101206733) (lf 16040943791)) (node (node (lf 1812127763) (lf 138548666662936) (lf 1812127763) (lf 1812127763)) (lf 90673421238057828838834188) (lf 123709622493337) (lf 974953)) (node (node (lf 18143619768341) (lf 13893058618) (lf 18143619768341) (lf 18143619768341)) (lf 11585104750433446281242) (lf 140202833862875) (lf 3178761)) (node (node (lf 14966595743) (lf 139653010145376) (lf 14966595743) (lf 14966595743)) (lf 46734412128261) (lf 9076870068535266394310) (lf 3350935))) (node (node (node (lf 84122371432581) (lf 10200743943) (lf 84122371432581) (lf 84122371432581)) (lf 96218610196643) (lf 14430134419) (lf 1007735)) (node (node (lf 15944596496389) (lf 138548935098396) (lf 15944596496389) (lf 15944596496389)) (lf 16040452267) (lf 16846151899) (lf 17114816699)) (node (node (lf 1269787) (lf 14362894422) (lf 1269787) (lf 1269787)) (lf 8389107741) (lf 1013431976714764496) (lf 3490073)) (node (lf 123705863954585) (lf 40136939708425) (lf 7047028777) (lf 3342675)))) (node (node (node (node (lf 1335431) (lf 3514795) (lf 1335431) (lf 1335431)) (lf 11476983971) (lf 1925339) (lf 68726792478765)) (node (node (lf 647185) (lf 14227767303) (lf 647185) (lf 647185)) (lf 128105521160329) (lf 121510330671253) (lf 2056419)) (node (node (lf 954846693886673028) (lf 13087637548) (lf 954846693886673028) (lf 954846693886673028)) (lf 837769598262853778) (lf 121510733455517) (lf 140204578824415)) (node (node (lf 51129237069845) (lf 14227767375) (lf 51129237069845) (lf 51129237069845)) (lf 2089143) (lf 59930430971973) (lf 3522857))) (node (node (node (lf 13221568645) (lf 3211631) (lf 13221568645) (lf 13221568645)) (lf 55528088969221) (lf 1695823) (lf 16980484269)) (node (node (lf 3288604689) (lf 100065759117336) (lf 3288604689) (lf 3288604689)) (lf 129205167038635) (lf 122610110881943) (lf 8523800679)) (node (node (lf 118207768879251) (lf 13893025846) (lf 118207768879251) (lf 118207768879251)) (lf 12282290327) (lf 9298167940976408625308) (lf 3252619)) (node (node (lf 8117288054694580748428) (lf 125358553464916) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 811075) (lf 9003074085041038983332) (lf 3359031))) (node (node (node (lf 1630343) (lf 3539321) (lf 1630343) (lf 1630343)) (lf 1026915284114751620) (lf 1008921229322190992) (lf 140203773485287)) (node (node (lf 10403111059) (lf 100066027552796) (lf 10403111059) (lf 10403111059)) (lf 846771849111306380) (lf 123159866671256) (lf 8389615707)) (node (node (lf 1261025489527685128) (lf 125356808634426) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 12550824091) (lf 140202833862815) (lf 3211535)) (node (node (lf 1302679) (lf 138553901154406) (lf 1302679) (lf 1302679)) (lf 97926681115943859833552900) (lf 9076870068535266164902) (lf 3227975))) (node (node (node (lf 684626317392527492) (lf 11274616839) (lf 684626317392527492) (lf 684626317392527492)) (lf 127005338443943) (lf 51132995624981) (lf 1007715)) (node (node (lf 46730922074117) (lf 102265856147496) (lf 46730922074117) (lf 46730922074117)) (lf 26941189365801) (lf 9224371956933029675162) (lf 8389501021)) (node (node (lf 32437673615379) (lf 15302418532) (lf 32437673615379) (lf 32437673615379)) (lf 12685107357) (lf 1013430876934635680) (lf 3277083)) (node (lf 10805813393) (lf 12101532526851584983048) (lf 15638241449) (lf 3473749)))) (node (node (node (node (lf 873787397950718084) (lf 3391845) (lf 873787397950718084) (lf 873787397950718084)) (lf 15235113123) (lf 7315497029) (lf 68726792233005)) (node (node (lf 1433745) (lf 15033491552) (lf 1433745) (lf 1433745)) (lf 1044936279962468488) (lf 9003002018649834406036) (lf 1859763)) (node (node (lf 30238247673875) (lf 116559775957036) (lf 30238247673875) (lf 30238247673875)) (lf 169328817618964) (lf 123709890928797) (lf 17114783967)) (node (node (lf 85837127663780156267462668) (lf 15033172047) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 17114292399) (lf 13134568224772871192612) (lf 3309867))) (node (node (node (lf 11074183301) (lf 3342703) (lf 11074183301) (lf 11074183301)) (lf 6778298373) (lf 909391) (lf 130307497500845)) (node (node (lf 14026940557) (lf 10201137176) (lf 14026940557) (lf 14026940557)) (lf 1053944579064430763) (lf 8191327264458147414166) (lf 7986667575)) (node (node (lf 100615985488019) (lf 125356540198966) (lf 100615985488019) (lf 100615985488019)) (lf 12416639129) (lf 53332690034719) (lf 3326211)) (node (node (lf 8117414157133615890572) (lf 123159664394326) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 1859779) (lf 108203214782563847118798886) (lf 3506487))) (node (node (node (lf 40133315338245) (lf 3391869) (lf 40133315338245) (lf 40133315338245)) (lf 30239724216359) (lf 5704933395) (lf 16040927441)) (node (node (lf 7748434236364146507923) (lf 10469572636) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 8707709974640019669132) (lf 8255168603) (lf 8255266875)) (node (node (lf 119309428007061) (lf 589891) (lf 119309428007061) (lf 119309428007061)) (lf 4094124077) (lf 9371954918371161129118) (lf 3178773)) (node (lf 18144022470681) (lf 125908377182341) (lf 57731273498697) (lf 3457353))) (node (node (node (lf 24740957921293) (lf 12214255623) (lf 24740957921293) (lf 24740957921293)) (lf 6715398561535624495238) (lf 1531274456545771540) (lf 811059)) (node (node (lf 5704491029) (lf 11274936360) (lf 5704491029) (lf 5704491029)) (lf 450611) (lf 51133398294557) (lf 139105067049149)) (node (node (lf 87421711769747) (lf 16913031292) (lf 87421711769747) (lf 87421711769747)) (lf 139100906021021) (lf 6778806307) (lf 3178785)) (node (lf 123705863905425) (lf 745549) (lf 7315742763) (lf 3408215))))) (node (node (node (node (node (lf 548869) (lf 3359067) (lf 548869) (lf 548869)) (lf 2885984291) (lf 1679555) (lf 16040960235)) (node (node (lf 95118293049477) (lf 1597575) (lf 95118293049477) (lf 95118293049477)) (lf 10920940888539839889416) (lf 121510330785989) (lf 2007267)) (node (node (lf 117108525670547) (lf 125355600674856) (lf 117108525670547) (lf 117108525670547)) (lf 3691405331) (lf 51132995575837) (lf 1139548161054572732)) (node (node (lf 120407194820755) (lf 14227767368) (lf 120407194820755) (lf 120407194820755)) (lf 1135011022429847708) (lf 15772459235) (lf 3309861))) (node (node (node (lf 4630585349) (lf 3359079) (lf 4630585349) (lf 4630585349)) (lf 3020202019) (lf 14027432077) (lf 139104127639781)) (node (node (lf 1695919) (lf 16912449543) (lf 1695919) (lf 1695919)) (lf 32438613270563) (lf 52232641470487) (lf 16443547861)) (node (node (lf 47832446984211) (lf 138550008840236) (lf 47832446984211) (lf 47832446984211)) (lf 30239992635415) (lf 121510330736797) (lf 1040481)) (node (node (lf 103914654638229) (lf 15436734566) (lf 103914654638229) (lf 103914654638229)) (lf 1515681) (lf 134706081079461) (lf 3309873))) (node (node (node (lf 73735) (lf 3252619) (lf 73735) (lf 73735)) (lf 95119098552453) (lf 1712209) (lf 13503584176538449985582)) (node (node (lf 1204243) (lf 123155503644696) (lf 1204243) (lf 1204243)) (lf 59927477723173) (lf 123709622509781) (lf 16577781943)) (node (node (lf 7896026205551489900678) (lf 13087752250) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 67624059232299) (lf 105784551419033653416149022) (lf 3514795)) (node (node (lf 6375596055) (lf 125359358771296) (lf 6375596055) (lf 6375596055)) (lf 46734143692805) (lf 128108608413863) (lf 3473723))) (node (node (node (lf 40134926082057) (lf 3359103) (lf 40134926082057) (lf 40134926082057)) (lf 88858040197222780681601030) (lf 14698586323) (lf 15973843152)) (node (node (lf 1946329107) (lf 123155772080156) (lf 1946329107) (lf 1946329107)) (lf 7449468967) (lf 16846135515) (lf 16980598971)) (node (node (lf 7969822186296669536392) (lf 1695939) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 68723570860061) (lf 123710025179345) (lf 3326231)) (node (lf 10805829789) (lf 98531217785703672605851654) (lf 7047258185) (lf 3244363)))) (node (node (node (node (lf 1335429) (lf 3277151) (lf 1335429) (lf 1335429)) (lf 11476967587) (lf 1925327) (lf 9224444023324234498218)) (node (node (lf 918828892453707908) (lf 1695751) (lf 918828892453707908) (lf 918828892453707908)) (lf 101716168335497) (lf 121510599237781) (lf 2023651)) (node (node (lf 117108525670533) (lf 100067101294636) (lf 117108525670533) (lf 117108525670533)) (lf 12282388627) (lf 139103322218715) (lf 2089087)) (node (node (lf 981886983952621714) (lf 15435874376) (lf 981886983952621714) (lf 981886983952621714)) (lf 2089147) (lf 15772442787) (lf 3309863))) (node (node (node (lf 9463472261) (lf 3539303) (lf 9463472261) (lf 9463472261)) (lf 55528357437477) (lf 15906611405) (lf 15906676941)) (node (node (lf 2214731785) (lf 85772107743256) (lf 2214731785) (lf 2214731785)) (lf 129204361732267) (lf 12618104422856248573974) (lf 974951)) (node (node (lf 84023517546408279781031942) (lf 13087719478) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 11437512780695877238806) (lf 8265136760400524181660) (lf 3195139)) (node (node (lf 121508719730837) (lf 17047347326) (lf 121508719730837) (lf 121508719730837)) (lf 565315) (lf 8707908163813707907236) (lf 3473717))) (node (node (node (lf 1122439) (lf 3449251) (lf 1122439) (lf 1122439)) (lf 774711505958748292) (lf 123709085556881) (lf 17114718439)) (node (node (lf 10134659219) (lf 139648178307096) (lf 10134659219) (lf 10134659219)) (lf 90673421238059478307602444) (lf 123159866687700) (lf 25233899624)) (node (node (lf 13745439023113) (lf 116560715481146) (lf 13745439023113) (lf 13745439023113)) (lf 94905178115550791936065562) (lf 123710025195679) (lf 3211529)) (node (node (lf 10671579287) (lf 126459138850916) (lf 10671579287) (lf 10671579287)) (lf 55530505150469) (lf 9076870068535266394278) (lf 3547567))) (node (node (node (lf 92918464454789) (lf 10201653272) (lf 92918464454789) (lf 92918464454789)) (lf 100616656707747) (lf 14698569875) (lf 974947)) (node (node (lf 1946361877) (lf 139648446742556) (lf 1946361877) (lf 1946361877)) (lf 1433767) (lf 14967070875) (lf 16846250171)) (node (node (lf 32437673631771) (lf 15033172035) (lf 32437673631771) (lf 32437673631771)) (lf 68723570745373) (lf 1013431976714764448) (lf 3522841)) (node (lf 15100813471) (lf 57729259986953) (lf 15638257893) (lf 3375445)))) (node (node (node (node (lf 1335443) (lf 3228003) (lf 1335443) (lf 1335443)) (lf 12013854883) (lf 1053962173398220994) (lf 68726792429645)) (node (node (lf 9961593105864873607174) (lf 14228185172) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 828755251310133384) (lf 134705007206549) (lf 2056403)) (node (node (lf 954848892909928580) (lf 11543314476) (lf 954848892909928580) (lf 954848892909928580)) (lf 4093943829) (lf 139103053766813) (lf 17114816751)) (node (node (lf 51131384569877) (lf 14228774996) (lf 51131384569877) (lf 51131384569877)) (lf 2089135) (lf 13134568226422340206660) (lf 3195179))) (node (node (node (lf 10000375941) (lf 3244399) (lf 10000375941) (lf 10000375941)) (lf 3020201989) (lf 663631) (lf 15906480301)) (node (node (lf 5436088337) (lf 102264782405656) (lf 5436088337) (lf 5436088337)) (lf 129205167022243) (lf 122609976631495) (lf 8523800631)) (node (node (lf 100615985504407) (lf 116560447045686) (lf 100615985504407) (lf 100615985504407)) (lf 16577388695) (lf 1826911) (lf 3260675)) (node (node (lf 8117414157133615939732) (lf 126458065109076) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1614019) (lf 1892455) (lf 3408183))) (node (node (node (lf 1122313) (lf 3187075) (lf 1122313) (lf 1122313)) (lf 1026915284316102788) (lf 1728595) (lf 9372022478413690945710)) (node (node (lf 12013723795) (lf 102265050841116) (lf 12013723795) (lf 12013723795)) (lf 1062952877763674276) (lf 1794139) (lf 8389615675)) (node (node (lf 1261025489527668744) (lf 126456320278586) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 12550758555) (lf 140202699612375) (lf 3244303)) (node (node (lf 14966579351) (lf 139653412798566) (lf 14966579351) (lf 14966579351)) (lf 125908377247941) (lf 9076870067985174806694) (lf 3342663))) (node (node (node (lf 756683911430455428) (lf 11275395112) (lf 756683911430455428) (lf 756683911430455428)) (lf 127005875314855) (lf 46734814781461) (lf 1007699)) (node (node (lf 5704458261) (lf 11274838056) (lf 5704458261) (lf 5704458261)) (lf 26941055115281) (lf 1810525) (lf 8389369917)) (node (node (lf 10404224882845128286226) (lf 15435874371) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 16980091067) (lf 1859683) (lf 3440925)) (node (lf 123705863938193) (lf 12101532530700077023240) (lf 128108541542568) (lf 3490133)))) (node (node (node (node (lf 1089541) (lf 3424613) (lf 1089541) (lf 1089541)) (lf 8338730055520019054755) (lf 7315628109) (lf 13429788191944845590604)) (node (node (lf 1695889) (lf 15301640199) (lf 1695889) (lf 1695889)) (lf 1044936279962452104) (lf 9002984002601856041108) (lf 1728691)) (node (node (lf 47830433718291) (lf 117659287601196) (lf 47830433718291) (lf 47830433718291)) (lf 169328146415636) (lf 139103322218701) (lf 17114718431)) (node (node (lf 85837127663781805736230924) (lf 15034081376) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 17114292383) (lf 13134568226422339960868) (lf 3440941))) (node (node (node (lf 13221666949) (lf 3482023) (lf 13221666949) (lf 13221666949)) (lf 88255274378863047984037892) (lf 1712335) (lf 139104127393965)) (node (node (lf 10805715081) (lf 10201194520) (lf 10805715081) (lf 10805715081)) (lf 1053944579064422562) (lf 9076798002144061571222) (lf 17114783975)) (node (node (lf 118208171532435) (lf 126456051843126) (lf 118208171532435) (lf 118208171532435)) (lf 101717107875993) (lf 69825498701911) (lf 3350935)) (node (node (lf 2214846491) (lf 125358687682646) (lf 2214846491) (lf 2214846491)) (lf 1613893) (lf 108203214755541699262988326) (lf 3522871))) (node (node (node (lf 22541666164741) (lf 3416479) (lf 22541666164741) (lf 22541666164741)) (lf 56628540153895) (lf 6107619411) (lf 15906709713)) (node (node (lf 1220629) (lf 10469629980) (lf 1220629) (lf 1220629)) (lf 1062952877763625100) (lf 6107586587) (lf 8255135803)) (node (node (lf 119309428007049) (lf 1597512) (lf 119309428007049) (lf 119309428007049)) (lf 4094124061) (lf 9371950412022486253726) (lf 3162391)) (node (lf 18143888220177) (lf 954875284410613892) (lf 57731273498665) (lf 3490121))) (node (node (node (lf 86321394720901) (lf 12214919222) (lf 86321394720901) (lf 86321394720901)) (lf 8486322024707295297670) (lf 1531270608053633044) (lf 679987)) (node (node (lf 5704425477) (lf 13892911144) (lf 5704425477) (lf 5704425477)) (lf 483379) (lf 53332555767885) (lf 139104664527037)) (node (node (lf 120407194837147) (lf 17046683715) (lf 120407194837147) (lf 120407194837147)) (lf 12684992669) (lf 7181492323) (lf 3244321)) (node (lf 15100813465) (lf 876621) (lf 7449960547) (lf 3424599))))))
set_option maxRecDepth 524288 in
private def p2425680 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6623bbc38b151d1dc639389ba8ec70d640e58ab68ec30df4383419983320c644fc87768003016c0008a888e6b1a6c24e400180020164398c05d1179137e37184818dca105a0bbc6e102571a94048c529000b0e0c3834001800a046c02e805700021ec43a387f70902000e46e8987068207c408581608003001402c8091004a008c001800115460c7c09582ff0ec605dc39a87728903001402c80910046009c001800114f604b43b087310ee205e426f84db090127ce1cb89f295830a74106829e957f295c23f4abd84920a7a55dca5706412ae6189831100392ade17580a8800b016c0028a88956b0e045434ab38b0a16aa558c62d0b592abe30884f70e052ab631a866a955310ac214870295431b8438148638c5a1b8435187028ef71d14428400580ba016400288bc855b20fc431426d84da0a6a003c26f061a0ce2002c007000a046c057805d0156009401180270042015c00f834112be2614445877b130e0ab42ec8aa912620e4405481eb02c2041400e824104de0a5a156c88b130a257c1a0829f053a0924120898d003a2a8408282ac8ef7222c4c2877b0bb22aa44988aab87220e4c0544aa98d662a9e17e8aa5946e0c7a3bdc88b130a0d0414f829d0492263455080a903d61dec0b4898b0996262422c847f0fea1fdc3a2874710421ec4540898f04ee24c4551c2fd063d2a863d082751262263c17e85790bb62a7e18f8a9d943a166a3bdc77b150a0d7c3f78393071a1d2c49587b515371acc54cc2fd06552a5e16a82d70866022a547c38d01512a36410883f0fe927d60e580a88f4309cc14e479f8e8a1eba3bdca8d15091dd63a4877a880320fc3d0400780ba001c48b42cb93ea20720bdc85f103902c62ce8a84800f001405880af00b20254048802500460084003800300020da419187a90f5a1d2c3a187b50eee1e7c0cf82cf0596136c20f85fd080610043f487310e721d843ba812b025a05ec35e8a8e952b0a7c14e820d04a92a3e182832a951b1fcc2818a8c800b00145474a938c6a1c12548c46709392a3e02d8a8980ba23ea543c7050e1a1b8c50a4a7d8d4618ec1c08a708f2f07fc0b1478d8d4e1a6c2c48a7d093d024e36084be800b016402e88bd00ae009c011802500b2017402d82590122024c3c68327000a0c7c3d7874510420d0414e85d90b3615e42f9898e800b015c0108023004a016402e805b04b20244049878d01620c9c0028797150d2a0e42c87708f2f0da418c82cb0f5a213c3cf459d92d61b3a156c0a903d60582002c09300b60ab4544809100b21e34193809300b62a0c0128023004e0014000831f0f5e1d14410859b0b3a17f415587970e621e242ed82689507001400085790af609a41558a830f112a363a18777033d2a2602d805d151223ea545c6a30c761c12544c05900ba22f4156825900ba015c543c98d122e0d041248296950b140c2414a8390b21e5a53bc341052d29d623f896b941e212a156c3690559100604980050f2e100453b46f592d60072156c0910126016402d878d064e000415680b1015e02540128023004e00840038005063229d43d687af0fc61f943a187450e5a1cc43bb879f104220cc3c4819f059e09a42fe86f5150315e42ed859a94ff225c4cb80a88deb1bd430f4a7d820a007253dc45908fd207e23480dc8f37213c40f43ff928e220c00e43fd83fe271a156c0b1015e024c048802500460084002800307fa0ffc53d836302f60ab43ba88390f3529ee18c87ad0e861ddc3cf819f083e0b3a53cc1ff0ae910062008173055929de3f28771012a0244003800302f60aa42014a7586d20c643d687430eee1e7c0cf82cf083e136c2fe84028f1b001400180010256099c3b288390f191d7e42b875e8ed305443da88690ed11d5604b84030eaa21643f24a738a521c1a538c6e10e0929be28d849c94db1194260482b909e20aa3dfc7490f7d219e434886694d7213c4264a698b0a17c42e741cf904e212206ac1cf01aa0512533c5850b9d299642787b88fff213c3ff4a6383a213d2530c5210a22105a52fc7490f65297623284ba94b7054c52cc7ab10be1daa52bca2d0f61295608284690939294e2f1898e94a30e544fd484190821a02527c09700d61d4c42b874c949b030414d475b81020b7a39fc0970e7e1d6a525c22d063529261b58a4784720c6a522c21504fd290e0fa80a8948307bc10080a8947f184437d4a3d8f6a1d2c51dc8490d9d28e618d8a378f661b3c3a4885493f70d041cc80a900e627ea51ac6310b5928ce039829c946308cc18d4a2f93f22182516c7470fed28ae17f831c94530b7c16d820f057d217642f885c944f114c2b84a2594462122413c869104d288e43487b49443002404b872f10b21d5250fc0090e671cd43994a1d8f5e286e41f8820943311ac2624a1785fa0c7250ac5130a4a105a509c11b06592846211866a941f217c3f84a0d8a1e147c20b4a0b8796282600484030e66211c3f34a078a361c0a502c4f714071bec42e8a018e8227fe42586ce93fb105429949fb853a0a7c106827e93f31d0c3d649f788a619a239ec0090e7e1cf24fac85f109527ce1cc80a893e3212c4f7c85f0f5527b607e831c93d71ca44c849e987021c124f3c6e90dd6105a4f2c5f313c709dc14e49e1929225544a789df878a11ea209c4130039277628b852b082d276e255867f0659) (ReplayFast.packedGroup 6 0x26bc4c08697156a1a142408a8709be1b8c50a870d139a2cfc0d3849907b20444067868d0dca10842b681cd0abe13041f583bf13261b9c4ad87e905fe233c5a38b1b063a1eac3d787410e8a1dac425882102ae1b3c033866f121a166c11c89290be62ab23b7c6e10d0a1b8c373895b130226bc26f87e905fe1c344e687471376131c4c989c516361ac45a247498e921dba18cc2ff04660c645a1ca5902ad1c363708ab5119e26bc371898109be1a145a1842b13262c6c5a580ef0e1a23ba5a1c6e11686274c4d786e313021d1c4dd8a150d2e1a1425080df16962d362f3899296972d1c3708ab5119e1b9c4ad82ff0d0a1b8c4c089af09be1fa418e87ab0e821dac0ab805710961b3c35786b313ae250c319870d11de264c591890d067627925a1c6e1135e26043a389bb09be1b9c4ad86950d0a18e41eb85ab150e16cc2ec835b04420bfc51c86af0bde275a55ac6e1135e1b8c4c087471376285426f86e712b61a144c987e916362ad44e983d716852ad63708685130226bc26f874713762ad449489930dc6285458d86e712b61fa417f823916952d0e34b86850932128406f8b4d16852ad631f8ab496971a5c342831b0f5e1d144108a390cde1ac42cd89c5077e132424c4b478dc2264c58d8981135e137c373895b0dc61a143f48b4b01be2d1c5a6c2ff15ed2d1e3708981135e137c3a389bb0dc628545a388cf1696037c34286e712b61fa417f8697168612642158a87070224a45a68ae513a52d3611c8b4d143a0c825a1c4c916852d361df859b0cde1b3a5a5c6e10e8e26ec5a388cf0d0a1b8c373895b130226bc26f87e905fe285434b849d0942132421583d71326271454389d316361ac41c08929169308e451c4b478dc21a1437186e50dce26044d784df0e8e26ec50a8b47139a076c59f84c7138a1ac44c9895b16922a1c386835b11de03bc17f831d0f561d044258b1b0d9d2d263708981135e137c3a389bb0dc628540ed8b3f098e1b94212857103b2157a5a3c1db135e26040f088ef0e1a0e0c21981b903a206f4068818e85bb0bfc3d587c3063a0c6c077822104720b725a2ca3706392d0e4e286b10d9d2cfe34b8685167d2d0634b8685093205742504b3f8aea108424c4b3d83a6063a3bdc77b0f252cee3a28792967304d406e4b378d621164367896b08f92cd62f785ac903b20743a0884b0d9e19bc338859b151a11fa599c14106712cc635989428fcf1f9c201481d8fe220745934b2f8af2165a596c13b09810b7649482dd11dd2cae07e8b298a062772593c59b0cf611fa592c3c514f527761e284828e1b27741c1870c96470784562c06702ad1d1e3708981135e1b8c3a389dd07061b843428981135e2b12590c6af13ad2c7e1c2805a963b0e0c02d4b178be216b216ec38505b92bf607b847e8e8f1b84373895b05fe26044d784df0d2a1a14477835f01fa0c743d587b10e821d1c42587f7162e275c4c98b1b0d9e19c423f83bf078a274c31c8afc96371b844c089af09be1a5434285d90bce274c31c85ab163310843354b178dc21b9c4ad88ef06be03f417f831d0f561d044258993162b1abc589c5e10d9d0b7604481bb05ba05b4150834e962308e44e944818dc226044d78480961f0e0c0f8805b086606f23f4c9af13020d6c1af835d11de24a44ee863f0e191ce620187390fd12c3612e832a96170ba410a82be8edb20543b64a0d8d461a542c38a0d0e051d0e3d687af0e861d14430882116131bec33a8598960f132c582c72913992c0e1ae8b0185fe292a56ac5850be22b5257fc13b06712bf62f785aa95f71aec12f832a95f31acc3674af793e20c72521c37f07560e645214af58092012c1974af384be17941434af1958a1c1421484de95df144c57647fb81ee0c8a12bc8690ff50946128800f04ad1d761b5831a82030024080872b10ae1d72572c69715c92bb623384a095cb126437186e507ae105a567c6a704960f742d84ac990e6236c4708ac90bb22b3c47388dd0bc223ac2f388e90b0a2b942268aeb11de1c8c47686a30c5a198c3248a0d082e1b943814aeb8c9e1afc4f385cd0e4215441f44ae98aa21c82573c139097d2b9656488dd0bc223ac2f388e90bb22b8433588ef0c5a2b8e39188ec95c3193c3344adf8d4618b43814add8d461b842c286550c4e173c30785ad04e209d41c7824905712b6e32586230cc12b662a6872095af088418d4ad5848616b2569c6210b0e16aa568c10d093d2b3e567872911d92b3e5648acf0e4e23ba567cacf0c9e23ac2f088dc959f1764331862d11d2179c46e4acd91de2b2e1ca88d495931b3c35988d50d5a0e5447747e388a615ca396c72d0fc6100a563c5790b312b1602d87070903188c31984808bf717ec2ff85969513116425540b387ea02cc1f947f381ee0c7433f847e8ef31b6c1a5474b8b361cc650e831a8e1321840ccc84f0fe502be35b832c80bb07fc1d5405b8e121a14386400180b60004544405985fa23ca012c2ef0539000602c80010e6100863f2840280071d1c3bc40018002046c057805d0156009401180270042015c4c2888b0682066446e800303e21ddc4a48ac505fe0c843d487b10e961d1c3e087f708fe19dc1a64199911626140cc877712912b161ad83aa873f24ac1ae890e873b0e741cf80a895871c9c4ad4ab785620d62547c6e70dda27620ccc2ff06be)) (q (ReplayFast.packedGroup 6 0xbf457d452d880a10342964ba78d621acc49c4ba58c6e199a4a3c94714c2235a5d1c1910a652e8632586250ccd2e7e1b680fd0b2b0bf4359831d0f561eb43d8885f109e205442588610fee1b3c23e84830cee165437d4b9d840227ca5cbc34107552c4617e86b30bd208cc51c4131820604c40b24ab983aa0372508c087034a2ae41ac44778cf611dc2cd47b984b20caa2d7c2490b0a16ba02cca1100b21ee2583c45908f91ee61b582c109ee1bcc3948723139a26bc45688cf132607fc583890d06820eac5ce89430d660bf43dc85d90bea2c4451c47b98de626bc45681ff06820eac5ce87b9070e1ddc039845317020a7c2188039011d1ee64a181ff075626044d784f70a220dd40d78b9712b615a436b81650236075419683a10f720bcc427866310c228fa5cec1ff07120e441c98387015206c42298b80960f1c8c1b5822d160e14d417e82ff1737250c5ccc38912b52c1e3918729139a07fc35886b316ea27144a180df160e0cf409d8164972f19a4335842f0c0e105a5cac1f103fe14c25c9c03d022d2e4627284e309752c863568b2092cf0e2447a45358bda28e202cc535072a259c02c4b8d86ea2352533c93511fe2bec4d3405986d6299c27b80590e122e0c5c6893d0c320ab43a1831a971b0dac5c5c6b305fa28e25c1c239045a241a575cb8915c11c2632786bf0bde16142e78b5500a60ee42208ae1089a2baa02cca6700b22e0c424885510d21f3c3e087b30e1203f45c585f717220bf45c64b9186d6292c47f8b7d0dd218842c3860f05420e3c47a8b8f8dae0d2a5c6c8f316062dfa5c5cb8b05fa0bfc5bf4b8b86d6292c52488ff10ee2df448386210cc22e2622989f2970f0bf45254b858d2e1c8202cc4450c9601643d5885f10962e0e5c18af912612e0e58a86cf0d6624fa02cc36b170603f4191831d045a01625c1cb7d045a2c0c4108b7f871e24aa5bec8f914c22342533ca670c9e294e52985ed0bc22422529ca5311f5299e5be843f08a6299c4f94b7d8bb219a2533c8770bda222a4b3c39512cd27ee12b884892cf14d450882c10de62df45bf81ff06820eac1c783870a4206c45c08a67088a103c4b3866713f619025c0c07301892dfe1608b7d06d613dc45d88c1116a1acc17e838f116e1b5c5bf866b0cd21844217864b0df6105c43285110f9e22bc3d980fd0e112dfe2ec85f5147208e44644b7d8de610fc229856b14ce21bc4f94b7b81fa2cda533c34107560e3c1cb8399070e02a40d78a6693fb102c4fe45358e5214d24fdc341075606bc4fd8a6780a2013c0b049fb8bea2de41a08399072a0e5c05489fb14ce16141f48b5496f3111421f86688b6b16d434385ae96d311642564a6780e6058414f8ac1026a092c00e45359422231c27b8535120a0dac1c7839512a624ec18286d716061acc3d487ad10d2213c3da886106562bec37d82591392186435f89c70c9e17bc53345358de611cc29881f1133e22741b584f706820e5449d86b305fa0e3c1cb839912a602a436b8073075606bc0b0811b065a1ee43da884f10d21f1443087a906961bec16188208a6314d42048530942303dc5b484f706d62dd439489e7063a1e4c17e8953071224ea4f3c4f70e4627344cf897108e61bcc3d587ad0f62217c4278815109621843fb86cf08fa176433b84590df626f430886c114222db421189e70e42193c4e48b15131528462ab8a110a592dd63398671165d2da607b836b09ee1c243d587ad0f62217c4278815109621843fb847d08ae19c433b84590d9e1bec39185d90c2218645ba8b6916ef13dc07b87b1102a1fdc23e8459138a1eac42f884b0ce21b3c2ec845709061dac4c985e107e2275c0a986c5023619ac2b484be96eb17645b8cb690bb22dc433586c1087e11342b484bf097601441dc83eb13ce2dce327872096e317644df896d1132266c1f489890bc227045b7c58516a92db62ec866a96d31594335470986d613dc18e83230f2619cc33c867f05fa088411c870908fa18443f8885f10961b3c39185d90cd610fc229844d0aca2da4456877712b52da65b38b690e42194c1c7839916d7220c0544b698d1e1a0c36185ad12792d9e376894713cd2d9631882de96c716142c3865696c31a0c34382750ca2173a5afc2ff06c20c8229cc45f0a7212a25aec8570e5600225adc67b09512d6609281528ea3211c3a84b5792d611ea5aac6bf0c9e17325a9c6bf0b1a1a825a8c68d0d062d3e319870296971b5c37d86110cd52d1e26084c308d61572597c31d14ae11f258dc43101152b96250849b08ca134a55ac0ef15591fae3f58402955b055c52c831c950f0bf41974a2b8a52127250ac35f063927d619c82ef13e928062fa89d2894703dc0ab449b89361a2425142ad8cf219f437d82ad0b3115fe2bf85811411208617e875c8fd3048408e8a208f3f08cc551479386c228aa3b7c3c5165d1d1618f87418cfe11f2386c79f0f251c2637d870908f9137e11989d28903049435e832c87b30f942df42ad855a208216ec6e1135e1b8c4c087471376285426f86e712b61a54342870d139a0b744e9863907ae2b942d585b3150e131c2ec822106b6271435882ff14710b76370870d139a2ad446789af0dc626043a389bb142a137c373895b0da21a5c34287e909020f6424e84c71326271458d86b114020b721ecc6e1115a1d1c4dd80df0ede) (ReplayFast.packedGroup 6 0x1a023c0c8430d01181641886048b07205c2c147599032160a270c80709c1118e3f6846284171e0410547578f06082a04bc759012d1cee3ab809680131cec00447378e6e00223f4c0490fd12b7635f8adc880710f4201457f876a15fa578c3b715e11e361de878c949f011c5274b0f8a322cfa506c3bd141907962958b0e8263079409845af8be216ba5e0c5db158d02be18280ae957b17d455e47a186761e82135c04b04d5099e025826684d3012c13444638766118a2c1c3b50b05191e21e86468c8b10f432245478876151a2a4c43b0a910f561d783d487a70ebc1e9406b808e01aa034c04700d10f9e02683e6825f0124097412d809204b25b0c5f316c12d8e2228b6295df1a9457743df876e0f7a03bc04f00ed01d6027807488ab10fc22a414980a205220a2c0510289051e0288146948b0ba4522427d80a609f213fc05304fd1576221855c88e30eec23843e1876e0f822afc4430abd156e221855a87d30ee41f44657888a195a1f5c3b907d501e6027807881ab014406a45bd8af216f25dfc9570bc225225dec5510add2eee22c812509551d9e3b387cd10791cbe39780089773037c0db4bb784be0a1a5cfc2b305ad2e5632185bc971f214450d859e8f931f3c3e44b4b869a215c18d49fd869a215e3d487c190d21f02427c589043d213634a85ce908319f42cc472b801208fc39588570f091f962cc867d063d1ece2f686ce8e6721a4420453182f2002439987728807100c32287e510b220d2296c35705a9016602c852d0a621eca3f8c073170205ac2188037011d1ece1ca85948a6314b442689fd0a611eb636787ab90aa212c3e7885f0f661fc43a0c741063914ce217843105b514c637984730a6614c427b838916ee0e241ca8723115a233c4ad8aab01ee114c5ba87930f561eb442f884f1096218436785d9169527f623986f3172a0cf45b8853309ee0e541c48aab13fa1c8c5bb890d12b623bc4c980fd0bda1e4c5ba8a3696e3004c028800b009e045c0b049fd8de611cc5ca853313fa14c40398391072a0cf422989e507562e0432b82d30ccd2dae329866690b718443be484d8a5a216c4264a618e4622b24a3c94d16d5216e4a383610dae07e41bf8aeb072a13dc1d5833d10b61bec3918611135e0e54456838906fe2ef45b88aaa90b70d8436b82ff10b6219443487cf0f821ecc1a5879306360a8407b822114c218c416b494787120dfc0c8894d1106251c555862516e3020422986670c1a0b6a575c33b0755298645882331191213629687290e460e544e647b5884610bc33345358c6216d2296c05909ee14b429a890f122e0bf43da88d306da03f45cf8723063a248c49487ab0e12217c5be89248f6b14b402c853512362454530890f0d6621ec27b84730f6a24441b087231252192c42689f31423114c333484d922e18443108923109a27862f386ce8f6b016429a838f0b2b1c8c49445358a5a11cc37987230a6a14cc2ca8931128623541b680fd071e24ac17f87b4843308643fbc2170d411ed643f84f716ea0c743d5885f10962c54367893f0bb22baa2caca1116ee0bf427b8595129223744c986d701fa0c743d587ad0f62217c4278815109621843fb86fb0c2203f435984f7173e1b3c23e85d908ae11645b8459596ee0bf427b85950f6a21cc07e8b9f063a22843d5870910be2df445247b58de611cc4fe853316ee0bf435989e10f6a2e3a5bec84b16291ed65ce82fd0d6627cc1d184530cd6199c2ec864f0d9e212442a88690f9e1ed43d9832d063a046c06f80fd01ee23ac4578afb02c201cc5be4b8f96ee27cc229866b0bb21b3c51c884910aa088443487cf05ae1f043d982a1063a03f45c788d693c313dc23986110c6221343678b150bb2179c57589ce909b2134425884f10be21843f886fb0cee1b5c4f04b7786da0d8446b4a1194220e3c4c94a1189ee0e3c2cac2fd0d6623bc1b680fd173e0c744e987ab0f6218c442f881510961fdc3678b15090617642f689d7077e16bc486453589ee284429a8445087e24d44a686b30dae0d845bc86670bb21844501453596ee14d4445895f0b2a264a5bbc92f10fe250c2cacb7714c114d617e86b3142214d44438883115a298436b83610dd22eea29ac37f03f20eac508853506820dfc0fc8bb9177a16545bbc9f308a62e822cac2fd09ee233c4ad80f706c20c742ca8b7713a615945db866a977b0dfc530898113e60e5c0408a289773064427b86250c6229844a3897511760d8407b85948a6b28441bf8bbd0a6a27cc1cb845301022e84514453585fa1acc4ad890d0dae0d842f685350d9e08844248bb905ad2ef60c886250c6229844a38b7d12ea0d845884a1194220e3c4d74a1186fe0e3c456898114c218945084bbb8c9618945d086630aca176439086cf0d1e21243078bb990d20a843e0834a976f17d45dac3430755284653082b50dde284416d4bb388ee11ea508c379142114b602c852d0e5224824f3c259053914b623987290e46262c49d89cd0d6614b446380f7071e254c1b089e70f2514b617e86b3113a1bcc298837f0a5a2e541d58341071e27cc4828953010217b41b08a39162208845b289c68efb193c3314753812e1d4c42b877c97631b145344baf8c6209242da4bad813a026c1d044c381ee233a25ec4bd0d22130a299c405081a14ca598c6ad16612eae11989229753))) (q (q (ReplayFast.packedGroup 6 0xf9440084ad0cfe19ec1978c590b7d200635d880510021efc3ee832f0cfa16fa654c67f0959329e31b8bce994b08e44884bf38b2e2fcc1f94ca38b0a162413f4ca18d22127a0ebc1d70291327e3ee87f4993b0f942564b4396860c8a5b3c51916cd2106420831a99370f145fc4c99877e128264bc5f91411325652f831a9927037c24e47698ed221ca648c4c10976075c0678144968f12f40ec8b4698e331c42d54c8f877e16aa646c23312a9322e22c84a89913119424c4c8780ae0fda642c67b0b75320e2c586a099030494240867f095531fe41385ba964703bc5914bf584662fd2638c04107bd31be1f285ba8fa71cf43e94a3185fa28c2631c6e50a261c1a5e8cbd1122104664a68c6f0c4618cc6318c71179d044e089800d023131f60fa83aa8ffb283c3fe4c7b81ee260263cc597151b2a3423d4c778526094a5fcc0f717f131d601e85b098e731bc5e8862b18c531c6372870698df1c1402d86e318c531b642a87491645318e4a6851318c531ae0f0815098d318b43828af10d2a16aa633c5850ba5319616e8ade98c714945e74ab18bea2ac2630c92b0dae250262fc7650259316e1748c5a98bb08f418f4c5b842a0aea3f9c9ef141e1fca5fcc23317f219f433d8abf063d2fe61198bf898b31f743dd4c578932315624e8c53807e0f82628c519089a15d2627c0d70291313610b827c989714342a6856e80bf017c0768156942b03bc50a4c398c2630e2624c45f08c22822091c30d061e0eda08fc123023e28825d2c4511749311e2a88a5c988b0dfc1d54c438c322fc2620c2f104f930fe2cb867b08f517fe2ff8732987b18bc3108bce9877117423f4c398af62fc261bc64d0ccd30d60df834c986715ec2cb4b0d860a2c32618c30502420cb2617c67b0b7d30b632586e90e4130ae3f3857d143d30a60bd8a0f07a208d45934351860a0d42613c0970f4f1e9c17c4c2587660ebc23d4c23838a0d4257acaf510f908962be8224980b011c6028754984311ac3504c1f86562f241964c1d8aa215c260dc5890b65306602f82350511305e4d5801b0022006441f485f932e217a5e9c6e50dc623040088bd2982b1b8c3728bdb8c5a2f6a609c44d0ae12f6e4d18633003600445ed4a898d622a22608c62d1245303e31688e8981b0bfc5eb47e58c2218ec4aa82330fc90896112859897a7230437186e517a5302e033828698033004182892c98130eec1de86a089c31cbc3c444d988b605cc27e84d909c1301e26c8546980b0ecc1d7847e980718ec351870a89b3116c26c847c8ea71d4c0f14c0187660ed4399407b861208942be84770e65010e0cf848300f60efc021481191fe004400d801910212ffe1c083aa97fb116c27c847c97f71b8c313870a90bf004442f4bf98b3620944118a5f145a0c7c33f8afc979b00445e64bab845a2eaa5fbc44d0cd5011e024804702a52fd62bc85df0b312fce0bd87da97e308bc2cc4bef8236054a5f6c9350036004400c883097d703c4281847c97d30f142cd4be78d76097c2ef8be58af216fa5e7c011179d2f8e0e881d909e92f861c08bdf8c6a016a2a0c61100b514ee29d85410ea90b3e17b807d059d2f7648d863317ab00445ea4bdb803220525ecc45d08f92f464a68bd097af03dc18e4bb982da2ee25e8cbd717a11e76004879d05552f5e383805b0dc61b9431f801097ab006400d880697a7006c00c883897a31c1c02d86e30dca18fc5e7c01b00320ffa5e6c01b0032205a42fc01b10bd2f2612e8bc897970a945104bc984b61fa25e3c3c709052f162d885ad08560f7a5e1c22f05111ade35b832a9777271c2f48904967f1a1434b849c9673114c2ba4add88a619aa528c259065e046c0b1828f02c9291632a858b0c1d1cd6343873493030bf4439831d12fb27bc3db49798de213d24bac4bd097e1b141f349718d4e161c350431186260c44208496d820a2ce24b2c3010606287a4afc42f08561282497c6ad164209ec409491580de031247cc57b0e65236e35385b28bab13a437885d511770c441ac489782d60584264814891271a2c34f84a0910f234411988e890e70bf419645d58de21044434831306b117462e8868f0ba921a60c4841090bf006437a485985b60b543128631003600441294847872e2942422c5f115b9210e35e8bba803b227400e483f915220fa41cc86f107120c643f88308deb225c37a482d913220b240cc8a51031205e4398816902b228440a4813915a204a408c8771021201e43d88069007222c40144179126105a3e6c8910f990ee602a83b8875b22141d643eb80a629121f4c44107d10f9e22083ea876310e41d883e6882f221c20b401b8036105a008c011082d006600c8416803b25c400e483f92fa007241cc8bb003920c6497801c905b25b400e481992f2007240bc8db003920564ba801c9027260400e481191f20072403c9150039200e4af801c8f9b259400e4411882200721dcc3b900390eb61d6801c87770eec00e4407880e00721dbc3b700390ef61de801c8f231f343c840979026025a004c81300111f5640988108e6f20e439b4583908e160a3c5c8470f151f3e42387d480432164010472f90b21cba3cac7cf0f291e8e3e787a28f03217c3c047c390be1f0a3f6c81510051f7e40a87de8eaf20fc3ab47dd907e20b23c1c83f0fb9138643484e0841721a41054681908a) (ReplayFast.packedGroup 6 0x17742bc83d88897112c1fc4cf987860f245044681895a1fb43404ce9881633a23cdc035052d066637d886103321e6c61f4cf78e4207642ad469b959e0f7434d85870a4e14540084cf5893e127421483e099e70144029833899e30a64019829c99df091c14f469b959e043c34d84a0985f30bc2564ced86c20d744934ceb84960a7a674c4150a5d339e22284430e412bc6351862d15e21c1434a85b294df131c5374ce58b1619242eb4ce380ee05a2018c165006205a22e3c5c707cd338618683b8993717ac64d4253801a005c1294cdf81fa03bc4614b33861e2cca66ec5850496090c1dc85d29657274c4c98b2b1375336e077831c979b27bc42e831b0cf21bea470c8e1179933661ad84f7165d335e23284c70d4a146c62b49fd85fe1b5c4fe875c98431bac3608c20970b110422184450d822e142624cd186c60d3250cc411105a0ee402886c1143132c620b801900360eec1dc882d0aa21b0426284bb0996051218ac01b062932b623780d109e9325e00c801102212efe11688f2862b00640088417062a30225cfc625173d2d9e119830301c60c7a440c47f0cf6165a3f2c6730cfa334436747d18fca255c2ed86af1102254c393895b16ce25644a486cf10aa212c52f8a0f1656253c3e88cad05fa2d9c4ac831b063a08e407e8911129e0e045df47e58fca22044a9872712b62d9c4ac85f30efa25241ca86350bce24ac4888b498d660bf41b48b48985715ec6154b9d82761b242648a6c855b08e43a182ad0eb92d9e5ce88819962220464b86ce910322045b389589103220464bc5e71291220664b8881116d325e425817b10aa297c3f2894512220da411c831b064619f406f80fd0b32253c30884cd0d4a146c59f8702928b0d041c0805c9103212c50780ef19ae08e4115823d12220e045df894f17c225344408945129613dc28f850f08fa120c5e7845d08b60f2c64b4cd7909605ec507885514be0c8c18f835b0fa219f433f894f0b3211f4441c61119a91f9647a85e90466220c45b80ef16ce256465886cf10aa212c52f8a0f02f60c8c18f835b06d21f4433f8911129e1f9423e8cd589ee016a658c6b30d5a32c2441c8f5129233544a7888312b60e544958b6712b21f445884b6786da2d9a3bdc2850ef61b3a441c94919aa253c4a688830e4e1c8c4a9895903fe133428d87d10aea114c5888aab1255335611985e901fa334e1e2881c8fa30d6c1b48bbf12210f4e5ae87d107a533461658598999f0cfc09b8168999b0cfc4f24ccb893a126406f83bf153a0c8a664cb6712b1281e3528a06998f1abc3674cc5878a11fa661c31b0cfa166a660c22b143d32fe2f78585197b1a8c2d54cb38466167a658ccad12b5079e0fa81e6994b19242c585ce991f192433141198d4a04620f3c1e7015116be2c28631049216bc2d682df00761a9c21683de98d31a8c6344c738e4e0b7260ec1f1172d2efe3528c72973b1ca44a94b7d8d461c125b7c5ef16dd2d9e39489530e46256c5be8b66971305fc27a4af78d9e0bf40778af696fb18444a68883072e27cc52084530cce192c38f8a2716fa01644a74b7d929a14642868bce96cf1c8c4ad872912a625344418b7d129e2e244ab864f0d7e0e541cb89f312562904055845315c22e7465f86670bb217cc4aa8c1d129223d4488822f177e289c5b38720977f1acc4408945129614dc2a889510d9e21244258a2304ae05ec4ed85990b3e049c094867d079228841954b899106253439489530e46256c5be894f0b6e32cc4a88bbf0d5e1b3c424884b144621746478cb10a9a2e2435786cf109605ec65f866712aa30746528bc099632df44a7872312b61ca44a9894d11060e541cb89f3125629042298a270ae613dc26686fb116e19e42404c8f96fa253c65e88f510a61f7c424882704ae220c4a6872912a61c8c4ad85b7196625444a483e5177e1abc32186530b7632c452085770cf615e427b84a912aa14dc35385f50ae2111c32d8c8f07e532f6424882711061ca44a9872312b616dc659895112920f945df86af197a190c2e0825f195932f6441894d0e52254c391895b0b6e32cc4a8894907ca32f44aa8b89197f25344418b9d0cce30f64a68c3c973b15342868b9d0ae132f614088530fbe212c0bd8849104e16dc5df89490d5e16442bc8bc10bee16fc14183f7088e19a265dc22f1973329c5e04cb38d82154426383e714b932c6424884b104e21742dd86750df52df65be872312b61ca44a98cb10aa2254422c86b10a6e25246598ae112ae32de1f284a904ae32d64248b14996725344418b8899632df4391895b0e52254c4a6888317121c8c4ad872912a6253444186690ca62904657c0590ae12df65be8948994f05ec4ff4c1d929a2e846534b7d96fa22dc65785d90e52254c0ff872312b60e5449586b3110625344f98453015622044a2894b00b20bf43678a27183a212442a853712a2288c12b8a5f15122a6418e811b0252032406f80ff02c2288403988f4995f176419e8341125623d43598b1105fa1b3c4aa88490bde288c57d895696fb1764391895b16fa23d464d89550bde255c58a885514be2f5c17e8cad872a24aa5bec5d90bea17cc4aa89570ede05ec5be4cab85fa0c6a52dc12505fa03dc52d8bd68a93202c2a44a2184ba096c5104c598c6216ac2d6866b049a10841ef4805844216c2400c6bb024a)) (q (ReplayFast.packedGroup 6 0x24fc213ca1b178106a60e981a302ea06f404181b70e1e1c8c4a085d517da06145d6417582ea109c6b34175884e2504487836b01be074c05581a3071e24ac63082ff0f261ea43d789f90f82286c430834b069a0aa415282a702da06e404180bd035224f411c817483532b1c5f681a90c22199c38f88ba835306a437d4ac78c42192c33341a98dd62b1c2a681a8958f13d42b884671276140449b441b8bde2b820bac941121e24cc43e892d0b2218646aa84db158e190430386690bb2167c20d875502ea33e44984ac78cce19ac32785d9158e24fa213c0df121e068c02d85d50c2218b4319893d17da1b9438386a5047224dc2138943071e0e7c19187b10f5e28b450d89310bce2b5e1e28880884f068c2ea805b0c662fb437287070d4a074c1d5870f175a34346878185022a06e40ae80bd0aea358a0e9c90f034621fc49a81d301be109c49589f312861b6c56b894100b618b4319893d073e0bfc11c831f0f521f041a6816d037200dc0464ad7926a21fc521c9f31ac920ee0d489408eb706140dc4427926a21fc3bb41d38eb6068c0de84331a0625040d181bd0eb6109c21981b71076074c45dc571035120ee43f893501520bcc333475b834606dc0b681bd121e21fc49a808d007227cc3bb89431256354c36d8d67126a2bc449e823905fe2d2a2eac62300b5125e04382de8693025c41d41a3869235640d141998c320f140cc43498a3a24ec39481a39282148c2958d4f0a2e2fb445d86a30346352c3428687127621fc49a87271286192c1cb838f0c1e0e7c15989f314861d6c63b866283472504291893b1176145c2958bed0d0a1a0c3438d4f0346354443f89350c960e5c390860f03ce0a840ec838f13e624ac33382ff017a06cc0b6818f0692005c3e282b913f22b5c16f41a389ee037c5af81a3092e0e3c1cf8d5f0c1618342ea89410a5224dc5ba87ab1ad71b3c6b4c5d90cc5125e24b88bb1acf25046b2c723128522ee28b852b1a9e22ec38244979286125c49b80591282148c6b1c7271275358642a884b14be1d1650787449abf0bac15e4d5d8b6610a41ef48bb8dc62fb22eacd590a3a06a6394893a83472d7c48781a301be13dc0d485d5126e14a40878107092a35744a088310b1e22ec4958d55127a188446d4d5586d6186411c8a2e91771bbc45d45d58baa35526abc6210b5917565af890f034624d428b852b15e2353c5f6893d0dc608e438286870d16183c1ac86490c9624ac1cf893f16420bfc2ed8a3883532d7c0d481a301be00f42ea8d57128214a428b852b07562fb437187050d46094412a8341002e04526abcd571ab23576293851517d9355e5af890f06d6037c0d1803d044206a427b8d57125628bc30c893d0756357412180590686042c49b4d5d807a20c40838d5980b224da6abc6ef06b2084418988308bab088448784f710fe18442178d4f12820dac517892b0baa2fb4377862106b2084412a4d4f885e353a517c6d7145d2d7e6ab8d58945f2d7c51786fa9aaf10bc3128bed0a2a355c49b4d599ab206a40d682db05be083c4188103020e24dc02c89410a2e14ac1d58bed068618346adc2930cc535660d6810f007a24dc16f8d578c6a355602c89409aa7352c4a083611255352e1ad8d0d1a9618d41cf4d4b86b63434006887f126a016c681851717da0e7c04382db05be0abc01e81e7036607440c74d0d801e352c686805b0a4624ec1c78d518e4e250a686c6e70c66188c5f68517030a1c1c3458d0c9a9f145c6a6c62317d9352e31a8be1010e340c28b82db056a2fb26a4c06702a9351e1188223143d35163178621182d350e2a884cb0add2f0e2f58bc28f7f1efc4124d418c6e189460b4d3f856a1894324860e9a7b140c07e8d3b88b22cba69cc2dd0d4a34de28987029a6b184431a85991a6708e44944d31868201cc0b04a6f88ca29ba697c05300aa1742692c441088a1742684c6b91a4933e61d78cf893b71af44ed4a2180962882640c6bd1901047e024811e89b31b7c26c453b887614ea642c6b91909312619d8d088b5f17bc2d743d3875e0f4a1d9c3b3189127d667989f499bb17c466e469b8d4e1a6a019c33b0065285617f8a1483131bc40c4476f8bba1dba537c6a514dd2ba63608ae8965b1b245964b358b0a2cd2558c6a315611d6e1bf875a92db11b44b64bdd8c6a2f72497c92f16612cce3648b3299f71b2467d4cbf8c5a32fa5fdc6a317f5304631a8c10948b1ba45224bd592362f525e7c94d179d171e02985c687cf01541f34d2d8d1a1a3c695c2eb05e6183a68bc9af0022345a694c4e30abd1c36386831a9a4f27bc56b4c9f8af211641f283c50b7e327c23f4d2587ca11642bc85dd078a166c40d882304ae1f7c51684ad07ea11fc08d805701be059a691c2b506b1348631587049a33097c68c4d1f813601cc0a481689a3b143428c801a9a370f2411e859a9a3317944004d17935e006c00c88129a2b15e42ee85989a270e14315805a9a230e2c1ac820f057506260c48313002e10546864d0f83120c4c00b84150dce0ddc686c35907160aea642c257104e32142564d0b84ee1b1c6334d0998fa2aaa633c5f118cd341e31387049a0b13dc4ee40338f4209cc682803305310fa602a83e89a0b027403a87a09a070e0c295805a9a031a7c25d4cff81e22ca25f2c5dd17c933f61f084a099f711b40a084c487b3) (q (ReplayFast.packedGroup 6 0x161451a402f805e31f2158c02f056121660178858991f00bc68e4af1805e2bc2634c02f192d316e0178cb0862b00bc18a469b805e1a6a624c02f18912d1e0178b4683cf00bc0f34c53805e31a2008c02f002100660178018803700bc00d4aab805e2aaa1cec02f073927ce01789f293eb00bc4fa4a0d805e2832520c02f14811d8e01787628eef00bc3bb4847805e211a054c02f0151309e0ec81d5097d2fd64948bc386d627625c7c1b3037a13a40c74b8581120b54299803d03792ad655a8bd696f300d41f04a058be2281255aca570fad2a7e1be8d52952f126401f849c94cf126424e8aa918a5281666e8298933f19cc07b899f0ce22d2a4d7c0c1053915061ad85408383054c0ab81c1016a309a4d5c4ed0d41201633786730932201424e49a78b161bbc69f480581be0efc54f47e182a60fd408d83e314d91f6e07b86710ce61f843ed8a5f141e20124d1c35b0635267e52b831e933717bc3108c8e8e1b19cc3868288932f105428988c0930b127401f812292c730443188926929b1bbc4ea89270b1634fa49ac9bf0c76247a460c9b911da149c28a8c16911f14a4289852511c1201657e831f077e20123ebc3c515f91efe1b48a168e631cf43eb46b781c603cc39e4497824a31ea222c3e50951110e07e879e888308cc614420b8afa082a21fc21504f910d60f08ab4884f04cc19c440f845a0c8a206c52306fa016a202c0ef06450a161238496823f08b441040a7860a1ada04fc32309ee0d6c02d402f887e00bc2228666805f00bc1408b790bb2029c31685ef1356047c3918d25135e28f404f411f8882111435586ad0d5e1acc35889af134e24d44cd8c5b170a1a5419a85d6814f268c5bc85d9005e18444b18435081a103c21f8443080a029c5ee822f084e0e544d786ad0e62269c4c288ff132e0a146a58cd70a3623844cd856d0ae213340ed86cf1182215442580670e921e540bd8bc302aa017c11282f505ee047a142c22f130a1ab447f89970d8e258c4478441088a267c367884910aa212c12b879502f630e45f8859f0aee19ec1e185d704b20a1414382f505ee019c1f6853b118212a45ce899a8e630e546b94427934608bc2ec8281126a1cc44d787bf130a1acc4d188ff132e109c3b688530d9d23fe1e28b8f0d9d1efe393899e884f146c213473199561afc4d3809f0f7e2f02053cb790bb226ac69289350d661b3c308802f1356349449a86b3088211144248a23014e1c8c4d7838f0d7e2534673830506561a5412c85d6884f10fc221856d0ae2131c26681db1336352446040a79346212c0bd8bf5134d027e49a838f14ce0c144a6402f884e18c44d1840d0c6a350447f80a70c221cc46b889a71a4a24d46b3809f005e08845e0882505fa325204fc5db0d5e10fc2218729133e0dcc4a683a50dae28142b8402f91fe18c44d18d71134e176c16a8d71134e1abc206809f081e101439189af071e25346b788e1152e00bc14b8341118235d651b8a149adf1ca44cf843f088607e42b880590a3a265a6b3c427081a18d46a08723135e0e3c1b0894c8e63109c20686351a8223fc3988d258e460e544d74731888a10fc33485d90e62096449a8a99947a2a62398c6af0d661cc248dc0c9065d109e21388fe8e63269c13b8934884f246c308840f087e10142228d6f0cd2268c32085f3134e109c4a6823905fe0d743988bc099571b846734c5b8d86339a213c61119550aee21387ae814f184420680a7081e359c31a8bdd17b60af415d8c5b043a349447f8d71134e32ae206840f087e110c202838f135e08e43938bc1133e20946a58a5f11c20da41c48cab126934963738441088a08bc6ba89a71a4a175c2ec86830d561afc4c289af0e4e267c367884b06ee05ec383859f0a360f144cb4d758bbe0e3c6b9c9af0d6a32ea6b8c5f31a4935be2fa8b789acf26ac6b3838f1add359e4d582a10882029c2078445129a0afc15e8215043a359c4d385d70d7e35be39189ae9acf18c44d589a30bb61abc6b38d6d90aa1b3a6b3c36105fe1b5c3e4834a9acb08cc3988bf49a9707e4291857098fb0dd463e8776956f26d407b88c885632adc1bc82b11a9618dc16d4ab786f20ac46a582db002a003c55b862500350cc611989ce86530cc4339832894b329640a84d638cfa19bc1954d5f941e05ec5d94d5996ba1d326aac2cb1501354e3738d518d4a29ca6a7c2fd090135260928d489a970054040877690b30b6c31b88589a1f1c1421787069a1b06dc0dd80bb011931de289852517d931861c2863b0dca1c2a55bc379030a1bc41888ab698531f9418f4b4b81ee11f2572c0f5185103960728bd884d71e241354ae18a461d1c3834175926a05d40fa887f13e6250c0fc8d62958f19a4212866294870f9c26241d38d4e2b920d1c729128105d60e9838f1286068c0ba8be111771c8c4a041d3834605d45f0894110fe24d40e988bb0379074e49581a302ea2f844a0836105fe318443f893501be1e4c0e988bb8102290a0e9c7a90f8206e40d4c16d069905d60d1890f03a605d40de81b7010602f40b681a912860e3c49588bb12822b845f68ac7169624f25afca6b0d9d2d2e1b2823913f92b860d4894303a6068c0ba81bd017a06dc2778571071e020c41d88bb9256250c48781a300b6175416e8c650c222fb4383893d09de1a0c11c839f05fe1c8418d864f0f5e) (ReplayFast.packedGroup 6 0x165c37d83bf09ee126c5de80cf03de051206bc0d70d4e1ba4375899a909b193c2f9884c8e8714343a1484d909a2ba24cdcb4b13352dd632a858b0bad10d635984351ae21acc6478d8719c224dc07b8b750a02140c0bac94111aa0e0c0ba4d878d6610d46c0c39506b60e3c495835f1afb05d446a4d7993720d844a74d498706312269fc395127d323e64786af0d66338449f4d358c4e16ca647c4350d6635c439486b3191e10d404886ab19c2250437086a50be6193c3be8ac70c461c841c78557062933861ca8434995f1a7413b85d319e20702647cd83086925c6374897098d317c42c28acf18d21a8263ac525160931a613b81c118cd2ce6239888f118129ce62685b0886b024435686ab16622c843588277138a0cec5998993086a26ec07b85f30532281411089d30bce334a21ac6ad139a349435682dd0d5a2c845988091067609dc0a589cd0be60a746788a7300ae01d405f843507560e0c4774b0f8a4a137e2898d16863311b435041c1861e3382048c6ad01222434359839511e5024635580910632070426f86af0d6601641ca8ba7127e24dc2a8850d100b1d0c37486550e411d0e28c84c7191e004400c83b914b9137e04881c1072a0e5c3598ba710fe1544520844f944e27ca0e0c44f063202443568673115626b44e982330bd2137c402851d09ee23bc077836d063e1ec43d787430eda2cec30c899300ce0702402c6ad0d6227142638b31115a2aac1008b3889bf1ab469f844f8632024426f86b3100a1ba43758719072a0e641cb8ba710fe2fb40548a41161e113c65789369697146428e84c7189a31a424f499b898e313464448058d66024426f831902961aac4cd80591b060e54402499b8d66024426f839507320e5c5d3887f0aa2290451380a8900b24dc23280d7898e15440498d530d4e0e541cc838f072e051452080d7177a312c4b8851906291f860de81b506ea063a26fc31901221ab45988b210d62271440284df0d0a1ab435889c5166222b426387e111de07e428e857508a62aaa3f0c6ad0d562c8435889c51326019c2f684c70ce603bc1b6831d0f621db43ef87e1155a0efc0ed8c511912266c2868d16900b1ab435889c516422cc418c8091100a137e4dd80f700b2137c47781f9115a2aac2f78453144e19a4335854b0c9218bc68b44df8ce219cc26f48058d5a1ac44e28b210b0a2cc435586a708ca131c350830f061a17bc40983dd18ea127a18cc091063220143598b4b1af12c3e2638b0e96971acc0a58d83034e0e5449e8937193624c2402c09106321ab44ec89d30d6208cc2f489c51a7e146c3528465098e201218cc6b306322d2c3708d7897d70d7c4764b4b8d6635e4570c6b30d5e1aac351800515c2360c2a88721072a0e641c7893f0b0a19545f6850f08d6308427a80db03152b86351851f1af926160088019003620b2002c52300090c6635886ad0d5622b45988b21138a27642c282dd0d460f8c4dd80f7063223bc4c28b7509ee31924c2c2dd06b60da4545892887c7146c23284c70d422614644431987062b82048c6710ce6024407b83e306321ca447384df8a120db459743198d66137c18c8d7094df0e0402d431987c629bc18c84de960b0064008801b003929be26f80910d6635e407b86ad14dd267e281835f165d137e1f1809101ee1ab43388673139a2764477850317d62cbc3fc835b14be267c26f831e87c70f8c58286b31b012c163568b0487c702445a583e308e61acc6a48383072a05d21f1cb4b01221abc69a86950d0a1b8437589d5132217b403385ef07c534d65a586b31af216441c186a314e21c1c313851717b52d2e04880f70d5a19c4337867313b20e0c4cf89d3046617a418f87b10f5e28b450d8d3519aa2d2a4cfc0910d5a1d1c23986a30e0e2a2c27b899e8e1b1ca44dc41c18e1a0a1c17181c099b317b42f4898c8123336404886e10d6636046bc4d858022093a048ccd90d6602441ca89369b070e545d34d818e5235c2048ccd90d6602446b84c4d87ba0f5c20b801900360eda048c72919b21acc62680911af30e544a040918d6635c4352809106331acc56580ef03c20e541c7893d126224ac033835f063135de00c801b00222062626ccd90d621abc35586a71af235dc3598c4d1ae30e5449d4c4d8d4e1ac43578d7108ca31344c788eb00ce18b421a835b14e131363558c4c9aff1a9c2928d7d8c722a826bdc0ef11a535e635386b10d5e1aac0488d7793aa270c2328c4c99b31ab44e689bb19b20b746924d738596166a66cc6ad139a3364692c72913b1336635689cd0d4a264c0338a73086a02444774a738d4a0d6c53987071a1e1c142898d24989b0e5c2c2864f0bde1a842e78395189918f61eb863d0b692dce3278ae88fb71b845b943e38fb635141f14a6f8ce219cc37086a30c5a319466c8704834f1a94370855108ca131c28d8a6f01262a5c383856f019e069c0884d7187d22dbc4e043e38c9e17bc5b7866107c6111c1fb4d6f8bb22d526b3c01b1005268e52f89a29aa7014402a84c09a970f9c25d4d49921635244c84d3f9a7e264a6a4c9d1193626e221ac6730869267e356890d137624a4116899e9a7f24344e98c9b137534964778d1706d218ac4944d1d85ba29ca673c9b30a46238a658c51710bd32ae28b862b1021325e106827c992b193c2e74c7d97062eac4784a358492))))) (q (q (q (ReplayFast.packedGroup 6 0xc7257fc6c915fd375e50b8a571649375617e8bd69ba718e45ea4dd1803200446b34dcf9b96373637186e511c1372e28f863f00b52c7e2918b1e9b93148c3b04269841209a26e3c3af076a165a6e2c181036e1444290831386261bbc00c4dc38cd219ac31186569b8301cc0b54dbf8d4617d43168a0d0b5536f622c84449b7718b45068ab0993f177464f4b6580760f7a126c24d16c936e6318866a828311b40a084be9b6f17cc32b4db580ce17b414445338a6610c43da82ed145136c62958db097a31c1c3738bd08ccb18b42fa86649b6718cc02d4db18c721c2a6d7c7cb06e1282e1158a0a8ec31b9c3b04d9d8dce0df46ce4b4795be2d1c65f480988b611740bc450b943e20242854dad8c560ad416b475b8a2e1d6a3a2c9ef0e89366e1818d9a9b5717645604d358b0e34d26d4c5e70bf5315662a8c889b4f179c5684abf81fe0f4455f8da29b4b03fc1e88da314ae120a6cdc0eb1b35368e07f8c5c987703ac61d4da18a2631325ecc0eb17b12f7e1c28bde9b3f04e425e4d9d8e0e343c38285171a47188c42f43138626060469180189b37117459745bd84be16f26ccc25f014d34063498d0098eb144c63a4d9781fa285a6cac04900960ca26c9c6e70e0d364601d83e09b1f1ca448547318e620ec2620c5d30b9a08346204d8d886602326c5c32b065a049c5104d8392460f1448b4d55962a0f146aa4d81878a2a02515cd0913a5214611c83228f071e0c42849f58d4a042c515441d88ae12a20b3c5790bbe310a05fc6c90276059c0b280bf13e90f4e20e83d2911f223c47141c18d3e070459649fb93f612ba665c72913a92a362bc83c5151a166a55ac6e715691d064f78a0f0e81323e39189b88a7f14fc5444c778a0603f45834be98fa225525d9c6a5070a34725a3c429155111fe35285130a4a121423f86a1082e004400d80190779208e0858822964315742624ad1878a05ec5078bb313b92aa665f862d07be010459a4a798dce1c124cfc103021220fa41dc103021220b2411c10302121bd23a5ca57064511fe3718c8281af16343a5409181221abc359893f072a2c82048c6b301221aac06b847f1076208c5d388b511e621fc26585510c9e17cc5b9884d13ee1a5c1778ae7015120ee3598823127620ec0d1492f87ea02cc034483b88fe035c35986ab10462e9c479864f0be62b1c6558d4d0cc5201611c89208d9b1494258447f81ae0e5423f80d70d9a1acc04886ab174e22d44a08551099607fc5de8059126e312c40246cd8d6611fc411883a8ce71ca4466466d924e0dfc47645eb827613245ce8031038111fe06b86b3012219bc33686730d9a17ac6c08d831046193c1c7893112560f8c49e823308fe0c6c49b87a9099211943528ccb0f8231dc1a5862305422912411c39501ad17ae1ca88b48ac70e0454544b18022006c5f4447f8bda17aa21ac44d0ad90f8e3168c8e86331a9c56840d78d5a2cc404888cf115a035c0d3c3911b0d035e3568091119e1ac44e28b31027622b4355833d01ae243413b8b3306722aac18680731a620f8c40940d78d5a024446786b1138a069c26589cd132613244dd8b31067a04ec2f6831913a608cc1e280d7104628b423f856308690c663568091119e1ac44e28b310d56069c26489bb0996273439489d90e8e0c620d3cb310d5a0244467833d0d62271409d88ad02d2069c48680731555069e3568091119e2cc419e86b1138a04ec0188165125e26ec06f8673034e274c119831f0f5e286c06b8992834f2cc43568091119e1ac44e2813b067a00c40b284b1050224bc4dd81690d5601dc06081a714f201644ec492f8d5a1ac44e28b3102761aac5ce8105038224bc19c44b181be1ab404888cf0d622714598813b0d560cf41c4895b0ce219cc4e68b4703820ce44978105020626ec4cf88ee863316142f786a306320c3413d86a10962174a0d3c585115a069c65f86a305ba0c64554800f07bd0c662c288ad0c5a32fc35182dd166a0104409812306312b461ee8ad09b130f7c0448429037911fe33887df145a0fe423f805701be05826c3c1fb03d602a269fc44707f133862f9866299571bac2ab8720991f17bc3314c5b84ea02a25f4c01910712dfe0b2816b027201cc0544b4b8436183a570c0110032006c40a4ab586f61c124cdc01118b5216e4688cab11e11f6e1f48b6e8faf1bac626474b84f6174a384c8c50d72232a2f5c233078a19bc339874a80db01b40b544358ce2277a1f1c03d052d035e33780d6834f1a8c28d83e319121b8c3728c4c81af17ac5f440918d5e1acc5a58d3f086a2d2c35986710ce61aac6c1839512621f6c048893717ae1ec451687d70e1224f2048c6b30d5602445a584350296360c1ca81a712821f6c498867308ca2ba406b88d5127a03bc2f3831d133617cc42d41a78d56052c21a86b31696360c3ed8395126219c433986e1034e2b8449b8ab512791f6e1ca87db12820d845bf47db8aa21f6a5a5c6b1086a0244356814b0d5622b45988b21138a09dc5a589bb098e17cc65280331482323c628854b1a2d323e2f9803314820cec13b89e519e201d4060857296971ab40488b310d562c841c4895b0d6227146478b4b13a6264c33886731569323e456835b06be31244774b4b867609dc5998a0495d3131c0fc851d1779266e3558551098e119425f866f0cda1ebc4fc8a1b10c2) (ReplayFast.packedGroup 6 0x352c4758ccb1d2f18b43518d0307063a1c3824d9188ca132424e4b1d8a5218b458e4d4b939e263c3938d91121217d439489d50c5a1a8c53c895705fe198c3358561114a275c632864b084635dc69c84e309ca26dc6388d3d0d1e27044238d4a9b2302446c889b701fa140c3d587b29b2302443538d910d9e215452f8e971472292c110892519963a661c08af09d2f0bfc394895713aa18b453c49df88b2277a74ac5e7131d3a4e28f850f1d0e341c6bb4e919b663a1a3eac7d5180d3a3e09088550e92212412b8a2302a2070c4ed4e8d824207740a84e8b914a0e944f98e6f144e18bc310854d1aed3a262878d769d0f1b943718d769d0b07e41d54dc593aa0d6c1b5836d06c22494475895703f214741588def1032041c6e24def810e37ba741c51b1d031c8c4ea4e7f86f2392c0dc4e7d8e46275a73dc361147139ae17f8a3898371a9c24c8c1b1a6a119c7354e798c4218bc0084e778aa2397c3a14ca987ca32a2584c17b10ba2c226afcd5f1095376612f8d631099320e35f8c8281c7038c6ec4b178b0a2c5a59ec4ef167939d604882ff0db61cca260c46d026a1302739c3a5066e0592738c3ab03f61dda5e5c6db069a1de40b781711795338e0188ce299f307ec1d54617884611521d9c46108be0ecc67c86169cdf27cc6238a109cdb38a418d4beb96ee2faa6f8c1251be139ae31c8e69882e006c0088019076e0eec24c4c098d223022733c6970dca1b8c250895f00220f82732c2eb0c1d398e36b87329cc312cc1f44e5f8aa230b272ec3d30b35396e35985e9146e1e7a72cc5e90d9d2f1e07a8bc695db0efc5764a9d953a0c825a1c22d1685395e04087769cab22c41ad83811166394e17f8e51845a28e253cc37714f11b3628986cc95b31bac56c4e4f85fe08e41ae831a9c9b0ad416d4e4b8716079a5a1c06716850d4e1a982eb0571392628d8c959bc22b7a3e7c5f30e631afc64a4543898e32221d8c4590e62150c3f38a090f9e049c1d884ac8e63116454484a9024e1cc2723c5e7147136e62fa8db8876b02441e285e70d9e207442580eb01fe05ec1da8ad092e317cc5aa47d7894225c43eb86a09c8b2064721c5db1029320e3748c829c7f1bac27a4d5388d2119c0c74c5b838e21ca426c6b107ca17842df43498d5e073c1ec41c9887a0d243234093898e154423280930d82354c2ac8c2d0e8638fc2b681c907ce114c62d884c9c8318bc3354a5994b2285a71fc4c71779326606f8c989c7b03bc50b4e15823614dc2574df5989a37d2660cc4d0b55311e38f8a26971308e468a4559898e311a27fce15142d13e611e8cc088f315645c443b589fe13e423c83b4944b1b3c5128480837706ec05d81b697bb188c5ee4e3b824a1da271cc46b0aae12fa71bc0910bce0f1436787f310952abe2f386cf1096283c0bd8aae89db13b42af4e3589d6157a6a5c4d51a9538ce4a086a3127938c66ea8e2f92fa2a6a0e7c1cf0d9d38b608d8457098938ae3118a449c530bf417f892a9bf311ac2ab8df89c4f188c5824e258c462f6a654c6bd19512abe2f383c515ae2abc2414e2389a215ba609c5211825388617f8b2e8597179c36782cb15ad387e11c8e1d8fca28e270dc503166d302620b8c089c33116c23e4c098032302270bc8ed0a42272a0cdc503033537b62288dec991710ec6454e15824a296238ac7150ccd322e21c8c8b13310f3607a83cc908714dc42143b5876a166a709c309054e1de26e7ca93163e373a708c62d0e09383e31188e08df31be42414b658c2230442f48440885b10b45b24bf797ee31c663885ac9c1b0ac44874e0b85622062704c6e50a1e2b7a703c0ff046e0c8a702ca1f12ca089c3ae4e03929a305a440c8ff062e220266accd508f520e6009800b107135ce33e8d7298ff31fc4244e0186560cb413282630fd137fe07180cd02a1378634b86e30dca37826fec6e318e937ee47288d51a3223aa6fcc4c501aa13d230ec61d0c2a1faa6fbc43f094137d631785aa9be71bc43504ca9824a288c12b8ca89be303bc4c04de99bd212726f7c10f037937b631b866a9bd710fc24d4ca9995212026f4c499152e041c1db4d578b0e355a6f3c3dd021a126a06bc5850bde2cd42d580d71bcb01041db4de381fa375a58fc635163d378662684989a9b18cc6a6406d821a01b26a3cd470635377e2938515062533d60388cf49b1717842ed898c809b013402585be8c2f185c2cb4c098022006c60443cd879a120a5dccbb906990dee1be837b11a52a362ee8a8c91ff179c47f45df8d5e177a634c6a718d116f635d85bc98c31a8c6304cbb8846109402d4c2b8d7a362a4f1c33b13c5299e3528a668bbf177c65d43b5876a30aa634c6c718d127f61b289fc8ed302443b449818122260251cc091147137161bc8dc49b3b2a7c6ce45bd8bbe16f2554c6a31551216e217885a995f1a4c657484d8d82213224bc6bd092d327e35c8c9e945f0d845174c7b812231ea3adc37d0eb536b61bd8dac9b7b1ae46de43d98d720f62189c379062537763708706946b17bc51a4d1d8d4a3472630c51718c134c60fd8d3090e7024443941418d9205026c8c28114a531d628d8c749a6b1a8c69a4cab8d8232aa5bac6bf16e9035e36380d692c716444b1499788e6265a6a0c6351a8135163168d44887f10b46c842e985d210fa6d8c6a31b61376e0758dd98606)) (q (ReplayFast.packedGroup 6 0x2754352805b18761c1a37cc09313ae06844db82851d062722227c285139206844db809313ae0cc41d1844f098e31442b7854b1aee1754740444f91960a144e4898f0126275c04888a513821be45138aab0eee113a37cc98f13821be419888cb01260a144e48091114a07642af8415080a02a42298a110cd21764367884910aa288c52f8d4f127e0cec1c489090bee255c581863112491be6465809313ae02441c58391089f255c714893f09021edc51189ef109228544f088eb0e46273c74b89d4880b0bcc32b4093850a27240d089b70662232c04888a5074e0e3c4f9839512ae38a4229893f0686024c4e084810f6e288c4f78849142a1b3c47585d90a3a311c33441a1834210144ea872313ae1be402c8331050a2724452862f0c4235dc2a683a7089d068620289d50122068439189d70d9e176414289c9114a2b720d0c40513aa232c07b88551096297c742879311d6255c1ba88a303422492451c40513aa232c198836b1baa1fec49f822d0676242237cc8cb080a27544e786f9131d06864658285139203dc20289d510963a1447581f910aa297c3c9895700b211cc4528e4b03411be607b809113c238dc1e2884b141e1be41654405919603dc048898f080a0d6c4518ccb00b61a8c30889cf059625ac4f048a3880a0d6c4c782851392232c07b8091134a25dc45184f70a3e143c5178d77139e17e44f08a0b109510164c784051196303471b8957139e0ddc517852c9417283c3a284831c322f6411e8a0a945f0a144e486a31d25101604889ef10961b3c2ec84731d160a145fb89c8866302445178cff119610144db80f710aa212c52f833114822752198c85514be212c71f88cb080a26dc07b8a2f12123a6c19887451d221fea71fc8cb080a26dc07b8a2f1212024471f89cf06621aa42a0c5e90d9e21544258a5f0e8a30a43fd84f70a8138fe4658405136e03dc35189d51c7e21544258a5f14833a1452088ea9d0b0db428487409c7f28bc71f4405945e38fc42a8a5f050a272451784051b8a232c52088eb01de285450b8ea494830a144e48a2f121222940178957160629044924405921210144f7884b1c7f024467fca530d9d101635282851392146c66588cb188a33fc49288eb045a1012622c28513923a141c08dcb1d0d28be5178285139231146e286a50a36332a622ca2f050a272462289d50a3638fc31685f51d1138fe71f8957145e0a144e48c4513aa146c5f0892505fe3aac4e74e8b931e27844e74c4591960a144e48e8b03f223ac07781db145e1c8c4eb839501263112745ce3f12ae0bfc51788cb050a272475489d50e46275c1ca8093075624fc4e08df1090223ac3db851d06fe27bc74589251c9e273a754ce3f12ae28bc46582851392024428d83ab070623ac50a89ef1096263c4f086cf139e17643168e899b7e2b7c33584211d0d38fe5178285139236ec4ea86a50a360ddc6c94dbb8e460e3c4eb4c45927e13fc4e04a4183f23112517c9b71d12290412582431032088446580f7050a272445285f517ee275402c872313ae2b7430886210c5e35dc2a6846f1c7e21a40c1895711d614245174add95ba27ca5fbc6a30c5a28345fb4a419d120a144e48dbb148217d44ea829904b239f446583951c6224fa74dc6a31d3e232c07b88550f56297c27b8c0d0a5a255a744c8cb139e29047544e85850a27241c08d211b963a22520c35b050a272445283ab1d0a2904475838b1d353ace17e82ff1d4b3a9449f41a1837a068473f4eaf845a0cc431d89249d133a243834e9f850a27241ad8e9319953a4627b8cca9caf122c24a816a9a430e046904e4b914a395a0f2c1e507063a1c3834c038702300a705c1851a1914b61bb86a31b25068608980d10342045401e852c99970d6c3838d9300b63a1c4ab863f06ba2492392c1030212382a163c2ff06c20c6a142c725050a242411982c712ae0bfc66588eb06be352e2f48a389997332c14289090e4a08cc4d288a319fe26dc1da898e99ff0e0c2948e911aa130ee3198e868a030eac27cc38906850b1e1c78d4a850b263c74f8e4b06b624fc39285e715f2212c507828512ae0d7c1b0835d11d627544928c1d17be232c27b8529136e03dc4ee4285914a3a7c725835b127e1c942f38af9109605ec50789a512ee228c1a28eb1119633fc4758285136e03dc1e283b513ba2b5c61d82c709f214046d7428586b63abc14289d506d6249267fc8a51c960d6c75888cb1d3e24fc39285e715f2212c507872919fe275475789b69d630d047384eaf86b62a7c37386a511d61c1c38283691d5b144c5ee4e4b9d3e24fc17e87250e5227547258381124a3aae11c8e47131d392e72588cb0e4e275c39489d50e4a02441c789571d5623ac50a89ef109627844c74eab9a3a26dc754ce37131d392e39389d7114a0d0472583ab03f627ca725c72913aa3a7c49f872506ee0e044ab89251c9e27bc4258e4b0bb22be2725c72713ae22944234ddf87063072142c8a51c960ac414288190302041c6ef81b6850b0a146f786370c4a14546bb4ea78bce1f947234ea58712255a751c2ff1d4308e47234e9f872a352e39389d68e4b273c3928d4a99d701c46754e9d8c5a17d433186a302660e441ca865716c62aac2058d31020a31c2392c72513aa18b43518e9714f223ac74dc35f12ad1c961b08957071e1c944eb4d4b939e) (ReplayFast.packedGroup 6 0x4c142840b082a0de44548d13011a06f40da837d031d0de614284150816028404c80150016004c391881306f202343f043798142004c1bf81b7071e063a142c0050d66028400a800b00260a141bc83ff060a0dfc0db816d031e232c45487230dae204c475888b00ba178436788490f820d841a648cb963e0a1614280a10132002c00988cb11520e0c02d8d8d171d232e00a800b00260a141ff887b000a1acc39183651026232c20b854d1432222c475805d0bc21b3c5c58849044232a44378819081a21da475c6bf0c9e2b62465c0150016004c391881307fe0d9400280a1081211340c781b50866232c4508239171617643be8e449197001402a8b6f00ba103443b87678bea19aa206c22d0bc62e2a142c09900160dd40de808d08660e3c206828511590de61bc876680a3037c05180a10132013c02880fd01de29fc43784cd0f2d21fe1af8d968df30154028845708b21be444c481980a6013c53b4767837a06dc0448185082d1be636084c48b43019c5db42e181e63172002c87f000a1b0c456828505c20e0c43f80050d8622b434686830e4e1c1c291889c85c30b8400a800b0026205c1af800b002600542d088168bfb1a343418a928b4321fc2d082e1000a1b0c45680150016004c17f86f90ece215452f85fd10ee2c0c51c88070e46088411988a91d3222822fec2e110fe014c2d080050d8622b436d82ff0ece21243e0834d02e605c43bc884b02f6215452f88270d8e01743648899009e22144488045053a0a5c2fa82211142222c1908a8107b2345407c83c3041217f45044767800a1be435586ce8df321fc00286c700ba014c02785d90bc60a7443b45a190fe0014363805d0d560b8400a87668663145c20b41e58a4a105a002c0150016004c43f8331002a004c00581e50b4221fc00286990dca1b8c67984170746147c6d9400590fe001400a800b00260cc2002c6f90b4221fc0298051103221bc19e81ff06722dc43458004903321fc2d086f90d5a0054009800b0dea0b84029804f00a203dc40c887706760a7419c85f50d162284557888a90330054009800b0dea222c00a800b0026326c3d988a110aa2b7c52f8523142a205a37cc87f002a002c00986f9003a1f8e39383308ecf0cec19e88771072178c6ba46f98b42146c35282e110fe014c02882ff0df20ce434c870706b60e0443d8adf11423a8444546f98122168428d82e110fe0cec43b8be110f62c0c4f7884b0df21b943718417074636ca37cc51b15be22842d1c9e11115168643f80150016004c454844f8e460cc61ca881285c321fc050809901460e244a342858e4622a20f2c72700390686511848111322ba453040d180360afa049c0d1167901760d0892503ca27545f08093050a27240d0892503ca27544a28909188a1a8c4e786a5136e0e0429188eb01fa017419e8e5b127d07960d08925050a2724452872313ae079402c89b70a1a14646bb864b0c4a28444f941e58e46275c45289f30342249439189d7050a272404981ff114a114c5138ba10a9a35dc31b8e6e834306844ea83310126229439189d703ca17d442341e58342275439189d7071e255c17f836b1031068619882e1034226dc07e88eb01be024c14289c90a461a8c0f24331939e08e4198823905c206844db80fd11d60a144e480910706148c02d861112ed068622789d512d60682227c44f03410cc64ea836b0c323a5470e42e18b460b844e081a1136e273c11c898f164a1be43fc87e314be3acc19041a1939e0cc414289c90a36024c26681ff18a23a1c5038a670c460682198c285139208e44ea8dc50e46275c74a85a085c3168c14289c9012607fc26582e1136e232c04982851392132c0ff86a50a3615d42a1842119ad0b864d289d50b46273c517870f01260a144e484cb094a0b040ff83310a6e154c170809d08a615d46e185230bee0d043f842e18b46273c11c8093029602444528aab0eee02a449f8e2912ae0b84551835d0db61ea44c087c110ce0d341a58713019a071415486450ece04b2198c239050a272404981ff114a15bc1988523155623ac49f83691d2a2e2a517c093050a272426588a513ae154419889f292ef23fc4c745a38b4627044bb89b7050a27244d289d50d463a7c048862d14f2255c17f831d13de212c5fb85d90d9d269614289c9012607fc39180591a86275a4bbc093050a272426581ff12d6232e4ea872313ae1b0473b8bbc8b47232c4db896b13aa113e22785a292d71a9c04982851392133472445a381260a144e484cd03fe1c8c4eb8c4b18a235dc310864b0cc5113e14289c90bb2113c4ea8dc50e46275c2fa8909045a16861ca8b8b127d113e3538093050a2724266851b1bc2281c22785a10b46306a465c98f11961be40498285139225ac4ab82ff0fc6229418e87b1145a29ec1df8dbf13aa211c73e496b812622943928dbb13a91be6048890914a61be2465c0910bb217d448486f9845a1ecc59b885509ee297c37c8322914728dc6cb48199212294c72846f98df227541ad80911996016c35186111d5e23fc4e746f986b601641b5836d06c2249447586f912ad1f8e049834106b60a1402e89c88e4b0d041bb8e708df30a144e4809303fe1c9472581bc889f024c14289c9099a1a9c6f38a5510310cc60fe87e28343119c6bb4093834226dc198809313ae1be422783a90e46))) (q (q (ReplayFast.packedGroup 6 0xd8c5e541c1838204ec19e80308a871a9428d8542881f0da420749cf870614a40958c1500b527261ae8ea293830d744dbc2ff134f08b44d2c5ed1471263e4958e0d11a925de0778c6a92e31ab4367496b8d922cb409d84cb1641255e2c283ff04ee0aea4a3c0ef11d70db450b48839106120a2dbc5370e250176475805c880b16dc20249458b6e3a7249fc97100b9249658b805c9213320c02e47cf8f9e0172398c73100b922b62db8a42915338ac02e48a58b6e37ea450cbb100b92276666805c81af035c02e48999a160172448cb4700b911fe23f805c9117310402e48859552017243dca6900b90f8e1f1805c8e1316dc3844877995e0172437cce100b9211e51a805c908b2acc02e483996ea017240ccc6900b91f6e3ed805c902f2dcc02e47e193c601723becd6f00b91be6502805c8d97269c02e441b88360172363cc6700b91b16672805c8d7f337402e45af8b5e017232bcca500b9195659a805c8ca332fc02e464f96de0172324c77d00b917f6522805c8bef2d8402e45f38b6e294a2f8cb5300b917be5aa805c8baf2b5402e45d3908a017213cc27900b909d613a805c8b97172c02e427184e2017213dc27b00b91746328805c8b87170c02e45cf8caa01722e6c64900b916362c6805c84ef09dc02e45c58b8a01722e4c6bf00b9168e362805c8b1716dc42345858be60172221c5f100b9105e2db85f687ff1b1c02e43eb8b6e0faa13fc5b704fd0f9e2eb805c86f3174402e43318b9e017215dc5d300b907962e6805c822b193c02e40a38b92017202ac58b00b9014e2c2805c80a316dc32b40458b6e0f9a00ac9e500b9004e2f7805c801716dc3654005800a1acc02986cf10aa297c02288a90e5222740058013002a045440b800505fa0db4028831c80a701144548013002a002c02a872310261764029877d114902661108b8a80ab015402288a9002a002c0098723102618c404c804511521ca444e800b0026005408a8817000a1acc1b680511071015600280451152002c0098015022a205c43d836f0e5222740288a1713de212c39188130d660154367809916de0174029c5e11115013e17e8a4704720aea022c045009e1b8c5f0862310f60ffc3814045802a004c00580a3113a146c37a84f7009e17e408a8817000a1acc4428891008a014402986cf10961eac3a28a0b06d208844508e99100d014e051889d0a36013c371805500a6005400580130b460e042fe8a8b19ca3912051c04f0dc6045400280a3002a002c00985610e4e33a440986a50c46192c6908a7114f221ec1ad82b90c1e161c4508099014308e45c5404f8662013c20b4099802a002c00985d906f1013e00a80130016013c0f286f509c6143c00e872710261be4050811509ee205c00280a301320bf407e8b2f06be0e3c4a34331802a004c005804f03ca1bd427b8423085e147c00e872705ba2db4335833110ee17d4450888b078a002c0098015022a205c00286b30d9e02c442580f115a221bc11088188663002c0098015022a205c00286b30d9e215452f83311a1e1a8c22188a0866300141ad8d9683cb144c0f2404f8016004c00a8115102e00143598331115a1c9c44e8be110f60ffc02883690fc2285c4f7884b0d9e176402788a10c5a38245068cc08fc3002c0098015022a205c5f0887b06d2014400286b30fc220e651b8a168fc32f842d1c5d9009e2fdc450404f8bb2014c0278015001616442f48255053621da1ffc00b0026005408a8817000a015402986870d061a8c450836904722e2c2ec85d31c890cc643188a10016004c00a8115102e00143598be110f60bf41b48a4713de212c2d14115800a1acc00a800b0026045400e87290e4e22a440982dd07060ffc198805d0d9e212c0bd88390fc22f84431805b10f622843088239178120e60518099002a188c2ea864b14e21a1c307838f0572185c5d047e18a2e14ac20b433180aa014c5ba86bf0c9e175c3438ddd1a1e0cc21ffc0150016004c08a801d0e5222a41c187271026176462983799c8a193c69742858c42198208ac1150016148c45480150026147402c86f4834332a465a411580260de400580150fc22264409854d143212940fc856f022a0a1400286b317be23ac454838f0756017444583ff02ba178418286cf1072388c0d0884891331c8c58f88a886f322643f0811503f2028400a800b0026105c6e58089115206e43918379031d22663f081f9050a037c00286b3002a002c0098d1311521c8c40986250c960e3c6b483ff0d9e215452f87928fc304540fc80a10132002c00987e11132063c48481b90816023244cc8991152005400580130e46204c43d87e107fe0d9436b811503f2026420488eb011a01740dc888b02da178400283050d660d345af87c49213226445480150016004c39188130fc204540fc80a1082e063c2268c13037210cc465c71f0ccd226608a805b0c2221ec00286b3002a002c00985d50c6618b420b88a10dca04ac44c86f48fc321ec08a80050d66005400580130fc222a402d8a9f1b26184437a86a31142226611c88ff11151f8600a800b00261c8c1bcc38f102504561ba835b03f20a1406f8005002a002c00983ff060a0e0c45487231026285c3d489ef10960de441c81a102290de600281f9050a037c02a80151046350c44c888b1bae2c544508b6f11490a1605080990016) (ReplayFast.packedGroup 6 0x272c08e8ad512420074066893b0512241423f83d708160bf4713800106310f5e14486a518ea2c141eb8bbb090a2d3a1ebc3d70ca10a2649d82fd118e024414484850256239c243c36915ed121646380910dc61b9c58289530c66340c6ba88e685131a942ec82890d2a1b8c3738b0512a637d41ae89c704721006723898a85131a9414489c70bb60ccc63a8b4f16090a262ec862d15be198c63a8ab30b990336463892101220334482833b000a239c077849705110b3e589898a8513231c077892106d2290c18e40cd85020244144401d95aa24844e5811d0122007448280cd05130a244f7884b09b10a26581889c819b2b5449089cb023a0074482893b05fa0c644e5811d15aa007448280010c66389a000c0910f52288c4e5811d08fe12144a98b0d15aa24841ae87af08022cec3e082fd045a226c4b7899d090e029c05786db04b61de41a682a1055203340e28617160a106468188e702e62824396875510660b3c00082f70c3e17a414446178dc601542e6860e890f1a944e682dd154217241cb811518ea33dc02a85fd145e086c15c44858d4a1b9c1bb8a791a1e389a23fc2fd15aa24844e5811d06321ea45118afa86332c0c525895306d21f8200ec9210d4a00741df8319160a31342158421138e08e43358d0314f216144738953150228745304319866600744908319127611fc1ad836911ce14a408581f1037a2fec21f4319890a185c37186a50e0a1994243848b092a0d042c38319024639cc3504665890e122c24a834119ea0e9472b461786821c040d383aa890b1b8c20586a516a511fe37189210d4a1214381801d124212143718325090e122c24a83410d4a29e438283a51cae05940398cf503aa185c4f183a105e6199200ec921003a2cd2199c5850665007663a852911ce0da458b801d127611fc5a344858c22189c02789c688ff31d455985d90667188c186c5cd0cc5007618684c9137a262c24784850a52239c1b48c750d4a024444d896f133a0e541c489e5139a254c0558d3105fe046c19b8133066611fc35085e107ca15dc2c7801d003e2d7c3e287ff105612bc38885ba96bf384c4ea430d890a31d41a086a5093e0414086801d0b1e0c34350839113ca0cdc5038b5580e605a2242c341090a12240d38aa902d52cd64908b170d4a2cd45a9ce270e052d1e04886cf10aa297c17e8b8b148e088469a89c6966b248458b86a5169d2c865038168962f0d0435280910d2e1a3437186e718ea2c144a9849909420d740ac80df020a056c0868407000e24ec50b89ef109636ac3674ae98d4a1c1a3f4c15702a6077c3f44add8b1a0ffc18686a095ab047453489ca955701145ce4a6987021a9431a8be11bfa1c12530c2ff06be0c6a43bca1513e22782405c6a50dca34da3f0ca9f11cd0f8e08a83e2823b26cc04889cb0fc203dc08e8905101624ec72d89c714c218b404f8a68901704743f0880b1395027e42a8a5f1096027c3a2480b920a26cc07b809114c2136442a8a5f14860c7a26cca69120904763f089b301ee02444e5811d1276001419d88e70712254c50a84978f6227bc3b6884b0d9e176455983cd84ee0ffc43b80150672015c5f7411d81ee024456a811d0c5a2b644e3411d812203dc56a86cf0bb22aac4e682fd113625bc4ce86630c862b744e386a318a629e41ad83810706254c6ea892111ce1b6c3d487b1092e26043e08867145a048408e8e1306961c4c26c82a9180e20344058a1f0042141c1e64add812203dc56a8ad993c2262a56ac8551096297c5078aa3142e08841ad8af1138e08e44908be109ee2b52555c2fd01ee02445558aa3142e08841ad8af1138e08e44908be10c6a13dc56886cf1096283c56ac483078a262a568c5d90bb61922555c9ef1526212c4de86cf0bb22aac559c5e113152aae08a8649158e32ac7134a938f52288c2404a4385fe22761c489528fc3272c4638a430fc22412402c22114711f864d98a9312761f8453b83810e4a254c17f8ddf11ce03f44f28073113a262c55585f5138e15e41e2880495572794039889d06820a7c14e8ac1066a34c401e8a95128a007253bc1a714ed1f862ec898b0bc21f84554c07313c92a4e1a08ddf11ce2aa44d980911526365a554c35b06be28344a94a9393de212c36785d9131617842f389c70c5a221458c865094e3179c4c5485186d22142521c9cb14c20a044d98a43138e2eec5384a7f8c2229e253bc33d075529c6048898b078a23fc367881d0c22212c07e8a0f02f6239c23b838319a9290e53080910d4618b453c895305fe290c18d89ef109629a63d9898a94c30884119822d138e3a644904a538d46341a402c35b0702201454e4a4586be0c82521c35b06ba0d7c49088e70c762a2c6818c610dc62c12520c125015d28d612b8827185d28be23285a30d4100160028d488e4b001439241a7800a069a513c0051d61251600289449433001473f4a11800a3792506c0051ce1282e0028de881af001406b4a07800a361a502c00516fd00be002802e93e7001462441e7800a079a091c005024521a600288688623001418843b7800a0eda1dec0050779104600284108827001420943bb800a0eea203c005080d25d6002897493cb0014555439d800a0e724f1c00513e51d8e00287628eef00143bb478d800a1e322c5c0050b1502a600280a893af03f42848d3a93ab)) (q (ReplayFast.packedGroup 6 0x161409c89ad022a27dc4f141398122025402e88fd00c600040ca88490e5a214c3ef885514be095c2c2843b087210dc19982831342179c1fb83f3077e0f144ca81390a8629a445f8999123212a425782390cfe053c18f428397ee36fc7048c4c832b161436787230bce26a44d08dbf1c120ccc6268bf680c71c9c4d6809500c6179c0ca89a080c7018c1df8439086e0be43c183f2832b0f8c21e4063935a017447e809500c626540ca89a10886014c3538acf0b62211412187cd0c9e0454569862f07d232ac00c41958bce26b402e88fd05f2215452f80950b0a1ca44d4838f0c92252c31a8e4f1231018e21c84370122018c4d085e7078a137c1f94063812a0a0a02ec095087210dc04885ed0ab222fc2e083f70d9e0fcc02b8063109221541df8a2304ae297c02e8995078a322c4d0819500020a0e328843c832b0254328809513521cb44d68195058e252c3768816832b1544265809501220a0c0ca8975023604ec5438932832b1a5c40b405d81221b3c4248257077e25841fd888d087610e423981950002133402e84a9095e19fc230811b083a08cc11183d4883b0244367885514be0c7c06f8796832b0244367884904ae215452f8139135a025420e872913521f6c0bb89a1071e237c1198194883b10f423284c9135a1a9416e8c89093e14942898105021a1f342f8801b043622a209cc0910e5a04e4393800082731a9421d8439099a150c28d8999083a126202ec0951332119409c89ad0aa2017409d897482731c8c4d481ff0d4a146c6288c9519ad01764cc84650b4615444ba813900ba397c4cd87430869170604887df10a61eca2acc5ed00ce0fdc26fc7830d9d0f563e983d4832b29844a5409589be26b40ca867d0af20254000898301221784367885514be1ca44d486e113421a8c3c38e110eba24641ad8a4b11f910f639489a8812b06542bc89a109be26b43b185810cf619f44b08095111a10ec21e8439086e024402289830bc232dc4cc86c10ab2265458a884910aa214c51c882714be1f7c2e0831d17ae376c1fb80290e5e0a0c3d2c74f00d11e1e26f89ad032a15e453e89a08ec71e1c48c87a511be0db43b147a5963e26a41b0838f12951e1e1b5835d06d226a44a588df0d4637223b1ca7d1351137e0ca857913421cb4351862d0eba23f453c894b09be1a8c42a8a5f16061c9c48c800107023a646e7822114c11d760ca8579134219f42bb84df156217d442a82211346314a0cac09109be212441381950bc2260a396c7231351137e0488b131305065621c843d0b75002668787070c56137a000c009120a06544e382331776000439189cd072a0e3c4a98e291cf513661b98a0c87af0db458843a9846639aa17cc0910d9d06560ca83d70c62004c1d48649139902d605a87a505f111fe57983ed17cd109e00b800f022110063418ca087af00041eb8009120a178c35786cf1092288c1ca84d91275005655480148013000420089530e5a271c004822101220b1c4f7884b15b1002639689c70802254c00488e7084e0d0446387871315109e3ae847f0e5a271c213840112a60024473819513161d8c4638787812221da3b1c4db03f601cc169829f0cbe031223fc75d08fe262c39689c70b0a15e43578195084e2b4420089530012239c43b88c706820e54039893b052e09641f58a9b05b21eec05e87dd172a199a3aec9e3084d11fe2138401032a198c23f866a8e63297c50a472d884e10040ca82490c6217d46dc866308ff192c4f180bd01820b64585829a884f0ea44e640098012254c200c001071e0f5a176c2490c6217d416b82ed0cc500260ca800906fe27cc49d83050002088412489c706c21002004c001001206541bf82d5010211fa004c19506fe27cc49d830500021b5c21388c705020b044b7889b05421acc1b0834b0f8a27e45328a6b01c61e4c163832b01e6081400486cf0f0e29c411f4427832a0dfc60e41bb83761d8c0db430f861e109a332c3051cc5187e0fd8dc08a63165c2bb8579127d136e1d581fb13c513661c78afb060a254a24bc073053d121608d8c9c832b00041eb81951ae10ea63918000859f308462641d381fa14245974195924206540e982cf044208dc000809105fa2a6c1d48419138e09644ce896f0bea0a641a088c71c0202ac23fc9e307ad0b3e00089210122065454d81d3075220844f7884b059d10661b58619009d0ea612c800107520f5e39189cc87530bf400081bf0f9e271c2bb8619047229243d78a1b14e216620e9c1951536096417e800112420dac4828afb0e4627340df8b11138d06fe00980530e6106560ca895305fa0004490836b0f6e27bc52589050eba088452389c7063a17d40df80df118e03bc473837503a603dc4d941d38bea1a9c6ab869b03a6102428a8e0a83a72c14626852703a506fe1a0829f00e61dda0cac00112420dac17e87b713de0c7406f8a4b120a1d7411382370442291c4e38a2310921ef43b6885d0f8626744b7889b0dae0d2c1a682c3055205b406586fb0e7a13dc26d81950fd6239c29884190a0a07140df89b30202000404885f50d3634340aa898b00ae0a7c1d481b5011a1c8c36780bd139a178420d4319826e338a144c5090331047653a86ce819b0454390401d8b0a0de2000c9cb023a2b5400089210a261b9435287070e062b7c1ad8611138e08e45388e1c8003) (q (ReplayFast.packedGroup 6 0x8040544909826e2b7a482c6331a4516f611c8820839f26d42f186af0c86073c2de48fd918e21242f18cc691cf04dc4f448df889a000246dc36b0819231e5118ba8917f11344f248a9889a199a44ec0950a1a147244dc6370c4a217a447c7290899223617580a890ef0f942a8834910a609643ef8c87052d20ce1b9882b875608043bb463b87fe18ea377c52f0e0d06ee37881850375093e09b86a31121083e02985cd1aae2b4c31086ef0c1e1b2c127820f14210c6604d83188c9b02a432686628fbb2cc43ee48178026144414287e6900b1c8c3ffc9930fd702443d94565840207bc2b247e98d4e355c53947e787c6132c68b47478e8e27623f0c623161d1d1e35589bb0d4a0b743a388ef176636746a885291252256c1ad8c65045a0bfc6a589d28e8f02443a389ef10961f763d989928e8f03bc35589bb0d4a103c50a8b6512522ad44ad46ab8e8e1aac49483810c6a2a2c4e985e9012203dc119809f0d9d1aae35587db8bda264a355c0f7045a024436787431096027c33e817b0c2218b45f889d2850b173414240cd8b9203322b5c6ab166215ac5d347d387c6132c5f647cf943e10a23e6c2ff15260c723a5c6a3197a16b41df82210e96120a02ec05d0fd10ece02e83b2876301741d847bb80ba275230ec05d0c391e5e02e8a088ac301742b0478780ba30aa3c1c05d14411d4e02e87528ec7017460f475580ba1d5239fc05d18091ce602e873880430174010473b80ba1faa35ac05d0e7d025e02e80968b6701745e4457f80ba1f9a214c05d0e75109e02e857e82b301745274137826e08840ac82dd0dca1b8c37385b3050210a435a842710be2f3c39682ff0bc61d0c5e9876314c237340f887831092288c6cc8bed067a2ffa3c1c6e30dca004400d8019162a200a3b1c5e313de212c4b8474381ee2a92214c1370dca1b8c2138019003628443284427884e10a42d986e30dca04dc14083810e5a0e0c3738159026e08841ad85c713de212c16e86ad0f661d0c17f89488e870d6c213813704420b7451c85d90e4e0fec33546cd87f614422e3c31b06460bfc36645b38b8e16cc3b184270d2a1e0c2ec87428f071b9c47a82ff06b6201409b424f801a005c12747638b8e109c34a85f50e872c6465e46fd913209dc59983e88c7709dc43d45c7884e04dc37286e30d2a1a8c00c801b102228442fa85aa8b67109c214cc730ad1109e37286e30b222f6a1edc6ad147a366209bc6950d4604dc1ad86fd0dca1b8c37386950d46006400d8011179e0edc1ae85b30c762f5209bc6e50dc61a543518591026e006400d8011076e2f6c2d941378d2a1a8c31c85ad0bb216cc1df815905ba1ab43738137168a19fc17f811d129d04de31c81590dce04dc17f8d030d9904de34a8ab1084e1a8c34a86390b660f6c2d6815905ba1b8437286e30dce1d0c1c1813719be2b244f885c0826f04dc39381fe880f0bc433341378d9a037c2ec842908421ab436886970d321a5409b8339080e28ea19cc8d501fa24da09bc6990d2a0cf419c8137027604cc27683b70a3a133c0b5833500ee087c04e82bc86730cf434686970d320ce40b283930b8e25ac27684cf0a39101e3e08a23015e029c08d834d069609640b682a1043e037420347438d2a1a8c37ec6390b6610a402d46cd929e03f446b45c191c62f5c45744278d2a1a8c31c85b3085229ba0acc6a30dc61b9462686950b222f6c2d585f50dc61b942c88bdb189a1a5435185ab0bb205640a58b1d0dc61b94626847305ba1b9c34b86950d4618b446d82210b8212845f0803d084e093a0acc6e30dca313416e86950c5a236c36681590dda0836393813882b3088437186e5189a1d0c2ec86e70d1a1a5c34c86a306b60e0437e8de109422d040ac803d049e083419c875d9c5228e2366c6e30dca31343a185d90dce22dc3668e550dd91d0e37286e30d2a1a8c65e85b10c7218ec396c01b1b091bb6316805a8d7703c463686ce8b831b94371888f0b822f3c30fc2ff06be28e22e0c72705050c9e33e8327109913ce27589aa89e313c427986a08b431b0420e84a90975017602e8982859f11944848053059d15d60ff81648ae7119462a4571889a278a2b7c51b018614622b6c6c10ad7107461645698506016a2b3c1390e0d073628c8511039a08042b2c0a90ba219a21e6c5850799158635d8e008abb004c32443b580ba0ed22adc6b9196d074e1b681d28ab317942d0455586da275a2a9c4091be900561a08014888b1ae422245518d722c4a1a4c5dd0691153e1a0861e8a9b07ec5c0454b868a2faa2a1c5f5175d14be09c8ce6899f158426744d58ac21352291c5610a5d134e2b084d288ab158422a45218ac2157228fc5610ab500062b980008a3b15c4000451b8ade000228cc56d000114462ba800083fb07f40004201840200020f4c1e9000107b60f6800083df07bc000450f8a960002286c5110001133628780008997143400041ff83fe0002263c4c7000112a62658000893f159c00044998ad60002229c569000111362298000887b1594000443b8aa6000221cc555000110de2a78000886b1534000441d8aa200021fdc44d00010f8e28c800087ab148400042838a3e00020fcc51d000107ce0f9800083ef07dc00041958a4600020a7c4cd000104e628d8000812b07e400040638d4e0924492405d80c6000402e88fd012a) (ReplayFast.packedGroup 6 0x245c4f2872306ba02ac4c8800511ba271c2a780df153a0c843d487c11cea1de466887bb08be0aa4152816f079d275e19f8395132629dc4f283a500da271e393814e90770e44590482f867e0e4450381608f930bfc52241ab93ca00dc1c88a07067e2aa40b0803d129622fc5c082d1035620a201bc7c9034e27a419f8aa902c2037c0b48aeb06b60e5400a829f071217642fa8037138a264c4ad89d3155612a417f857913761ca41e289d9153a2ffc69940378e4e0cfc1ca81a715d6271c13789e9155205a40b087c913ca12a445f883b170200dc2188723011e0e044e147c9834e27a419f8aa902c2037c4e38259072a005414f87c9105e264c64f8a00905f27dc3e48aa9067e069c5758015072a271c4f4816113ae279425280df04b222fc5c08037105e10c464f808f07021c8c4c8482f905e27de0d38aeb067e27a4554816113ae27940d588bf0a9920be554833f034e0e544f4816113ae0a7c4f284a5117e17d43918b8113a200dc5ff8829811e10c6218821c8f932aa419f81a715d600541ca89c713d205840b489d7029e0a7c2ec89e501560e24137825906b6261c4dd8969112a208c4a785f511c626d417f87230af20f644dc882f10522ffc3e4817b123a346c4f9ce130f7527a619a89c693af12940d38395067e271c13789e5066a01cc69889d702d1267e1c1899e93af133c08681050e4e204a4eac4e30a3d27364dc810d107d272e3e888d6938f0cfc5548296924b131c23286c1124907b60fe81ed015111a623483ba935b304438245678d4a159a3acc4350a3516e612c85d90c8616e42d189ac8927173460b435989a2146a10ec40907f614740ec855e82330c9438784a50e4e0d6c00581190e462562005c1f9012a0874005838d0eee1a2c226851d0a22157c24981ba843b00bc0fc80950eee1134288814f0685002e0fc8095071a1ddc226851d0abe13b420a8185036e06e4083810f010202e420883111a220d6410e821509e60a6c005858487630ec445781251592212451188728a5f1b9c2978ae885ef36d403382f505ee1d4c0aa43cb829e04e452a43b195c60ec44688ac910aa297c4248a2305fa052c39381ff0e4a0d043ac83ab014e0d6c1c082590636234c1108e4f053217d447443b1959221245118a9b04b62ea439188ed138e0ec45648849144621cc094845910aa297c17e88d913962f8447488d3157e393c3c388d701561dda1d8c4591592212c507884904ae21c446c87270d6613dc14184cd160e11ec47080ff077e17e432888e9078a0f2c1d849c78e4e238c4e68ae30d4e16444e349cd9592215452f88e914621e7c06f835b029e2b8c09c86a5167e1c1a4e5c137180614b44698b0311ad271e09b8139181e1c0a4dec3410b0a09d414c4809836e00dc0dc479180a616b23acc8f5116e377c46b413186b60dcc5c388d280c708e430c8ea680871c8c021872902ae110c3798341002a0eac0988063070e1ddc2268073018a19ac219808e80c718c42a18db900c6081e1fd83de8263250c17e834107561d6c0488443050216440c8802f06fe256c5d689290dae04c414c822104860c6c4fe899d0f52288c3e08a9b10e60d2c08d81c5054a09a410482a902ca1e243c88759029e2a0c3998809137504c636b82fd012225fc455825904e209d454d881301521edc063813113de1f0c0a784a9058e0d2c4dd89c5046e081c15484590e7a1d643c040438e46010c3adc6f306c20db45fa895b056223ba021c72300a6110c56789bb008633c4675825904ee233c718894280871c8c0298443159e26ec394833b0086250a0abc443040207bc05485d104ea0de445083e88087092c02c84730682233c07b8dd50f621db40018a2d0eb6076c04a815711de044c02b850900851d6e1a088cf1baa1ea4511824b08862a6c12c829b00ae00d452d85b5138a39e4450850f0cb61472314c50f1a2d16ce67880e184b22a6a02ec25b00ba16cc070815503ba1e0a189c3cb0f2d0ad615a83730c520b5a158c37305621d6c20584150626204c04386251c9926ce06280a880130b740048704935b014c19844c391560b744c98091135a04ac1c189bb00b61c1427b81950d46274c2f383b50d9e08cc425890d141e377c26189dc935b264c308862d0c6a274c49482390706024468e88ff137526ae1c185d4935327844c949a381de0db404885090f591d6e158877701020e2c0f383730eb60d5c0c0818510262e1468b475b94321d6c68b85270a56268a3adc75b0a2a268e4ec8059137517ee1f28579078a2124425885304ae209c0bd87df1b7a2da41ec85bb0166071c17385fb03911cee30d8613134515f62f383c50b2e2b5c2cf8c330cf615f401480e908f61cf427e85070e7503ee507817b08f6120c22d845d01f611dc4d1c2290f2d2686507817b187d00b6016802b06452676084810310251d2e2c3874a93371a9409c8702839f18442c88281126e073c4ccc4170cc526562f0855107ca31fa4c5c1f7015119862d584210cc1260e226866892e316b433182f116c525be21a80cc892f125c0544755822a15c433443cf879e1d524b5c4cd0506217a4b0c0ab0ac1254e09384ac929727941008aea82e305c40b9879692770fa40f249338402278a492c41d097524864f18afb089a045433340bb85be0b5c05d81ca911b025420e851c8397072c446491983de)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x244c43c868110aa1eec52f8d470d791a062a0890f0d661a023ddc9230a82243c17e86b310f221245118733084e1c8c49487b9037d1e861ad8541121e2c4449185b701fa234c359872312520dd448889170dae1e843d980131096192442e8a3e8f43150447e890e8f37231c42446bd8da61b542bf4023804600a41434307860e246a34fc41d125117ee2fd85508b6f1ca42ca89330d7a247c2398541121e1acc2db88b30d3e1b3c59b884909ee095c37bc84306b11a7e45985d9123e1504487891703421d522dbc5b70a82243c359834107560d6c48b869f0d9e2c542ec87548d7b15b437985fd122e150448786b30d3e1b3c58a85d9022a32ac5638bd48d3f1504487885514be285a2fec38f19da24422dbc72312520e3c4888541121e23c4359879313de212c34045418d7a1a7c4948723124e15044b1813716f9150634f89290e46249c2fe85b7067a22cc07b8091067623c44918bab0a811a7e2fe85b7067a22cc07b833b11e21a7c42a884b14be1e6c4918bab0bd230a419187450c221bdc04f89268f371a7c42a8a5f0d7a17f42db833d116603dc1c7891105fe303418f8ced04422bc235ec69f06b617f42db833d116603dc42a87ab14be3034488837706ea249c28488d28d3f16dc048833b0d3d16de3cd839512520e441c489e5123224442db86bc8f371c9c1ca89288f1317b460547518e4e24a237ac1ff075516de1ad86db0d5a17f417f83d30e4e0e0c469844d01fa0c743d489ef10ce212c36785d90cd619a438086430b6e147235ec391072a24a4393891907551a7e47886818f66245a2fec91d072a24a448b85fd0e4e1c8c4938139012224244f089228bfb24a41c4891113ca0e4c1c8885507a6297c3938139123211343408511029e131c45984ed142a17f2340c1391232113428e45fd8256234a2f8c1370e4e1a9409c812b0e0e1c0c29688d306b610844888a1508ce0bfc459831d029e324a2dfc0910942037c5a24581872e246428e45758d4a2f745ea85250e0515262638c888a7f2f744cd45218e5e16ec2df878905ce099a1e9c723124d0c0e494862d1afe34e45ea402d8636330c4208301060600b41e944b78dce2442238c6e11bba113e7568704886304dc1c187050e0e145c210c6271ba5104604a81f9191215cc210851087b31af412b8827146a14e42df8127084d0f3e28986e508ce299a10dc7010dc610542e485cf0bfa1c840ec83530436005c2f88215107212dc4ea813908e10cfe0a78574866f0c144f94335898e29b2146c5f5089a19a43358607080909ce020879a84df10d4266851c84ab04541f483e680d307f403980c502d601a40d68510842700842a4413380e607f40b440398582095201bc84d07b21604395401f9396255200ac07119dd001e5548037002a0cfc1378393003e04ec3648aff166601144178751000e1a7c262803d09520e542088520803f00dc01c87510266084c139801f007a1f8a00fc273042600e43a88133006e007c12587e2803f00e419f816b03e2007c10987510236005401b8221072a0a32139c33f006e090c00a8395003e084c01c87510266046c110827302d607c4146c28d0e4e2712146c28d0e4e28aa146c99311ba14fc3fe8c7684e7090c239822117261ca46ef89d1132234244e1421380720e4c0ff839504231a042af84e3036327940d5c44d0a2100e60d8803902660e5400f8473099e06aa0d8c1a70726007c2398037001e0844120824304260e5426788bf0356252c4f28337170210c40478ddf03621aa428e84f30abd00e60d3801f08e600dc13989e50072133c2264273834e09bc19f829d006e113c41f8bff0bea0952137c33504dd00e601c891484df09cc5038aeb006e20bc1c4839513ca00f419f828d04de007c23983cf152a1bd44ce8723133d1bd601b8015172625141c343cf84e6281c01b833f17fe0b445c083cf0e5222fa1e7c9d90e4e22fa00fc33f003e1e8450387c7079e1eec37a813302d20e544dd8727095206aa3ddc01f006e0cfc3dd43cf8f8e00dc19f83cf0f7700f43dd882e8f8f0cfc56043cf8f8e053c1e787e28f8f0cfc3a887bb866a0a723a8c33f1075007e01b828d003e1d443dd8039072a26ec39381ff13ca22fc5c047bb806e0a3419f86f50422090457f839513761c9c39181ff13722794002844d105215323a8c33f02662ccc1ca89bb0e4e06aa00fc01f0bb200dc110839514ee0d6c1c4830f9cd6256a00fc01f0e1e0f3c00a8045173a0cfc39381ff029e1eec667810b061e10442af868183fe237c4f2430f83fe00dc19f824113ca1134034c7f10a21007e1878037067e00f441787bb002a011408d8395173a1c9c4e28a77074a00541ca80370496274c2bc83e5048e24a44bf8039003e1764357814b050229dc1ad89e5071202ac48a895b088e0bfc340888900d21b74154861306962e2450d87c680d30f942bf80210ea220d403483f70fb228d464282e70c8d22261e1861b17e51a0636f845f0d011eee0ff814f02d50c3e01b8987079e1eec401824b061d1eee01b8243061d0f3e0998105105d0c3e00a8037131a0e544c9830f0d1a0f3c19b882e879f088406f810b11ba1c8c4c8872512921f243d78a1b17821844393899a861f00541ca8993131a15e40228b9d131225744448037051a1764110833f0712252417f86db061e275c40182030482) (ReplayFast.packedGroup 6 0xa605983d3122e150448780d300522474359820d0bce228c469411993e2365a069c541121e00a448e892301a6046442a40d392461a8c0598541121e00a448e86b30d9e17644848727086213dc14184cd1822234c5ea80fd0e9502ce49480b3124e245c0d480d311e108360d488f1005224740768ddf124638dc45941a9805224742a0890f0d661ecc58888551246046652f86a30862365c46940d38a82243c014891d01a6215452f8d971baa234c6ef88b281a72be458a85d90bce304432440b3805211d448e40b18b22150448786b3122e360c2f380b080c30dec09b8704806f1b8c0304029816624a40148115006e249c2a0890f0e52278c226841b0cd2248c2c28b1111e100a62a0890f0d66245c2f086cf10aa297c50b8037124e02cc4948029023206a46bd88b2805302cc4948541121e0bf448b85e114721acc367885514be285c01480df10a61f7c4248257006e249c06985b7066a0f8c26588d317aa03bc07385f90ada192c459891f03fe0f9410b86e9077e1004106421787e60fd42238057000238540b1420d8a82243c35985e10d9e212c0bd88491446244c43c833f0e422d7429b87850ab62ea411f867b0765034e10b8037922e02cc4948541121e0bf4359817711a6034c3678a39109221545118257104e297c50b80ef01f2039c45981190a2604e42928bd50bf208340228037123e1b042648a1314d900de1108541121e1acc48988791bb200dc1f288f1040a14e41a0872b0f2e112443b420d8a2614945ea86a5043611c2069c9290bce17b42f0892311e2174c18140b38e46249c05989170bce17b42f0892311e204dc48483330a2615d2059c723124e08342a0890f122e1acc367885514be10ac39189270d4a046403080b311661b8c48880d30e0d10ae39185f1124d108623284c70939104630085fe86f7108426686ec865f1e7c64c8cb285f71a5c09b8df6859f176c6538a8084c7245c08c852903f2085e394892681db1a8c218405d90aa1d240aa81531092288c1828c31161a0cbc3a980ed00b901862a0890f023222cc35980611246278442a8a5f0d4a085c48880d317a1085e03080b38d4a1504487811911661acc49189e110aa297c4248a23142a234c0598177125102ce2a0890f060a1c9c240891f098e1042030c0b300c21a9c2a0890f023222cc3598863124e1ca42a4891f07d2193c5898ca9109106fe02980130b6101860308c4c80170dd400540db88ce131c287897501aa25e2030c061016702cc49440d386b638f41bd40b38e462424493406188ce0f741df86a70a82243c08c88b30dd6036c06f849100c202cc35080d3062224440888479028a38e448f812502ee249c6768a5903b61ca43ac40b388ce1504487811911661acc0298589008a201c6488cad123e14dc09283e513f62c4a030c541121e1acc48988790b921b042f0891f024a0f94400826304ca085c424885510a63a3c12b87490fbe12b40a980b308c201843e740db87ba1a9c54881bf01b6172410b85b71091085e2a0890f0d662c4a06dc541121e046445986a71522131c48f86eb08ce10d427a83e90d66085c403886901b624443eb8305059e014c51188491625085e3538541121e046445986b30b121f5c17d8217059e288c42487b316261b1c47842cf8a82120448741bf8dd6119c1ee86a70a82046426985570d8213d46fc8045059e036c4038217037d046608c86a5121210ac1ad847112521c9c0a783cf17ba016a215c11908560fa42a0890f0d66242449185e716221b3c47888551096297c0bd8a1701be12dc4948727029e2cfc1e7853e896f1a94550861117ba2bbc1df85308233249c39488790a82243c359842b123e249c25b892305fa179c367811910aa297c18d8723125208ac50b802901be2c4447888530fbe0fa40a58913029e1cd424d83bf035224fc46983e501ce35644974119924e150408c890e896f12dc493411986da17f467688d3023224a225bc42b123e0fa425b86810c9e1652340c6a70856247c2a8884904ae10ac48f8729029e07fc24e851b08ae14dc22244b78a82243c06f810b11a60db450b89ef0e46212c49485510c9d10ae264842b121212da215c9230bce132421584b7896e249a28cc1fb018912de3948723096e15c449444b78e521c8c34f8518885713242328541121e1acc35289f51b2232242b988d301be10ac367885514be285c1ad835f096e1c2a2fec6f30bf90cfe2a0890f040a2a6a19ac029144606442a0890f08ea24744898879067e245c0228a9b10e6081408d80c9066a0404654891e8b6f150448784c7029e247c65488b2867f15044878a9b04b206fc63e85850ea906a62a0890f0d661ca448b81a910921b3c2f385e1124615c420d41a9871e244436b8475123a1ca406f8541121e0bf451187c1067e06a219ac6c106690cfe0fc8541121e278c1d18873089a046c446833f123e049445941a9812a07e40d481b688eb1bcc2a0890f0d6616dc06f82fd01ee03f445988d308ea1ca4391805903e624a41c783ab036e17f4488834102da245c36b88f10f6621243e0834c88eb16dc07b88b301be11d4478872312521a044248a230a82243c35ec9e310e6046c69846818a82243c391892908ea23c42db80f711661acc39486cf0bb2162c3aa447586b616dc3d084750a0a13ec2a0890f162216dc07580ff05fa)) (q (ReplayFast.packedGroup 6 0xb0c06586fb0202381427d85050afd0f6e1ed802883d704dc2b140a5868202940f58a0485ab0b540144307800e259a004c9d913760e0435280088463052c18283251092288c57a885514be1e4c163823104460c1a2e9c465098e1b0420e84be8b7722bc09288e48b6f288c42487ea819f05a4067816a8b3b00a44e189bf126a1a8c47345958d6628da2c1c62d133515d639489d087030d6c1c08a4b0051025e04b87a68047008c183c3070201151e5d48a2310922be229fc449111102c60648395016107be287851a8283143c235814109ea146c0f7818a819303245f080291212232411c853f06ee22dc17f835b1c8e22f229fc0c900b618cc5e9856711862f8401486ed119208e4308809111fe22f2064c8bd0272230c0ca88af09ee018446786ad01921a8c4648cdf0a630f142f3859d0905032645e85310c4617e409c88c3032a22bc1418bd309ee21b445c870514f234841ad88b70052337c2a380c90a7e161c46445478a62188c53c88b705062f4c38288bd0272093c19988c90bce395229fccdf06b622f4461886d117217840648e55119211d62fa8c7080c321b4387806108ea0a0c09c85311186188c2b68adb0c922314384843d117a30b4347868318e217842fd88c888eb11d43198623096214f621a853b8ae2160223ac6e115be2324030870f1336016c32488c306b61abc2ed8395116a028429e802910aa2f7c52f8d97115d0186370853f00c2188c3258aa10d0e1a0c3078c2d05d610e445480a880c314fc030868316a22a84258865f086a1602030c6e10a7e11d406687210ca6196432e899b00b61474461835b00c214ec1ca88af10aa22d42a0ca5f1b2d11d629b841d086a2314258863308ea230c22c8541022a156c45e454187f6199a29fc5d909ee06544578139118614c42b68b7b118914f646788bd162a05dc3d988b08a772c5445e4531899a14c229cc7ab162914d6009862f0cc114c614184b08a5f2e940144513883a033226ec6310051136e1308a9a896f26fc49c8b111205129e352813919f911e609c870a88eb1a942928aa088e31c8c4e8445f8a1a0dea227c6a3121219446d0833488671c9c266443180a61a9c265846708620f742d8803d094110c626586f108120c4451783e900160de404785d10cb62464288851d029e10dc03c89b28807219c2bf84030e72160c389880f1cea129c2a3442b8cae17342d183e906f1091612280288837006c0088019077110061b48d3c87eb16341de43db826e2a2a124c24900510f4e3348ac7079311544d7809d01820ece560827e86f70dec1418e1686f7305c0ca88e086e70c143bc433f8a6a00a219ac13711210c5e5ff802886071bf413b86f885eb14945a742cb86e600a2164cded00510ade1a084da84d70e04014423f8702393c0144229942a2fa2112c0ef10a1079e1b9838112b1072612b845f0e66137422241bb943e04a4214419d898e2972010c579009a2f942dd82e70a76191c0e488350a7a008207dc61b0c26283c2f383c5184a03ea0bbc11510dd05c62f183da81db0d8c36d8cd11c2605c2064c3c509061fe43fa8775143636043b7823b0452186c1648171033901860f4898a806f0e0c030800502ee264c39380950ace2a7c07686970dc61b940878107006e359a058c727119d01864c38005805201841c18005037608fc48089b5012208bc3d9884910aa209c52f87951606253c05882cf08fe0e2449b40b1920202443d9885514be2c0c4a7838301621844681805b0a2e217c1c585cd0c2e1ddc0f382b70cce0e241ab80bd0686208c0d940b1920202443d9885514be212c0bd87951092288c11785ed112a25a461480b1044a0f24064814b1b6a2d9c3c4834305ea1cbc192826a81930e0c44a89690322230c0808a77019221cc49b41bb80c200a400281ba847f04dc3768db104c632c20ddc901005e27044a740058376001449b41bb870606ec28b852b10be098c4da823f1392253a131c6e314a508fe0dd8195071e1dc20ddc2fd01220e0c02d86ed136a08e44e489e1129e21543b08a5f0d160c7c06f81bb120901861c1806084370bfc15486dd069502ce25080b30935085e1ae8a3881db1a9429486ed00b6399c095406180c200a407689ce841b1b9c09b895481db05dc07689c9158506a64f7884b05f103b63528d9c816308e42cf4061805214a40c880950ace1bb429786970dc61b9401b8bcf13922b8201bc52900b61a9465d895f086614740838b3d037100a6014835b122e018405881a9032a03b448e80370acd06a6058806101da24740bb875081db06a407b80b100c2245c014835b0a82243c35980ed12462784069884b0c22283c682805a835322cc058806104c6247448b802906b6150448786b301da248c6c185e70d9e212c50781a90c22016c27b89dd062e369a0d4c5e70d9e212c0bd8a0f1101034e4f0884b141e03dc16540b388ca134a058c927005217f42ca40618166247446980fd122e11d4493802906b6150448786b300c21a8c4918d830bce278408e884b0cf6283c0bd88830b2d018623a892700520d7c48886e701fa0d6c03080b11359018648b8475124e150448786b300c22abc491406180520d6c35180608167234c01480b306be2442059c8d301a606a405940d380521a9406941a980521b9c069c36d124d02ce469802906b60db4493844f1b25) (ReplayFast.packedGroup 6 0x23bc07786a7004e27643ad8a150646256c11082b50e72103c4864027898623bc16e8027137603c403589d300522b7c1b48993049e13dc29c406b804e26ec355890d0122000c26188ef03be07844bf806b1296250c17e80ad09ee13341418da51a2e0ccc2ed8a3d0ac102b626188ef004e26ec309836907dd01ae01389bb06b60fba013c003098623bc0f082dd0dfa160c2b389d313260d6c3d340038122000c1ad875b13b2130c16e88ef06d20d7c01485050c26256c4e987050d4a0e2c4dd86ab121a01ac01384cd1326345c1e2869f0c920884167402780060d6c3ad89d9098623bc1b485050c260d7c4ad82dd0e0a0e2c35289bb0d56243403580270a4501ae2058cbb0f6a36dc335402780061d6c4ec84c311de0d7c4ad82dd06b60da428287050d4a0e244a186890c2603bc0a584e31c761da44e2811b09a9000e06d8d25098623bc077826d121a036c048897f115613b43d487b113de12bc511876d000628b442589bb12ee128c0cd8a850d9e140c63b8dff038a0fc4013819f015a01ac0ac874f0e9a1cbc3af84db025d13b60778a150f7512be16e809113de212c25789d315be2c3c1998b13132512be04889a884db036c394874681b7036c4dd80f704da243435589d9100a21544258a5f1d0a1fec60688ef045a0ac44ad426d81b626ec13689d307df38dc4c9426d81b626ec07b83ef12b609b434042ed8596252a136c99307de256c06d89bb0bea1f5c07b80910f6227bc3b68a2d1096128c3678b1507e2055c136848309ee0bb43bb43ef81b626ec07b8c0d0f6202444f7884b0d9e28b43d48a2305fe2ab402b85f50fae264c58a83f1049e055c1368afd090627642d1845709ee1424477815504ee02a4176c44d050a18a428e42778bea1f5c21d851d05da096413b8a9b12850bb62d180530bea228414d86570cb61afc68b8c7103061a1427a41558ba209d443d40db8122264c3b889d305da036c4ad89c105fe24342fa87d702aa0c743d889ef0eda212c0a88b130236055c13684c708ca168c40b8975089a10ec28780a91a2e09d432b426d938a0fa427f8899128505564c9895b138224342fa87d70d4e02440a580df01de23bc0fc80950d3610844e2826d036a023404e809b089a02e428e866b0cd214dc71a84ed0c42128402885a910320a6c4a18259024a0ca43de8a230eda1fb44248155095e0fbc36747d787f63902136c5f50d3609b40bf817d1026162412187e884db1a9c0fc84210bea1a6c04a8d5309421f3c2778183113a204c2268243015201d413647cf8bea157c626851d0c42113432640db8ee2274c35380db01be03bc47781f908421f3a06dc0db05da1dc44e98993168624342fa866b089a1dda06dc77113a61a9c31786210fce345c3eb83890296250c06d84ff13891a0650b86808faf037c077842111de1f3e1c4800a85db1dc44e986a7132600a44ec824511de03bc17687c78f261eee50b8b9a8d030e244a142ed81221ec44f7876d10962b1458986371219091601489d909ba1a9c048814b03f202541bf82b10d02256c17680df020e1e4c40989ef048a212c589865485db02541bf83ab0f4206dc04081d113ca02a417683428ee3264c048859113c2212442a87c114be1e9c37e89d90ee223bc0fc809506fe0ac44ad82ff0dae2ee43c9477181de1dc23d3c5e7139208e4031895b1c3a276454783770c2211e635284788f4302541bf81bc8f0b285c3c987711286256c477837512951de626384cb0a1e15cc28d8683123229743bac0450bed1dc64e98a17064608a4428894304661c2419d890c8ec3130c4ec475985fa38a45c68d7c8d6b03dc284836d0906295c6ea461d8d6a18723aac0f70f991d4e10083aa8ea3060c0da4077801a01dc067421183fe0c6410845e5800e24e20e7c93705fa073c6b243b38bca31ba14ec3b305390afe00782bf05b11d2e436887d000e21d2159c58f0566183a39cc5f51aad190623980370c811cd63598a2481eb0f4407a8b268e67196416b443191ba229445741eb8dc61b2a014c1eb00510026004802885830b04218472d90b200a200ac015005100de160803680d30b040344005858200120f3c1e7005114ce299802885630ac4014472b858233b2385c89b00511c264198028856b0ad401440bb817600a237eca6900510bb617680288ddb0b0439646cb9a4200a234fc6cb00511a066f780288b5f16bc014435385820d4a330cdb90051150e2a180288c9336b4014424d849a00a2320cbb3005118f631e80288c7f36240144637908e00a231acd410051062616081888c632e7c014462b98b200a2312c2c11755184e5f080288c072af4014439f85820e7a300c2c1152902060408028855f0abc014408f8582023a159c2b300510b4e16980288bff18ac01445fd85821902043c08700510e161c28028811b0b0404642b985820ae215ec2c1057917ee514802885b30b6401442db85b600a2044c0890051021604280288be318fc01442518582094216bc2d700510b7e16f8028870f0b041c3457f8c4a00a22b1c6370051141631a8028848f091c0144241848200a2168c2d100510dfe1bf802889ab13544ba44d989b200a227dc9610eed100e1ff830284131f0451186db014e02bc1b98e7505ca082409485930c06100a161c4a90a3504060488d7481970c6c1138237063a1b5c1a5834d0552))) (q (q (ReplayFast.packedGroup 6 0xc7c1108af10b0a23a414d82390172141416f407b81be03dc69888ae80d7235c17f809100f60d6c239826b159201ac42a88d514be051c5c385c1063a23bc46880df02fa046c69889e280f7235c06d86a311d20174564885514be393c03d88d10c261414199853302ee238421988ee80f70bfc564885514be393c4248a23012217a4119874306360c7c457807b024a04bc47780af030d04be1ca817d11a901ee2f4884b02f6212403d814d0db62b32092c09105fe2b244248233109605ec2f4885514be0c7c23b817101d61d0c4578da31c9e04bc0928187804e2352097c5e91592212c0bd88490f82288c477812f072a2c3446a41718dba23e2097c8d910e205c4097417d95922124511832c825f2364438879d184604ba0b8c6750dbe0c4c2cd414d909605ec424807b04b60d1c105412f91de23644388a1f085202ac4f14125959221245118091161a08cc425817b0bd20bfc42a8a5f063e11dc07587431b46393c3e088d910e21b6c73a83b1015e01ec2bd879d0e6e308c62f40db91ae036c4778125025e23540a3c30500ba2364438835d1592212442a8a230f82297c05383731c26292c7038ddb054a1384134412f824a01ac46b41258c2607ac28285331b9a1c1206dc05d0dc203346ee87051a1e138c70740c784460c0451c40bb838e084a05bc43511c1017605b88d700ba23b4391838f11dd02de564885514be2124511805d11da11cc2a582ff0f26170406f872311de0e5446a86bd11fa2342035c35d05fe11cc564885514be1704580800711a1017603588d700ba00a41ae82ff0d4616442398ac910aa297c2e0831b160208844688341181e17d42c58971053101ae02e86a30b22303c53c40678bea314a02ec6af11b223a42ed805d00ce1c941c488af11aa1d645648743109208f451184fa80cf23a44438d5511b9017646b88e91592215452f805d00c7393c309405d89ee0174564884b141e23a403188af01ee120c1e288dc80c7234446b800706822b2442a8a5f1c9e1414309826b056e0eac5d681cb01760b6c1238b1a80bb0174477839511fa235202ec8d711d2176c357817111aa08cc02e802701620bfc3a1405d91d208cc17f821680770e3c46b4027867a069c18b400b96ee0e3c391875a8007000c0138d248007009c4ec800b13a6000c48685e9100a21544258a5f02f61d6c119884106460b1c30c80ef12b60ac44774003804e276401d894305fa1d6c048800b13a6000c4c989e1109221545118a5f065a05343c2403b804e27643ad80910016274c4a583891326256c03189e106fe215439888ee8017002c4a1803b121a0cec4f2828d080500ee0058943004e2764402885514be00ec47780ef0f262e6201dc00303b601ac01d89bb0d4e264c03385ed004e276440288530fbe031c4e286b110aa1e543a48a5f1092095c45581910eb609140978a4b045a053433f82f7038612aa005c6b3064a00ec4dd89930d4e01ac01389d90006076c4bf88ab0016243440280670bda215442987490fbe031c4e281251a32054c009805301b6037c2a98d1708ce12841df83dd07f2111c05b851d0cd6017426e895b06220b0433480a309e5031e26385490a220efc69f400b8d66264c01389d900061d6c0058b13109221545118a5f142e0534439400b804e276401d89bb1326061c47782450bea1a6c3ad832500d6000c0ed897f1156052c0be80ab013a026c22685110a3a0a142638e610abe2714005814709de04944ad82bd018e204c1218271109e1a4c36340c78dae0bf40638107103e1a4c363825906521edc4f787c3142e03cc702877f186a078a0bec5f50d361f5c3538075011a074c40984691416041c0cf84c7094206d40be87ce83a7090c138829a833f041c3a84187804e27643ad85f50fae1acc0a5803b1376264c353806b0006076c0c880ef142e1ea43d889ef14461db44258b1300a618dc567808f030e074c0cf85a90a9237c44e241d3807626ec035800303b6113428880c5098e015c5ac89c4833f01d4070829a830f17d40298acf0d4e1f5c42285d70cc619ac40984690b9a174422680190152061c21b851b09ea124434c81d5103d00ee01389d9000625fc455803b03ba077c078850913261d6c74289a31b361dac2ec85ed0bc224340cd894305fa375435a81d30f621ebc4fc83bf078e0f0433b867b08b628b443085430df6184430a85b50f2e1cfc11082a304c21d5a01dc99311de11cc035802713b2000c0ed814b012203dc09787a90f6227bc51182570eda212c3ff8b13121a004c01d86890bee1f5c0cd8943033e09dc226826d0dee271213bc28502b2345a136c0a90876147413b807505220a3c01a85b50cb622820cfc02f0b662eb454d807513cd066e19d83cc825f1d6c3e3403b88e6004c029803b0fae31c201dc01308e6014c31588ef01ee009c4ec875b00d6000c0ed814b0c5e188468b803b04420c8c3d489ef1446212c3ff890d0486092c409846f03060564226865b00ea023431d81b912860dd44ad87cd138a168c13b812e82b3144428e850f09a100ee31786211a2e004c2398053004e27643ad806b0006076c0a58bc5037e00fc01d83bf036a1fcc277817f109622741ac87ff089a168c486812f82aa02a206dc621015b004c186406b8122009c4ec8059137607e43f389930c4201ac4f7884b0d9e2c4c2ec830c80d7) (ReplayFast.packedGroup 6 0x269c4c94009932600bc48680030bda1654021802f121a11cc00182fd0011010e017890d00060bf419287dd0eb6215452f8a31170e0c6c4e9822100861a9c47e80b6808700bc486875b00060c943ee885514be28c44e98729170e07fc50b80df05fa0c6c11089bb1b2e016400588fd0f420dfc00980870c7e0cfa017c0e103fe04944ec875b01c2052c00182fd12fe22ac4c98129029e12a44dd89c50aaa002c1a0802f0756256c1bf812d13a6010c58a884910aa212c3e08a5f10ba032a096c5e7014104a609280e100060d041d5812913a617d409687a9144621cc54d811b04b204cc0b282990eee0924121899d070d04b61a0812513b21d6c00182fd064a0c6c50b822101be0a640b2854f05de07543bb83a082530d041d58993024a27643ad800305fa0c94048897f115604a42de831b142e0dfc26c8221047a08ac06f800b12b605946cb80e70dae046c0ea873d10e60e843db8a23137a1f0c42485790aa20d343c0817308c504a64c985e7035104960708003024a274c261800b03fe0d041d5826b1326179c5a44125826e1a8c0708adf0b0618b42fa84cd0506345c2c38c7081c3000c39489d9024a274c484812913de1edc2fa862d0ece108c070834114661152094c5f518a60d6c261800b12121a8c00182fd1b2e0c6c4dd82210e722c3a092c1251376164439489d90006130c005872512b60d7c6cb87b1145a2caa092c72913b204941358b4d00060bf439489d90c82002c392895b06be1654523412585ba1a9438287e10e0d03361b48037001502e60fc800a8007000c4868943000e036a001c943173204a406680b905020bfc09289d90ffe000c42a88cf14be0cf40ff879301be059409d82108253033405c838912b60bfc09289d90ffe000c42a88cf14ee297c0a7837f0f2626ec07e800a824b024416e826b004e00a42b388cf13a626ec11985e90e85033605c87290006276401388ce817302e400580cd0e521d82066c0cd01b7000c46740cd8172036c5e180cc81b70cf400583830de9033619e80b90016264c01789b712b502e60c883690006233c06d80b913761f6c06640b994ee02e41c483868173053c19e828105ba04e435280b905ea15cc10840db8006233c53b8369045a1ca44ec87db06ee0c3a066c091018f03f451b840e81731a8c16e813913360f2c6f3852d0c72189c409895b00362c04233814113de2b744c989c500f7212c2a8406381de002a02ec1370e0e098c5874023812a002e01188ef00161c8c02e403b8402237a005c00b11ae008c477837715c5002e00588e91592215452f803b11da08fc02ec8ed00ba238c35280630e0a1c1c3118b3880c723b402e88e30dc6373459c8db280770494011c03b00461ca400588e91592215452f805d11c623b403d8b3900c501ee370805d11c61a9400588e91592215452f8e4f0d9501ae20b866a80472b244248a2300ba238c1ca88d50d66008c468838f072e278c46b8919060a0cb408d806b0ba616ea035c14f06822d52011c00b11d217a41ca88d51592212c0bd885514be0174471838f11ae008c34286970dd61ba447083fb07c6160438a8611065d008e1ca88d5060a008c1ca88d515922124511892115f6158c2bf806a8047008c476800b11d217a41ca88d50d662b24425817b1092288c62181670aee01ec28987b904a9008e1ca800b11d22b2442a8a5f00ba238c35286e10dfa0e3c377822f06b639b2005c0b911da1c8c4778395019a2344063800b017223b439188ef0e5201744718ac910aa297c46c88d50aba1acc12f81310046235c1188430819b002c05c88ed0e4623bc39485710ecd031e00580b911da1c8c47787291592212402e88e3018e234415b894b0aba237445788d5004632a4472400b801602e4476872311de1ca402e88e30c5e2384265853c818f02e4476872311de2b2c05c88ed0e4623bc47e855c80470114492400b817223b439188ef0e52017456488550f2a297c4248a2311b221c41ca856d11aa15ac47283e911ba193c2f081a1115e033415b88d10016031c01140cd817223b439188ef072a2354394856d11ca188402e88dd07d2193c0d088af0ad6192c564885514be236433185f511a204c412f823111ad02e602e88e30d4e1644564885514be1bcc09b8029181e242453c870516720d6c46b8b0305fe234405c831a8047285c12f8022817702ec25640b984421ce203dc3ff00f502de26e865480f7036c46a406b816e033202ec05d00f623442c2806b11da02e447781150cd2223c4f140b980d62b8a03dc0b900f608b403588ed09ba01742ae81258e4623ba03dcac910aa297c03588ed00f6002c18d407b80d623b4564885514be0b1c03d88d681732b2442a8a5f050201ac4768887058e235c005831b00f70bf405c406b80d601ec05cc38911a901ee02e80b9025223bc092806b00f617a43598ac9109605ec42a8a5f1092219c51183450de6236443882fd14621e7c6d180f701d62a6c439825b04ba287c39b87cb106e1d941b8812d1872316c32287130cea1b645f8861b0f2d04a61c7806a824b017405c807b1592215452f884904ae288c03586e711b20ec447780cd073a14dc0558a8902520bf46d1878681b717242d188ef0762239205cc8e900ba1a8c239833480f7234417e806b06ee2b2442a8a5f1092288c02e8777153621cc12c811b00f6)) (q (ReplayFast.packedGroup 6 0x1b8c4cd803b000607e410888f3126e03f4714821780ce04a449e42118076000c0bb800b03ae0d6c1bb826b03f21ab410880fd1c522d12108c6230dc6266c4808067130e04b44da41f991fa0a040f9ce29177e28e20ebc1770016188c371899b04c6016c38284f70d0607cc0fc81d70756084410b80c914ee0fa411188fd043a24da111c6230c2e0ba4362421d96f624e210bc03b00061ab40a5834307120462108c62300b6075c1d581f304c6085c1a1821113c9085e31186e30e0a1a1c6958263007629dc254821707421a24341843b15cd07e631186e3133607cc48087050d121a0c343805b09ee098c0bb800b0076075c1d58d2b16f6240c0fc80c914ee12a410b8c270741085e3bb8211889a199c33584170b9907e60a5810112ce0d0a0f9c62304c600ec00186ad02ee002c371899b0666252c0d380c903e61b3c49b8969136a212442a8cdf05fa288c52f822918ba13ea0f9c62300b6075c1d5803b0006069c06484f704c61ab40bb800b0d9e215452f81f30cce19ac3068293039e1cca0f9c44d0eee08a20ebc919093230da0d3c1ff172d05de0ca89aa80cf188c20585870d4611d200fc1a700ce05dc01d80030d5a1bcc00f861300520a0c1bd81d715c203f4119820b01920cf472d8bec803f05dc379801f06b60da41bd805a803f019c11681770076000c35681f3003e082c0fc80c884171b3c07b809e803f00dc0eb890900b60ddc00f41f9834e0cf40bb803b00061ab43678a39013e03f43ac41f39ca6019a0ebc13912d5069e0bb803b00061ab40eb82830ad2340c48483770016069c141803b03fe1b34254821c83c718943ae41d780ce05dc0eb89090c26016c570835b06ee08bc7358bce83af078c0ff813912d61bcc1bd81950022006c00c83b90776045c07e81d709522cb40b28bed02360eac1ad898083c704e44b586f306f613dc033803b00061ab406480f10d9e21544258a5f141e11f433f8381039e1d14080882b07b63232033c06702ee15a41bb83fb03c623d41418909120e184c4e488fa83c700ec3358667080a16120eec6ad034f032408cca370451019e40881771ba200ec00186ad034e04640648b1310aa212c52f8a0f00ce0ddc1c18bcf142a002a033cdd10de6016c03384f706f604e44b58ae101e22772031c35b0706018c50b411983fe018400383411bbe217c5f683ab00162c541ad8118834f05dc00d801100320edc1dc83bd0ca216144ab8ae10cd6198c5f6844d0ba224640ee81a70682377c1d5800b169209aa0eec2210472184c135819516360b7a0d3c03b0006032417e86ad03ba1d0c37e885e82ef00ec00186ad0a0a2f6c0bb80c9034e078c6a6823905fa07760ee80a083c718cc008801b00320ee41de8bdb0a0a18444ab8811045e078a0d3cbdb0a0a184411c81a682ef18cc030890517b61414308803b00061ab411c88ff1ba1018609c814f0d4a39a201dc03b02ee1844319850500c2107421a898517b61ac411c83951ba2353409688ff0199078e70e87e503bb1d0c066406180c214ea0e9c63317b6067e2f38dd080c305dc2828633007613345ed801b002200641de83b9033e01840e985d90bb617ba0e9c4cd012204e44b586f306f613dc0e7c0f106d21eb20cfc03b02ee18cc2668011003600641dc83bb17b61c0409c82b70b4220442f481d682ef15c40e781ff0dc2266c01d86f304de074c27b828306f625ac00d8011003202441dd83bd077203f42d0819f160e05dc507881110961b3c2f1877c82ef0064008801b000e0adc3b3817717da09ac5708e431691074e4658580839f1b844cd857116d624640e780610ae22dac48c826f03a600ec379828306f6006c008801910221d9c0bb8ae11c8604041c787d083a715c40e941d78de613dc266837b12d62dec0cf41d380c21b844cd803b0de62dac48c826f039e0a0c1bd896b1ba203c43f58c9b013e2b841168028839f1604288841d09a1070e2ed81a78d5e32e201dc6e10c96188c0e187210d062a8401d8453034d00ee0e1803b13c5072e0e789008387192c31186670872188c370843d089a2a8405486871cc9069e3118666833f13341418984830f064422f417d8e4e05ce1c7800282e31c8c001416f82d6058425a81d682cf1b5c3e2886106960d3437d82a502e605bc30e40fb81f615f20a3c115016d05064b7800282630da411c812f9d4e23ea094c23906d20c843d88a2d0f5204940978131169204a449841318bce23ec3938723095226444c4872508b229ec4a485931ce904be0038a7711f60d6c2f38128824b08e41b4812511f6179c096812911e60bfc183412586d208e42398007024a24c42f381290cf238a41448725128104a61e28321153a1ec433d8a2d198904961a08369032208e42c88b4915461c9c2ec87a903fe288c54d898104b2046c678829902ca045c00b8038821727c442840e18122396206dc1f30015033e03980cf1a3d02de2888d2900010176085800a8087002c2348a0a805f365c004c37f0015000e06d80090006274a004c05d008600a44ec4003801226ec05b800b01fa00bc4868e5b0005032e26681ee816f010c3b0405d8086276402e83690986002a02ec02f121a08b400182fd063627bc42587fe8013000c017890d00ba274c02189d908e600240668b1080bb010c4ec86a5016e0d6c02e40b7805e243400182fd0012) (q (ReplayFast.packedGroup 6 0x1e4c54d8873069a02ac6ed80ff038a1e0a017c35b05fa1acc3678a3910aa08b452f802e82571c9c095415188ce053c265849c828706f4005413d8ba20bbc1bc412593ca11343354123814e25f443f40d78d4e21141ee879100a617442e68919189a119c265866b089a02a421b851b098e12441f4812507fe048c06b813d09e20372092c88b0d1a0492095c01d08e104a628b800a8223061c00540b7861637ca027c5ed007700744c840378a2a002a019c43b0151007e28782c2803b02dc3bb80b700660fa401b800b0076000c356801d0192013c00f86e5099a184c48481110e0e1a1c341812b1232050c2fb85d103ca17640944143803e133401b800b0076000c00e890902ed04ae00f84cd0dca02dc08887070d061a1c02d803307d2013c00e84d1006e002c01d80031212144432f865b02ee079205bc04f003a00cc268803b0136113410080b6822300cc1f4804f0076000c00e80c9006e002c356801f099a24241d28359086e02a411482f305de27bc42586cf0bb2362c1bc40d58ba2198a019c037001600ec001801d0192007c37284cd1212143c23584f502da00cc22681110cbe196c0a180d50eee05441ad812a82ef362c0ee41518e0e1a1c34181d107420bbc4568330828722fc01941118066113400f84cd006e002c01d80030d5a007406486131212016c1ad837702222794098c11919b22e0c71489071c8e23ea088c01d006e007c287846b099a1b9427a87030d06016c1bb8111008a00cc22685f7024a02a2095c2291c521ea43e0813102562552098c7d102571b6c1a64111898a044406a4033806604ac00f84cd009e00740ac81db08d61b942878037001600ec00186ad0192184c48481290b0a03bc367885514be1d240a8811b115a1a0c3838377045100ce095801f099a013c00e8159123211ac372850f09ea00ec00180c9006e002c35686131212159402281290066035426286830e0e0ddc0ee412b803e1334027801d02b224242ec8d8b0ac904a607786cf10aa297c094840f120104a61b48b830ff5032e49b80cd142d025651b87fa806f007c26686e507061c1c3448683012a0eac00e804f0c26102401d8159089a04ac277818502fe060c4f28359074205141a187750989007600f86e5099a184c48481ff003a12a404883e9019606441c1803700b61c1c53b8d7d075618443438683068205740db84ef113a197c32d81e51b161b3c424884b144605ec0948ba9120d04a62ef876f11f5032e065800a824b10dc53140cb803e13340278613121200ec0018369019608e409287d105fe28e466c85e7130e03f4094412584720da41bb872500b6184470e8cd90261032e00f84cd0c260da4372803b003a12a4048804f1212135c00186f3136a26344df80cb12aa0ddc392870714ee241c71982fd134d032e22c80fd12e60da417f8e21063a269c28387a90f6227bc4838a2d1096001c53d8b150d9e082449e401d803e13340ff86e5009e184c48484090076000c06585110a3602441f4844d086e13bc054812b0016007402d8707034e29dc32f86870d061ddc17782bb1b160da409281f9120d007600f84cd1212184c02781ff0196146c21b84090a221134277812b015214dc1f4803b0122000c1ad8377024a26d44c68955137e0bfc22c89a70ab6241c2e882750039049600582390b8e27bc425812513c2261a092c0fd01c20492095c38303722024046404f803e1334484804f029e0f3a027c04f0d4a007c26689090812131c2b9404f8192007c26689090dca00ec00186ad0ace0ddc095800b045203bc3d487b113de288c3b6884b0d9e362c027819b02861f442f38931148226220a1c955137e290449e41118d92131467d8143031503ee15382a90f2d019e507817b01f5018611d873a806b07b42548a04803f007c01a85f3003e00d4027824f006a007c0308cd9120d018601a801f0bd2179c47d404f8272242466c88fb0bce241a01fc5db0bc6241a01ac01f006a04e44848d8b006a04e448486fd08e600dc00f85d90666074c335899b07f61a5c008801900c204442534035803e00d419981d3006a0ccc00f85d90cd6093c1fd819f15c100d600f85d90bc2176c712866b131a0fec0338dd0803f00ec001801f0c461b8c4cd817700161ab40eb8377006a032401f8067023100fe01d80030192075c135837702ee188c371899b0d5a002c367885514be337c50a840f11e900d600f817703ae09ac1bb835b0076000c31186e31336102c01a861706660a84442803f089a2794076804f001503b649888f31c52269a027cb830b8e1ea43e0837317d100fe31185cd0ccd00d60ff801f02ee075c135837706b6188c371899b0076000c01a84a90016011401f804f01da24c419c8e29134e085c47940ed8d5a228a063c0fd142e27c458a404f8bf222544b4894f130e0bfc49b88fd1202019c4da8579009e393c30d87a90f5e1f0450d8d1b01d900fe364833d027613040b28031022d00d600f81d704d60ddc1ad86230dc6266c1088007067a00d401f8987136e253a01fc01f02ee002c10881d706ee09ac003833d006a00ec00186ad018d00d60ff803b00061ab40bb800b0c461b8c4cd890111ea240c07e82ff08b204a44838adf0b0e1a8c27b8b070fde1fe412b8a5f0f92088469a8d5d006a00fc47d848502c108460eb826b06ee0d6c0bb800b0c46) (ReplayFast.packedGroup 6 0x2ec66c80b9099610bc2bf8ae106da10bc26580110036106c0ce8019105a1ac4367884b0c2213dc1198b08817702e4265842f0c2213dc102857f0c6a2b8420d8011003600646e88811033a0eb441685e70d621b3c424884b04ae05ec42e836d0df61b4433a86770da61b542cb80bb022a088a102c0b9003a10bc30884f70bfa1824303820513a2241c4c6836f044601140ce89bf0aa208ee425885d0df61b5c0b98cc8840b007421785fd0c0e18242fc80b90c2213dc102836f04760a7c6c582ac847702e400e842f0bfa17e43048607040a0dbc11d822311f60aa409688f284771ac41b784f71b161b3c308884b04722c2205dc6b107ca0f0c05d855a840b184400e88a712f626444858223008a15e4357819d13860d242a883e504b6070c102884905ce191c11d8257106e1e2c50f826708c2254a0cec19f04c6067214fc22304de240c0cf800284fb13dc2658307137203f429c427b8022106c00d8019077a0f9a130c90b04ab23f44a0416b85e6014414e816180e6060a038c1a7003a05cc0c181b3089a0b4c2a6403d801a01c414b803d02d605842548148844716141378003087a19a2056c0c3028209bc056418d84da09a457040bf84c2000a036ca7703fe007415489e50726113400084e30582070405f81af174612240a781ff055227941c98389089a01b40c68001058217ac5968aff12da011413d83b883e727941c8844d00a219a20b7c09d01360b0a051c5c50146260c3bb40c384de1a541368269015b106c0f2404180820dc408a826f05ba0aa40b98003015a138c15886130e0e0fa434381e507ce17642c282590186058e0488a9903e5030e04886cf1092288c54d839e815b0dc408a826f056e0ad4054829f055202b4008841b0032006c1fa81e507ce161413e40ad803a0dc413782dd022a0adc001851f02e60aa415a80a9053e010406580ad0666188c2ea82230cc6199c0c884b30972176406080c31afa0eac1a1816301be04240818413056602440984169878a08bc40e413197062a9a065c6a506fe1c14311831480830dc408a826f05ba0adc15a80a9055205cc001801d06b609ac17283a3074a01042ec85850196147c14f80ad04aa188c1118667096612e4060816901221b3c098885514be05ba14fc63308a2199a065c0410b0a17641b8826f05ba04541d283a305ca09ac1ad82b7056a02a405680030a6e0aa40b9801d0812138c27784eb05620fa414f800d002e023c1f0827d07ce1a1c34e87030cbe031403c8381096e02440f986cf10922154511825714be276c08d80dd01be386c0654381820a2bba14fc4090bb20b7400e8149053e299c69c84d30cbe0e045778b7902c10e06086815b011e146214fc4cf096e02440f986cf10922154511825714be32040b781650062045a0b7c8b1160622da020c37104de0b7408a83a507460b94135835b056e0ad405480ad055205cc0018663158e19a431186ff01820c5427582b107d20de412c838104fa180414f800d008200f40b78aef0706337c7178a16870724c449b893d1c6e22d212acbcf10222b8417f8254870316343fb437f8d4a318a056c44f0c5a02b21bec23901fa2ca41b48aba84a70b94094805a831f0d040f883aa8017002c16f8253031d0dee2c2866a858f0b94163805a86eb13dc28182e500b50dc6393801c86c71194263819f12e90d6604081b8868f14245bd4345829e017405c849c867301746c8433780ba02e424d43358c160b7a197c185036d0ca602a82bb00060f9c0cf83e88627088414c8275092d07a628d856f03d202a20fbc1f7060e1472187c57f0ccd06460c88522836706441c341178322045a047c191011d022e0c8808a831b06440c641138322044a005c1b3001506e60dc800a836b06d400541b7836e002a185c385001507a60f4800a83ef07dc0054195832a002a184c3d500150c1e286800a8103020400541ad835a002a043c087001501fe03f800a82130424005410f821e002a0d7c1af001507d60fa800a83e307c400542fb8a52002a17bc37d00150bd61ba800a85cb0e0c00541038206002a083c1070015020e041800a8113022400542db8a4e002a163c52b001506160c2800a834b069400541818302002a161c70f07410146387805085831c3c2af40038e42000a15ec43900050aee2e78002856f0e6400142b5872e000a158c55700050aa61ca8002854f1c7400142a38e32000a147c65300050a363258002822b045400142898e36000a142c71f00050a0e38b800284ef0e6c001426f8b92000a136c6eb000509a6374800284c71b0400142618d86000a010c5dd00410536184814c82cf0d940b3425f86c60cda105c0910415051e32e814683931ae40e4425d881614ca069c09101a5096e35c8994841f004c10742558466352a127c5ed0d75091e35c83b2848b014c29a423f8d4a0bea118c0fd1d09087635282f4842f0b94134421184d619b2104c6910d0610f424f8c5683f327c43df41dd886a000a0ebc0f901ce1e5a0e9c6a70816154a024c04900960ca443e41c587d60b620dec11b01be26020cfc41d0005062e15b8002830f26340c38073136e241a0c3c7270307278c001400581de03dc002800a82ff03bc2074171871e05c20bbc72902e211cc0bb87eb131905de4da801d13a2215452f88490f82288c17e8973071e25544f183610dae))))) (q (q (q (ReplayFast.packedGroup 6 0xbf404884010f5626fc3678263056205120e3c371055107061f4888a8133026428841bf850a1472056c51d015a199a0cdc8fd0229022616d808902850156137818d15c20154350416f822a0a7c3344169875607d44f2416783da237c054414585ba362c0a241538bda05a20a3c4a9057a367a0a2c1150005050619a82d4822f292c4f7884b0fd62642089c38912b103a6040877681770bfc17e80bb12b1037605c84c7004637ac0a1406d80da0cda057c6a505f60bdc38340778dc617fc23c406d887e050a034c03100da01da018c1ff00de00740d38007068200c43b385f5089a114c3318ceb03061ddc17982c303aa05940d78069040e06cc2a140698d4e12543c685aa806301a44f7803080d300744e8884b1322179c0038af9128100c600e89d1132213dc5078031029e12a44dc89df138500c600e80071282069c1ad81ff068200c403b838d03aa25640b2830501be0c72018c01d13a207fc1a081a700d207640ea80e9014a00c44ba821108ca11b408b4069803a274400389410d6607fc1a081a700de01a421e844d0152060c3bb82f305de0bac4ac8663007a0c1436d85850af201143c084bd1a02115c09a84bb107e1a3c696821f022206cc120406d80de0144034844d01520bcc331801d0eee25640c181ff07560d6c4a0899119c6046c05787b7144627bc424806d13a22c54009406d803a28c4485406983fe007403780010cd6199c0cf82f301520b0c384806904c2018400989d080a307fc03780070276070457f8ce301ba0bbc226806d05520494333840b00a2004a03bc1ff003a02641fd807700da250204cc06f0002199c27182c1050901de19281ff089a026467180770291026603781ff089a02a417986630bb2007417582ef07f60c941d5835b0bea00f408982110116026416c411393a226441ad812c81d307fc0308341003a069c1c681d502ca06cc0d740dd83fe01bc18c806d024a1ed420b85c315fe051a030c59100de018420b812500cf00741304061803a25ec45384f701ba26e403081150b9a1ab408889910bce019c4ff4061803a03744dc859112f6229c27b80e90d5a264414385e7078a1b3c4258a0f02f611ec241845b08ba018423b40e9803a03744dc84f71322179c1e282051386099c34b826d04d21ed407440dd80de00741f184cb182e173402a80dd04de09a411183290c1e34ac174821504ee0ae206ec01d07c6132c60b85cd00de044c00e806f07c6132c60b89910bce1ab405c8d6d003a17341b48a5f0cce113406e411390de242a06ecb8713ca250205fc66300df007403780ad1a8a274431a861109ee264414385e701720da470f40bb87122502056c723005501be0158723099600744dc802b0e4601bc18384cb0c2213dc00e828709ba02b40eb8012815b137400e899100561ab421784f701fa0da43d587b312160d040d38ceb011f06cc0478777089a1532037c3070996139427484e709c6135c01586ad0c2213dc00e8c8f0e46229c4bd8991050e233408984dd03ae03c40e783690026014c0278d9b0e82242c3b5819b11760bf46cb8b2f0f521ec452f86770cf611643e08a2d1386120c5e385a3077e0f041f884a302a6077c08d84c5097e114c33486430b9602b4037868b037e092c188816e80df184435080dd0b4e0a6c03783b90406213c3cb82a10c0902b63bb825f199101ee0e589b4805710bc05d862100f600ac73c801b00320ef41dd80e9130a02fc05640e98032106c0cf82630976131425481d50552051205fc0bb0c4210bc0158dd1003a305c26e82d306ca0aca015c16700f602ec26e861109ee007426b84e309ce0c1c0a080bf04ce00ac1b780e91262071c2a08864838f1bec36b8173129103a611d8b1480571abc453897b132225044e18b150bc22cdc22c820507ca212401580e90ab60f0412b8827084e2da412d81c7064e10441094167817600740b38d45099626e20b3c42f0176188413e807b09ba059c73c885f0836006c00c83bd017206741b7898505a602b600980ac85a702ec30884f70aa2212c42e86fb0dae0ace0b98c3c82cf10bc05d862104fa01ec26e84f709c6139c2658307028202fc1338969112a05cc0c189b1129e38a4055855114d6059a03dc0bb0c421374217801d0cb2045402281d700b201ec13ec9870996374203dc5e10c421374217861109ee0dac13e8e7910be006c00c83bd0fd206741108985179a01ea13ec6af09960c1c154893711fa2404367885514be23ac0388cde83af26446a2830706d209f205dc1d701760acc4da41d7885e075c2ec8d8b0bce336408a80c3044623ea0ebc0bb03ae261c159c01d09ee184402c8286855b07fc15641d7803a13dc30880bb03ae0a1a156c001053f11340c141d78c2213dc04886cf10aa212c52f817b10ba371c15683c50786225414f8599047208ac38584d7060e0aa41b689370df623ac36981d6853f184427b867d0cea292414f42ad90ba05ec30884f71342165c2cf867504720a7e37d870b06da0c1a143c99113a226e42f383c51342212c367866f0ce231e2102c6b108b22d5c36740bb803a10bc30884cb017633641028991182e18d44e886090c0e08bc13389c30d62177c367826f0652212442a884b0006096412b879502f614dc1438bf10b3e0fb45ad4267833e098c0014205840a02ec05c836f19b20aa40b981e2840b) (ReplayFast.packedGroup 6 0x212c511879502f6310c2bb83e907ce09643c48d63126101ae04b81ad03060804226806a835b07740c18285089a14bc1878810812f020c154803f0306080404b844d030e01ae056851d022a01bc0354187889a0774142852f061e2fb204bc183040202ac0b980970336113405640978d6617a4367884910aa288c12b87951b2a061c18286d718622c3404b8c1918021d8a0c3c537033e32044a840838106065c041818b030e00fc11785e90c320dac70e41878106061c0c54197855225020c5c2a911e5061e041803f0316061a0c6c28d0fa5062e2f48173055224ac1af83a8830f00241548d7c8107020c0c3890b007e05cc4ac872b1621061e041803f030e1acc11c882113de212c4f088fa830f00fc041836b1621020e01f818b12160324041817312b20d7c5884083807e242c11985e9064a061c4dc818d022226441e28d550576020a0c8c1910305062e0c581971162053c0a441a587c61b320a4c1ff056e05240c1418b831600fc0cb89010a1203f41b6814511f5065e0c583d7007d05262268149033e02620c8c44d0a5e0c3c05681dd0961062e1928187031623f40c8418b8316064648088b100b20636004802302e6060c15a815d0755062e137800900460c940b98183056a02041d5834302ba0c1c184872d03361134174830f04f50576040814306b2040c0ae8b3d03d1061e0118009176a05de011806c82d30cf40b44171822a1614334414983fa237a0a2c0910bce1eb2095c11510dd04262ff881081cb1ac4367884b141e0f14592819704090366134828d04cd032606488cc815f0074485408389ee0444102826904ce270a02ac2330bd20f143f58d73147100fe057812b055224f40418131007e274402a836d01b2285c4f7884b131a01140638551028a26d206cc08300aa037c07780fd119226d40a7854f0305027e08d813281070aa449e8907007e274402a898d013e020c464409f8122251c4f7884b0f65020e49e8907007e27440bb89b507fa053c0cd808304de105c3348ac704120ab2041c0830f6a01bc0c68667087a000a02ac12b055204ac49e8055015e232417e809f01ca042406c8131008a1cd40a2c19d137d04c62c2816e82130bf401f89d106d6061a072c8c905fa00fc4e8809f06d602444da8bd713de212c36780d98bb2362c0b7405580aa02bc0f8814f0172020e14f851080ab26d449e8055007e274404f836b01be285c4f7884b0212040c40a8177120e26341a08b150b0a09c4519818280ab07c44da893d007e2744354872900b205dc4838341131a0adc0c182b5089a34c401a851d170226fc0a48c4f0a6e0774041845901b2156c02a409f813e02be01f8574813f008c04f895501ca26d405c803f015e2742036c0b9029e017403640e5807e274402c80af8e4600fc4e883610dae0bfc004818301020d640a1816d01be0d3442b831c813f00fc0b889d0807f0dc407280af136a051401f88c9013e02440c882e5090e362c02040af815e0396154893c815f00fc46480af012237544f7884b0082362c36740af828a0d740e3403f803a00fc04f8091113e001c1a08725127a38a4057818b04d61c0437f80e5136a01043198e2508ce26341e78d8b09921b3c51c85bf137e21244298237077e0f841f287df04e60fcc12c844907b1039601f80af03160b941358725000e38a41a082dd003a027c04880fd0a0610043d589bf1c4a1b3c13180410c460ac42ec816b000502be01f872512aa0d7c072403f8122241c098814517060694464803f012a26d43678a3910aa0bfc52f8955041a05fc0574095812202520d2c145170604c401f81a506ee39ac4aa41a5807e05145c18131171629dc49e419186fe3892098c091007e05140668b8306ba2554098874305fa0e2449e4131828a0d744aa8369007e0d6c04f8091119207c41c4893d0262037c7128129065d0516608809e814b13340ff801e813f051404f84730d4a29e40f58955019a0bfc0528187920e269c4c6403f807e0102052c09f0d4a29e40a286e30e0a0b944cd8091014a2324114872713de0a344258d6a814b027c3528a7912aa0bfc0a286e30e0a0b9423981eb019a266c2058007068224f40208d8b032226fc2648af9147221541108a5f142e037c05281870a9e0a5c0548455080d06460a58281081602444b9889f0e4e1b3c51c828d10aa214c11b82270cce297c3ef8447142e263422a80e707ca02ac39787a507ed027e04f801c81cb0d6c0c7409f936a03940208d8b013e03f41728a77127a063c47e8906813f26d41ba80e50396051420a840b01221b3c04f87ab04420d6c02d8a77032224f4043818f026103964da81450bf202444b9889f11922adc00e8375039e06b41138237034a1b3c4258a0f01ca2ff42418797078226320d2c01d034a05120d6c01d035a05120e7c01d136a23240e58145082a102c13586130322021c11081ad8416069639385d9051a198a043c6890d1618c416b82df055e06b40d28081010e02a455c841283970514371841508161c1438182e5032200720a2c1cb136a1a940a28ae10a4a1c0c09582dc8397051457082c706e2007428180411b1603f404886cf0f560d7c0e3c17312a905161b8801d0dca094c0488d39136a03f428181c700b61c14271868302e625541af87ab028a1b3a0e3c26b06b600741298d39136a140c07e81c7127a)) (q (ReplayFast.packedGroup 6 0x212c52f874902f62d9c220831f00be2c8c33e83011cb901ae01f806b1186024402085db0d9e02c642a8a5f02e608a2035c001007e010428180910bb61b3c66f80d0804f02140588005004e0104000803f0bd208cc03588fd126d02c600280b1000200fc48080e1008102c61a080b081c3140c07e85db01221b3c068c7ab01970d7c0b987d081630c5c0fd8182810b0014000803f010a26e4048897b114e02c446680cb0bd208cc5fc80950e860f44066c2ff12ca36ba065c8cd1372002448580390676032c4c8812b0c22034a065c94105fa26e4466809112f6176c3678743109208f451180c192c2060a058c8a7010e242c11983b5132102860048168810f00240c74085800a02141408087012e0aa41a14097801200e2043c041010e0212005c005001205cc15b81830102002a043c005004e0a0400485051afa066c4cc4085808202c416e8005007e021448080a11162046c11080090a0a184c15a8173010e0b1c12980d105ad021616e8009010a141430982b502e6025c2fd80810305025e0048097007102c60208133000a1414163825310220a344cc4097810e0a346ad407b83260adc0c183a5112e03043334019932202ec7234005800a00fc000823900f61ca405d8173003228e203ec35b06d6063c485407b8bce27aa002c00500810136182856080730eac016c1f503050016000803f000a1abc2ed87290d9e215452f8e4f002f05cc4ac4005807e005c00286af0bb600b4077810b0d9d00b62ed80b1169222d2002c6af0bb615e411c80390d9e046c4248855109603344138a5f02f60c8c0268005005900e617280b11afa00e41ae8173116d00e611c85db1715008607787be802f000401f8017004208bc357872913220384167884910aa209c3ca847f032d00866c780070bb6008401c8b49034500e6003818f06b604b40d140219322106408c4017802e00841548001007e08bc2ed806b06d20a0403d86a50bbe29fc0f1402185ca0a0453b8190802f000401f85db035a2d240c5803f0002176c0d681af033e2d2416e8007068224dc352821d0042184440587050e062fb4146866708aa030404d81fb0072066400b4039820a043424784890826025c2c7826316961a82010c0070e4a38a401f80010bb606b43e881af033e2d2449b892d02961d2c1b482390d5e15e42cc881b104a1f0412b882714be1e8c19080df01f2039c00b82630bca0f940e4853f01f60b34097807d0cee1b740108444802f0b7410e87250682001c06582b703060ad41d28073112e003400b803904fe0a5a0d7c5db11f62d2408c41ad85ca04cc53b88fb10ea1d6411c83b5019a28e20cfc2390a060df433f8a8c83331a3c44b860f002e0d4a0c9ccf9030506461728d7d007e08e435785db0d9e2e2c3cd835d02e623d204bc00703f6025a099c2e5031d04be1668193069d0096012829c8237176c0e1861104150466003893082131a9457788931812128207ac5f102110286185870510b61c1a042c30b0e0a1c1c0948bdc80d703f42818d6105f100463948001803a0aa401f806b0002004404281830ea60d6c0d682b502e625043598099006a04644664035895200d40de8132813325044e18df1019204bc4c88de3137102160c1875306b606b44a080a1042100460008011128100663958958802300040358341119a00fc359817300320044038c22913de212c00dc9e1132100664ac89c9132100461d38183000201ac17e8341119a00fc04081ad089a1cd406289c3052a067c06c82c903ee305a000c03f00d605cc0c1820100e20044000861906de04c40d6844d0d5e147427b8cc90dae280a000c01100e2060c100806b056e0ad41548173007e04c40d6844d015a1abc2bc80010a3a0a0c144828d00de19ac02280190ea60d6c042801b09520e0c367884914461f4418286651c5a0cb200dc753003603d2042c4cb091a0f8c18a401b840201cc0978b810d5202141688315052e139410c827e803301bc01f834107461f4414986cf04ba1b5c1b382d710920a8406887c10696132c1828382802301c40c1820102e600fc04c81ad089a02b428e81f7051a13dc18480b90022217c5e7801b00321b5c1b281991005033e2548035035e07a204cc0710306080403582b7056a05cc00480810132113406c851d00de17ea04cc009034e080422680990a3a02e42684071830605cc0678753023606cc038412f840204ba038c11b030601ac067875306b60a140ee819f055201c422681870a5e0c3c6f889848283113404c412f829e025a038c183089a199c297830f00e212c208dc18300d6033c3a9803f001218640988239038503d6100844d09a20262067c2a9033e2e9c0358173007e033c07a87d106ce06b4367885514be38a466d40f5807e01ac1d182a905460a9c0ee8183040205cc07a8d7d083204c207ac081012610f418480b9018a1aa414881410629024e04083590126050a067c34105520a140c18201116a04c420c8190812f0d04067408396062562035c2a9010601ac485803f12821acc2f4897b02e6060c4ac80ab060a1b3c39a88491096270c5118a0f02f61d8c196823501ea046c1b189b880d700fc0358619012e08e41b5812e835b17642ed816e812f00fc03580830c32060c10080970bbe113408a80ac812f0aa40cf8ba7050a0a9c11785e90c32177c367884910aa) (ReplayFast.packedGroup 6 0x435380b2807b00043538467016d00e600083ff06760c0a016c00100a6110c56786a7068a00b4348846907d209c4363402d8002168c264834100ba07c40b28a05026a09d437c40278002004c6ab40118002004c26e80d70cc5003600080530026074c13781150306030c19881e50006027464b83e905621fa2005c59100030044000802d00021c8c00680230016002401c803f007a0074013882b01d21ddc119844d0a3226440af8d550a2225340884027807e00e42f489590466009c27b8991078a1fac6af8cd2804f00fc01c803d001608cc0068009000202846be86db12f6229c01185e90d5a26441e287eb00aa334c424884b01be03ac07f814d14461f040bd81b7143e2c342cd816d0f3215ec013403d803a00fc01c85e90192000435686cf109621543a4800d12f600fc11985e900021ab40058ae501ee1d0c04a8047019900e60008723001a002c00480010d5a00fc00e890b034e032401c80f700c100e6005800d0012069c06480f700021ab401f803901a600ea01cc01d12f6229c20f89910bce0f14669811d045608f422d845d0a150036000800d005b00b400e8c8e801b003401e8039019203c400086ad007e016c030c5310075016e01c80c901e20004356803f09fa141c01d801d1c6e179c1e289e11216229c4bd8cd306b6039408e884910aa212c4a5823d045619dc22e88670e92283c0bd89410f2e287c7468da9101a301c3894039801a00e401ec03f0bd203f41198cd3007500e600086ad007e002c391805b01fa00f400e890b034e0d6c01d80611bae051401c86ce80c300fc2f3803a80b707fc003833d062e242a01ec1ff11e625041a083168073215452f88491446142427b800b007e285c43f835b0fa200e45138902807312a401c83410eee027c43940399216029402d402d807a00e40008723007a07fc0a7802d0502018419e831900d206c2030c01d005a00fc11985e9128201843e8835f17150186005803d03fe053c0d2801d005a0a043bb844d0a22132c0338e028097049c0dd403d80021c8c064803f005a17a400582f9007a00ec02580df01de02e40048023028602044f2404b807e08cc42a87950f12012c52f831f007e17a4425817b046619f42cd83af10aa1e543a4800b1b6a1e245628d1b05c6259405a403d807e00b42f480c905f2215452f884914460a040058001068601b405c800902ea008c03580dd007a01844e18a4112b101b601f85e905f2215452f82330016298411481e7105501ae01f82330016037c08781071cb60c7c41882ff131d016e07a805a807b002c18580770272050c044803d087e0422030c0e90285017e083810f107d00f605c823f028500e6005800902ed00de2bf85cd10dd00d61b68df0805b0004391801d0016242c016814f03fe0d040038031010e069428d851103b2113405482ef05d600f404583e10936041441f82410532197c16c402d803a00fc466802d12820bf44c885e7006a00e42c2800b098e017c3bc80370c6a0c3202fc3e307f6073201bc01d0ef2305a01ac00b007e0074466894100021ab44c889e110aa297c01b88491446179c17e897b006a00e639a89c2806f0d6c71e8008806b11942638045006a02e401180dd034a146c2888209192100d617e803f05c213ec114402d803a002c00086ad007e252c17680710011009e1558350803706ac671400b80021c8c00d800b0022032401f80010d5a08944f7884b13c200ea00dc0010e460044005803f003607fc1b4803f003a0184485899100aa26e40a78511089a279401f801d12160da4588894080370da400381a7068200744a081b30eee0e2c01a8098801b1c8c000400b80021c8c0058011001a0066140801d132227044ac82f509f220aa006c00b0022036c140825100021ab401f801d00c2264400c89b9029e017403683370a361b3417a843f07c206d40068b3c80330a04030801d0bd208e41e287eb00aa054c47f884b06b61cac06f82c502f6050c4ac81b70ef6166c1ab818106aa09642bb8777043e01fc41f400b807e08e40058011003a032448580bb003225044a5835b1c8e264200cc03f003a000405d82390d5a00644dc89910bce28e44f0835b109221545118a5f1546120406f80dd1385006600e8001007e08e435680d10e85002e01f8011003a002c0ba807d025a2642008c7270001002e0f88007067a242c17283aa800b00dc27781b6800300440028001007e009c239806b114e024400580190bd208cc00d81e101de017c72c401b919a08cc2f4801b12820cf426c861f12b1006e11985e905fa032c51c401980160064058803f004e01ac048801a8033009c035803f119a006448588cd005a0d042c282b7062500b648588cd0442001c4a082fd0122176c57c884914461ee41a08161052d0066013806b001600fc002890b068213644ac835f0031002e013806b000a002c016819705020c941a18096805b0014013806b1216002c000803f007209bc4858009022a05c4095858502e6109431a802d018611544cb8093000500e600485db119a024436780390676250417e8849144625ec42a8a5f05c20302005c005004e017404381f10012060c0408143132e18d4005406b8d4a0014135837f05ba2f743824027800200fc042802700d626e2068c5e7132101ae28180fd019605144c84027810a009c035405f90aa))) (q (q (ReplayFast.packedGroup 6 0x44f585e10d9e21543ca87270e5223344a0800d121608b42ac400d800626e402388cd12f61abc2f086cf10a61f7c42a8a5f1092288c0b9895906ba2e2c50b8221046e037c07f804d1182019422583bf007d000639382a90006000423986af00821ca44c888cd1282031c127835b001a363a000c7270552000c357872713d6178436788550e92010438680011b1e2c8c339400180ce011c03080f5018203ac331806d08aa0a3c0008a4c80831c9c01cc009012e0d0c03080118022003201bc341002500ce39189c2805b011c02140138006018402d80990cd6108c1e4400d81ea018400640118006002403380bb01ea0b7c03882d701020fac03a829a8007010400882a9006600b4008800700061c9c39189b91216264407e87eb10aa297c207801300ce0492019c011055200b400880070e46242c4c887eb10aa297c003890b01420e24041402d80220aa40168727002200e439180c91322242c2f68101022500b639386ad000600441c48723137203244ac899105fe00e448585ed13821d0c00480528023004400e802c805f038402a819505ca1c1a016c011006600b40018011006e1c8c4dc8941121603f417e8991009e1fac017885514be103c18f80538442000c009800d80ce003201bc003005a00442c287231372250407e803706d21efc3d88a2d01ba00f40648df11386168c07d805300de02940ac846b089a196c05480d117c60964378812312b1014e2d180fb0b0a03e400189b900a619ac33180b7089a173434286890152305c21d8be309ee114c5c88483097e172c1df813f013e01aa01bc0f50b0a000c029809d01f2019c05d8037019a17dc21683df05960afa01ec34101f2069c069808e805b00b40088033802605ba016c02d00060244008802300ba323c39189411322242c17e85ed0fd608b401789a7109221543a1872b1446297c4ac8aa301be004c01984a507d200f42e68111036e061407c8c168067004c466802300a6270c19584a90b46096419886570ba20444019405d8006004402987230162004c04e80d501f2198c33586850d1217342268111182e2f8c054403d8026014c0f280a306f100b6008858502de0044016803d0e46021c1a080230b0a069c01880f901a601741f4813d0586026c0ec81d1011a146c0da810302b62b0441f405d8b4603ec16181d9019d00f60168281000602440088e290e4626e4064894112b203dc36d803d06ba37543aa8c7b0f521ec44f789c30242288c3e08867145a212c053834b0d9e085c072878f0faa1c4a01ec009019900b600882f5034e004401180030e461ddc226837b00de0564052401180820042013c0e100aa1bcc17287070e0a04a4052401180221c9c394890b13221fac42a8a5f004e2c0c0be8958804f045400980670cc5004639380110b0a09bc0298115127500462c2826f0e52045456386630186009c052400d812a10b416f400581360502001c0050552000a002c041000600443918991008e00e448583ff00a627044ac8013021200f406b86ed01b5000e0068003008225ea001c00d000a011c1378053022a004c07880c30cc6000c0f280a505620fa2002c37100090036394872302620032013c2b10005001623980050e46250417e87270022009c016805d020a0da44e6807d022e242a016c0270442250417e8091005a0da418d87a91446004c023815103fe053c4a080530212029460b80d50856294464b402d829e014c023802d068a02e419b83390d2201dc0e0402783fe053c029804708e6004c06580db00de05440e68a55003e146c226865b139a10dc1f480a904f20de2002c72312820bf4466801100a6004c08480050442009c1b48727007626944858df101ba270c2d184c701f600cc2658493017d00ce00981cd0a36113401940278026014c0848727004e0d6c1ae895910560d0c145809300fa10ac41f8189182d009e46680b9007608844a082fd008e269c18d890b0f5201f4511805f090210844e1400580261c8c4a082fd119a004402980470196036c4c8800506d21c9c4d3806f121603746f8810b13850016009804700a601fc06d802708e62304393802301e60d744ac80e9000a1ddc05e8491039903ce4a080530026036c02389910e4e008c01384731182135c46682fd114e02444d3890b021a270c24087b714ca27bc3e1886b142e038c18d80df01e6089c35b8a1f107a1dcc00289590db60dcc1a6821b054a05e432285450e25001623382f5030a00144bc410d8b46131c28780fb03d1042e26381ee81d30bd40c281b88023011c07487270021000665180008213074c00041078ece000207fc739000103ee0aa800081f31f5c00040f584920002005c00b0b3900a6014800081e3091400040eb8c7a0002074c637000103962dc800081c304dc00040dd82ae000206dc7e90001035e107800081a733ac00040d191420002029c0530001004e0098000819b16bc00040cb8caa0002060c661000102ee2a18000816f31c400040b5849a0002059cd35000102c64b18000814b3514000409f8d7e000204ec62b000102664848000812b0cfc0004093959e0002044c60300010216310800080ff16c4000407d8486000203bc5a5000101c61ee800080db16b4000406b8b6a0002034c5890001019e26e800080c317d4000405b8c5a000202ac6a30001011e3538000807f) (ReplayFast.packedGroup 5 0x1c45888fb007223cc58a89f1128d001e14f80c0800b000400380150e4600ec002800305020074005833d003229dc4e1835b0aa221244d38257104e19f433f82470e221112005c25500050016001803b03fe0a04014801b003e0cf41c4801914ee2564005835b13ca0bfc2a8800510aa053c52f89ed1371007e001802904a9006e0018029014225042db8ba8803307fc254813b00a2006a00ac0070e46004e00180010192178c0098015035205fa00ac0010032004e01d82810026008c0048bb513ca113404080c5016a01e2009c0030bc600a406482f910aa1d2452f828101de285456281e712b2076c2804011916a05fc3ac40078002004c00f800300221abc00e87230076242c2f08061034e001c1a0802506b625043ac8551147221241108a230f720a62008c0290042000c033806101820044003834101ea005407c844d0532022c0e2401f8026000400e80210006000400e8061006e1c8c064803b03422502009c001003a004c00f8032804b0074030803c803f00740108723000607fc1a08061000e009403980f909520074018801f0a36029460b843b0c99004e000801d0066009c000801d002600840018001003a018401b8723132223344a080ef03f22c52009c027000200740108023003a01840098723119a26e40168037800607cc0428124805b000c00e8991162a215452f8849144617844bd86af0eb205d43a18bd7046e1cac27d8958804f009c0008723001f000c00e86af1322242c2f084df0006019c03080bb018203d433180f9077e111c22683f900ae022414d833b07d60bc413f82d9001e022a013c001003a0044010c7231215004e02384c708ca02e454b851b005a143c034807d01b50046060844d00c2021c00489e50021000639382a90002004c01b8727004e00a4070805500b629e4382835b1c52008449889a711e50086001805500b629e471480e10e0a0d6c04c85f3029600a4022802115f2031c4d38a3910aa214c43a88f71202088411b822714be1f7c69c821d0f7e204406f80e7051a02cc39783bf09161d3c49783e51206098c26083a300f50086001840d11f5004e39382a90006000407080550052016c382835b14f21abc71480130be628e4367822d177e21544588a5f00c5004e070805500b61c141d18012801b000c17e800900ce060c5d480810f6e349c16f40018e4e0aa40018727000200342f987291282151c485401791fa000a006c003068201841e9828d02d5000639382a900060004357800d13d61784367885514be1ca446680211281003600180010d5e1c9c4f587590bc21b3c42a8a5f001a1ca44668bd70e56005a006c0030d5e)) (q (ReplayFast.packedGroup 4 0x2b2007c00300120db400585f30a8e000c00588fb0292031c0a78900801b0a3c0068939068e24dc0a7818d0a350036254814702cd002600586f303fe025c0048d7d02e6060c15a815d00b202e44808d790019002e0ff800a800f001c00282a8800f000c0088001000e0324357803b00261784077800f0d9e007442a894114be1efa008c001000e00bc00280230026242c005c0610015001e00282a90006000400286af000e0a042f186cf10aa297c1a1801506d6047c0088a4a802b000c35785e30d9e215452f809706da1c24714831d01de005c45a4007800a0aa4001800706d600544588001000a1abc2f986cf10aa297c02288f305fa3754480819d0e6a240a00ac0050552000c000800500c203e400386af008a00642f086cf10aa212c52f80150462006c0ce8cdf11d624da00dc0030d5e178436788491446012442a8a5f104e0dac00d88b5125a24e407180ef07ca0c74191867d060208dc290401b80061abc2f086cf109608c442987df10aa297c1b58b8b128e285c1108237044e22e446188c501be039c02383e50e5e03fc3a784b1125e132c576401580c2005200cc0030002001407c8045117a24c400a80351312067406c89870306374402c8201089a056200ac0230017060c22681070cd200ac0df4007800a0aa40018001000a) (q (ReplayFast.packedGroup 2 0x400380050006002c0578017003a2502001c001000e0014005800906d6000c0b980ec8007000c005800906d617cc357800d11f621d447b814902e6060c0a784a901561b3c5c5890102c6240c4248237044e09941f2825700962da2006c8db00050026001800b0be607fc02280090306003c0c3844d001a) (ReplayFast.packedGroup 0 0x50552)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2425680 : (runProg 6 (evenMask 217) (s2425680,get4 s2425680 0) p2425680).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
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
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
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
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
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
  intro h26 h28 h44 h58 h60 h64 h88 h90 h95 h96 h100 h120
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u31 := (R u95 Z1553 95)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2425680 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3721,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u96 Z804 96),(R u37 Z1885 37),(R u37 Z2714 37)⟩,⟨⟨Z287,Z3907,Z287,Z287⟩,Z970,(R Z2142 u58 58),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z462,Z3990,Z462,Z462⟩,(R u57 (R u26 Z1244 26) 57),Z2341,Z3204⟩,⟨⟨Z631,Z4102,Z631,Z631⟩,(R u96 Z1541 96),(R u57 Z2503 57),Z3477⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3780,(R u1 Z36 1),(R u1 Z36 1)⟩,Z864,(R u101 Z1932 101),(R u120 Z2780 120)⟩,⟨⟨(R u71 Z327 71),Z3928,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1023,Z2168,(R u121 Z2945 121)⟩,⟨⟨Z499,Z4010,Z499,Z499⟩,(R (R u26 Z1313 26) u58 58),Z2370,(R Z3258 u128 128)⟩,⟨⟨Z683,Z4120,Z683,Z683⟩,(R u95 Z1605 95),Z2579,Z3531⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3833,(R u65 Z71 65),(R u65 Z71 65)⟩,Z891,(R u101 (R u71 Z1997 71) 101),Z2804⟩,⟨⟨(R u71 Z367 71),Z3950,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1076,Z2220,(R u121 Z3037 121)⟩,⟨⟨Z535,Z4048,Z535,Z535⟩,(R u96 Z1437 96),Z2392,Z3331⟩,⟨⟨(R u7 Z710 7),Z4142,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1723,Z2619,Z3589⟩⟩,⟨⟨⟨Z156,Z3876,Z156,Z156⟩,Z928,(R u57 Z2080 57),(R (R u120 Z2906 120) u128 128)⟩,⟨⟨Z441,Z3970,Z441,Z441⟩,Z1129,Z2299,(R u121 Z3132 121)⟩,⟨⟨Z593,Z4081,Z593,Z593⟩,(R u26 Z1507 26),Z2435,Z3424⟩,⟨Z771,(R Z1761 u100 100),(R u60 Z2655 60),Z3660⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3745,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u1 Z823 1),(R u101 Z1891 101),(R u101 Z2734 101)⟩,⟨⟨Z293,(R Z3915 u100 100),Z293,Z293⟩,(R Z996 u28 28),Z2150,(R u121 Z2933 121)⟩,⟨⟨Z477,Z3994,Z477,Z477⟩,(R u57 Z1253 57),Z2348,(R Z3208 u128 128)⟩,⟨⟨Z644,(R Z4106 u100 100),Z644,Z644⟩,(R u96 (R u95 Z1580 95) 96),(R u121 Z2523 121),Z3500⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3786,(R u1 Z43 1),(R u1 Z43 1)⟩,Z871,(R u101 Z1936 101),Z2786⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3936,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1032,(R Z2191 u44 44),(R (R Z2998 u90 90) u124 124)⟩,⟨⟨Z512,Z4016,Z512,Z512⟩,(R (R Z1362 u28 28) u31 31),Z2374,(R u64 (R u60 Z3276 60) 64)⟩,⟨⟨Z691,Z4128,Z691,Z691⟩,(R u96 Z1644 96),Z2586,Z3563⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3858,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z903,Z2022,(R u120 Z2833 120)⟩,⟨⟨(R u1 Z389 1),Z3954,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1095,Z2253,(R u121 Z3041 121)⟩,⟨⟨Z545,(R Z4053 u100 100),Z545,Z545⟩,(R Z1468 u31 31),Z2406,Z3339⟩,⟨⟨(R u71 Z736 71),Z4148,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1728,Z2638,Z3596⟩⟩,⟨⟨⟨Z162,Z3881,Z162,Z162⟩,Z940,(R u121 Z2100 121),(R (R u120 (R Z2910 u88 88) 120) u128 128)⟩,⟨⟨Z447,Z3974,Z447,Z447⟩,(R u71 Z1167 71),(R u101 Z2311 101),(R u121 Z3142 121)⟩,⟨⟨Z597,Z4085,Z597,Z597⟩,(R u26 Z1517 26),Z2472,Z3432⟩,⟨Z788,(R Z1813 u100 100),(R u60 Z2662 60),Z3666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3755,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u65 Z845 65),(R u101 Z1898 101),Z2753⟩,⟨⟨(R u7 Z304 7),Z3919,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1010,Z2158,(R u121 Z2937 121)⟩,⟨⟨(R Z487 u90 90),Z4001,(R Z487 u90 90),(R Z487 u90 90)⟩,(R u121 Z1279 121),Z2359,(R u64 Z3219 64)⟩,⟨⟨Z652,(R Z4112 u100 100),Z652,Z652⟩,(R u96 (R u95 Z1584 95) 96),Z2541,Z3506⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3809,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u26 Z878 26),(R u101 Z1940 101),(R u120 Z2792 120)⟩,⟨⟨(R u7 Z340 7),Z3940,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1054,Z2198,(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨Z520,(R Z4038 u100 100),Z520,Z520⟩,(R (R Z1366 u28 28) u31 31),Z2378,Z3320⟩,⟨⟨Z698,Z4132,Z698,Z698⟩,(R u37 (R u1 Z1672 1) 37),Z2591,Z3569⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3862,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z912 u90 90),(R u120 Z2053 120),(R u120 Z2839 120)⟩,⟨⟨(R u65 Z418 65),Z3960,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1119,(R (R Z2273 u100 100) u124 124),Z3105⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4057,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,(R Z1473 u31 31),Z2414,Z3353⟩,⟨⟨(R u95 (R u71 Z745 71) 95),Z4156,(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,Z1732,Z2643,Z3632⟩⟩,⟨⟨⟨Z181,Z3897,Z181,Z181⟩,Z947,Z2112,(R u57 Z2921 57)⟩,⟨⟨Z453,Z3980,Z453,Z453⟩,(R u71 Z1174 71),(R u101 Z2320 101),(R u121 Z3150 121)⟩,⟨⟨Z605,Z4090,Z605,Z605⟩,(R Z1524 u32 32),(R Z2485 u128 128),Z3443⟩,⟨(R u96 Z796 96),Z1834,Z2677,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3774,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u65 Z853 65),Z1905,Z2771⟩,⟨⟨(R u71 Z319 71),Z3924,(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z1018 u88 88),Z2164,(R u121 Z2941 121)⟩,⟨⟨(R Z492 u90 90),Z4006,(R Z492 u90 90),(R Z492 u90 90)⟩,(R (R u26 Z1309 26) u28 28),Z2366,(R u95 Z3253 95)⟩,⟨⟨Z673,Z4116,Z673,Z673⟩,(R u96 (R u95 Z1589 95) 96),(R Z2563 u58 58),Z3521⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3823,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u26 Z882 26),(R u37 (R u7 Z1971 7) 37),Z2796⟩,⟨⟨(R u71 Z361 71),Z3946,(R u71 Z361 71),(R u71 Z361 71)⟩,(R Z1070 u69 69),Z2214,(R u57 Z3013 57)⟩,⟨⟨Z526,Z4042,Z526,Z526⟩,Z1391,Z2383,Z3324⟩,⟨⟨Z702,Z4138,Z702,Z702⟩,(R u101 (R u65 Z1698 65) 101),Z2601,Z3575⟩⟩,⟨⟨⟨Z152,Z3868,Z152,Z152⟩,Z917,(R u57 Z2067 57),(R u120 Z2886 120)⟩,⟨⟨(R u65 Z428 65),Z3966,(R u65 Z428 65),(R u65 Z428 65)⟩,(R Z1125 u88 88),(R u37 Z2278 37),(R u57 Z3117 57)⟩,⟨⟨Z576,Z4063,Z576,Z576⟩,Z1498,Z2424,Z3388⟩,⟨⟨(R u95 (R u71 Z751 71) 95),Z4167,(R u95 (R u71 Z751 71) 95),(R u95 (R u71 Z751 71) 95)⟩,Z1756,Z2647,Z3652⟩⟩,⟨⟨⟨(R Z191 u100 100),Z3901,(R Z191 u100 100),(R Z191 u100 100)⟩,Z956,Z2135,(R u57 Z2925 57)⟩,⟨⟨(R u26 Z457 26),Z3986,(R u26 Z457 26),(R u26 Z457 26)⟩,(R (R Z1206 u32 32) u56 56),Z2330,Z3178⟩,⟨⟨(R Z621 u5 5),Z4094,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1534,(R u57 Z2490 57),Z3456⟩,⟨(R u96 Z800 96),(R Z1844 u44 44),Z2700,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3722,(R u1 Z5 1),(R u1 Z5 1)⟩,Z811,(R u37 (R Z1888 u5 5) 37),(R u37 Z2719 37)⟩,⟨⟨Z288,Z3908,Z288,Z288⟩,Z973,(R (R Z2143 u44 44) u58 58),(R u121 Z2930 121)⟩,⟨⟨Z467,Z3991,Z467,Z467⟩,(R u57 (R u26 Z1245 26) 57),Z2342,(R Z3205 u128 128)⟩,⟨⟨Z632,(R Z4103 u100 100),Z632,Z632⟩,(R u96 Z1542 96),Z2511,Z3483⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3782,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u26 Z866 26),(R u101 Z1933 101),(R u120 Z2781 120)⟩,⟨⟨(R u71 Z328 71),Z3929,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1024,Z2169,(R u121 Z2977 121)⟩,⟨⟨Z500,Z4011,Z500,Z500⟩,(R (R (R u26 Z1314 26) u28 28) u58 58),Z2371,(R u64 (R u60 Z3265 60) 64)⟩,⟨⟨Z685,Z4121,Z685,Z685⟩,(R u96 (R u95 Z1633 95) 96),Z2580,Z3534⟩⟩,⟨⟨⟨Z87,Z3835,Z87,Z87⟩,Z894,(R u101 (R u71 Z1999 71) 101),Z2806⟩,⟨⟨(R u71 Z369 71),Z3951,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1083,Z2221,(R u121 Z3038 121)⟩,⟨⟨Z538,Z4049,Z538,Z538⟩,(R (R Z1444 u90 90) u124 124),Z2394,Z3333⟩,⟨⟨(R u7 Z714 7),Z4145,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1724,Z2627,Z3591⟩⟩,⟨⟨⟨Z157,Z3877,Z157,Z157⟩,Z932,Z2086,(R (R u120 (R Z2907 u88 88) 120) u128 128)⟩,⟨⟨(R u26 Z443 26),Z3971,(R u26 Z443 26),(R u26 Z443 26)⟩,(R u7 Z1135 7),(R u101 Z2304 101),(R u121 Z3136 121)⟩,⟨⟨Z594,Z4082,Z594,Z594⟩,Z1508,(R u64 Z2449 64),Z3425⟩,⟨(R Z782 u32 32),Z1765,(R u60 Z2656 60),Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3752,(R u65 Z19 65),(R u65 Z19 65)⟩,Z833,(R u101 Z1892 101),(R u101 Z2736 101)⟩,⟨⟨(R Z295 u69 69),(R Z3916 u100 100),(R Z295 u69 69),(R Z295 u69 69)⟩,Z998,Z2154,(R u121 Z2934 121)⟩,⟨⟨Z479,Z3997,Z479,Z479⟩,(R u121 Z1274 121),Z2353,Z3209⟩,⟨⟨(R Z646 u69 69),(R Z4107 u100 100),(R Z646 u69 69),(R Z646 u69 69)⟩,(R u96 (R u95 Z1581 95) 96),(R u121 Z2525 121),Z3501⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3787,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u26 Z873 26),(R u101 Z1937 101),Z2788⟩,⟨⟨Z334,Z3937,Z334,Z334⟩,(R Z1046 u5 5),(R Z2193 u44 44),Z2999⟩,⟨⟨Z514,Z4034,Z514,Z514⟩,(R (R Z1363 u28 28) u31 31),Z2375,Z3317⟩,⟨⟨Z695,Z4129,Z695,Z695⟩,(R (R u96 (R Z1658 u88 88) 96) u128 128),Z2588,Z3564⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3859,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z906,Z2029,(R u120 Z2834 120)⟩,⟨⟨(R u1 Z392 1),Z3955,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1097,Z2256,(R Z3050 u124 124)⟩,⟨⟨Z546,Z4054,Z546,Z546⟩,(R Z1469 u31 31),Z2409,Z3341⟩,⟨⟨(R u95 (R u71 Z739 71) 95),Z4151,(R u95 (R u71 Z739 71) 95),(R u95 (R u71 Z739 71) 95)⟩,Z1729,Z2639,Z3601⟩⟩,⟨⟨⟨Z164,Z3883,Z164,Z164⟩,Z943,(R u121 Z2102 121),(R (R u120 (R Z2911 u88 88) 120) u128 128)⟩,⟨⟨(R u26 Z450 26),Z3975,(R u26 Z450 26),(R u26 Z450 26)⟩,(R u95 (R u71 Z1169 71) 95),(R u101 Z2313 101),(R u121 Z3143 121)⟩,⟨⟨Z598,Z4086,Z598,Z598⟩,(R u26 Z1518 26),Z2476,Z3433⟩,⟨(R u96 Z790 96),(R Z1814 u100 100),Z2663,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3756,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u65 Z847 65),(R u101 Z1899 101),Z2760⟩,⟨⟨(R u7 Z305 7),Z3920,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1011,Z2159,(R u121 Z2938 121)⟩,⟨⟨(R Z489 u90 90),Z4003,(R Z489 u90 90),(R Z489 u90 90)⟩,(R u121 Z1280 121),Z2361,(R Z3237 u31 31)⟩,⟨⟨Z657,(R Z4113 u100 100),Z657,Z657⟩,(R u96 (R u95 Z1585 95) 96),Z2544,Z3512⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3810,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u26 Z879 26),(R u101 Z1941 101),(R u120 Z2793 120)⟩,⟨⟨(R u7 Z341 7),Z3941,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1056,Z2201,(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨Z522,Z4039,Z522,Z522⟩,(R u95 Z1379 95),Z2380,Z3321⟩,⟨⟨Z699,Z4133,Z699,Z699⟩,(R u37 (R u1 Z1677 1) 37),Z2592,Z3570⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3863,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z914 u90 90),(R u120 Z2057 120),(R u120 Z2841 120)⟩,⟨⟨(R u65 Z421 65),Z3961,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1122,(R (R Z2274 u100 100) u124 124),(R u57 Z3110 57)⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4058,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,(R u95 Z1475 95),Z2415,Z3382⟩,⟨⟨(R u71 Z746 71),Z4157,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1734,Z2644,Z3641⟩⟩,⟨⟨⟨Z184,Z3898,Z184,Z184⟩,Z948,Z2117,(R u57 Z2922 57)⟩,⟨⟨(R u26 Z454 26),Z3982,(R u26 Z454 26),(R u26 Z454 26)⟩,(R u95 (R u71 Z1175 71) 95),(R u101 Z2322 101),Z3158⟩,⟨⟨Z609,Z4091,Z609,Z609⟩,(R u96 Z1528 96),(R Z2486 u128 128),Z3445⟩,⟨Z797,(R Z1839 u44 44),(R u120 Z2680 120),Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3775,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u65 Z854 65),(R u37 Z1910 37),Z2772⟩,⟨⟨(R u71 Z320 71),Z3925,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1019 u88 88),Z2165,(R u121 Z2942 121)⟩,⟨⟨Z493,Z4007,Z493,Z493⟩,(R (R (R u26 Z1310 26) u28 28) u58 58),Z2367,(R u95 Z3255 95)⟩,⟨⟨Z675,Z4117,Z675,Z675⟩,(R u95 Z1592 95),(R Z2565 u58 58),Z3522⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3824,(R u65 Z68 65),(R u65 Z68 65)⟩,Z883,(R u37 (R u7 Z1973 7) 37),Z2797⟩,⟨⟨(R u71 Z362 71),Z3947,(R u71 Z362 71),(R u71 Z362 71)⟩,(R Z1072 u69 69),Z2217,(R u57 Z3014 57)⟩,⟨⟨Z529,Z4043,Z529,Z529⟩,(R u96 Z1425 96),Z2385,Z3325⟩,⟨⟨Z703,Z4139,Z703,Z703⟩,(R u101 (R u65 Z1703 65) 101),Z2615,Z3577⟩⟩,⟨⟨⟨Z153,Z3873,Z153,Z153⟩,Z919,(R u57 Z2070 57),(R u120 Z2888 120)⟩,⟨⟨(R u65 Z430 65),Z3967,(R u65 Z430 65),(R u65 Z430 65)⟩,(R Z1126 u88 88),(R u37 Z2285 37),(R u57 Z3118 57)⟩,⟨⟨Z587,Z4064,Z587,Z587⟩,Z1500,Z2430,Z3390⟩,⟨Z758,Z1757,(R u60 Z2649 60),Z3653⟩⟩,⟨⟨⟨Z247,Z3902,Z247,Z247⟩,Z958,(R (R Z2138 u44 44) u58 58),(R u57 Z2926 57)⟩,⟨⟨Z458,(R Z3987 u100 100),Z458,Z458⟩,Z1235,Z2335,(R Z3183 u58 58)⟩,⟨⟨(R Z625 u5 5),Z4099,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1535,(R u57 Z2493 57),Z3458⟩,⟨(R u96 Z801 96),(R u37 Z1873 37),(R u37 Z2703 37),Z3716⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3724,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u1 Z814 1),(R u101 Z1889 101),Z2722⟩,⟨⟨Z289,Z3913,Z289,Z289⟩,(R Z992 u28 28),Z2144,(R u121 Z2931 121)⟩,⟨⟨Z470,Z3992,Z470,Z470⟩,(R u57 Z1248 57),Z2346,(R Z3206 u128 128)⟩,⟨⟨Z635,(R Z4104 u100 100),Z635,Z635⟩,Z1546,(R u121 Z2516 121),Z3488⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3783,(R u1 Z38 1),(R u1 Z38 1)⟩,Z868,(R u101 Z1934 101),(R u120 Z2783 120)⟩,⟨⟨(R u71 Z330 71),Z3930,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1025,Z2170,(R u121 Z2978 121)⟩,⟨⟨Z503,Z4012,Z503,Z503⟩,Z1341,Z2372,(R u64 Z3267 64)⟩,⟨⟨Z687,Z4122,Z687,Z687⟩,(R u96 (R u95 Z1635 95) 96),Z2583,Z3547⟩⟩,⟨⟨⟨Z88,Z3840,Z88,Z88⟩,Z897,(R u101 (R u71 Z2000 71) 101),(R Z2829 u56 56)⟩,⟨⟨(R Z386 u88 88),Z3952,(R Z386 u88 88),(R Z386 u88 88)⟩,Z1091,Z2222,(R u121 Z3039 121)⟩,⟨⟨Z540,Z4051,Z540,Z540⟩,Z1447,Z2401,Z3335⟩,⟨⟨(R u7 Z716 7),Z4146,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1726,Z2629,Z3593⟩⟩,⟨⟨⟨Z159,Z3879,Z159,Z159⟩,Z935,(R u121 Z2093 121),(R u120 (R Z2908 u88 88) 120)⟩,⟨⟨Z444,Z3972,Z444,Z444⟩,(R u7 Z1141 7),(R u101 Z2307 101),(R u121 Z3137 121)⟩,⟨⟨Z595,Z4083,Z595,Z595⟩,Z1509,Z2463,Z3427⟩,⟨Z785,Z1773,Z2657,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3753,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u65 Z840 65),(R u101 Z1895 101),(R u101 Z2742 101)⟩,⟨⟨(R Z296 u69 69),Z3917,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1000,Z2155,(R u121 Z2935 121)⟩,⟨⟨Z481,Z3998,Z481,Z481⟩,(R u121 Z1276 121),Z2356,(R Z3210 u128 128)⟩,⟨⟨(R Z649 u69 69),(R Z4108 u100 100),(R Z649 u69 69),(R Z649 u69 69)⟩,(R u96 (R u95 Z1582 95) 96),(R u121 Z2529 121),Z3503⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3789,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u26 Z875 26),(R u101 Z1938 101),(R u120 Z2790 120)⟩,⟨⟨(R u7 Z335 7),Z3938,(R u7 Z335 7),(R u7 Z335 7)⟩,(R Z1049 u5 5),(R Z2194 u44 44),(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨Z515,Z4036,Z515,Z515⟩,(R (R Z1364 u28 28) u31 31),Z2376,Z3318⟩,⟨⟨Z696,Z4130,Z696,Z696⟩,Z1659,Z2589,Z3566⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3860,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z909,(R u120 Z2051 120),(R u120 Z2836 120)⟩,⟨⟨(R u1 Z398 1),Z3958,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1101,Z2262,(R u64 (R u60 Z3057 60) 64)⟩,⟨⟨Z547,Z4055,Z547,Z547⟩,(R Z1470 u31 31),Z2411,Z3351⟩,⟨⟨(R u71 Z740 71),Z4152,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1730,Z2641,Z3613⟩⟩,⟨⟨⟨Z178,Z3895,Z178,Z178⟩,Z944,(R u121 Z2106 121),(R u57 Z2919 57)⟩,⟨⟨Z451,Z3978,Z451,Z451⟩,(R u71 Z1171 71),(R u101 Z2316 101),(R u121 Z3144 121)⟩,⟨⟨Z599,Z4088,Z599,Z599⟩,(R u26 Z1519 26),(R Z2482 u128 128),Z3437⟩,⟨Z791,Z1822,(R u60 Z2667 60),Z3706⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3763,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u65 Z849 65),(R u101 Z1901 101),Z2762⟩,⟨⟨(R u7 Z306 7),Z3921,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1016,Z2161,(R u121 Z2939 121)⟩,⟨⟨(R Z490 u90 90),Z4004,(R Z490 u90 90),(R Z490 u90 90)⟩,(R Z1282 u90 90),Z2362,Z3251⟩,⟨⟨Z659,Z4114,Z659,Z659⟩,(R u96 (R u95 Z1586 95) 96),Z2553,Z3515⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3820,(R u65 Z65 65),(R u65 Z65 65)⟩,Z880,Z1958,(R u120 Z2794 120)⟩,⟨⟨(R u7 Z342 7),Z3943,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1058,Z2203,(R u57 Z3010 57)⟩,⟨⟨Z523,Z4040,Z523,Z523⟩,(R u95 Z1384 95),Z2381,Z3322⟩,⟨⟨Z700,Z4134,Z700,Z700⟩,(R u37 (R u1 Z1678 1) 37),Z2593,Z3572⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3864,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z915 u90 90),(R Z2059 u100 100),Z2843⟩,⟨⟨(R u65 Z424 65),Z3963,(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1123 u88 88),(R (R Z2275 u100 100) u124 124),(R u57 Z3111 57)⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4059,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,(R u95 Z1485 95),Z2418,Z3384⟩,⟨⟨(R u95 (R u71 Z748 71) 95),Z4160,(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,Z1737,Z2645,Z3645⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3899,(R Z189 u100 100),(R Z189 u100 100)⟩,Z950,Z2124,(R u57 Z2923 57)⟩,⟨⟨Z455,Z3983,Z455,Z455⟩,Z1183,Z2325,(R u64 Z3172 64)⟩,⟨⟨Z611,Z4092,Z611,Z611⟩,(R u96 Z1529 96),(R Z2487 u128 128),Z3446⟩,⟨(R u96 Z798 96),(R Z1842 u44 44),(R u120 Z2686 120),Z3712⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3776,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u65 Z856 65),(R u37 Z1911 37),Z2773⟩,⟨⟨(R u71 Z321 71),Z3926,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1021 u88 88),Z2166,(R u121 Z2943 121)⟩,⟨⟨Z496,Z4008,Z496,Z496⟩,(R (R (R u26 Z1311 26) u28 28) u58 58),Z2368,(R u95 Z3256 95)⟩,⟨⟨Z677,Z4118,Z677,Z677⟩,(R u95 Z1594 95),(R Z2566 u58 58),Z3524⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3825,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u26 Z884 26),(R u37 (R u7 Z1974 7) 37),Z2798⟩,⟨⟨(R u71 Z364 71),(R Z3948 u100 100),(R u71 Z364 71),(R u71 Z364 71)⟩,(R Z1073 u69 69),Z2218,(R u57 Z3015 57)⟩,⟨⟨Z531,Z4044,Z531,Z531⟩,(R u96 Z1426 96),Z2386,Z3327⟩,⟨⟨Z704,Z4140,Z704,Z704⟩,(R u101 (R u65 Z1704 65) 101),Z2616,Z3578⟩⟩,⟨⟨⟨Z154,Z3874,Z154,Z154⟩,Z922,(R u57 Z2074 57),(R u120 Z2891 120)⟩,⟨⟨Z436,(R Z3968 u100 100),Z436,Z436⟩,Z1127,(R u37 Z2290 37),(R u57 Z3123 57)⟩,⟨⟨Z588,(R Z4079 u100 100),Z588,Z588⟩,(R u26 Z1505 26),Z2432,Z3412⟩,⟨Z759,Z1758,Z2650,Z3656⟩⟩,⟨⟨⟨Z261,Z3905,Z261,Z261⟩,Z964,(R (R Z2140 u44 44) u58 58),(R u57 Z2927 57)⟩,⟨⟨(R u26 Z459 26),Z3988,(R u26 Z459 26),(R u26 Z459 26)⟩,(R u57 (R u26 Z1239 26) 57),Z2336,Z3194⟩,⟨⟨Z626,Z4100,Z626,Z626⟩,Z1536,(R u57 Z2497 57),Z3469⟩,⟨Z802,(R u37 Z1875 37),(R u37 Z2710 37),Z3718⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3733,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u1 Z817 1),(R u101 Z1890 101),(R u101 Z2729 101)⟩,⟨⟨Z290,Z3914,Z290,Z290⟩,(R Z994 u28 28),Z2148,(R u121 Z2932 121)⟩,⟨⟨Z473,Z3993,Z473,Z473⟩,(R u57 Z1251 57),Z2347,(R Z3207 u128 128)⟩,⟨⟨Z638,(R Z4105 u100 100),Z638,Z638⟩,(R Z1551 u90 90),(R u121 Z2519 121),Z3495⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3784,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u26 Z869 26),(R u101 Z1935 101),Z2784⟩,⟨⟨(R u71 Z332 71),Z3935,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1028,Z2183,(R u121 Z2980 121)⟩,⟨⟨Z509,Z4015,Z509,Z509⟩,Z1355,Z2373,(R u64 (R u60 Z3270 60) 64)⟩,⟨⟨Z690,Z4123,Z690,Z690⟩,(R u96 (R u95 Z1638 95) 96),Z2585,Z3550⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3854,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z902,Z2011,(R Z2830 u56 56)⟩,⟨⟨Z387,Z3953,Z387,Z387⟩,Z1094,Z2250,(R u121 Z3040 121)⟩,⟨⟨Z544,Z4052,Z544,Z544⟩,Z1456,Z2404,Z3337⟩,⟨⟨(R u7 Z723 7),Z4147,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1727,Z2630,Z3594⟩⟩,⟨⟨⟨Z161,Z3880,Z161,Z161⟩,Z938,(R u121 Z2096 121),(R (R u120 (R Z2909 u88 88) 120) u128 128)⟩,⟨⟨(R u26 Z446 26),Z3973,(R u26 Z446 26),(R u26 Z446 26)⟩,(R u7 Z1148 7),(R u101 Z2310 101),(R u121 Z3138 121)⟩,⟨⟨Z596,Z4084,Z596,Z596⟩,Z1510,Z2466,Z3430⟩,⟨(R u96 Z787 96),Z1788,(R u60 Z2661 60),Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3754,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u65 Z843 65),(R u101 Z1896 101),Z2748⟩,⟨⟨(R Z298 u69 69),Z3918,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1004,Z2156,(R u121 Z2936 121)⟩,⟨⟨Z484,Z4000,Z484,Z484⟩,(R u121 Z1277 121),Z2358,Z3211⟩,⟨⟨(R Z651 u69 69),(R Z4109 u100 100),(R Z651 u69 69),(R Z651 u69 69)⟩,(R u96 (R u95 Z1583 95) 96),(R u121 Z2532 121),Z3505⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3792,(R u65 Z62 65),(R u65 Z62 65)⟩,Z877,(R u101 Z1939 101),(R u120 Z2791 120)⟩,⟨⟨(R u7 Z339 7),Z3939,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1053,(R Z2195 u44 44),(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨Z519,Z4037,Z519,Z519⟩,(R Z1365 u28 28),Z2377,Z3319⟩,⟨⟨Z697,Z4131,Z697,Z697⟩,(R u37 (R u1 Z1666 1) 37),Z2590,Z3568⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3861,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z911 u90 90),Z2052,(R u120 Z2837 120)⟩,⟨⟨(R u65 Z415 65),Z3959,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1102,(R (R Z2270 u100 100) u124 124),(R u60 (R (R (R Z3076 u28 28) u44 44) u58 58) 60)⟩,⟨⟨Z548,Z4056,Z548,Z548⟩,Z1472,Z2412,Z3352⟩,⟨⟨(R u71 Z742 71),Z4153,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1731,Z2642,Z3620⟩⟩,⟨⟨⟨Z179,Z3896,Z179,Z179⟩,Z945,(R u121 Z2109 121),(R u57 Z2920 57)⟩,⟨⟨(R u26 Z452 26),Z3979,(R u26 Z452 26),(R u26 Z452 26)⟩,(R u95 (R u71 Z1172 71) 95),(R u101 Z2317 101),(R u121 Z3149 121)⟩,⟨⟨Z602,Z4089,Z602,Z602⟩,Z1520,(R Z2484 u128 128),Z3439⟩,⟨(R u96 Z794 96),Z1828,(R u120 Z2674 120),Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3769,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u65 Z851 65),(R u101 (R Z1904 u69 69) 101),Z2770⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3922,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z1017 u88 88),Z2162,(R u121 Z2940 121)⟩,⟨⟨(R Z491 u90 90),(R Z4005 u100 100),(R Z491 u90 90),(R Z491 u90 90)⟩,(R u26 Z1305 26),Z2365,(R u95 Z3252 95)⟩,⟨⟨Z671,Z4115,Z671,Z671⟩,(R u96 (R u95 Z1588 95) 96),(R Z2562 u58 58),Z3519⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3821,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u26 Z881 26),(R u37 (R u7 Z1962 7) 37),(R u120 Z2795 120)⟩,⟨⟨(R u7 Z343 7),Z3944,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1067,Z2207,(R u57 Z3012 57)⟩,⟨⟨Z525,Z4041,Z525,Z525⟩,(R u95 Z1386 95),Z2382,Z3323⟩,⟨⟨Z701,Z4135,Z701,Z701⟩,(R u101 (R u65 Z1692 65) 101),Z2594,Z3574⟩⟩,⟨⟨⟨Z141,Z3866,Z141,Z141⟩,(R Z916 u90 90),Z2064,Z2858⟩,⟨⟨(R u65 Z427 65),Z3964,(R u65 Z427 65),(R u65 Z427 65)⟩,(R Z1124 u88 88),Z2276,(R u57 Z3112 57)⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4060,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,(R u95 Z1487 95),Z2420,Z3385⟩,⟨⟨(R u71 Z749 71),Z4161,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1755,Z2646,Z3651⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3900,(R Z190 u100 100),(R Z190 u100 100)⟩,Z952,Z2126,(R u57 Z2924 57)⟩,⟨⟨(R u26 Z456 26),Z3985,(R u26 Z456 26),(R u26 Z456 26)⟩,Z1194,Z2329,(R u64 Z3174 64)⟩,⟨⟨(R Z620 u5 5),Z4093,(R Z620 u5 5),(R Z620 u5 5)⟩,(R u96 Z1530 96),Z2488,Z3454⟩,⟨Z799,(R Z1843 u44 44),(R (R Z2697 u100 100) u124 124),Z3713⟩⟩⟩,⟨⟨⟨⟨Z35,Z3778,Z35,Z35⟩,Z859,(R u37 Z1913 37),(R Z2774 u56 56)⟩,⟨⟨(R u71 Z322 71),Z3927,(R u71 Z322 71),(R u71 Z322 71)⟩,(R Z1022 u88 88),Z2167,(R u121 Z2944 121)⟩,⟨⟨Z497,Z4009,Z497,Z497⟩,(R (R (R u26 Z1312 26) u28 28) u58 58),Z2369,(R u95 Z3257 95)⟩,⟨⟨Z678,Z4119,Z678,Z678⟩,(R u95 Z1595 95),(R Z2567 u58 58),Z3530⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3830,(R u65 Z70 65),(R u65 Z70 65)⟩,Z887,(R u101 (R u71 Z1988 71) 101),Z2799⟩,⟨⟨(R u71 Z365 71),Z3949,(R u71 Z365 71),(R u71 Z365 71)⟩,(R Z1075 u69 69),Z2219,(R u121 Z3036 121)⟩,⟨⟨Z532,Z4045,Z532,Z532⟩,Z1428,Z2388,Z3328⟩,⟨⟨(R u7 Z707 7),Z4141,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1712,Z2618,Z3579⟩⟩,⟨⟨⟨Z155,Z3875,Z155,Z155⟩,Z926,(R u57 Z2076 57),(R u120 Z2897 120)⟩,⟨⟨Z440,Z3969,Z440,Z440⟩,(R Z1128 u88 88),(R u37 Z2294 37),(R u57 Z3124 57)⟩,⟨⟨Z592,(R Z4080 u100 100),Z592,Z592⟩,(R u26 Z1506 26),Z2434,Z3422⟩,⟨Z769,(R Z1760 u100 100),Z2651,Z3658⟩⟩,⟨⟨⟨Z284,Z3906,Z284,Z284⟩,Z969,(R (R Z2141 u44 44) u58 58),(R u57 Z2928 57)⟩,⟨⟨(R u26 Z460 26),Z3989,(R u26 Z460 26),(R u26 Z460 26)⟩,(R u57 (R u26 Z1242 26) 57),Z2340,Z3202⟩,⟨⟨Z629,Z4101,Z629,Z629⟩,(R u96 Z1540 96),(R u57 Z2499 57),Z3471⟩,⟨(R u96 Z803 96),(R u37 Z1876 37),(R u37 Z2712 37),Z3719⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2425680 ok2425680)
