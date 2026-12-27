import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s2483420 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 125355869110316) (lf 286725) (lf 286725)) (lf 125906229502117) (lf 1925339) (lf 139653413519542)) (node (node (lf 9961593105864873607174) (lf 15033172035) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1450033) (lf 5973401673) (lf 3522835)) (node (lf 117110136283269) (lf 94905178115550791936065562) (lf 123709555343520) (lf 3539285)) (node (lf 846764701413179532) (lf 565315) (lf 15906726059) (lf 1105984))) (node (node (node (lf 1409359877) (lf 126455917625396) (lf 1409359877) (lf 1409359877)) (lf 11879620745) (lf 1827023) (lf 16980476092)) (node (node (lf 82209907429036952849055752) (lf 123158724870216) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 3557187603) (lf 119311441666201) (lf 3211559)) (node (lf 6715326495144419672198) (lf 35738221977645) (lf 130307497435301) (lf 3375461)) (node (lf 18144022470681) (lf 117111747322053) (lf 139104127639725) (lf 16912539772))) (node (node (node (lf 188423) (lf 139650191573046) (lf 188423) (lf 188423)) (lf 1053944579064430763) (lf 5839167571) (lf 925793)) (node (node (lf 1220629) (lf 16912449615) (lf 1220629) (lf 1220629)) (lf 103366241058964) (lf 68725718605909) (lf 3522871)) (node (lf 972865490711134344) (lf 103915996946589) (lf 131407143297191) (lf 3309935)) (node (lf 725166411895472272) (lf 8486466157489704943750) (lf 110621361578709332567638062) (lf 125354526933016))) (node (node (node (lf 10268844169) (lf 13422362688) (lf 10268844169) (lf 10268844169)) (lf 8707655931444491223180) (lf 1761367) (lf 3522821)) (node (node (lf 83418980840616371454885892) (lf 139652339056726) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 35737953558553) (lf 140202833862871) (lf 3490121)) (node (lf 1286173) (lf 105015911309487) (lf 132506789404873) (lf 3219847)) (node (lf 55528894341157) (lf 8560262142083443769480) (lf 1085498367919390896) (lf 125354795368476)))) (node (node (node (node (lf 1106053) (lf 139649520484396) (lf 1106053) (lf 1106053)) (lf 56628540137507) (lf 100344827939109294114897932) (lf 8523833403)) (node (node (lf 1302663) (lf 15435874371) (lf 1302663) (lf 1302663)) (lf 62125695672337) (lf 6510288981) (lf 3375385)) (node (lf 47830433718291) (lf 104466222637210) (lf 7181492323) (lf 3473751)) (node (lf 4228112411) (lf 1614019) (lf 62129722712109) (lf 1695879))) (node (node (node (lf 4630683653) (lf 12214337590) (lf 4630683653) (lf 4630683653)) (lf 127554490237064) (lf 62127843418185) (lf 17114718399)) (node (node (lf 11879456905) (lf 138551887888456) (lf 11879456905) (lf 11879456905)) (lf 3959840803) (lf 123709622395033) (lf 3457325)) (node (lf 13745439023113) (lf 68723839311917) (lf 129757741613220) (lf 3506533)) (node (lf 35736342732825) (lf 125907571875973) (lf 139104396091597) (lf 94568200896536))) (node (node (node (lf 1237127) (lf 12482895930) (lf 1237127) (lf 1237127)) (lf 59927477723173) (lf 5839151123) (lf 3187075)) (node (node (lf 46731190509587) (lf 117661971955796) (lf 46731190509587) (lf 46731190509587)) (lf 34638441930775) (lf 68725718556749) (lf 3522875)) (node (lf 32437539397651) (lf 851282596235411612) (lf 62129454243941) (lf 3391859)) (node (lf 2886000675) (lf 57729259986953) (lf 140203907735727) (lf 139648178307096))) (node (node (node (lf 24740957921293) (lf 14362001472) (lf 24740957921293) (lf 24740957921293)) (lf 4228243495) (lf 12617996333166656897046) (lf 3211529)) (node (node (lf 99516339626131) (lf 138553498501216) (lf 99516339626131) (lf 99516339626131)) (lf 4362543157) (lf 1843297) (lf 3260747)) (node (lf 85837127663781805736280084) (lf 140200551866527) (lf 16175145189) (lf 3383707)) (node (lf 10773348923200854310916) (lf 745551) (lf 1007699) (lf 139648446742556)))) (node (node (node (node (lf 1204359) (lf 13087703092) (lf 1204359) (lf 1204359)) (lf 11745419427) (lf 13758931085) (lf 8389615709)) (node (node (lf 1695919) (lf 16912449603) (lf 1695919) (lf 1695919)) (lf 11879686289) (lf 6510288969) (lf 3195163)) (node (lf 47832446984211) (lf 35738222026805) (lf 57731139264581) (lf 3277149)) (node (lf 10805829787) (lf 55530505183301) (lf 68726792429645) (lf 15033171975))) (node (node (node (lf 11074084997) (lf 13893025846) (lf 11074084997) (lf 11074084997)) (lf 32438747504683) (lf 132506252353741) (lf 8523849825)) (node (node (lf 7674638256168252833928) (lf 14362001487) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11363464596172608782356) (lf 1794139) (lf 3424565)) (node (lf 84628054252196339615170568) (lf 68723570810909) (lf 57731273252903) (lf 3457383)) (node (lf 35736342700049) (lf 7822338331541218279556) (lf 139104127590573) (lf 10201071640))) (node (node (node (lf 40133852209157) (lf 123157785346106) (lf 40133852209157) (lf 40133852209157)) (lf 90673421238059478307651596) (lf 12544200349672429731860) (lf 3260675)) (node (node (lf 46731190542357) (lf 131955623329876) (lf 46731190542357) (lf 46731190542357)) (lf 11437260579666835947542) (lf 1826911) (lf 3440961)) (node (lf 120407194837147) (lf 35738356244535) (lf 62129454243913) (lf 3375481)) (node (lf 11476967587) (lf 99135754527527676485877768) (lf 62129856946257) (lf 102265050841116))) (node (node (node (lf 95117487743109) (lf 16107044928) (lf 95117487743109) (lf 95117487743109)) (lf 12819243183) (lf 1777753) (lf 3178765)) (node (node (lf 99516339658901) (lf 138553766936676) (lf 99516339658901) (lf 99516339658901)) (lf 1531963) (lf 123710025179297) (lf 3178833)) (node (lf 88521223397525) (lf 1144019320927797406) (lf 1925227) (lf 11543085063)) (node (lf 99517413499043) (lf 1695949) (lf 679987) (lf 11543248940)))) (node (node (node (node (lf 1597603) (lf 116560312827956) (lf 1597603) (lf 1597603)) (lf 15503646887) (lf 778319) (lf 2072812)) (node (node (lf 2214731785) (lf 13422420040) (lf 2214731785) (lf 2214731785)) (lf 1080961229026328720) (lf 119311441764553) (lf 3359011)) (node (lf 118207768879251) (lf 33539064504365) (lf 13134550210374361710628) (lf 3318163)) (node (lf 10671579287) (lf 55531042086981) (lf 132507057873125) (lf 15435874311))) (node (node (node (lf 13221666949) (lf 125356540198966) (lf 13221666949) (lf 13221666949)) (lf 102815948431523) (lf 123709085524113) (lf 8523751521)) (node (node (lf 10134659219) (lf 15435874383) (lf 10134659219) (lf 10134659219)) (lf 103915996881045) (lf 14967070875) (lf 3359031)) (node (lf 88520954912905) (lf 139100906021045) (lf 13208337187768711561254) (lf 3162479)) (node (lf 88521223381137) (lf 56630687899719) (lf 9298226494919463764140) (lf 10201194520))) (node (node (node (lf 9731907717) (lf 138550948364346) (lf 9731907717) (lf 9731907717)) (lf 103915728511141) (lf 14497259668) (lf 3350935)) (node (node (lf 46731190509573) (lf 125358687682646) (lf 46731190509573) (lf 46731190509573)) (lf 104465886920854) (lf 105785658223678075989245982) (lf 3342661)) (node (lf 837756402579759250) (lf 34638576148527) (lf 7584161865) (lf 3473785)) (node (lf 29140078338083) (lf 8560262142083443769540) (lf 132507057856721) (lf 13892812828))) (node (node (node (lf 918828891648401540) (lf 13423370312) (lf 918828891648401540) (lf 918828891648401540)) (lf 16040452267) (lf 48934106603545) (lf 3260687)) (node (node (lf 117110136316053) (lf 139653412798566) (lf 117110136316053) (lf 117110136316053)) (lf 94902964506261946789871642) (lf 1013431976446263456) (lf 3391829)) (node (lf 720662262378037388) (lf 4362575929) (lf 8255299691) (lf 12214919222)) (node (lf 12148056197) (lf 1794255) (lf 2089143) (lf 13892943916))))) (node (node (node (node (node (lf 286727) (lf 126455380754476) (lf 286727) (lf 286727)) (lf 8412526040113556504708) (lf 1053962173398220994) (lf 860249)) (node (node (lf 1187975) (lf 15033983072) (lf 1187975) (lf 1187975)) (lf 35737416622125) (lf 48934106505241) (lf 3195157)) (node (lf 6641530511650192507012) (lf 105016045559963) (lf 6913040483) (lf 3359063)) (node (lf 1302559) (lf 581699) (lf 16040943787) (lf 1597575))) (node (node (node (lf 2483101701) (lf 131953475846196) (lf 2483101701) (lf 2483101701)) (lf 96768164659336) (lf 1958095) (lf 2089087)) (node (node (lf 10805715085) (lf 125357748158536) (lf 10805715085) (lf 10805715085)) (lf 3959873587) (lf 123709622493385) (lf 3227943)) (node (lf 7896026205551489900678) (lf 35738221977629) (lf 129757943210180) (lf 3391845)) (node (lf 35736342749213) (lf 125907840344261) (lf 139104396091621) (lf 17046683655))) (node (node (node (lf 319495) (lf 12482773050) (lf 319495) (lf 319495)) (lf 1417261) (lf 6107603027) (lf 925761)) (node (node (lf 15944596496403) (lf 16913129596) (lf 15944596496403) (lf 15944596496403)) (lf 103366241058964) (lf 51133398294557) (lf 3309881)) (node (lf 972865490711117960) (lf 139100905971885) (lf 15503777959) (lf 3342703)) (node (lf 1008894837821505680) (lf 1646665) (lf 140203907735787) (lf 126454038577176))) (node (node (node (lf 13490069641) (lf 647232) (lf 13490069641) (lf 13490069641)) (lf 8707709976289488437388) (lf 52232641470487) (lf 3547567)) (node (node (lf 86321931657363) (lf 125359358771296) (lf 86321931657363) (lf 86321931657363)) (lf 4362543159) (lf 140202833862815) (lf 3162443)) (node (lf 15944730714125) (lf 105015911309471) (lf 16175145191) (lf 3391869)) (node (lf 55528357404677) (lf 8560262142083443753096) (lf 1085498367650955440) (lf 126454307012636)))) (node (node (node (node (lf 1204357) (lf 100067638165556) (lf 1204357) (lf 1204357)) (lf 56628540203047) (lf 14027432133) (lf 8255266875)) (node (node (lf 1433735) (lf 15436636262) (lf 1433735) (lf 1433735)) (lf 11879702701) (lf 5973385289) (lf 3408153)) (node (lf 30238650343447) (lf 103366643761306) (lf 6913024035) (lf 3490135)) (node (lf 4228112407) (lf 1630403) (lf 68726792478821) (lf 14228185172))) (node (node (node (lf 4630814725) (lf 13087719478) (lf 4630814725) (lf 4630814725)) (lf 127555161342088) (lf 53331750363153) (lf 17114587327)) (node (node (lf 11879587985) (lf 139651399532616) (lf 11879587985) (lf 11879587985)) (lf 3959840787) (lf 1008925627905638552) (lf 3522861)) (node (lf 18143619768329) (lf 68723839311901) (lf 1062977070777794724) (lf 3539301)) (node (lf 53328528777241) (lf 125908377247941) (lf 139104396091565) (lf 98966247473176))) (node (node (node (lf 1368199) (lf 13893058618) (lf 1368199) (lf 1368199)) (lf 59926403915789) (lf 1744981) (lf 3195139)) (node (node (lf 46732801122323) (lf 123159530176596) (lf 46732801122323) (lf 46732801122323)) (lf 31339772698647) (lf 51132995575837) (lf 3277119)) (node (lf 50031738724379) (lf 1135011022429847708) (lf 7047274597) (lf 3506547)) (node (lf 6644129827) (lf 57729259970569) (lf 8855513644349823500462) (lf 94568469331996))) (node (node (node (lf 24740957888517) (lf 15033172032) (lf 24740957888517) (lf 24740957888517)) (lf 7449468967) (lf 12617969311018801217558) (lf 3227913)) (node (node (lf 117108525670547) (lf 139653010145376) (lf 117108525670547) (lf 117108525670547)) (lf 3825639449) (lf 6510338129) (lf 3293515)) (node (lf 85837127663781805736280076) (lf 140200551833775) (lf 15638241481) (lf 10200743943)) (node (lf 11611185315) (lf 876623) (lf 1007667) (lf 98967589650476)))) (node (node (node (node (lf 1335431) (lf 109963242962996) (lf 1335431) (lf 1335431)) (lf 12282290339) (lf 1062963875027648652) (lf 8389501021)) (node (node (lf 927837191354318982) (lf 16913031292) (lf 927837191354318982) (lf 927837191354318982)) (lf 16174686381) (lf 6510288921) (lf 3244315)) (node (lf 47832447049751) (lf 35738222026797) (lf 59930162274341) (lf 3211615)) (node (lf 10805829783) (lf 55531042054213) (lf 68726792429613) (lf 15033491552))) (node (node (node (lf 13221568645) (lf 116560447045686) (lf 13221568645) (lf 13221568645)) (lf 32438613270563) (lf 123709085556881) (lf 1040497)) (node (node (lf 1204243) (lf 15033172047) (lf 1204243) (lf 1204243)) (lf 11363446580124630417428) (lf 6376104027) (lf 3473717)) (node (lf 84628054252200188107210760) (lf 68723570745373) (lf 56631493189671) (lf 3506535)) (node (lf 53330676293657) (lf 8412634141899923931268) (lf 139104127393965) (lf 10201096216))) (node (node (node (lf 40133852274697) (lf 125356808634426) (lf 40133852274697) (lf 40133852274697)) (lf 90673421238057828838834188) (lf 12544182333624451366932) (lf 3285391)) (node (node (lf 29138736029701) (lf 138552693194836) (lf 29138736029701) (lf 29138736029701)) (lf 11437233557518980268054) (lf 52232909938719) (lf 3522881)) (node (lf 102814874558611) (lf 35738356244527) (lf 7047274569) (lf 3408249)) (node (lf 11476983971) (lf 99135754527527676485861384) (lf 132507192107241) (lf 10469507100))) (node (node (node (lf 95118293082253) (lf 16912449600) (lf 95118293082253) (lf 95118293082253)) (lf 16040468655) (lf 53332287348821) (lf 3162383)) (node (node (lf 117108525703317) (lf 139653278580836) (lf 117108525703317) (lf 117108525703317)) (lf 34638576115739) (lf 123710025113761) (lf 3211601)) (node (lf 103914654638235) (lf 4362592317) (lf 7449976939) (lf 11543830572)) (node (lf 12148121765) (lf 1679555) (lf 1666398938913718322) (lf 11543273516)))) (node (node (node (node (lf 873787397950718084) (lf 117659824472116) (lf 873787397950718084) (lf 873787397950718084)) (lf 100617059360931) (lf 909391) (lf 16980476092)) (node (node (lf 3288473609) (lf 13893173320) (lf 3288473609) (lf 3288473609)) (lf 3691421747) (lf 119311441764505) (lf 3457315)) (node (lf 100615985504407) (lf 33539064504349) (lf 13134568224772871192612) (lf 3342687)) (node (lf 12819095707) (lf 55531042021381) (lf 139104396091627) (lf 15436144742))) (node (node (node (lf 13221798021) (lf 126456051843126) (lf 13221798021) (lf 13221798021)) (lf 129205167038635) (lf 132505178546321) (lf 1024113)) (node (node (lf 10403094675) (lf 15436734566) (lf 10403094675) (lf 10403094675)) (lf 12617949348) (lf 14899962010) (lf 3408183)) (node (lf 720660063086346376) (lf 103916399599773) (lf 13208364209916567142438) (lf 3211631)) (node (lf 123705863938201) (lf 127008023060679) (lf 1957999) (lf 116558433779736))) (node (node (node (lf 110510650499205) (lf 139650460008506) (lf 110510650499205) (lf 110510650499205)) (lf 130304812884133) (lf 118761551593620) (lf 3416479)) (node (node (lf 46732801187861) (lf 126458199326806) (lf 46732801187861) (lf 46732801187861)) (lf 35737953558581) (lf 123710025195735) (lf 3375433)) (node (lf 981871590655615122) (lf 34638576148511) (lf 132506789404901) (lf 3506553)) (node (lf 55528357404707) (lf 7969930299079227113608) (lf 132507057660081) (lf 116558702215196))) (node (node (node (lf 647185) (lf 14227767363) (lf 647185) (lf 647185)) (lf 12819226791) (lf 53332287348809) (lf 3293455)) (node (node (lf 99516339626117) (lf 138554572243056) (lf 99516339626117) (lf 99516339626117)) (lf 94905178124558541550665770) (lf 123709958062240) (lf 3424597)) (node (lf 846764701413228692) (lf 4362575905) (lf 7449960491) (lf 12482723847)) (node (lf 15369412773) (lf 1925327) (lf 1892567) (lf 116559775957036))))) (node (node (node (node (node (lf 286739) (lf 131952938975276) (lf 286739) (lf 286739)) (lf 1368103) (lf 6241755205) (lf 206715166064696)) (node (node (lf 1302673) (lf 15301640259) (lf 1302673) (lf 1302673)) (lf 35737416605713) (lf 5973401625) (lf 3277077)) (node (lf 7822230220957683957892) (lf 105015911211163) (lf 7181475939) (lf 3408215)) (node (lf 4228128799) (lf 680003) (lf 130857723322538) (lf 13422362631))) (node (node (node (lf 4630585349) (lf 138550545711156) (lf 4630585349) (lf 4630585349)) (lf 127555161342116) (lf 1712209) (lf 8523735135)) (node (node (lf 14026940557) (lf 126457259802696) (lf 14026940557) (lf 14026940557)) (lf 3691405347) (lf 123709622493337) (lf 3309863)) (node (lf 7896026205551422750854) (lf 68723839311925) (lf 129757943210148) (lf 3424613)) (node (lf 35736342749209) (lf 125908377215173) (lf 132507057823949) (lf 17046757502))) (node (node (node (lf 581639) (lf 13087752250) (lf 581639) (lf 581639)) (lf 59926672416811) (lf 5704933395) (lf 794689)) (node (node (lf 29138736029715) (lf 17046683727) (lf 29138736029715) (lf 29138736029715)) (lf 1499191) (lf 53332555767837) (lf 3359035)) (node (lf 1269787) (lf 139100905971869) (lf 1071984270166769830) (lf 3482023)) (node (lf 1335331) (lf 44535120453701) (lf 140203907735783) (lf 131951596797976))) (node (node (node (lf 13490135177) (lf 1695808) (lf 13490135177) (lf 13490135177)) (lf 1433647) (lf 52232641372183) (lf 3383707)) (node (node (lf 99516071190675) (lf 126458870415456) (lf 99516071190675) (lf 99516071190675)) (lf 3825655833) (lf 140202699612319) (lf 3195211)) (node (lf 51129237020685) (lf 140200551866551) (lf 15638257865) (lf 3416479)) (node (lf 55528894275589) (lf 647245) (lf 1085497268139327664) (lf 131951865233436)))) (node (node (node (node (lf 1335429) (lf 102266661453876) (lf 1335429) (lf 1335429)) (lf 10846928735012479320070) (lf 15906513101) (lf 8255135803)) (node (node (lf 1433759) (lf 16107044931) (lf 1433759) (lf 1433759)) (lf 132503030849709) (lf 48933972287513) (lf 3490073)) (node (lf 47830836387863) (lf 104466155389082) (lf 7181459491) (lf 3539287)) (node (lf 6375596055) (lf 1613893) (lf 59930565189677) (lf 14362001415))) (node (node (node (lf 78582687194285503361908741) (lf 109963377180726) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 127555161325704) (lf 101553901350691461298487312) (lf 140203706269886)) (node (node (lf 14027071633) (lf 14227767375) (lf 14027071633) (lf 14027071633)) (lf 1482805) (lf 977398781112287384) (lf 3375413)) (node (lf 31337759301641) (lf 33538661785629) (lf 1892455) (lf 3359079)) (node (lf 35736342732817) (lf 117111747289221) (lf 132507057627309) (lf 100065759117336))) (node (node (node (lf 1630343) (lf 116560715481146) (lf 1630343) (lf 1630343)) (lf 90671650296583557193433100) (lf 46734814781461) (lf 3227907)) (node (node (lf 15944596496389) (lf 125358553464916) (lf 15944596496389) (lf 15944596496389)) (lf 30239992635415) (lf 68725718556701) (lf 3350935)) (node (lf 10404368998033204142098) (lf 1135011022027194524) (lf 57731273498697) (lf 3539315)) (node (lf 87650737709102135901454371) (lf 99135754527527676485877828) (lf 9372022478413690945710) (lf 98966515908636))) (node (node (node (lf 42334217805837) (lf 15301640256) (lf 42334217805837) (lf 42334217805837)) (lf 7449600047) (lf 12617996333166656798742) (lf 3293449)) (node (node (lf 117110136283283) (lf 126459138850916) (lf 117110136283283) (lf 117110136283283)) (lf 4362543129) (lf 6510338081) (lf 3342667)) (node (lf 85837127663780156267462668) (lf 140200551833759) (lf 16175145161) (lf 10201653272)) (node (lf 12148056227) (lf 876635) (lf 811091) (lf 100067101294636)))) (node (node (node (node (lf 1335443) (lf 12080242740) (lf 1335443) (lf 1335443)) (lf 15503515811) (lf 663631) (lf 68726792364093)) (node (node (lf 1187857) (lf 17046683715) (lf 1187857) (lf 1187857)) (lf 132503030833297) (lf 5973286937) (lf 3391773)) (node (lf 84023517438318590189256710) (lf 35738222026781) (lf 13134568226422340206660) (lf 3244383)) (node (lf 12819112095) (lf 46734143692805) (lf 59930162339885) (lf 15301640199))) (node (node (node (lf 13221601413) (lf 117659958689846) (lf 13221601413) (lf 13221601413)) (lf 58827831877675) (lf 132505178579089) (lf 1040481)) (node (node (lf 1543675923) (lf 15301640271) (lf 1543675923) (lf 1543675923)) (lf 11363464594523139899412) (lf 8255168603) (lf 3506485)) (node (lf 84628054252200188107194376) (lf 103916399665325) (lf 13208364209916567371846) (lf 3441003)) (node (lf 123705863954589) (lf 8412670172895966150788) (lf 9298240007368016167116) (lf 13087473688))) (node (node (node (lf 9739988966106397196292) (lf 126456320278586) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 90673421238059478307602444) (lf 12544200349672429617172) (lf 3293443)) (node (node (lf 46730922074117) (lf 139652204838996) (lf 46730922074117) (lf 46730922074117)) (lf 11437260579666835849238) (lf 105784551419033653416149022) (lf 3547567)) (node (lf 120409073885339) (lf 35738356211759) (lf 7584161893) (lf 3424633)) (node (lf 93469629776035) (lf 119311039013061) (lf 132507192107217) (lf 13087506460))) (node (node (node (lf 95118293049477) (lf 17046683712) (lf 95118293049477) (lf 95118293049477)) (lf 11745452199) (lf 48934106603593) (lf 3211535)) (node (node (lf 99516071190661) (lf 131956831289446) (lf 99516071190661) (lf 99516071190661)) (lf 34638576050203) (lf 123709622460577) (lf 3342673)) (node (lf 103914386186389) (lf 4362592313) (lf 7315742763) (lf 12080701492)) (node (lf 11611185285) (lf 1794253) (lf 2089191) (lf 13087637548)))) (node (node (node (node (lf 1089541) (lf 123157382692916) (lf 1089541) (lf 1089541)) (lf 8486322024707295297670) (lf 1712335) (lf 2072764)) (node (node (lf 5435957257) (lf 116561655005256) (lf 5435957257) (lf 5435957257)) (lf 3959857203) (lf 123709622509769) (lf 3506467)) (node (lf 118208171548823) (lf 68723570860085) (lf 13134568226422339960868) (lf 3490145)) (node (lf 14966579355) (lf 97926090784102505085681668) (lf 132507057873069) (lf 16107233392))) (node (node (node (lf 7231862348606289805445) (lf 131953610063926) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 102816082649251) (lf 132506252353681) (lf 1024097)) (node (node (lf 10403111059) (lf 16107044943) (lf 10403111059) (lf 10403111059)) (lf 12617949332) (lf 53332555817045) (lf 3473719)) (node (lf 7969714099905612644488) (lf 139100906021037) (lf 128108608413863) (lf 3244399)) (node (lf 123705863938193) (lf 7896134315035445444742) (lf 62129856929895) (lf 117657945423896))) (node (node (node (lf 10268778629) (lf 548928) (lf 10268778629) (lf 10268778629)) (lf 130303739076749) (lf 14295793812) (lf 3449251)) (node (node (lf 46732801122309) (lf 131955757547606) (lf 46732801122309) (lf 46732801122309)) (lf 31339772813337) (lf 140202833862875) (lf 3408201)) (node (lf 981886983952629915) (lf 69823216705591) (lf 128108608659657) (lf 3539321)) (node (lf 55528894275619) (lf 8560226109437932765320) (lf 1085498367919587536) (lf 117658213859356))) (node (node (node (lf 647199) (lf 14228676692) (lf 647199) (lf 647199)) (lf 16040452263) (lf 6510288983) (lf 3326223)) (node (node (lf 117108525670533) (lf 139654083887216) (lf 117108525670533) (lf 117108525670533)) (lf 94905178124558541550665754) (lf 123709957996704) (lf 3473749)) (node (lf 846764701413228684) (lf 4362543153) (lf 109412288176133265261609002) (lf 12483354682)) (node (lf 15369281669) (lf 1794243) (lf 1892535) (lf 117659287601196))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 138550008840236) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 56628003266595) (lf 7315497029) (lf 8389615675)) (node (node (lf 1433745) (lf 15302418532) (lf 1433745) (lf 1433745)) (lf 62126769446957) (lf 53332287332425) (lf 3211543)) (node (lf 1237015) (lf 104466222637226) (lf 6778806307) (lf 3424599)) (node (lf 6375612447) (lf 811075) (lf 1941613) (lf 13422878792))) (node (node (node (lf 2483200005) (lf 139650057355316) (lf 2483200005) (lf 2483200005)) (lf 1044931881714614408) (lf 53331750395977) (lf 8523735103)) (node (node (lf 10805715081) (lf 131954818023496) (lf 10805715081) (lf 10805715081)) (lf 3691405331) (lf 119311307448473) (lf 3326247)) (node (lf 1253401) (lf 35738221912093) (lf 127558718357668) (lf 3457381)) (node (lf 18143888220177) (lf 117111478853765) (lf 132507057823917) (lf 85772107743256))) (node (node (node (lf 1122439) (lf 109963645616186) (lf 1122439) (lf 1122439)) (lf 59926672416805) (lf 6107619411) (lf 3162371)) (node (node (lf 46730922074131) (lf 17047347326) (lf 46730922074131) (lf 46730922074131)) (lf 34638441930791) (lf 53332555702301) (lf 3391803)) (node (lf 32437673631771) (lf 139100905906333) (lf 1908841) (lf 3359091)) (node (lf 2617548835) (lf 40136939708425) (lf 132507192058031) (lf 138548666662936))) (node (node (node (lf 7379382255801213173892) (lf 14227767360) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 3288719399) (lf 12617996333166656897094) (lf 3178761)) (node (node (lf 117108257235091) (lf 131956428636256) (lf 117108257235091) (lf 117108257235091)) (lf 35737953542169) (lf 9371950412022486253726) (lf 3244363)) (node (lf 85835946946058649289785356) (lf 140200551866543) (lf 132506789388489) (lf 3441021)) (node (lf 10773132750418740527108) (lf 876621) (lf 1007715) (lf 138548935098396)))) (node (node (node (node (lf 1597573) (lf 12080119860) (lf 1597573) (lf 1597573)) (lf 10847144907794593103878) (lf 15906480325) (lf 2072701)) (node (node (lf 1695903) (lf 16107724912) (lf 1695903) (lf 1695903)) (lf 16174686383) (lf 5973385241) (lf 3522841)) (node (lf 47832447000599) (lf 1548349) (lf 1876069) (lf 3178845)) (node (lf 6375858207) (lf 46734412161093) (lf 62129722662957) (lf 14362402902))) (node (node (node (lf 10000343173) (lf 12214460470) (lf 10000343173) (lf 10000343173)) (lf 1400875) (lf 123709085556937) (lf 1040509)) (node (node (lf 14027202705) (lf 14228774996) (lf 14027202705) (lf 14027202705)) (lf 11363464596172608782372) (lf 1008925627905540248) (lf 3391797)) (node (lf 84628054252200188107210772) (lf 68723570810925) (lf 57731273482311) (lf 3408231)) (node (lf 53328528777233) (lf 125908377182341) (lf 139104127590605) (lf 102264782405656))) (node (node (node (lf 1122313) (lf 117660227125306) (lf 1122313) (lf 1122313)) (lf 90673421238059478307651620) (lf 12544200349672429731908) (lf 3252619)) (node (node (lf 29139004497941) (lf 126458065109076) (lf 29139004497941) (lf 29139004497941)) (lf 11437260579666835947558) (lf 105181121531399715726917660) (lf 3375425)) (node (lf 102815008792731) (lf 1564735) (lf 7584161895) (lf 3252619)) (node (lf 11208532131) (lf 99135754527523827993837576) (lf 1974385) (lf 100066027552796))) (node (node (node (lf 9887797112474236461060) (lf 15435874368) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 11879702699) (lf 999917878962077846) (lf 3326217)) (node (node (lf 86321931657349) (lf 131956697071716) (lf 86321931657349) (lf 86321931657349)) (lf 11511056563710617616408) (lf 106389051217826615441096736) (lf 3440973)) (node (lf 85837127663781805736230924) (lf 860289795624386718) (lf 1080992019110461640) (lf 10470088732)) (node (lf 15369281699) (lf 12175328519692063703106) (lf 811059) (lf 102266124582956)))) (node (node (node (node (lf 1597587) (lf 13893009460) (lf 1597587) (lf 1597587)) (lf 12282355879) (lf 647239) (lf 14020088513050138345532)) (node (node (lf 1140957193) (lf 17047249022) (lf 1140957193) (lf 1140957193)) (lf 16174686353) (lf 123709622509781) (lf 3522845)) (node (lf 87421443301523) (lf 68723839311931) (lf 13134568226422340206628) (lf 3277151)) (node (lf 14966595743) (lf 55530236715013) (lf 110016382146554406048989228) (lf 15301927012))) (node (node (node (lf 11074183301) (lf 123157516910646) (lf 11074183301) (lf 11074183301)) (lf 102816082665643) (lf 132506252353737) (lf 1040449)) (node (node (lf 82814444134824463330082835) (lf 15302516836) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 11363464596172608667668) (lf 6376087579) (lf 3522869)) (node (lf 88520954929301) (lf 103916399665309) (lf 13208364209916567371814) (lf 3309933)) (node (lf 123705863954585) (lf 1630279) (lf 8855504637150434525356) (lf 109961363914776))) (node (node (node (lf 9740205138888510980100) (lf 131953878499386) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 130303739125925) (lf 14497259716) (lf 3326211)) (node (node (lf 46732801155093) (lf 123159664394326) (lf 46732801155093) (lf 46732801155093)) (lf 11437260579116744491030) (lf 105785658228184424664121374) (lf 3178821)) (node (lf 120409073901723) (lf 35738356211743) (lf 7047258185) (lf 3449251)) (node (lf 1351717) (lf 119311039013001) (lf 132507192107185) (lf 109961632350236))) (node (node (node (lf 112711552966797) (lf 13422362691) (lf 112711552966797) (lf 112711552966797)) (lf 12819226795) (lf 5973401685) (lf 3244303)) (node (node (lf 117108257235077) (lf 138553901154406) (lf 117108257235077) (lf 117108257235077)) (lf 67624193450011) (lf 123709958062288) (lf 3375445)) (node (lf 103914654638229) (lf 4362592289) (lf 7449960547) (lf 12214255623)) (node (lf 15369347237) (lf 1925325) (lf 2089175) (lf 109962706092076)))) (node (node (node (node (lf 872488965) (lf 125356405981236) (lf 872488965) (lf 872488965)) (lf 11879637157) (lf 1695943) (lf 16980476092)) (node (node (lf 5436088337) (lf 117661166649416) (lf 5436088337) (lf 5436088337)) (lf 3557187619) (lf 123709622509721) (lf 3178789)) (node (lf 100615985488019) (lf 33539064438813) (lf 130307766132933) (lf 3514795)) (node (lf 1318945) (lf 97926681079912863791333380) (lf 139104127639781) (lf 16912449543))) (node (node (node (lf 73735) (lf 138550679928886) (lf 73735) (lf 73735)) (lf 129205167022243) (lf 8855378520966094717072) (lf 1024065)) (node (node (lf 84672462880915) (lf 16107823216) (lf 84672462880915) (lf 84672462880915)) (lf 12148048020) (lf 53332555816989) (lf 3506487)) (node (lf 972861642219094152) (lf 139100906021021) (lf 16040911047) (lf 3285391)) (node (lf 123705863905425) (lf 8486430125394151096454) (lf 69826438291503) (lf 123155503644696))) (node (node (node (lf 13490004101) (lf 1597504) (lf 13490004101) (lf 13490004101)) (lf 6936768500368374268044) (lf 118761551593620) (lf 3514795)) (node (node (lf 83418980732527781374738436) (lf 138552827412566) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 3825655861) (lf 123710025195679) (lf 3457353)) (node (lf 981886983952621714) (lf 96114251527134608856825886) (lf 15638257893) (lf 3187075)) (node (lf 29140078338053) (lf 8560262138234951729288) (lf 1085498367919587504) (lf 123155772080156))) (node (node (node (lf 647215) (lf 14362894422) (lf 647215) (lf 647215)) (lf 16040583343) (lf 53332287348761) (lf 3440913)) (node (node (lf 117110136348821) (lf 139654889193596) (lf 117110136348821) (lf 117110136348821)) (lf 94905178124558541550600218) (lf 1013431976446263456) (lf 3490133)) (node (lf 846763051944411276) (lf 96716463925156082222497824) (lf 16040960235) (lf 524295)) (node (lf 99517413499013) (lf 1925315) (lf 1761463) (lf 123156845821996))))))
set_option maxRecDepth 524288 in
private def p2483420 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a3a516c2e710e919d633a808094571abc09a4a298a0614d2505ca0b0c09289e39682b0833b06740af46b990261812332c6b90a961994512c7510c09288e13782409443191443a4a1d888218144ad84508e47156c292465b8e46196c4b046e78dce0fba391c6f90e46287250fc5030a29121e2628486943b14642f68452890f121c1c98454943707dc2924a1981ae114a50bc48b142b154c3024a138c8a23aa508c5a9141f190c47e46e991fa190c43a465387de194c3744a0d80ee098a346c71f0d1900ce4fc81fd04521494293840f00660ec2495c1b71255282e48c82ae9413035c15b47038ed21c0a503c32f055d1b2e33c873f0d9527f60fe82288abb0e942ae852693f307f41d7852693eb1f8c3e986370bea1fa2371c9f913fa27d437187e10a9617d43f146e38c32168c3714a058b86166c2ee4a03851e024a500c0f708b527fe1c6897693eb27d44fec7e90c6e1f4a4fdc56d0bc927d630284710bee1f7423e84810fbe1f5c4fa84f7086e1b8a4fac6050bee1f7423e87df0dc613743ec87d513ea27e63f389f78c7e1f4a4fac6190b3616a420146e38fca190c3e946498c921b8c1f749f3853a0c4415749f18a06145a4f7c2d1059e04441058209127127b60cd81588ae715cc2bb851493d7110423449e9879e02741e649e781ae123415885f108a5279630482fa93c724dc15749e18b920a3c2f147578ece1bee3ab86fa86bb0d74168499b85c6266a4e5c9df1396024a4efc23713bd1b9637283ee93bf0d8418349dd862621624edc64511d127661b383690125275e43685a310e1275643a89d38c6621c24e8c35d10e9273e11c830a939b03cc22c49cb829e0d8c18449c98c8a20da4e3c64510a1271631b87e893670c2418581951365270e19f861c938303a415e49bf885e14024dec1bb137710dc25485009373190c3f241cf8456073c11649b79262114a4dac321064a201a4d9c277012526c60f889a28d2b1d9434a49af8b4614924d6c5870c3126ae14985ab0bc926a627b8501032e07024d3c1f3052608b24d2c40f0c31268e1a182ba92e316ac1498970934323ec2d88618933f16ac30c499d8c861e724cdc35106fd2666322864311cd265e49f8538932b21bc4c9c98b10d926461d28526931f2504159498d85360b7c159498b8a06152c28c49898036261e1c4838b07bd261649b85188e4f1c9c3a286fc930709c40ca80928d2f198c34b46a98e8a1aa248dc91b0e4526063b2872292df12244b3896e92ff08b411581cf040525f60f682ba92f716ac30d497987c20f7c20583b492ef11dc4bac44108a525ce32187c492e310dc2f2496f898a122422a496d881e1792348c7610d2125ae07680be92d3039415e496792b618124b2c95b08a9258e3f8829310e125863a9860492bf15ac113495d88a6256e48e875290fb21f400d4959886e0f824abc78b115e024a422c4370a011c963ab87248efb21143be801a92ab03e4253813e92a715ac0fd822892a306740ad494f85a22536097894b8d721da4344494981020fbc33a87610dc91c7638f871c928f03b415e46c18cc61b023aac7570ea9251649e87508243066405e81208e0f1d5c3834943890a227a4a0c6630d6d1abe35787650d1524c632f86b4925f039c22c492b837e024a3a3c7470be524a604080570ce61d7c333467d81fe0b0232cc0810cb219f248ac1e1055d244e0e9821c8e5b1adc30286630eb908062d382010a491bfe396891e8cbf197c37f489b853a0ac23b1c7650ec5211e0fd82be905b10f427e481392761d42396c9150b8a22942e185c9125617dc2fc882d0e5a204c14d82df12611cb62dd86190b0e168c45185d70b561fdc2e98787113621e4430872d0126211c20188778b521862423c2e30a06227c30e8339108e0d4415184bb10ee064444e892912251cb628182e3125e1d443a986650cb61cb439185370a2e08140eb8224927f1c8449ec7690e591b3e367893b8ed21ae249cc0070102192c3b086748c9f001c326c64f0c9924c630c861d0b0e168c498830f11460abc2818517126f1acc49ac7450e4d24ce187861a926316ac2d187f703c2228a497c60508e21914450843d09ed24b614d82b08da7198c369492b922a171449588a4923b1d9437c49158bea229448e88a9122a24ae2a588a3124b168c30c4921810a021c1b748778962226443b87850c3a12ec1878339028a249442349158bf220b443082e3123a22a449087f70bea22942fb889f0c5a0d3c44d8879113221dc3c289150b0e168c2cd85a91146100c28184b10c3a12ec18781450606211c1518925113a24a43028471090a115c22c87b701ee0eca494c7510ea6199432d86b90e460b4428b8515021e07841c687b71026249e07c845c924b0a8c28184770c0a1d443a986650cb61ae43628723059e0b4417e85170a2a0824088860b03c60e64358c00707de19343a786e68cbb19743584923887a0a5c2f14657800e196432b4921922a16ac48fc8a9123b18fc430491b8eca1d4a48ac91510c124663a989178eca1aba48ac63f0c3222a2489c60508e213ec48545df8526177a488c1f30575243e0de81b501250ffe1ff801a921b11a42f882d09217242c23e8491113d242e46b84811141242623e84930f79241e464847d119524161d284569207240c476854f11dd240e2aa854b11e924063bc82e30f01) (ReplayFast.packedGroup 6 0x1a7435f4a6f8f962704366497588f225d22bbc47914dd0d6e2bb874686b30d6c1ac8654956f03044bb4aaf955e21ba55ac8eb1156238421b849d0a012ace2228452956303ec0748718955f10dc2b04aad8a0a145254fc2a302162a7a39bc5ed0a71165e37385070c9d0c7618b831d101d0fbe2cb83ef0e6d2aae221844e9553125444e4aa7870a0e042274aa5916a22143ca89489547171447b4aa189fa10dc4544a9f86b60b42457c8c30032003c00b873e8e9b22bc3a6485f9532217a54ec82b0b5221c254dc5ab0b662a5a54cc5a30b5e2a5e45f8019001e005c00d485f91de22dc2d48019001e217a40fc8230b46207a54ac43709f91f863f285a30fc12a4e14e88108e2303a407d877c899f1014267470f81d203ec39c4653868a1f4a202c451080a114a267c6530e22133a26ac4b30cc219e4387871709aa11044bb8451080a133a548c3850702114a545c5b10c3d12ce22184b308a129de06b8a44947707fc16144bd888612f4228474d801e1d324e5c3450c39250e0a483009057219441547b5801e1ed2484c041007e04c2459c3cf0a32225e4c086dc91271bf449a8518911f1cac28c488b8afe172a443c1b303521f7a441c8310032003c00b873491031c0c344487f84e6172a43ec3930a311f5600787d48ed31da415946778466142c33b48798ff220142d487f5801e1fd242fc0170dc920ae00c8017001e1cc2408c0d705611fd600b80190d991f5600c80170ef91ed600c80170dd51d3600c874c8f231afc34e846a8333149c292840f076102f60cc80bd02491e2e19d807304bd16d644088b30f2224e2131c3af007616d413147898e72121438547839212235c24287be8edf0a6c3a782b10ed3245c35d47658eca250c3db4765890212543de476188de17ec1df40b1853e0a84327405980b202c23afc5050e8d1d3e14d82d08e9b005c38c474b871211720f4ca530c9e1a7c373859103d11d2619d89ca80371e7400d47458f261d1239fc7a10e7d1ce63b687388e6b1de439a47318f021cc238fc7750e3d1c663c5887c8e171e3c38c46ef8f361c2a375c76f0ddd1b963cb86ea8dc31e9437246cd8ee61b8220fc7870d99100e3c48402871701341c54275809609d21e0c41f07810ef620f83bc877f107c1df44038f06100a00cc0190805003e0078402802f005c201401b911e006a3a2c88300351cfe449801a8e731ed400d47359056006a398c85f00351c7e408801a8e3321fc00d470b9116006a377c7d500351bae443801a8dcb225c00d46e18fea006a366c87900350ff61fe801a87170e2c00d43f387e6006a1c4c38900351a9e36686a68cdf1b3433743ef8e320fba040c7190101001e38c80068cdb1c6433646518e7e1942351c74f0d451b7e3b086e48c971d8432546838ec21a0a330c75f0cc11b563af8738816f1b5405b402d8daa00b2355c6d50d5519ee3b2867a8d8f1d94363469d8e3e1c2a34dc71f0dc119ce3a286728d331d1439846818e8a1b7a33bc7690ced17ce3a585f28cff1d342f9467b8e9217ca2bec7350af91026377840887df1bac1f741cd8d3a073233bc699039919ce34d81cc816f1a0405b40a18cfe0282040c67b0101198633980808cab19dc040402d8cc200b2003c655000d194632880068067003c0194a1d870e28ea4c3c477143925e64c38978925300fc4944a5588f22a2a51fc48f147d27c62b68a5492a7152c4f8491385d227ca1aec2a306b917060328952841b010c106420f8086083a26cc41b0b810e7e1c0839e89af106426c44d58832135221fc41909ad0e761c0839c80af00fc02b4055807e0152216c41508590456020811487630e241d84067808e019a20ec41d087d0496024812482470124091427584ea244a2e5c4230b950876025821c920f29dc48343b387120eca273c42109cd0f061c583c0877b0e2c1de45cd884617321dfc38b077d04860248120951f10e40494a8d89c213ea545c441021e11a233cc6790101192e325800695131d6449a851c8d931b543644a8785fa1ab4362c7690d89260e0558982950b17bc28b4647800e07a4323875f0d3d2a0e21b849d09ed1d1e3b48746851b0a541468092946308e418346938522024a326c14d000e193434946f98c0a1ade3ae87530daa1d9435b86f914620ac2540c5c90bc129fe19d823b060d29f62ab860494f7122c24488a094f3169c0fb852a8d97108420e84fe86bf0d7c36580808cf31cfc33c4a77891211dc46b4a758b5a1782539c2df05d61eb21dac389076915862b085c50bc511362f6844d0a3129c6317887494df11042284a6d840a0892535c107027529a6032814294cf0dac1b6809294cb1c0c3a84a638c7621c2530c56914bf16642924a5d8c7a21aa4fec44108d5017e02f89fc94b721d452cc5f91051295e11c81d494ab0a5c031822a837301cc0dc818094a71d7c323800694a30b7c414466b8e9e19aa4adc95b089d293e158893108a129362c185e094970c9443a46ed8dda0fba524c57f0bc5291e19a82c0948b0a7418882b094870a6c1694a41819e0c6c1584a3f85d6035c09a4a3d888211d41c984530e4e145251dc5090a161ac2367c2e106a20a8c1bf86cf145d28e62f48450940f0a6c5034a3783f6149a51ac2e7056d287e1c98a1e94670acc518c5f108a11d5e30b875708a128be08782d08d1f0ee429c46638cc6)) (q (ReplayFast.packedGroup 6 0xb62246c48d169105f61a3861c811f023c0be4a03811e280a007c08f001d005e04780168033023c00c4983811e260a533c08f14cd276604789d8851b023c146492b811e24aa4d9c08f13651d2604787488127023c049490f811e243a13bc277107d292e4da8873065e1fc2503c7d90fce0c943e94997949623fa463c45700721162461c45708b2269456248bf926a145224cc4991209219618782ae811f023c321886491770e341ee48b785ca28ba40bc32d12591fe60fc84228edf0b7c5034685821e1dba328c3b908cd0386328868501c1108e07a82c2884307ec4d7408f96d6023c46143fb867e1882047c08f0c310fe60f98a4687e3122c1c98a890c09024628183b9132e287a047c8bf011e0fe454c8b6b163d023e43288bf07f20fec04788b710be18fc5a1408f8ff20fec1f8850f0b7218dc048808f0842108c463862d0bf217d41b78817117520c60d486ce902f18742c3830f0672219440b81e116da20c44e78b6796ce1aca5b6c5f90c6e231a5b5c63f10c9295e190829b05b6278e5a381e113c5273e14d82db055d1e2e0c5812e8d2718cc47c45858726196a1b8c6af025d09de19288288473085452b417d867628c400982390f16260c138817d03361a4a0bec33b02f9097614d8a2e847308e400989cf067601dc039801913b20c2c0cd874906e209dc13f825d0b091e2e11c8013067607ac3c5830b04ee066c0494b69926e0ada4e7c33b02aa273a5b3c93512a52d962ab8b638726122c590498f931e1d725b0c5c30c591d0604087408b7b164c2de4a33923a28ca5afc23704bd2d760aa8308968716942cc88ae9297252c1684a5783d6295a58fc5ad0b3a22ba55ec15502fd2a3e2c0830c875b055425d4263875a098a388c2e50e211dbe16e876e94830bac5204a7785ce29da26ac41909a9194e3298b4284c700d4131474f85ba1d3a49cc0411271286e20c8abc8d971b2c547476985ba1da22adc55b14352b3e1c08b1e95830cec567405f870a2b02019c05f00652c8e16f8b2295df11d45774a41853a290233bc2a90ced287e2a68a1e96b711dc4f54879953221e2558c4a513992a6e07f8ab08e1f03c43874a998b422a6a425c59f15311fd63fc87f48fab212c3ea43c1809a0f021dfc04d077d2d46463800f16a11da614d80d70ed20b4a33fca2f0d8219fa5acc0f503f20afa5abcb1902492b5611d830a88ff163426c4085821e11fc56a4061810a0184092814096ab1af45a9c20501512d464638019002e1b8259bc9c112fa2cdc370440b881610725a7c43909ed2d36281854d0a2d2d2e1a385a10c4101c6038803b04ae104a2a8c55107722b86381893d15c211aa5a4c0d70726114a4d1c5871345017e2b5805e877b01341de40a98152019c1144b4783c2163c2a44b4581a2121a43ec54d0a0621f2347c33b02a605fa215c54d0a061a3a1e9c42b07a516f61c986fa8afb16f411a857c96870c3c40787d3056a07841a387f08ecf1a7439446fb8c2e1d9c37d8725157500c6112803104552d060fa822c8e6f1cdc2354b3f83b2193a59ec1fd04592cee4a38b3983da07e43704b3781f607e41614b3587ba2cce20783b496630e6c4944b2f88b2115c076838895cf081457345498a06152428b4a2d945a209a596c57f0b992cae032822c9653018c1164b27892e1162054c225015208a23ecc331064621ca3dac7d90f690c7e24b8ac684ef09dc13d81d485fb0c7c17e4b25817612ea591c29b1415211625188449643114c2f68514963b17bc58e860496272c4c421459785be0a6c1968b0c8a0b14142cb4b1f94a61b5c1ce4b1d9236145a58dc11b02812c660a18193027d2c4e0b082ad16252c5e22c845701820e344c282b6962718fc5898859162b0d2430e4b138c7e190c42c899f10ad2c4615785ef0a312c3e0ee864e961b07845054b0b872625da584c3b715c9286e2d38a1a82a3054425d4b078ada178a582c9531607246c3024b018ea2285a57fc763123a113c2f4861695fb071c1574afb810e019a57cc66302652bde1dc846c95eb1c4c21f4af3871a115a35ec10f09060ee4579846b0be217b416986bd0a712bce38687090d821a6416985ef0a712bc62f8846a95df043c1dc89fc81ab031c06a864a95db03cc22f48978a2a225c1e64aeb923a113a058c6750caa192c05880c505612a1654282ae95d300bc01b822895cf013c11549a3871a14523a7c94d0e9d19c60f989a280df1984338806e95cb11042334ae3879a14d449e86da95c317b429a4a01874e280236cc93d0a6917762f285dd04e617321cfc39f0cae1b6256fc91d0e091dbe06b876e95bb1454393844e95b7078415b44e7832e139a56cc0ed02021df256bc469110204ba56ac1ab025d2b4e2d1861a935f15a44d74ad1864a0c5c40641f1862e07c2498c931056126de06989b7026a1a2c48b891d056600ac50c49b7804600944db4acf959a28c439f4acd82a60c2255cca2f15722952501c29714052b2e0f983350575279e48b891d13cd26de4db82b2959310dc1f146bd8d321af2563c45708b22b1601c83b2951f13ec28084e3151d2b0e26e84fa9583111c22486b0957f08fc0ea4abd8dce134c32a4939821a042449c4a75854a0a9c3254711821e121435c82d4852b0a5421a8a7483e30c3c1928329065620343f787d1057607c438882bc957714542f6844e9573) (q (ReplayFast.packedGroup 6 0xd541ab810f0e3612c426e84bb0c3a051419c834305521f44424877b0fde10fc0d480d1180e1c5c34581670cf11c6e1a8871b146f307c42b471b86a2272c1a78877183e0aa43ea84d116c1196623085f50782112c0938779107a307c43b8659124a137425d86190c5a17542e985c909fa13dc0c884ad02b2024c031800b1669196641e888309ab166c30c42a988f20d440878a550fa21c343318c068397220431f8a371049035648e86750cb2135406a871b055210fc30684b70cf6072c1804a378bf2276c321863f11f620fc08784790bea23dc55f87e701a2301c345868d123a1d6c4ba8605071a151c2a58a3711e12afe31f883f0bea0d4442c810f08f211041a78337159a0c1c13a81ed06ee0cdc5ae81610f420b040608bdd15ae2afc00c84d1180522064408351186f17dc61ac5f9106930ce43b8b6e986318fc484c5f711bd220631f85f711be206c60f884e8f1b11e4230878d110224223c5c18f186106160c2878a95bf2c2c56f8bf492732d74007450d9292143449c4c31830a062c56b4c2f81ae204423c8c2d821e0dc2601c4310c5a13f42e4890e92a312e44a84a3b81f628ea5e9c1f305812cc63f485f70fb92796154823313c92b5604d8c2d16612aae30a84548d1f05fc601817a80ef1a3c03b8ad486570cac55549dd97a60ca44ee4c1b81ba077c15b43a38746306a5e7c34516e5269e2b689a6936307cc1a189b112d22f3c1614aab86462092260c4c1155530b650f824710f930ae00880090e71269e03289a698531b643a84c2785722ffa515ca2b025e0dfc086809b050624a2612c3a50ad628da611c0cf12592db6463845707422db2610c437178226a260fc3390c3930761518a2e945728ac15b4c1b8b4a14aa33ec3370cf9198633086f10859306608080ed0e892bc6087893b0e062bc260bc0fd03013056344812e95e32bc45174c13918e2cba608c10101da006a4c8c56b1321303e2b68a03039d30360db8b1a8437086c16c4bc9882205e25e3c10101da1ce20fcc5530a96228a0f6c1f903d9011602280430a711d0e39787050a6a189457246a78d4e1d0a4f7c065129712a44ac42e185c2252c60347cb81b60c8c4964589867e0cf43e5402d819a00b21f8c55707e101be01f806e8afb16242be4505979227ba016c397005901be04b806e870f0e1c28240918a9a02422bec60b0af924c6150893090630c544184a01894e28025e0c06317812b5619d8ad4963f16ac58f4b438b462d0a208c411178d1fae19c87ea8197032c605c2a10561302653a82d0980f06a4068812e899f17a42674c058b0e287a408c29b10211fd62d787f4883f005c007841e83ff07fc5234bdd8fce03a45ee4c0380e626ca600c9a50769223e2f185e50b361732016c06b03c60144016888e97ff15b45018b29042e0892594c56d14062ca40494bfd95d202a25fdc3c112b12fe6171883e83db07b439f4bf789960e6422749598ada25625fac44108ea19425f9c8bb0a292b26220847708a100be017803915912fbe0f981ed03f21b325d8c62317612f765f787e694df0bb43e341f1861e0ca41958bdd03e20aec01b8acb12fa29ba5f8c5a70bc92fbe07d873e899f133c51c4bed83f207b400d406f803e01ba387c34512fa1c3a5f5c2690a6d1bd62d9882a8cdf19bc37a469585d61ec20b3c69500d2059a519c91714652fa63348056884725f44b48b3908461b82498c0cb12622aca5f3c985139d2f965dd82c297c7039415f4be192d21d125efc5570ae52f7618782bc97ab00445ea4a298a9628a25edc1c7041d2f66032813c96e725f44b4871916e6108a5ebc97d12d21fe439845f38cbe17ca559c0cb15652f1619f8bc497ab039408c813f00ca1d825afc28b16bd2f4e40383170fdd2f461a3897a979f03d400d4bcd8b361d3256ac15315aa005a01dc97900760f7a5e5c0db12592f26020804305a92f1e01a83b2972f03bc5cb4bc582aa05ea45fc6fd0bce22fa5e1c0f908b12f062b68bc08fd70cf43f54bc188760f82117c22f03a92efe1d2856707b12ef619c82ba880f101c56740b5889202d42354bbb83da07e43a24bb98c961a841064bb783da07e43984b7383da07e438c404b80962dcc16c4bb581ca03d43984bb3976221d431a886a976319145d7c63711d51e36020804513fa1e325d5c0f3175526d64da882506521faa568cad1063a20925d6c0e301de1cfa5d5c0e301de1c625d4c0ff08b12e9e32187b0974b0f3c4f48054974721a432288d6973b003c00c8b9c93b718fc4ed45df8ac6177a5d0c49b13992e7e1d18526973b005c39c4b9b801e005c00c86e497330d3c2dd84d10c592e5e0718730972b136c5a84b938c8623d25c8c43709ed2e3e31f88f6971b18fc5c64aa9891e2aa25c6c64311f52e2e2e28544971321d431f88fe970f219c5bfc64311a10c761568b7f063a0c944214b7f96fe21ca5c2c30f0c390c6e18d832306221f425c1c64510dd2e06322886696ff0c4442c4b7d8c8a2dee31e88728637210c18d87d296f3190443845298b3e14a25bbc203044d2dd65ba88ef0aae229a5bac5590aaa228a5b9c21701252dc625189be89ff127427f4b6f801e005c00c870a96db100c5b5c01700320e225a4c0170032003c3774ac58b5e186220fc019083d21964a0886495170d1c5454a9d90e2166c54e4a89921e1b2a025c0490096) (ReplayFast.packedGroup 6 0x23cc1e488ab086e15b44d5880903c2282448b875307950bce31b80d505c2209c32288eb0c7e23fc32188fd01ae123c037868511c221dc424861885c318dc06a863f11fe123c03786450c8623ac47e8925139623cc3f481a901a20b8433983c3086e15b4179828106fe1b443aa83cb8bfa0f2c47c42f3924a23cc4e585e50b0e0bcc2fe888e85e71fa406888eb024e021c04681c105e62ad2339c3c911550b8606a86370c7e23fc17086188797152c30242e18c6e210432288eb13961fa4068864311fa21dc247859b16a2187419c885b05c2238426d877a8793155c3028753123a26041e441b189fa13ec21c84ac804b1e340878441091e01bc2348ad715721c34382870303620a9c1528663123a1d44098897715221814012864b07962fa232ec9450c09160e41f8af111bd0b8603782a3021e0b8206ac2ed01a914c621d89fa855318744cf834881ab17e432180d500de123c2fb84ff055220f42c188dd1046043c17082a3146d0aa606a84ff055214c441a865d0bea20ea32ec82f091e035406881a900de249430c88390b56152c3f686050eba1d4c3698663123a26041bf8c07026a25d4141810d15a914c606a84ff0bea123c06a806f0cba0a8c42a884f021e301c344868d12762bc43ad82d50a62181232ec48f01aa03440d4806f05c2042c08788b111b6249430c88d90b0e16ac2a587fd0c0a1d443ae875312761b4c331891d13020b3c1bf81351642099c56a42a981aa06a427f848f01a201bc154882f106a1104492861d0c3220e419e83390b0e1fb440581e114120fc435a865d0d1a197c3688453073628aa154c5f50ce60a6c60f881b1042043c1544673891e035403782e1021e236c492861d11b20cf419c854b0ffa2c3440d46658ada281227fc63f091e01bc46f8b8d107e043c60386890d1a24ec578875b05aa0edc30282050a8e14c45c588f681ab0bb42fc864309fe035403786730cca01bc2fb864517461a1441b46738f9e204448c86e28ccb112c093861d0c3217dc2c188770b36199426e84bb02e60bda332c8830d0a2dba2c1c83d0d0a237227fc5f909fe03543e6806f1016190c4e1880d0546186440f85f70bea206c41084790cca28ba2bdc84b10be166c477436f832a0dba27fc5f909fd14de0eb89ad07e113fe31b80d513961f3c59889cb0dc61d4449d806f116e307c15187d08793155c4d68b6281ab035431f83c8899f287429b857b0ce50f262fc882500de20fc342890886a710dc27084fe84631c5c21f41a5831a10fa0c1cc0511b1035635485f901a905362a3854b1546248a06ac63f0fce0cdc1a0880711821e7c41f889110b21914151848f00de18dc2fb88df0882043c5178ab90d761afc49d86c7123a1a743a8846b0c0a160c33f860b0c1a133c0638183034a06c421f80d50e2608c4348814d05f1060e03787e7091e23043cf883f112221644ed8b8d0bee237c1518ab909a228bc35f869d021e1104235893b0ea218142a383530d1a1aec36386450c6e1b3c099828505060f2406a88a9030610dc4f0836e8d5318fc3f389c103da0aea2c1c52f0a1b17d447b43538f4218b42fa85c911ee243c5778aa085ef2a5425684fa82cf1fb43e7808f1476270439a406f86e601ba04bc345166d01be44086370c7e059c47f82ed012e209c03781a9185e190c42088fd0b06161c2d585a3101223cc0f08a090d6624d44a9896680df059c31b82ed1102110423c8097104e035c3c588950c7e23fc46287a30fd2160c2c38a13067e0d1c42d880906a629dc14e86b50d66245c346865f0d521d4c1bb8a3f025e28642028605136e04241e5806e812f22040b3863705da18fc47f8a110352034450983390686216c40483510c86210447e8097098a23ac492861911e6161c179c47908c217f447c83c10a96140c3028a3d0eba1d4c4558663123a10dc2b6813512ea013c45d409786a60bb4440844108f203443c581a90c6e059c44a88c50f4615dc37b87010cc61a5c6038135139205bc17b814b05e6007c04b806d0a1a1d1a509c6370c7e059c30e88fe9423059c31b87e90c6e18fc0b389cb11fd28361938acb101127260d480d102d1271e3218bd111f9259e2fe88f8910319140b3863712ce209c06b8a2d11c2220447549678c6e059c50982ed02ce18dc31f88ff13961fa406888e11103160c24786370c7e059c47f8a110c8623f4424c59b172a1dee2c385a311e62a0c455855712ce16ce2ab860512362d8a2c1c1670c6e18fc1cfc61911fd01be18882ad04860d240b0806f0b06094412a823303c20e7a291c5b30c3110d64d285af0a450dd62d487b482cf0ddc1b9843502ce0b9c61786430bf211e41ba816705ce20f42fa883b124a186441c85870b56152c3f6871b83c2196658e8a0a886b123c1b985f706ea059c61a82e71022245c321875311ba18142fa88db0a96249446c44338612053c183823701262d7458f828d086a01c450643758bf218fc41f816706ea043c618437586e6123c06b82e710220ddc1b8405988660a4402c416786ea059a0e5c85106a220da0b3c3731102072c0b386590bf2202a32cc8810396059c1a8810f101a17d415488208b07026c49442a988f2270c3e68c070d1a1d6c30286430a96207c30c41678bf2059c60f89c906a2271a0b3c64302cd09e62c182790b95059e31b89cb09d211e41a7865906a2)))) (q (q (ReplayFast.packedGroup 6 0xdcc0db85f5181e27521b9c7811376140427d887108722544186863313b221d21b8c80f10da0c3c06087b102060bac0bb82b7122e1d4c12d886106e212144348221071a17ec4ca43718c0a1554422887084b7125453e4259843e203c01b873101ce1ec417580c104ae0c3c10f880f03ae0adc48b8753006e1cc407387b104b2096c101837110c212543028559124a21c21b8c92510e2190443584a31209096e12c821f101e030412b830f03ae0adc48b87530d6624d407387b103ee096c19e886d10860a741c1886106e221ac31a849310ea18142a5855510de21c42e285de86e321b42518457071a26542b285fb10d21214302855512e221c212cc21f101e030412b830f03ae0adc48b875301d6039c3d88873069a18f40fb825910d621b431d887106e629c212bc58310ea095c10f880f05be296212bc21f101e143443680c103ae160c43a82570fe2187452582b70d6624d42ae430b8a960dc212bc58310ea16143d8821f101e1434436830b10e203040eb829304ae0adc48b875306e621ac31e897b10e50dce2fb8869090a18142a58aaf06e5161610f880f0a1a21b401b80c103ae039c07987310fa607ac3f8832d056e1acc49a855d10ea160e30e831a8abb0dc44a985870b26186c439450d843e203c01b80c103ae07dc0f787f10e62039c07587b10fa60cb434a82b7122e1d4c30e887314e217dc43484850c0a0dcc48284a314b90c6e3178872861718ec30e887284af087c407803703d61cc405d80eb140e0c6c18582570c3d12ae1fa84010b6d088624b8456843f03b45db411792a6161c2c9861910e500ee110821f03ae21b443a886f0f022ecc255811715d200ec00a80e50172080c0a0828b125512ae2a5850308e2127c25284a910d2219c430887d077226043a141178f022c6450189d280772edc407887510de2ecc110821f03ae21b42a5878101822ba439881eb0c6621c41478a03125600ec08b8b1b028220a408e898d10d20f0448b89590ea6218408fc4810c09045e23884a50952219c2c288608077075c436886f0f0200ec5d9892b022e2edc40782df1052046c606813b093e129425480c110d212ac43341178016005408b820301ca04ea01dc1d710da21bc3d882e505d620a44078bb70bfe047c43483c105b2066c05f80c101da219c01d84ab90c221f43938b0a807717fc28684ab0075143643a8781045208ac0eb8bb703f617fc43688690bfa21bc1e0854b0a0618cc438843712b2280c1ee84a3023e0e3443382d90a32066c39480bf0cbe2ada27fc63b10e513960768a468707155c175849514150dee2b48bf086ef2994302437390c2154c1b8c5f510dd0d962fa82a686ab2d5c09f4329906e0b8c43542a78dde152c37242a583f615a41164277837e2eca133c3b90aa614e20a6c4810cba10aa070c41b0e82136204bc9db05ee049c31f8b8d0f42201c41f85f711be043c24280e1136a209414d814d0fce025c1c18b230c0a075c0f0875111e224ec2b482d313f22d4a0a6c1a9019e09da070c63f171a17dc46f8485107e043c3cf8891004a049c156814d0c0a1d443ae82671276198c193837b06e604cc0978a2f00420a9c15280e084cf18fc5c685f711be121441f810f0f421d4449d870304ce067c0d483770fce28bc48682a309a22164416867d066e276419442678eba198c36987511276237c242883f021e1e7c4488133025e00841aa8583145e0b541bf8c09054a099c14286690d42083c1dc805686ab0084027835506ae0d943f380c306e2128c4ac85f507810dc646f810f0f3e224446088a900a6195433a864f14ea0b4c104850c829b17dc3d08383094610dc04b837111e205344d4437183f60dc21c1c8a90aa614321b8c4a3086e15741e08bbe86cb0d3c1a88859066e19f4194cacd03d90c5e1c1838508d50c261518351116d0bde012863f11a50bce2d285e484c70cf430e403d867601d401e82630476097a13bc371125908fe24b8a8c812f15b421b84a3012d08f610286bc83e307bc11241b183c2273a0a8c1c70c8d0356616892c812f2784544407383ca2c3a012c637004a03540398827170a265a039c637004a0354039885b062e2e1447f4073804a18dc03987e9141a0352039c637004a025c012863701aa07c447f402585da0092037c4e502a100960128b8501a900962fc80250c7e1f9c2fb84fe804b17e401240598c0a204c45b4025804a035456889dd0c7e216441f82a3091e0c3c03781f306f617dc46f810f116e1afc346812f01820b02012c9db01aa009419287a114960c3c0d8836513be29fc3a48b5d1582243c007807300b106c601280d504ee035c247806f06f60bcc61841718c7e1e82012c0250c7e2092012c02513b5059e0bf80a302f500960128161011e07cc523863f17b9009606a81610bf2059c1878685004a0b040b88153159a05fc0bd80a313b105c60f6832917dd009606a85f70d121a140b0830f0896049c06080fb01d2009433984d10bee05c41b389d9121e06c20b8c5f50bee0c24183862d02e208fc11e82f70b95059e18781668ce719cc5ee416782ce0ca441f468991be0ca43fe46858022002400987a10ce70ca436643cb953221e42cd880485e7043c3a740d585da0352170c48f0aae0e4c30289e70ea5035606a863705e6210432188fd05c2209c32288eb01ae18fc47f848f124a) (q (ReplayFast.packedGroup 6 0x26f447688a503c20fc235dcab116291a560c382e910411a4e5c9899f100519f633e88ec8b9b11dc2fb88da84ff09fc2e642e1891e035c12d82e107261d4c48e8aab0b6508864378b8f10de1a5434987c3030e20845c986bb0eba25041108855138618743f1833d124a033c40180bb11d91aee5c986370d7508860c388210d261f0c52089f30fc62f4449282208d772e0c47286930f8600bc49288a504b623b234ac695119d1aa64bb838d0a4d1a563e1802510dd1a4e3e1818705d62082039c0730dcd1a461758557163a0e0a344c29d0d0b07841c1443b8876021c2b685e3165a14c232ec05d167907c610981f08937126c22c4583853a0c02110c80303c223b20c3c1870442307c47b42218c7e21ba0c3c86f0c7e23dc4d6886f0cba20ec42a863f11ee0b8c1a882a3117222243cc8b8311ca061c46780250f860884476863711f2272c3f1858311ea17dc43b83c111b611dc22086190b362d2425884dd0cfa18143a88753127624744c082d1059e044434288a507920fc41c980d9038e113c55684cb0d611a162548b908cfb155c4f788a4844321bc31f822111ed061e437863f11ee061c47682218c86249447a418790de197441d863f11ee0d44151867d01f21f0c0c38751127622dc46d84970441061e47b865d107621bc17181868cfb21bc32e883b0c7e23dc171835105462c9c46d867d0f8628bc49d8751030f096c31b81868cfb129422c4187805e22920c2c43709462efa085c10b0eba198c3a88703127604bc0c281871219068608581a1025d19d608082c28ce703d460083da8cbb17e447c863710dd18ae2c3838d0a39169603a8c168443088447689250bee1972110c2210f3618ac017861f0b49197634988f48c57143c461461f9506136c26a83a68b4b18cc47a45838c8621ba25cc5990b4a003a11fc2e50aa60ee411f40c5818a302a12ec31d1496023c5cb833b011e06040bd807502a61cc20cec0650aca08a204cc4b90339008e08780d705361bdc380893b0e062504331825d05a627f41598131025e06141348023013224a404083b90d4a2f6a291c29d0c121d1a286c42b127e2d320c5c1550d1d045616982cf0316045221cc5bb0db10e9e1d383a116d500be01784a308b1056e0ad82e905c6202a0adca51101d02ee1908ada805f00bc28684390dd2128c30c861d0a4602ec079892f0692056c15a89a508ad056e2c181b7037e056c54789d90b4326743c0458389f625443158a8e8abb2d1c49b81ea8177128c30c852301761572291c5230b420ad2185c30b0fe102ee25185f70c3a0c3c30c8587017621a44078a9d00761ec424282eb0a3621b456283a50a520ad228dc5550e3502ee4b982430bee187418786190b0e128c17685f901760d240bb8b71056a167c2fa89030b061214321882311de078428d458391b2206c46e88db14ae20d228dc8230cb223ba05dc6190946270c22b88c70742040c15a801101762a3c3158b4f13b110e6286802f01f203fc08080ed0a36186430e834306720ae42fb85830cba10e400d8ad9178e1bac398870b050e20c429ec5f90e6910e625185f70c32161c0ea853d056a167c2bf8673071a17d42fc86750872187c27981c1032a18b233ac2050a0226a405380ab045a151c33a88690f6221bc4368829090a140c17286051236145233ac6430f8a20f442b88dd06a21c42339c4a308ad14f64d289bf085e26a405383e307b614f41e0465d8946160412082b5010e10bc4d4461f8026128c3658b7104220ad42c2c58103a9160e1a1855d8fe2190c1e5451b805e1ba2286c4a3120a231c20083f5005e186430e85b706860cf40be86e909ba2b0c25d8b25020606dc0ac437192322912017c4a30c3221dc2cd82b5005e116215ac4030032003c00b838908ad00be06084a30c3a10dc280861906e20c3c2d5858709ee065c49284dd08ae1e944798809071a1434420855d104e078414d82b50d6624d428d851d0a06151c47c8a030bc6171c495802e8abb128c21b84f709ba1e9430e850106e2065c07c82b91352021c594450d894610dc27b84dd0f4a14040cb861d184e128c30c85ab086e13dc26e89250f4a231c30e850106e2128c21b850109ee065c2b68a0312fe2ffc0328203002a040a1b8c17708b10d362688af68617168437a42599526210a12bc893161508fe087870315e22b845cc846c845f261415a402f886e00bc08188451352308400a80ab014e248c2a08b76843f0a8c36486c1059e0bec102822e83d70a740f08319055d045e31988748077095c187821f101e00dc06081d704b200540f781eb10da1fc401d830b069a1ec408181770a8e0bac15b89170ea6181408b848510ea08fc434434d901e21b406080f3094a0d341b888750c6621c42b688c2822f1acc49a89d3022e158c43743718a8e17e430c88290b0e2634359893515e61472185c21f101e09640f7886d04ae0c3c06081d7061621aa01dc21f101e09640f7886d04ae0c3c06081d7007613a4185c371056e245c3a984e917660c2c23e83738bee21a2185c30b0c090dc640782df105207462fc8bb28077087c407825903de07440f58257061e00dc06081d710d60dc43958941131a0adc41482eb0f6203cc252834d0bfa230c0f78065039e17e401d437190d600541b880f3069a0d2425280f310da18642c3895310de230c00a878100ca) (ReplayFast.packedGroup 6 0x70e4ae8604834721ac321867503a220dc5d9886b0dca207447486eb0672072c19486f503f6238c5dd82b903ae0d0c3ff8851061e049c35c87df11ce157c0d18471048a04fc0a18b190232070c4858083178109162388bc300ca29ec46541a3854602cc2a586050ea21d4c49d8981059e0b444c5820b0412041c122819f034606b409d85b500ca0e5c45042458546152c302875112760b3c104820b0ea626044c585030a2e1d7436986c501660dfc38b8285048a232c17c839b028e16d237ac86b176223ac2fc86750dca207447482bf01f2232c4358bb111d60304375833910a220dc19481cb0546190c473842111c61bd42b680650452157c102854b059e24ec2fb8751120e181237ac8e9114229ec1e446eb8dca20744be89690dea2f9235cc8e90dca20741a2870f13822f9233ac86b0c8619d2153c53f054d19d64358baf11d21b9440e867512fa0ce447385f70bf221ac49288e310a220dc37587bf05da235c3c186b9061119d643587bf004a232c47486e5103a19d419c8c190e1620dc0e582bf0dca207443587bf004a232c4748345110e0d0c3ff833910a20c3c17681d703f62eec471863711d61c442af87178546152c30287510eba1d4c49d86c50da62604168837f12a6041c122896b028a0be2388c86b0f7e009446586e5103a11c4363470b90d617e45d746f58dca207407a8be08ceb251c3a28bbb0ce91b96372886a8dcf196428e847115e514a60f785288dcb1b9447489990dce267c3ff832105d22494471850303c2152c30c85870cb211c458b46e78abe2eba372c8e910d6186437286e7120e26642c38bb111d60ba42d585a30ffe238c0f086ef8cb21bae2a5855e8dcf2ec42fb88ea8dcb21ac19183210fbe1ffc0be88e88db30cb456d40dd956603741c346d181f2126a367c3b913fa1d9c50f46cd8e0624f439b418b92d2006a004c00903150e9e00483a688670024219468f80121a3a365c009181d1b260048b288d8f002460946c180122ffa35dc0090e951a560048a02871300241c443fd80120ff2344c00913111a1600487608cfb00244c1461f8012299a30bc00913b10a36004828c8c03002449545fd801226ca049c009012517ee2408a148b9b123c30243ff86321a221f9c00907fa0fcc1ff83650e72173430043658c7e1cfc31b85fd024e1b842fd82f106c9180632287448bfb0024012874b0e3117ee00483f307fa0ffc3ea85fb020618fc60f873e8bf700241ff83f307fa1f544e185f58c7e1cfa2e6c4a505690d96004877d06ca1cc40128719165e1d2c23880c115361bac0d482ed0bf217dc39a870b0612043c4a643658e3e0bac09385cd0e62009438c85f50bf61df452289170ea618dc32186050dc2006c49283648bf7002439880250e32049c2fd816102061d2a2fdc9c30dd517d600480c10e95177e06785dd866224b22e6c0090e720e24238848f08ae1c622e5ca390c2d14b62f585f10ead09fe296827e887714b421d42798a5a21fa0cec52d04f1061e0ce81868b8f14b444545c58a5a223a2d0c5df030d08e611c81868adf14b42ee455b8ab6061a2b2c723030d15862b081868a8315040c34215842a061a1ddc3bb030d158e2e38186843308640c345438a86061a2afc5f5030d15162fd81868a7f158c0c344038abe061a1fdc565030d0f062fe818684eb14b413a43bf8a5a172a10ec52d04390a9e2a28186844314b4481408b8b8a061a044c53f030d020e29683c0809b14b42b740498a5a0efa023c52d0c01004e45f844e801300242e6401185360b7c48a81e116cd00263c080090c8613543ce40098442168402480890026002400887310c8a1e4c02387750c3a21dc19c840302b2137425d40478012004400987310cfa0b1448089250f2e011c4cf86cc808f0024008801300921bac19186450f26188c33e81e10362245c3a980830eda011c3c385570c0a12042fb878e808f0134023894a81070024008801300921bac191867d053619143c9808b0112020c012838312ae00bc3c340498026002400880490c3d05c624782e5047e2c02024c0490d2a18743d04049802600240088049067e05c439840498b9a19f4009800900221df415183fb0092030416283450e6224043ba86370c860d4452286e10f3a1ab448b85f7124a17d449d87530f1e0a9c45b86050eda11dc5d543fb8cfa022c04480830026002400881bb18561cc401286370c8618fc1fd89570f3a1e843b9861d138600bc492830f068a1df43c387970eea0a8c34240498112020c004801100920fdc20086950f422d2c03c818102f20cfc0af46958c7e1e02024c0490f020fee321863f0f3a2f443d040498cfa011c0098009009200443b983fb0efa1cc431b86430c7e0c4c370879d0f4217dc49285f513961e5c153877503c22c8c238813d0f110fee3c086430c7e1e743d08bc507f616a4201469380520f3a33ec7790bf2088230fc7450c8a1e022e6c1710f0108863d280130012004431b8730830f21bc5c78693030e2e4c5c188e5044212943cd892508ae230c032861f17f5061e5c9818710420c84467863711f21aec34a85cd0d821f8c2fc883b0bee19f2360c6c107f519f60c3882107822e0c47282211796245c3a98605124a19f235dc69504422e0c47281870d26090c30c86bb119e190c47a861d06921b062c38221170623940c388210b46))) (q (ReplayFast.packedGroup 6 0x6b60d6855f0e1d06b643386450e1e1c5c3dd82ed05ee06cc5c381ad113a23342a584370516187436f833909ba13dc372884d093a1814464875112760c2438f41b38e1e1c5c3dd81ad113a23342a58b870e161fec140869510ce0bb417b83130366187419c884d0e3618143ae86d313361c7e2fc88328e371214349c5f7119106ce0cf81b3086e138c27e431386260c9c349884c88770a5c21d4717970206b444e8b87086e219c31b88d50e2e06dc0df80930ada278238bcb87035a227421b8711895214020d6c1ad1192052c2fb88d4835b06b40a585f911a906b60d6870f829623520d6c8cd1066152c281870b0ff61c3c2fd87510eba1d4c49d823f0da626043dd88670c7e234c5b98339109a06b4282c1e3072e14620d6c87b06260a8c1a8863f05a2234c0898bcf0a0a1f6c0d6828513351c3e41982e310cd052e31b8866829305240a586748e1719e433888d28deb254c1e046ed893a13da375c28d0bc11b9623884851552124c464843709b613da36fc5a917991b6e31b88d4806707ec20185c100660662358c1e10edd1a6621b83e08d27270c3ed46798c7e219a145c56d0515059e19880d482ab05540b34355893624bc1aa40738c9e14ca017c02f00e5037601780dc804700bc0114005805e001233ac02f0d6119860178660870f00bc1c340b1805e02c202fc02f00bd0d7e017835e86b300bc1ac4655805e2522324c02f0c91180601786de8b9700bc376453b805e19e2040c02f010114ce017865483d300bc0f44505805e141224cc02f125111be06b898f0b99119e2458604883310c428044178c66201220ac2e5130d0fae31b882a87d318cc3e243e5805e11dc302875b0d361d4449e870312760ee44fe8113059a14140108692859b17bc166826686a71c0c49d848f0882043c3a3846b0a660b4a100c5690401087e3d480250fe1064e302821f0eb900be431802f0c7e23020c2c7510b9904b60fd8be280ff1a542b0407d83f6297a03dc43109ed012627d80ad09ed00be4318675025a00bc2708414805f19d438588bd030a04b4300802f102a13ec27b80ad086e0124237819300f62ea422c80f9038101ee33a870b117a061427b8437113218041f583e907ca01fc03e807b115a122c24c8925154906164318675025a127c24b85ca825b19d4458812d10c6106420b8185115a009422084770f72119c38486990c8622f41a98899083710dc25484f6882b18dc4624185830a105218fc31f09ed105627b8643117a186418fc4370b46230a0c2c60108e2128c25288990f72154c176831f0ea217ea096c6e509ba138c30088b1025a226420a841b063e1d440c2431f8832105c18f441b8c0200bc40a847108ee12144568bc30f71061620c8417030a1cbc39989810d3a2b9423388ad0bda128c482861908ae268c45a44158c02151c2a7854b117a15ec34a828b886e17920c2c601005e20541f583e907ca01fc03e807b0836105c302828b0a76140c1028aa510c60bb42e087b8825b04b4384869906a61c3a096c4150c02154c4588481082e061436d83cd071a0f443a8841908da1bac3dc812d0bf50d4e300802f102a0fac1f483e500fe01f403d835308422a92375c601116200bc40a8419082e2b9449388ac830b1064381893d030a1942267c5630bc5001600284ce80470b74011423f890608fa06ac2dd01a91ae60218bb88a37163c28d44f989462db216dc2db0f9505362a6814c83630c840d844e98ad229e2257c4e9095d068e27c81a289fb13f40d144fb89f6068a27bc4f70345140628081a2837f06fc0d141b5836a068a0dbc1b70345136e26d81a289e313c40d14497892e068a24fc49f0345127624e81a2895312a40d144f589ea068a21ec43d034513ce27981a2886f10dc0d144e389c6068a26fc4df0345137626e81a289c313840d144318862068a217c42f034506ee0dd81a2837b06f40d144a5894a068a251c4a303451806300855f1189172e35c87b88933106c20b84150a0615341c98ae286a7140c2a6828a863f1c0c49e8467030b17b4145402f805e068c0c2831f117a1bac2e5431f805e19040d141858c7a2302017c02f0a0622d438588bd063e0d4c0c288ac86a700bc28188b50e1622f418f849906a61ee235cc02511590c7e017831f118a1bac2f6841911321c442fec29114ca17ea18fc31f0dd61ae42e5c02f0a0622d42f785fd135e1d740eb886515a50c7e31988bc805f1c2c45e85cb116a152c145893d0ea2218c174863f0c8a18dc30288c10346231438b88ad005e21dc44c831f0de91c5e23b87118bee22c22e5c5cb0e1f22f4385c64310c51bd62fd88b08b97172c375c2e910c5172e2fe8751127a0a2c2a985cb11311ae631788c08b971ae41a985cb0f7117f635c85fd0f720d4c44c85fb116217dc462862f124a23021a9c5690952019421b83e101060d4c372c8c50c0318dc4314353886e278430083528bfb17f435cc1a30ceb191443145fd87de22642e5c185115a1266012886287df125450a4185830a1264041429189021942145c417083614d2039c07307dd040e17582e90f61003600a800d020507fe08081fe82f70a44145809282cf059c2fe817a8b6b15b459540978c1e17e404b432f8ec6247419984cd0b950ca62b4819883a308540c341a383a2068a122c32f0b2600420e8c86b0c1e276a0e5c4cd0b79) (q (ReplayFast.packedGroup 6 0x2a5c0be88d10c32116425d85b7164a05dc0c8833d02b105f631b817d11f91aa620686188c57138426e88dd08ee120446884f9114d102e5c6840108162a6430c440b812a23bc31b88fd171a0ba440281e101761acc49a88ef0abe26b44a943e5812a1914174847114162dd4181c4a909461c4216dc62b0c3102565c680951096186204acb8d0c6e23f431f8645055a268430e809506920c0c04382db07bf17e4490430389ba0fd418188d1004a1f140dd84fd077f13ec254841c8607137425d817502e6117427e83a5081502565c686370c8a187418788fd09ba0fd419f87e5012a234425d83030bee0b6c2fc88dd010e20f411e87c5019e06a424280d4847b12942b9841d09ed02565c686370c8a23f430c80250f8a1c6c2fb85f9010620f404a823d0a8e154c29088a700ca12a41ef42db8c6e23f432284dd08021c6c1df862c847b02542a38b8d0c6e187447e833f0fca0b6c06d86b50cbe08f2178c303097508f62fb86a911b902565c686370c3a23f401287c505c6025442b833f0fca0b6c48b87530c0a05f623b80a98bee237204acb8d0c6e191430e88fd09ba05f41908243055a0b8c1788349037613ec23886050eba250449680c106a205f4190829b05c6223415781d70c6e191447e80a911a2009416d87c50fca06ec30c86db0b5e137427e84fb0952127c453841d11ba025438d855307c902a632282e30c32117422c851f075e0e9425284970e36229c3e280a911ba154c11e471f850a0a0c29946e18a8e212c292417d8dc220141718645171a1c7c3e2872711a20b6c0be4727894a098c42b8a450e47030422c471f8e2e05f60be87e48e3718dc2af88fc8e2f0c8c61147118f8a009446846e18dc2237431b85f711f91b8648b87530d5a24ec32286370c7e2e3447e86e111a211dc1718605100a1ba647e89a10442157a370c80502fa098c30c885707960c2426e84bb0f8a129432b84fb036e056236dc57b03620f2a256c4fd09f610dc25646b7894a13ea338c4a3086e140232bc4a5125d17462548a688b03112408884688ae7129c4824215842a0ff22b7c40310d9150e19c8842884723ec1a2882287f710c41d843bb873219d21cfc43703761c42033c06710e909de0678331099a123c35b85cc8113035c4c6402b8056209a033c089141d00ae43a802b11fe019c4798421141d019e01588ff0a1e21d413b87c9004a23541cf83bb0ce2191432188fd0c3216a42cd801516720afc08083650426019c51181d480cf0e7c43a82770f92009446a850f0c8a00ac47f864311fa18642d4801516720afc080836504260eec33882250ada019a00ac00b002a03b436383b588ba128c1d94067873e09dc15f810101da1b84109822303aa019c043843d04821604526439f90ea0ed431f88ff073e235430e8619175209dc22c82b90c8623f4492859b1186191427c843709ee140426f83e78382021c36443bb86722cec5de43b58776216c31f83b4877709dc3e48841073e2354322849711c2043c25188ab08e20b9418486bf12761a343a8863f11fe272c3f481a9106204cc3218281009e23f4152825b11e50ed660f88fe873f09dc3e4802510e909de44a87a304ee23cc1dd88d5076a22ac1c98557091600ac47f86570ce221d43f4880907ce210417186050ea624744c084cb0b2a0e7c2c6870a87cf28841da88ab10ea0eec46a848b04ee23cc2ab83930f460f042ff850311c20ee432183fb0e5e1c1436e842b0a6a2fd44fe89e9079a09ac0c6866107ce03821fdc3bb11aa17fc4708441076a22ac01588ff0782195c3f4848b04ee23cc1c9891d1302113c1cf8a1e87ef0ee428183930ea21d4c3ad8703127a260434d8bf513fa10ac29a8a1f13d20f340c6826b0ae6174407043b58db601942118b5904ee0eec1da83fb12f2150c0c3822b05722c6434a86e8876b01945ac83bb04ee1ba4510856d0e1e10dc59983b507ee15ba387c56d086e0f8a36dca210951195e1a284228b9716542c686da873f161c1dd88d5099a0e7a265c48b0aae0e4c28a8b630a3a2ab42f68507004e032422786570986132c2e5470b923a260422784550886111406c844d0db7076c33a4603923a260455d43bb81f221d43228313894a116213bcb8908421ba2015c63f10e900a60158029056d022631f88ff011224944794089862618fc47f864505d2022446a80250f920eec45584a904ed0eee17486450c7e23fc189808911aa155c1c986050eba1d4c4a08981077620242d589c70c421fa419e80db148a2c4a1ddc1e106422c4213bc8d5086e15b403289ab07c620241c681e10a0206dc13b81bb0d2a024c3f485e301b6158c2a5865a8113187430c830f0b0e16a42d5859b10122d440f086590a8e152c2ab88ab086e128c27b84df0d2a178c2b1809301122f02189c63f11fe191423883bb11e60c4c0f08809052616ac14588ab0916230c46a43bb8c7e249447f43138c0611c431f88ff0c8a0ba418988d5004a122c23b87c91156238421b856d00ca26ac1f183e110120e341dd83210a062f9c2ff88408627186430e8587061e116437380c116d10c46188855f0db50c4618987fb0c6e235431f88d316fe21340d68819062217e441989250c3223342c380108dcb078459146798aa617ec1dc8c2886272dfc31f899f11a50bde08d813a836706f404941ad970e06b433c842111a5) (ReplayFast.packedGroup 6 0x155c1c98aa70e1506ce22184c3089d05b61c9848b08aa1c0437e8697126a21f450f81e303b61654125814902d906760da81b2824310dc1fd41178d0e0452023c6190a1e275c02386410541011e28789d7061e21842ac8117008e203c16f829b0e81011e2cf85af1056045c22b83d5075e218422585b100de143c4eb85a3067203e407681010e62149c02385450bee0482023c7b105ca21842ac82c50a1e21a4257819d008e15ba0cec55f09ba1af425d820513da07540ce862c822f167c2d7882b07aa0ebc060850f13ae21842ac851f022e0fb407c87b105ca04842fb88690d7a08145fe4121858a048443a43ed861e203c16f829b056218cc1f6807e87ff151443443af8a1e275c22e83af0a3e0ffc08bc55f022d0ffe22c88610ab2190424b84a510d21ec41728b5487ab00ec290845c80ff0dcc43a406f80a20264433861d10c201bc03f82a110d901fe03784a308b20d1440781e100de18642c3833f10860a741878161018205dc07986530ce2040c3598871126a1554373406f868a203c18786410c6a21c443a89250c3221b42c381e100de03cc3d8810309261bba037c63510ea190430c8a9d00de0d144078871124a21b40f0845d08b20e341ea8471094e040c085807e831307bc4c8409990ce0264407834513822edc15d40998312026408182df10520ffc31c842881330f0c438892513860b7c0818829013218d4214c5f910e90266079862b0376129432b809917922bb20c4c0510c3a11ec0c484288b072a7430c44298f620ffe25289cc87db245c3a984810ab218121aec5570b1e105a0c4c0510c3a11ec1a2880f067e210c14e885d0efe0c3c0b0849507fe21b449288710ab2181450587510eba1d6c0ec81df12761b1438189410d360ac406280c10c961a841ad88690af2062421483b9078220a4087820f06ba21d20c4c29d07da08d4305858305f606243264579871a1172214c3cd079e10a4094805f08d511ee1a2880f067e210c187847b0f620ffc2bc886c88f70a745d0886908f615e44368557161915e64928b78882f078428e43cb8b0e1b9a1d5c25b0ea6247424a80d70b65014602887f086b7125c22c42a189462412134c57906b508f61ab82d080a30144354421f80ca17aa028c64500a1057e005815e80a31cd43218805124a200430c83cb09ba087c3fd8051063e128c3fb421f8abe152c31186e90fda0b8c3b8821f0bee1ff404184770c0a0fdc28587f68217152c581898a80a31ba43f683ab0f520b94028880104b61d744a0810b0fde08f430e410b8dd21fb41d587a905ca0144400825b0ea224ec1e182690ffa1a6408542698dd21fb418487f08217125c46140518216014437487ed07561ea41728269100e18f420387fd047e157a134c925054108fe1f7823f0ea104861e180470c72125c26d84bb02421a12028c0510217042c404423d861e0b943f58c230b11042e3178807124a105a028c38d07561ea411e826901821ba43f682e50fe61dc42af85f70aa61ff408783b90d7a082410586b70ea21d743ad810b0e06198c34d846b026227a4224805100e509a61d587a908b2191c2af86b704d21d4235bc6e90fda0b941f7464787560f0c2fb84ae87571fc436d86b7124a200435b83c30a1e1a6425288c2847b0f0c2388481092a12443fe87a90e6e201c4618457124a0eac30c864709b6012411e42698dd21fb424b84a50ffa08fc3d4420f92760b7c14d810f145e08fc5218269041d1d0622e8457018211c45134407892e115a106c5350a7209ac106429f818a1ae414f8afc85431b6c3f84029855e2c44542829f054200a42034363829a0d8c33c47378c7e1fc2360c1d70d81099e2a583c082a3054413347358c6e2022393c43709ed1c462538bc28dd31fc431b85f910111b6e32188048d6f1fc4354c63f100d1a6632287f08c8f167c3fa448d80461232315c1bb0d6d17ae2b5822c805f162c2c8802e8a1715b428544b389ba13f2202c4050966180457a42ff8c6e0bfa285c06509521a6217fc5f9104d0be617c85eb05fd0dc62ff8370881718dc41343718bf20dc21f2c64301290dc6434863711c10d8e13586b884cf099c215850b0c8d0d2602e8b4085b3154c137c5f9115607c631b88608237084c0f781d503e209bc34a829302360b641b18a5f04810cf61c88595112d0c0e03284a9028103de46980f70e7d07ae0df81b7012505f61218348812b025430e8b8c812b0254477863711fa2e3432282e9061e05f40608303067a0d1c19f880510ae078414e81eb0d5a1c0c22c88d1004a1f140dd84fb09a2138446e847716b6282c0838bd916e90cf6181817d01821f9406d845911a10c0e0be864506061f9406d80cf11a212943e24303861e02544778b8d068e0cfc402885703c20a741f2417d812a23bc5c6864505d2102c0be833d122e1d4c3028b7506060254205817d05d22e34477833d122e1d4c3028b750a8e191431b88fd06e2134427184e109ba237454b862b11a218644d2840d07c6117c280806500c605dc0e0433d948a02ec42b833d100918ae35686b5122e1c0c32f875315ca2c2c4bb8605076e229c1c68547085e0f621b8c645171a102c27b83710d522a5a1b8cb8d081602541fa83710b6e18621b8c095081605f45c6863f0c6e0ba419e86e910ae0dc4302417d8c8a2e3431b88fd08e218ac27d84f70d52))))) (q (q (q (ReplayFast.packedGroup 6 0x11dc17281f706a619fc3a8852f0c0902be068841481530bac52080979232173200dc8710c8a21c400d842280c325f44a38c1107a900ce3fc818a803721c431b88fd0bf20c244688871004a1f1442b863711fa10b40548477012a208c41e82e300c2229c05c812517da04e400d8a170c0a100c21a86e1033212cc32e80af0839006e04a882317da0d4415182e311a2110423b80250f8a025c3f283150c6e22343a887531276247416882cf0226081401985fd0aa62d6415f801b018210143058192827304945f688a711de0f2406082be824b049445340b990e220f417180250f8a02a404a882310ae02e4092c12d17c614dc47740b9833e21c41a882a305c6025441180970fca0c545f6855f0bf61d443ae893b0da60b3c4cd820505020afc09c822280c3215c18488d110e218dc47e842d004a1f14054883d05460d4423b8461012a208c4d88065095201840f581b7017204fc07a80e50572006c108818704461704041827304e230041ed84f30c5902e642b883d06a20a8c171847708c200943e280951046041c09282d1025a24ec3a8860504421c6a030c4a900ca21c441e82e3012a208c2e88303017203d4083812500c2006c168808d0532073c49d854714490c2623183090f89118e43880951046111e2528bc2861321c442b8447107a18dc47e846311de02a404b87e503520bb42428309021e1afc49d868d0ea204bc12d80c1114e119e251845888c720f417682a1114e17dc46e823f0e35111e22385f911f9111e31b8870885b23ec1f4c63f10e1025e1f487c510e20bb44388097084718fc30e88fa812f025441183e90f8a108c1a080970c6e23f21f4c3e901e20fb21fdc09510e10fa61f4887087db21c404a8822831725f40c543e9812a208c31f842312d20f565f682c287a308d41294237846e0142026c223044a0194026425f84be01421c8c37110510e1e2c18872870b03e41ad438186a227421bec0470c3902e60a080b902850de63e98377873e21821a1c4a917850cf626e8726862f06b440c42ff884e0cf2166c34300a10a5626d84fa84d309a41f442878ab2119a141c269174e1f12134c2550f9218dc3d842558b9e17e430c861d0f5a1ec431b87c90f8a0b8c12a864504d1095632285a30f8216ac028859b0b522e742c3830f0c6e1f24171876b0f6613742af854b002209543d58753068a0ce448e89810f4e1ebc26583510f6e0a0c21b819f09650a0e2d187c10b5601442cd85a9173a161c18787b10c6e1f24171876b0f66191426e82690abe152c00882550f561d443ae8753068a0ce449d86d3123a26043d387af06fe132c4a982a305021edc0eb82cf0ada29b2134c59b0b522e743dd85a30f8216ac0288587061e13742af831f0976140c00884a30a0a1eac3db8679068a0ce400a85bb13da18b212ac605142e11c439387b6849f07ec5cf424d933e0142123c29500a108762d38050818f031c412420d8192172a04fc437013d081e17182ff101504c60878479026107de220810f145e11e43c841c98f7a0094464418d83ee01420a6c1cf04390386284857c818f18fc407409f83d6068a040c0c709920e1a02fc473089d01565208b12808b1d6c34d875d0cc6014c1e8809f0265007e38184470e8e12d43284001877212042818557008a00040f184290a4222cc08587210e56007c171893d0d56083421585350c861a8c135863706f21cf412682550aea1362022c3b90902140c2ab80450a42146408587210e561ca417182ed127a1aac34d83d5174a10ac29a86430392199c103863706f2093c36a847e808b0ee424085030aae076c02a80450e121c0c34087510bf60b8c17683d480ab0ee424086450a06155c3978733127a260434d87510a2a0f344f485fb0c861654176842d0cde2e92022c1db077212042818557085614d4135804513d21b7434d89810eb62f7c2fd86430c6e0b8c26c86a70419011621583b90aae140c29a826b03b61204322804505c618143a980551302163c28a4045877214d41358045090208341fd86a5070a0c5c040818d0ca101561dc84810a06155c3a887530eb61c0c49e89810d36011429a8515079a2f7c2ca805f07da198201fc6450a06155c143828301c2078c0ed8247029a1d4c4c085150a06155c0a68751127a0114215875b0d361c0c49d83b909020e041c883fb05c600fc1e8866106ee10b40c7818d18121bca01fc5570a0612040a687510e0624f41c0842b07f60b8c1dc8535127600fc02a837706fa09a4166846a86fb17c422484630c9e0b441ab853286ef0ee4240829108da112432781130a6505361be85fa80ab00fc1c88381077212042ab805f00aa286c1be85fc80ab00fc335864f00aa0424176837708d5038614182870772120428185570a420e041c883970a3e18dc1be8605029a19e43a887530eb6010c38189810d36254c1e8858d0ade136407080550e761624269847a8b130ee4328846d088e043432a456f8b1a0e441c086690cd611ec50d84470ca11486240837d0215147e1418287090219142818557072210b437886d50c6e0df430286790ea613644c0858d12a50fde2818751127a011431b83f68a0b1eec24b87bc88f716342ca86008853155c28243fb877214d41358045041a1ae4352844901020fb6235818d052109b61368bea87ab08345d2866d0d490ebe2ca858d123a) (ReplayFast.packedGroup 6 0x95403789250abe10dc0a6886d1052218428182e50cf20dca0a6c5f700de10c426a80a9124a10f427a84ad0c3a186412684bb0baa176c2ec862d0c2e00c60cd809304f605340be817500620ed20a6c61d139606ea037c47109aa01bc2fb862d0b9205cc0a6809309fa07ac0c888770461053627e806f0c5a17242fc855f0156029c30c85d3029906ee19c801502b105ce2e485bb0bf2157c04184d5124a21b4434882909fa21dc30c85030a9607ac41585870ba6095425d82e50322181433c80930ea62184053898117e501be30785cf00de06ec0b98386837701bc0dd81bf09f906ee30c806f09aa16a4054817387be0bc430e406f89aa185c0dd83110c3a1864252824d09fa16a40ca81c102e601bc118c4bb015106ee2af84d9004a0a0c25486ff0c3e185c1a7847109aa188c49284fd033e19f41b781bb0c5221dc2f082650212060c2f181cf064e11042a384d310721e5442982e3054618142fe87510eba24ec369811306fe0a145cd853b096208c226cc61f0c2e0d3c2af847109aa21743bf884310520a8c492886d0a06152c27e867d0bee18a443b85e10c3a21a44158587039e016425884bb050605cc254810910c21b3c04882cb041909e613c886089a70e4c00043118622219a0b6c30f10ba1dfc2a1816d10d9060e2fb84d3113e060c43444d3889610dc33285f709b2134c39344d98bee137461944d3895207260e48868830717dc2af8c3705c6285c3a98981124a060c30c44b58c7e1f1a259c0d708f211042968a4e84bf18dc015418786f2298a0bdc17b030e097a1a9c18706a503fe07f810889570ee4366442983b6193a106c4770c0a1d4c4c0891d0726132c1e48429041a14621d7c3af0995123606080f11592131408444538bf200aa20bc4370ac10e7e2af802a86ef17b4288845284af0784015863710e20ddc06d832d04ae0e7c238848908ee10dc43483910ada01942a2829b07c6152c281838d045d0e7e31b80db065a095c032839f0db21ad448b865f0ea618142a586350a8a12a438789ff10d10e7e16f88290722118431a850b01060f0212bc1e110c2155c245841b10520e4423f825686ef00ac31b887102120e7c244848b06ed0e7e0158635021218dc438847b03c206ec1cf88610aae0e4c20b860505be20a41c8844108fe146412b87210182148c421833f178a2a74310447f8a060f0220bc3930aae07843a9898110fa105c2c38621061e106c1e0882888f718dc18d447381b61b62216c1bb021103ce079810888470824058403d81fa00f21e5c3cb0c310f5e19083d68837155c37243d9865a2f2a1ebc32d00de04221bec7c711be307442c43758a961554045801a82131f4c4e287d30c8a27d43e9837d0fb618fc32187e70fca18642fb83750fba137418f84a509461e9c3eb82ed047e04221bac6190b360dd21b2c21d0ac908e61fc823901db03e4076810106ca2f1a1bec7d306fa18dc2af87e8877f182c3af43bb8bce18341dd851886fb1f4c32287d313720efc2c387d306fa0b8c3718753130218dc3f489f70fce00943d385cf0b3616a43f087b5143e137420d87d6877f27dc30c87e686fb1f4c31b87e9021317e43e740c3839e0b3430d40678212030c097402b80ce00aa179c43105e50a661f78298805325044c0802885df04e4145423d88ae231c1d983f5086201ec27385008227044c11e427d8f8e0094469405b87c20f6402d8b3284f31edc012889c829b05341154171890611042464167819e059a054c0190859001e06d80d101b2032417780070d85021e319864310ea190426e84bb0c8618ec439863310ea18741a288430546021c1a789ed0abe153c2fb886908ee016409687b080b30b9402c40878c8618ec439863310ea190430c84dd080218742e785f70c5a21a42fc855f097620a42e3827906fa021c046827d10ce02a4407834503f6056409687b1038205c425984fb10c20f5c4af40a98c8618cc43a863b10e6190426e85f910520df443385cf0c5a18642af85c7010e12ec0c983f50c3a0ab416f817d015205cc14183bf096502a6319864310ea18ec43988430152153c2af40a9853a035c05485cd0fa61d74211894106320ac2231c4450192114221ac18b108510ce4148833004a1eb215dc18b057510b600b800f081f0d9439c42578726095a0aac15500ed0d26207845680a30d240284243848612aa037c24300dd0266121809888472a2c02843f987f2014220ec6eb00a101de03b805083ff07fc0284201840201420bdc17b00a1105653f8050847308e402844038b4201421fdc5a500a10026004805086f70dec02843e989ca01421edcbd300a10f562198050807b00f4028435396be01421a5c91100a1098e1318050868f13a402843418d1e014219dcbd100a10cd64d38050862b090c4da43098486292a14cc55b00a1023e047805085272c7c028428d94620142038c07100a10a061468050837306e4028423b84760142139c2430b71098612185b680eb01d40284241868e014203cc24300f1088612182408423098402842038486080a0fbc243069507d62ce805083e716b402841cf8b5601420c9c5b100a1062e19a8050830f07d4028413985260142092c1f300a1018619d805080670d04028401b80c21f1400d83e911f60fec411833900650186216887100360254012882311a20ce403040b98882)) (q (ReplayFast.packedGroup 6 0x5f427b845909be00ec3644015924a005c01580070b9e053431b880f10ce012c00680170056249400386371052219c407877f029a0bc4134801510d2043c0b888610c3215b40e781e102622b9c3b44015800e005c0158173001a18dc407882905360b7c43384db002a12ec1d6833b028a210c304831915260e04543400d802e00ac31b824d0bfe21a40068867000e203c00b802b124a05342e7825704d218642c382670061003600685ff124a005c01580070c3212942518587039e09a4024886d101e21a409b88608093005c12f400d8bfe05cc49280170056001c1788101024e012430c861d1186115c22c88c70b0e073c21b8671071a13dc0bb84df001a070410180a70c6e049c436880f10d2040c0f084850062042c2a38219044d01261268101024e17fc0038017005605cc49286190b0e012421b84f70a02134426f81ad021207040a58587009205340938637091e203c434810308e600c435685470e062c2402d41ad802e00ac492814d020217fc00382f1009210dc280819d0c6e21a40be8031101d05f62a3854b099d01260a680491032232444e81378aae00c2024c14d024e18dc407804910c104060038017124a173c1418101067627340be410182e60a0c0038017124a173c08084370a0207ac30c81cf02fa24bc1548459118e0d8409b821b07f905f6188802a820300ac49285cf1186053431b880f10ce012e12b824c8093040c1d54015824e05cc26d84bb000e005c49286190c3a161c0e7830f02fa055c024849d0029012627d8049038100560158471029a00540f0869103e10056205880e800f005c0158173124a001c00a85ff09b612ec09389cb02120fd4080829508e2125c24e814d035a10cc31b80d105ca012a080c127021218740c881bb038205340d68433009218dc24780d105ca1274025c3c910c1005600381271396042430e8017005600540d68637091e03442a1886900961344256819f020209542194101800e049c02584d1002a12b44928017005606b431b886913960424068814d0c32161c17883c10a96140c51e8100809700544928017005606b431b88690c3a150c00389cb021203440a6812705e20994414804b095a0f0456f810190c210dc2b683c10b8a10ec168404b802e2494015814d04ce012a061c4370bc5012e00b8173124a00ac30c8587000e00540a681ad0c6e21a426f89cb0212034424782f10802030c38289eb020e11fc1e08a3d10c210dc2b6843b0bc609fc02540c3923a260458586f50d82218200ac007024e05cc30e86190b0e272c0848c1f01860bc400b892507ea005408084370ce2128c27b845909be0ae41f341018056053401586370056049c3b2830f10ba150c43488610aae0acc41481010dea1c843628703127a0f0423f850d077228a401685bf0c4a189c14889e508921ae2080c40103ae0afc08083fd042607541118afb0441001e49280170506001c2528385068608f2003c28302e618642c389cb0212307c06182f1002e00ac49284b1029a18dc0d6885d0efe0c7c434822b03ae076c5f185b510c2155c003853f045a089402e8214800f11dc28186cf012228f410682cb000d0c7e26d849f17aa12ec27d819102b108ae0b9861d0a860c3c30c85871396042406182f1096221a418f88610a16020c115431f8efe21742ab831e845714fc21b850b00ca178c2a0822a82cb11dc2208977089e03640b283d10ce90c7e22083930916147439587290d56197c4bb8bf7089e0364064816504a60c5e11982350ce90bc60b982f10c32176c27e84df0d290c460a68637101e095c43342f185e21a540cb84f705f3176c30c42f189e205cc34a819109750b4604681c085670e04151805884cb0e0415182e515710956087838105460b944a74231891624744c083ae837f1dfc42e85030a96264c28a818383c6172a0b9c0170056135443b83ea829b18dc436413183c229cc14d80d705661abc09840558e5a0152037c0db05be24b448c8a168063078424282eb0cb22c7423783d6802f186401884d50b5208c400b882b09ba0c7c39384f70092219c430842500de053200bc5a90b4600c426a823102e60ba41718255040e005c26e88c30dfe13dc0a68c1f062e10942fc8182802f006400780170a7905ce2af823102e6152c0e785a90b46161c01884d5037e07843028753130209541328019001e005c20f83f3143e1c62132c4dd11860c5c50f86fe84ab135419e8019001e005c054838b0a1508c62d4803109aa08c439384e109ba2dbc23b84f90e9908c62d484d50462138426e8b6f0902107a118c031063e1bfc240848b0d2506fe2af858702e6066e2a58b0482e716a42d1803109aa2e6c26e831f0e4e13dc024814d119a228c212806f8bf2185c0c1403189aa173c01884e109ba249430c85a9039e2a745b780a90952129420f86df02e6157a018c47100de1094218843d086e17e401884a50dfe053430b831103070d3c492855f09aa186430e81830b0e073c18783b902ea20e43ca888510a621b41518553077205cc25884bb028a0b8c2fd87510eb624ec362869b05a20b3c17c83cd0222082411a8395071e19d20bac5030a9a0e4c44b417389a62e6a0a6c62d0baa1862018c06f124a10f421884f509aa183c2e7814d0b7617dc31684ad0c2e186412685db0bb200c425d80a9070d00c6018861c829b) (q (ReplayFast.packedGroup 6 0x15a411685b500ba04dc0cc422397f221ca110c20714a1087e04787b105c61eb210dca6f10e502a6054882a8433158c2a089f10125085616d845c842318d4003420f88a618d43198871000e0c6a101c869090a043c43083bd04b61d4449d8af105aa0ee4102808b054d07e6250808283ef11c423b84fb02e221a207ec0f3093503ae07580fd0e610796079845e83470d2456340fb8b7600aa02fc44100bd03a607d80e90e6103be268817117ea21a2071c0ef01c61cc20cac1b5012505ee0d884fc81730d3c0bd817f032a20a442181a30546181c24e80b910d1077634a8b06839f07d420e41cb8b76022c2818678838305d404941bd886e19c42b684f7032e029c34a8a49074d05860b081f682f305840e0410582c204120aec16102b905660b08158821305e40844033806604220dcc241021106d60da8108836306f408440ef81de042207ec0fd021103ee07d8108833b0cfc0844191868a0422071c0e3021103ae075810881d303a408440f181e20422015c62d00550606271802a82ff0da4015417d86d600aa0bdc36d005505d62e4802a82e7170c015408b811600aa002c5f70055000e001800482df2a44202416989160f220aac48500fd054e19981ca82a3122c2d94059890a016201fc285007d008e23c8022829f0974503414585ba177a095c4c50421027e254809e82530bac13b411f88ea1b3a08dc2eb05c104362b4811a820307ec10f407d8ad201f206ac13906f5034e14b8530818b143c0a240bb8ace0e8a047c2ed011d02c624a811e815b060443340ab80a621ca04ac56b049d023e172882880c321cc434886d10c211040fc847707260ee40ba83cd0dba184c575405b8aaa163c14186430063203c018886880a7001c00d4049833a0422004c02503020b9c004863f015a191415088a90092101c46f86370056157c11f814e80930e34024855f04bd0126056863f004a06040048645054222a402482e7007a0fbc2a9875d0eb6250434d805b11be0ee402983ce80b7016c49685ff107d014e056863f004a06040048645054222a4029806105ce0fbc3ae8941015600f406286d30ea224f42a988910f3e023c0958129021a28d4158820303b217bc1bf826d0161023e03082e7015a18fc01281810012191415088a907de1d744a080ab0ea21c0c49d855311221e7c024803d09562b84235826b0be20a7c51783570845018632282e7007a002431f8643012a02b406a875d128203143a8893d017622443cf80250302143c15088a900c2216414e8913148a04040eb88df06ca034c0a84061804a06040938061011e06f410a40d5804a060432282a1053222a205dc63f015a18dc0158009004a06041738645054222a405d89170ea60fbc2af40bb8c7e02b4084863700560b9c38b814e815b190c0be8094811f023c030816f07f6055435d40ab807a034c0ef8a34814f13740154049801200940c0849509260a8408f40098c7e190c04a8645000e00242388495090a22a4053825e801301d432180950c8a001c0248109004a060431f82e70012245c3a9825b0c0a18dc4548547005610dc33889e1033901de2a5839e8013002403a8643012a1914003863f036220fc038c63708a5002603a86450c7e097c0388049021200940c0812701562164030808f001205bc03b873f07f606741b38172815718fc12f807100920424012818105ce00f414e8b8d015622a41c1825b03ca07743ae8941018a157c3cf88910c961a84454825b0ea2140c2fb88df041e0d8a055c4a3086e1c9c33884e309ba06741408293150101d631f86430c8a23c400388ee8093012403a864302fa23ba03ac075009306a4067802503020b9c01e863f0c86191431b80950056001c05580bb122e1d4c12d88a90946029c24280d50c0a02b441f837500921a52055c6450c8602540038637005618fc06782e7007a02ac09c80ad0eba2504496814f8bf220fa056c25b0c0a22a42a58416815711c424a8485023e029e31f88df171a138439340758c7e23c2038c619039e0f92004c08f001203ac07e83fc807b2e141918109064a0c84187831d011e00f45d680710682023c0a9814f0e7e024c03a823702f501c60478bad037100f6190832302120c740478325061e09f40b781550e7e01d41fd817f0322085405380ad015605ec047816f02aa1cfc03a8abd04760c14457816900e200f210ac08f04fa05bc0aa873f00ea05fc1fd819106a6024a0b7c0fd01d61cfa0b4c3d5082a24e2035c16902de01ac0a44213886225b2108c0d1035605ba021cc1b01962cfc15740418082010c5218776840f0ba4103420d84ea0842101cb3f0e3d07c604d83d283ab001c0bb41bb80c204220d6c3370211060631f88d302ee05f6322800682ef190c00d4173811e0184566840f07f6067411b830682e313840154099819e035c04c8108829b14cc32a864f046a0aac4a1414b830204220a2c57b168623ea09bc0f9057d04c600388a8823f247c24981270eca001c453810b8bee18cc01540298eba00a43a9410185d6016c158409789ee10bc15a874c80b703041ad404b84fa21ca024c4e306da18b2016c4db0dd9005e04b8a08802b155c08f400d8e8e145c01684490851001e00b802b0c6e05cc00a861d061e18640e7800d124a001c178886d101e20a40f082df05360abc35989350796155c43084370946) (ReplayFast.packedGroup 6 0x42403c80a50a0100be4148013004e01d4430855700fe12040268597005e203a026c861094a01d4216814b061e2f0c20d880e805f111c009c45300c212a403a801310e6001c00d80270b1e00bc056885d0efe20a416f880f04ca2f5c18783390a8600141518869088211dc1cf85030c32090c03d80a309ee13ec21781b703d620ac0ae85710afe00ac1a7827104f601340eb8bb70572152405980bf0e421cac394810712761d1c355865f05ae18345fb82090cea0e6c0b2407b8a0611dc22082a30aaa163c38687050e0e24744c0867b01c22fdc28a89530c1a0e6c0ed86750292032408880b680c3114c4308075002621cc003801b004e163c01780ad10520014030401388a6004c002863b10e210dc2858083011a08640ee4013815a009c03a88610aae122c03d84cd0666054c2f4801280f702b4430802f105201d4013859300aa0186434839f023e0b2c0484055885a05c424f84fa805f114c41480ad004e01d442e877f005e21cc003801b0b1e155402a806110c212a403d880f000a21a423b86050ea21c0c05184fb0c3213dc0f5840d04c215fc015839f04e209ec0cd81d70099028e2208065095213445728469076e041c181813f09e619ca03dc32d0b2e004423b83fe80c30a1c3a9891d1302132a02ac007003606ec013402f804e21743bf80750c1e00bc26680b910c218ec254806510e215b421b808d0e1e077434a821302e609cc145402f830e01d42c983f103ae078440780f1057d009e0138873032e203c0bd802710e6065c4078075000e006c2aa802f03721864131830b014e12ec03087b102aa0152030c4a50cae0562017c0ad14b6009c43981b900fe009c4398197101e01d4003801b0aaa11dc302875d12822e145e54027804e00bc03d844700c101ee03d802f024a009c03a81370f6218ec4388963000a024c2298829018621842518437014613da061c3c3077a21a40e584850c0a1d44381893b021e030c1518a2f01b60842061c3c3024a210c21a81ff07d21cc4146834f040501ee0178125004e03fc01982c0805f01d4407802f00f61ec4081863b10e2258c002809310d21214302875d1282051452d407b901e05ec01384a50c7621c403d824f10c101ee03a880f005e18ec43889630126009c25283c300f621a452d84810c0a1d744a087230bb9024e2a3854b0aae022c0618860805f203c0bd8027101e01d401787b10c7621c404988610162155c12d875112761c0c03d8869077a072c52d829b145e084408780db869e0814015834d054d00be01380dd0475009e013802f00c3114c10f402f8c7621c44b18075015a00bc0138195024a133430785b510c2155c1c9848b05762f5c421830f0c0e1bec2c3811b0a0601fc1dc84610882018422784250dee10e42f0402781b6203c056802f099a01d431d887112c6009c430856d086e0bbc19a85e303ea07cc3d8808b105603442a580a7130e13dc24e8868804f13342ab83930916009c3d880d112ca1732013c557099a122c1c9822d10ba1dfc09383910c0a1d443a9893b123a2604013844f08aa06cc231858b0b2217c406c844d03d218040e3811681b702b401784cd00ea0cc406d863b10e2258c0748861086e15b417785e303ea07cc0ba808b1056152c0538129013e1ec2074c55709161be2017c02f024a00cc161897d01d100be0178195901e05ee22982208237022c201402f80ea18ec01780330695009e1c98557123a260430184c10992009a017c96310e202b4407802f0f62046c430856d086e0bbc2f181f503e605d441580a702f6065427e402f90e2183c42e877f085a0de40a781f70aae0e4c30289310eba1d4c4a0891d13021304588802f072624742608981004e132457f4265885a03c42e84247800e05d40e581eb0ce222a2120c293014e13da0e7c42f04c105f60ba817c8027164c1c980130b79065e166861c814719c421b819702f2029c05181cf02e602a41d381f30825073e0e7824701510236046824084bf0a0c3e3417d82fa00aa049c671086e128c0da81b109ee024c0538175039e10740f9882a84bb1ec4058825783360e7a0f3c0d7091e005c2e6846f0ea62c7430a8a328377057c407842d03ee01d428d8319033a210a0dcc1b90c39057e0c8861c81bb12940f280f3085a19c420c84fb029610441d98181014e06ec0af8108804f122c1c9855716ca147428a8aad004e141c06e86490d3e079a12ac18109f9093e1778065037b06f438742418302027a0a5c4a501e6052a0acc4fb036e056211fc2090ced08f606b80230aed089607f82bc80f7125c0b8807b158d08461728485021e181440982d281f70d3c2368ae109a203ea076c34f01d907b631b862f042221ca0e1c007031718cc00d40e590e618dc3228b8d01ca07b407c88d301ea03040c58695051e06040db809f1152070c19488f08387122c1c98557038613ec220849f11bd062e07281ed01f2234c07880c111221e7c2da8225115223c424580b90726155c261865b0c0a070c3a98445123a060c0a840ed831603b211dc63b003508de33a81490c1a0bf211ac37d10b20d44439414b829607920d1c497034506760ce861c81db0fe414680ec829710440a540b98aae122c1188960809702b40158437000e151c2f18271013e012c31f87b10172077203ac07510d908b6220895b0c0908ae1518058844b)))) (q (q (ReplayFast.packedGroup 6 0x16542c684ed00b6076c0f185130e16017c38286f70b022d6c36282c9046d016e22082a3098a01d42a5850310ba1dfc02d813b020e27ac382869d123a19ec38584630c1a0e6c33a82330412073202dc441054601d42a5850310ba1dfc5da848d038a1bdc37e87030e8e24d42c0899307360eea01dc441098a152c28180650ada2b741c6803b00b6075c17c85b480b7067c4a987210e5213b4381865f16b61234535404d80ca12840a18141176a0474365403f800200bc0098bd70a8621743bf802b006601d452d854b0c0a1d4c48e84c508c615b4151803f135a013202cc23f0ce901362a586050eb61c743a989810ea224f449d850300ca049c4a9851503ae076c0f1838d0452192c01d82050d0e109429c82d3022a1194277403f8546152c3028753123a131423189810ea224ec032856d035e26b44a981d703b6078c114864f040a0d64167401380ca11c4244847d015a21a407c89551632004c08c8a010d960e22008c02f00022dec1cf802f101e05ec03a8001006600bc407802b065a26b42a581e10022196423e8390807b0bb4141403b87c607e41ee402b805600bc01d815f101d00ee000803b005e00ac01980750f620bac0f084930c32161c12b403b805600bc01d819117ad00ee017800116f20004017802b007a03f4434847d101e00cc22583d701e601d40f08127033a186442185a9053a11741c6803b0766218400e85570836085441487210e5211fc1e087030d3608bc1dc80b5174a037c3418668807b02b403a8033005e203c015800114b612241cf82df03c2152c0cd8b230b0e24ca01dc0f3094e1162019c02b0066093400d40338c820002018c2cd17ad00ae015802f8c8a0002015cb7b0001008e34b806a802711c422d400d82de2952000c00d03aa00f4006802305da01d40008031002600cc19381a9171a001446f8485021e00ac251856d086e00bc2a580830c0a0f843ae804f15f100ae46f810f090a0bb45c688a904b6072c3a8875d0e061b4c01f837f069e00ec015403f807e0e7a019c001001a008c0048031104a03fc0198467115100ce03a800d0002008c09382ed0062002441280ff06b6096c3a8893b046a06b41124013801a008c018800100ea004c2518b8d086e09041774013824e0024412801303520bb4454825b0ea224ec00288df006608d2017c437011607740c084f68047003425a802f004600f60188453107d00be22380008047003417182c5000201d40118643003618fc026800511be1204123802f1151008e00084a5001a01d401888250c86006c01180051152155c14d803d05c6237c24086050eba250439182b08067120c087823901da0fe41dc80c115e23052009c03301fe0f6a000c001000e006c321800c800300340128013015a001403a800d0062114c46f8477044601340728001115212a403285d1163207ac321801b086e05d40ee400191be0e4c000839e809b20fc06383150c86106c372801b1152152c03c40318c7e0032017c43700c1004e03a800d000a004c012c0ad004a009e31f825e802702b4229863f0446237c23b86430036004c011c139095210dc120828a802722a42ab860508ee0fdc1cf400d88a600bc0118013004e01d402680070c32090c00680050946001c00d85550c32161c30e844b10521ec40188869183e150c151805904220d3c102805b005615fc04b405b89460604091815d12d613e43638bb70b09003603a804d000e006c2aa80230c32161c30e802f1052004c10f87b1004e21743bf88610162068c12d803110d21d443a987550a86043c4c082a300b20d3c00684d1005616ec2a8839e801b0a8c381810f08d211b42f485ed001a14541ac83c7078a01a414481a70141013601780230026087c41487b100ea21cc31d8871000a013425184370ce213dc0c0817900c606f4069402f8026087c0138075005e001c0ce815f0036210c407805b0aba1512017c0230026087c41487b1004e01d427f8871005e203c07f835b08ce0136434810f090a21841de825b03961d4449d8703007600ac1a78af105aa0ee410282a68077134423683b9073d00be439859303c2091412e808b0ce210dc0da81dc804720a4009821f0f62009c03a80ad0046001c00d85550b9a1d744a0802f101e01ec026402f83c20222011c075004e004c3d8821f015a123c439859300460344197875300ee1732011c075004e004c3d8821f105202b40178861091e1dfc026803b101e21a40f0829b047a035c35886110882008c0f386ad06ee1d1a03dc07500261ec40688555043e20a42e68753123a009c247875d0cc606843a88703000e00bc430800510d2043c2208a55025e13440b7819f0ae218640e784fc809b057c03a802700261ec410f8829015a00bc4308873007621a431d8871086e013425681b5036207040ee404d89a2060452a86950e06024c0c2403b82e2127431d872710e100be3bf839304b61d4c4c0802f10e6001c01d801b06ba203a01dc16901a2057a017c25b0ea6260448e83930aae123c2c984c107e20544301851503c60202009c4530026009c03a802f00fe11840268065094a00ec40780f906a900ee414832d007621cc31d824500f221c201dc82905be0a6c03284a5000e195c00d8a0106aa1cc44f1803b03a101e621b808b00c302340ee404d80ca129421680f303ca280409e83a1017a) (q (ReplayFast.packedGroup 6 0x56000808110c1002600483cf174a077c01082b68013049c000c009000200f431f821a80130024012800080130004013801f00120244058400980020054016801f00120324036800508a602dc0d486430036004c05f80070aa60fbc1dc879f112220fc3a8875d021e1af45788663026604bc022820904160d5c033802100e5005600480ff00f50026000863f003e000412f80090c860052016c63f0001007e322800181921ec40168000801b20ac02c8618800302dc000854f0f62016c05685cd0eaa012400f848f01a21d4c31d8873009e00fc064861d0a86038448e875d0cc61d443818453000a20a40e481a10019016e000804709fd01260278049032e21ca027c0b7003e00042a787b10192203c067804f0c7621cc02380ad0b9a1d744a0881714b5011e064861d08a6011a027c04b009221ca025c09d0c31012631d8000803f000400f815f09fd007e05b80010a9e1ec4407801f015a17343ae89410c7621cc30e819d061e096200fc0b70a9e112c00f80b110c218143ae8941009213fc0ce83d70132226c4214049837213fa01fc64100031ec40648001005b114c0474001816e21c43d880c9012e030c05680cd0156012406884cd000209e42a98987000a0722000c0b7086e0ccc3d880ad01a20324247802d00fa008c00080a9014e00fc2c3832f09fa1a2c3a9819f0b9a04d4025804f0bae01e201fc03f006100b621b803f015a13343d8880f018a1794051858700b602a4259802d03910316407843701921ec4056848f0d2a060427b84fd093a067c0e4816714b5012605b88710192033406180ad0f6200a40248279142e1d443818453000a20a457781c88093032421b80c50bca028c2f1805b015205d4053802d009212b2061c0c90f62033404880b110c2001443480c3105203560648452818b0a3c34a804904a9030e05b83ef0ea21c0c1dc85530efe031406140d38c7a018443940cd96f60184438409790e200ac01480a10061007e04b80eb003d03260f6818a818b02dc3818553077208ac08780fa8187043c35e8af108da0114105818f06bd02ee05d8ae4817f237c00388dc806f00dc082400d8882003200fc01f08b902ee0d289fc816f02dc1cf40338066186205bc0b7038602ea05bc0b716f902f61c6802e817711ec1cf40b9814e13ea05bc641016b018400d4047808e20a2014c0290035000605d8000815f03140004087810e0002052ca610001028e179800081430634000409d8326000204ac0950001026e0868000812f0624000409382020002023c04700010246150800080fb01f4000408d825a0002045c529000102261008000810b197400040818ae6000203fc4b9000101ee423800080f30a94000407781aa000203ac347000101b6612800080d7297c000406983320002031c42100010186492800080bf1704000405b8b32000202cc59f0001015e293800080a707bc000404d83fa000201fc567000100ee1d48000806716bc00040318a4a0002017c52b000100ae10e8000805315a4000402383f6000200fc3a50001005e2b58000802b014c41240138262229a008c42d029d000e4398031101d000600186330001000e0088003000218dc05540118c5e0002001c63500030e7c0178075006600ac0018861002200042ab863d10e61ec400980ad000a12bc46140138a062d141c987010dfa1a5c49a887d0a2a092c124812a80230004017863d10e60e7c000802f0006218424880750aae00cc00880ad0c3a004c3688869135a03e42a1830f0922155c42e877f002e1c844c08753002a296c49e842b0e061b1428183b905fe0a8c00f82cb058e11ac23685e9089213ac17d8897072e0c5a00bc5030af21452009c30f101e07845918a5a802300bc001886110ba1dfc0158033000201d426280b9032a2f5c52d8543061e217403a877f098a08c436e872f0726140c2488557054600442ca858d02da03640648013030606fc33a823f0e41004e22181b30c1a17ca008c393098a140c50f8add0e421cac39487250bd2110c22286c50d56197c24380d900260c5c18082fb0022058c0a3826d03b609440f8814c802701b421384088023094c0b1830080070004320839f005e00045bd8453005e01d4019802b0efe0f0c00887b10002124c009880f000618742a1830f1052087c03f80750926152c302875112762a7c3a989810eba198c49e82a30a0606ac42e877f021e08ac042821100ce04cc13680cd0412126452980690136027436b8017097e131c1ce81be802f1d6c38e875313021d7435586970356124c3bf807502d613bc25b82f5037e09442ca8ace800700bc03a803300560f0c008800108a61ec406884c50a9606ac249885d0efe20a410f80af0c0a25bc3a8875d0ea61d6c3ac8399073624f4331891d0e3a04d40d0846308a212f42f880170c9618040ed82090005005e334871300ae135c04e84ee8027152c0f082eb065a181400b802880230e7c017800116f6114c00d801100ea0004019802b005e1dfc42e8bd7061e150c0098711015a20a401d800510d226b422082a3098a152c2818add073200fc0eb81db057e030424686f70e020efc011403f8a06152c56e839b07320a8c4a987210e520efc3a3865f0c1a118c02c403b805e2f5c2a18829054602b401f802b0002131400980750a96019442e877f0066067c02688690076) (ReplayFast.packedGroup 5 0x2c004880f000a153c008800f08ee1814319875d12820f6452d400f801e0012008c001002a02dc3bf885d0a9e10b400784770c0a1d443ae8703128218cc30e80330c3206741878059108620ac14e84b10172010c254871500562182007c10b10d1002e025800989fe001605a801100e200443228207001e002c18a80c7016e005431b80b3003600a4016863f006a0014448883f0026237c14d85530916285c1dc8a0b0ea21d743ad81d703b2077c38189410d36294c32586670e26002405d838d096202bc017400b80221914007800b003a006a008c873101e2dec008802108f6114a010c007016e0054014880f001e002c00d88290c5e00b4430855309162c8c0eb8068803b001c0128074801f006c030800f00e20072008c0010fb20042007c0070002003c5bd88730042006c014809b01c61cc401b803915d20214317802f042e1a542ed81eb04a9008600d80610036007401080b7002a00043228637040e0dc404d802d088211dc16c826f0c0a17f41dc875109a21c0c0be89fd03d6041c09d805d0be9008600e801b00420004014809b0e620174042828f0d2a07ac17b402190e600743188452803b00840ad80c7001e191400a80b70c6e0c2400d8029003a0714029802d006a18fc448883f00260a6c2a9848b142e01bc59187510eba1d6c01d81df12761c0c4a0869b11be010c06584410772044c328871514a610fc33384b1001202bc05e401d816e005401486370612006c01380350c7e004c448883f0e7e154c2458a1700de0a6c00e804d16461d443ae875b03b21c0c4a0869b0086032c38a8a530cce00ec46f83b9001202ec1c684b100fe00ba01dc055000100d605b801500821e1449d8b00804f00042548065004e1a22007c021018e0c24439800702b618f4010801b0052003c39880530c5e01a4016c001016e10dc254850b09ee05c4041400f800202dc00a882905361dfc42e804d0c5e01ac01388610916285c03787510eba10b4381894101de010c27e84fb0e2a10c424f800f10d212c4015c3b90175009e000805d095200ec3874021803600840008029027201d404d80510711008600d8061000e006c0158029027201d45be8021004b048403b4021800202dc050805d006a08341134015815a001e00380210001001e0138025000e0fb43218014804f005432180c7000202dc01283ed0122009c07980150656039c0608207089600b407b8013013620fc4968637122e00143a985fb11bd00b631f8015808e000405b8015101e21cc01380c101e6083c0ad88290bba18bc48b80050ea617ec434402780020c4c012c001003e008607c807a803f19041f6864501a5))) (q (ReplayFast.packedGroup 3 0x25f400c816102ae0c3423d817e800b001432180050016000c0118009003a0ce40028829002a00cc015882b0022009402c808b0062005c007402b80f6000a004c0050c8613fc002c01b0002000c01080230052029400f807b00c6001c02b802f004e02541c4863d051e1a5400c84df0055000600180890036190c001808900360ab431d80008007001432180088003000c000402f81ca0002016c0f10001005604380148057027c000402781260002012cbb5000100860468000803f2d64000401d97ae0002003c00700d1004e02f8000802303d4000400f800e0ec2004c0050012056c005c63308a5002605b8015003e) (q (ReplayFast.packedGroup 1 0x16001800100c6006c60f8829006600540064001800a088c31d800300460084000801b005201ec052801f005a001c02b8013004e02541c481d30d2a) (ReplayFast.packedGroup 0 0xd50002000c002806302ed))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2483420 : (runProg 6 (evenMask 217) (s2483420,get4 s2483420 0) p2483420).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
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
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1463 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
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
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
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
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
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
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h58 h60 h64 h84 h92 h96 h110 h122 h123 h125
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u124 := (R u60 Z3052 60)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2483420 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4011,(R u1 Z6 1),(R u1 Z6 1)⟩,Z908,(R u101 Z1901 101),(R (R u123 Z3050 123) u124 124)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4089,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1182,(R u60 Z2231 60),Z3410⟩,⟨Z486,Z1472,(R (R Z2487 u110 110) u128 128),Z3715⟩,⟨(R Z704 u110 110),(R u37 (R u1 Z1666 1) 37),(R u101 Z2736 101),(R Z3910 u96 96)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4029,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u84 Z1008 84),(R u101 (R u71 Z1999 71) 101),(R (R (R Z3210 u110 110) u122 122) u128 128)⟩,⟨⟨Z360,Z4107,Z360,Z360⟩,(R u57 Z1245 57),Z2258,Z3500⟩,⟨Z540,Z1511,Z2586,Z3775⟩,⟨Z759,Z1749,Z2788,Z3936⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4049,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1073 u69 69),(R u57 Z2067 57),(R u64 (R u60 Z3281 60) 64)⟩,⟨⟨Z440,Z4128,Z440,Z440⟩,(R (R Z1339 u89 89) u122 122),Z2335,Z3579⟩,⟨(R Z597 u92 92),Z1543,Z2639,Z3824⟩,⟨(R Z805 u96 96),Z1817,Z2830,Z3954⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z4067 u96 96),(R u84 Z184 84),(R u84 Z184 84)⟩,Z1125,Z2170,Z3338⟩,⟨⟨Z465,Z4146,Z465,Z465⟩,Z1400,Z2414,Z3658⟩,⟨Z652,Z1590,Z2679,Z3868⟩,⟨Z882,Z1869,(R Z2909 u128 128),Z3974⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4016,(R u65 Z19 65),(R u65 Z19 65)⟩,Z932,Z1931,(R u57 Z3118 57)⟩,⟨⟨(R u71 Z327 71),Z4093,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1198,(R u60 Z2235 60),Z3432⟩,⟨Z497,(R (R Z1496 u89 89) u125 125),(R u57 Z2499 57),Z3721⟩,⟨(R u7 Z719 7),(R u101 (R u65 Z1692 65) 101),Z2757,Z3920⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4035 u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R u84 Z1020 84) u92 92),Z2023,(R u123 Z3255 123)⟩,⟨⟨(R u71 Z366 71),Z4112,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u57 Z1253 57),Z2267,Z3531⟩,⟨Z548,Z1515,(R (R Z2592 u113 113) u122 122),Z3782⟩,⟨Z770,Z1754,Z2793,Z3941⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4054,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1094,(R u57 Z2080 57),Z3318⟩,⟨⟨Z447,Z4132,Z447,Z447⟩,Z1347,Z2346,Z3596⟩,⟨Z605,(R Z1547 u96 96),Z2648,Z3835⟩,⟨(R u1 Z823 1),Z1828,Z2841,Z3959⟩⟩,⟨⟨⟨Z261,(R Z4071 u96 96),Z261,Z261⟩,(R u7 Z1146 7),(R Z2193 u59 59),Z3352⟩,⟨⟨Z472,Z4151,Z472,Z472⟩,(R u60 Z1407 60),Z2435,Z3666⟩,⟨Z675,Z1595,(R u84 Z2686 84),Z3881⟩,⟨(R Z887 u20 20),(R u37 Z1879 37),(R u57 Z2924 57),Z3979⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4021,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u84 Z944 84),(R u101 Z1938 101),(R u64 Z3161 64)⟩,⟨⟨(R u71 Z332 71),Z4099,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u84 Z1220 84),(R u60 Z2240 60),Z3443⟩,⟨Z509,Z1501,Z2544,Z3746⟩,⟨(R u71 Z733 71),Z1724,Z2770,Z3925⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4040,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1025,Z2051,(R u64 Z3267 64)⟩,⟨⟨Z386,Z4116,Z386,Z386⟩,(R Z1311 u58 58),Z2276,Z3566⟩,⟨Z570,Z1519,Z2604,Z3789⟩,⟨Z775,Z1760,Z2797,(R Z3945 u96 96)⟩⟩,⟨⟨⟨Z156,Z4058,Z156,Z156⟩,Z1100,(R Z2140 u58 58),Z3323⟩,⟨⟨Z453,Z4136,Z453,Z453⟩,(R Z1364 u59 59),Z2382,Z3616⟩,⟨Z629,Z1554,Z2653,Z3858⟩,⟨(R u65 Z843 65),Z1843,Z2862,Z3964⟩⟩,⟨⟨⟨Z285,(R Z4075 u96 96),Z285,Z285⟩,(R u71 Z1163 71),Z2223,Z3372⟩,⟨⟨Z478,Z4156,Z478,Z478⟩,Z1447,Z2468,Z3689⟩,⟨Z679,(R Z1604 u96 96),Z2700,Z3901⟩,⟨Z895,(R u101 Z1889 101),(R u57 Z2928 57),(R Z4002 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4025,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u84 Z952 84),(R u37 (R u7 Z1973 7) 37),(R (R (R (R Z3205 u110 110) u122 122) u125 125) u128 128)⟩,⟨⟨(R u7 Z339 7),Z4103,(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1232 u96 96),Z2251,Z3477⟩,⟨Z523,Z1505,(R Z2565 u58 58),Z3756⟩,⟨(R u71 Z742 71),Z1729,Z2780,Z3929⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4044,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1054,Z2055,(R u64 Z3272 64)⟩,⟨⟨(R u65 Z415 65),Z4122,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1331,(R u101 Z2317 101),Z3572⟩,⟨Z583,Z1533,(R Z2618 u59 59),Z3818⟩,⟨Z795,Z1773,Z2804,Z3949⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4063,(R u84 Z179 84),(R u84 Z179 84)⟩,Z1113,(R (R (R Z2166 u105 105) u110 110) u122 122),Z3328⟩,⟨⟨Z458,Z4141,Z458,Z458⟩,(R (R Z1388 u89 89) u92 92),Z2408,Z3641⟩,⟨(R Z646 u69 69),Z1564,(R u60 Z2664 60),Z3862⟩,⟨Z869,Z1865,Z2897,Z3970⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4080,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u71 Z1171 71),Z2227,Z3386⟩,⟨⟨Z482,Z4161,Z482,Z482⟩,Z1468,(R Z2483 u110 110),Z3708⟩,⟨(R Z700 u110 110),(R u64 Z1619 64),(R u37 Z2714 37),Z3906⟩,⟨(R u84 Z904 84),(R u101 Z1895 101),(R u123 (R u121 Z3038 121) 123),Z4007⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4012,(R u1 Z10 1),(R u1 Z10 1)⟩,Z915,(R u101 (R Z1904 u69 69) 101),(R u64 (R u60 Z3069 60) 64)⟩,⟨⟨(R u71 Z319 71),Z4090,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1184,Z2232,Z3413⟩,⟨Z487,Z1476,(R u57 Z2490 57),Z3716⟩,⟨Z705,(R u37 (R u1 Z1672 1) 37),(R u101 Z2742 101),Z3914⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4030,(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R u84 Z1017 84) u92 92),(R u101 (R u71 Z2000 71) 101),Z3211⟩,⟨⟨(R u71 Z362 71),Z4108,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u57 Z1248 57),Z2260,Z3501⟩,⟨Z544,Z1512,(R (R Z2588 u113 113) u122 122),Z3776⟩,⟨Z761,Z1750,Z2790,Z3937⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4050 u96 96),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1076,(R u57 Z2070 57),(R u64 (R u60 Z3282 60) 64)⟩,⟨⟨Z441,Z4129,Z441,Z441⟩,(R (R Z1340 u92 92) u122 122),Z2336,Z3586⟩,⟨(R Z598 u92 92),Z1544,(R u123 Z2640 123),Z3825⟩,⟨(R Z808 u96 96),Z1818,Z2834,Z3955⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4068 u96 96),(R u84 Z186 84),(R u84 Z186 84)⟩,Z1128,Z2183,Z3339⟩,⟨⟨Z467,Z4147,Z467,Z467⟩,(R u60 Z1401 60),Z2418,Z3661⟩,⟨Z657,Z1591,(R u84 Z2680 84),Z3874⟩,⟨Z883,Z1870,(R Z2910 u128 128),Z3975⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4017,(R u65 Z21 65),(R u65 Z21 65)⟩,Z935,(R u101 Z1932 101),(R u57 Z3123 57)⟩,⟨⟨(R u71 Z328 71),Z4094,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u84 Z1209 84),(R u60 Z2237 60),Z3433⟩,⟨Z499,(R (R Z1498 u89 89) u125 125),(R u57 Z2503 57),Z3722⟩,⟨(R u7 Z722 7),(R u101 (R u65 Z1698 65) 101),Z2758,Z3922⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4037,(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R u84 Z1021 84) u92 92),Z2029,(R u123 Z3256 123)⟩,⟨⟨(R u71 Z368 71),Z4113,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u57 Z1254 57),(R Z2272 u124 124),Z3534⟩,⟨Z551,Z1516,(R Z2593 u122 122),Z3783⟩,⟨Z771,Z1755,Z2794,Z3942⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4055,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1095,Z2117,Z3319⟩,⟨⟨Z450,Z4133,Z450,Z450⟩,Z1349,Z2347,Z3610⟩,⟨Z609,(R Z1550 u96 96),(R u60 Z2649 60),Z3840⟩,⟨(R u1 Z830 1),Z1834,Z2855,Z3961⟩⟩,⟨⟨⟨Z264,(R Z4072 u96 96),Z264,Z264⟩,(R u7 Z1148 7),(R Z2194 u59 59),Z3353⟩,⟨⟨Z473,Z4152,Z473,Z473⟩,(R u60 Z1410 60),(R u64 Z2443 64),Z3668⟩,⟨Z676,Z1597,(R u84 Z2689 84),Z3895⟩,⟨(R u84 Z891 84),(R u37 Z1880 37),(R u57 Z2925 57),Z3999⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4022,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u84 Z945 84),(R Z1957 u110 110),(R u64 Z3172 64)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4100,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u84 Z1221 84),(R u60 Z2242 60),Z3445⟩,⟨Z512,Z1502,Z2560,Z3752⟩,⟨(R u71 Z736 71),Z1726,Z2771,Z3926⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4041,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1028,Z2052,(R u64 (R u60 Z3269 60) 64)⟩,⟨⟨Z387,Z4118,Z387,Z387⟩,(R Z1312 u58 58),(R u37 Z2278 37),Z3568⟩,⟨Z571,Z1520,Z2610,Z3791⟩,⟨Z777,Z1761,Z2799,Z3946⟩⟩,⟨⟨⟨Z159,Z4059,Z159,Z159⟩,Z1101,(R Z2141 u58 58),Z3324⟩,⟨⟨Z454,Z4138,Z454,Z454⟩,(R Z1365 u59 59),Z2395,Z3619⟩,⟨Z631,Z1555,(R u60 Z2655 60),Z3859⟩,⟨(R u65 Z849 65),Z1844,Z2886,(R Z3965 u96 96)⟩⟩,⟨⟨⟨Z287,(R Z4077 u96 96),Z287,Z287⟩,(R u71 Z1165 71),Z2224,Z3382⟩,⟨⟨Z479,Z4157,Z479,Z479⟩,Z1459,Z2470,Z3690⟩,⟨Z681,(R u64 Z1610 64),(R u37 Z2703 37),Z3902⟩,⟨(R u84 Z901 84),(R u101 Z1890 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4003⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4026,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z954,(R u37 (R u7 Z1974 7) 37),(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨⟨(R u7 Z340 7),Z4104,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u57 Z1239 57),Z2253,Z3483⟩,⟨Z525,Z1506,(R Z2566 u58 58),Z3757⟩,⟨(R u71 Z745 71),Z1732,Z2781,Z3930⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4045,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1058,Z2056,(R u64 (R u60 Z3275 60) 64)⟩,⟨⟨(R u65 Z418 65),Z4123,(R u65 Z418 65),(R u65 Z418 65)⟩,(R (R (R Z1336 u89 89) u92 92) u122 122),(R (R (R Z2325 u105 105) u110 110) u125 125),Z3574⟩,⟨(R Z593 u92 92),Z1534,(R Z2619 u59 59),Z3820⟩,⟨Z797,Z1799,Z2806,Z3951⟩⟩,⟨⟨⟨Z180,Z4064,Z180,Z180⟩,Z1120,(R (R Z2167 u105 105) u122 122),Z3331⟩,⟨⟨Z459,Z4142,Z459,Z459⟩,Z1395,Z2409,Z3652⟩,⟨(R Z647 u69 69),Z1565,Z2674,Z3863⟩,⟨Z871,Z1866,Z2901,Z3971⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4085,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u71 Z1172 71),Z2228,Z3388⟩,⟨⟨Z483,Z4163,Z483,Z483⟩,Z1469,(R (R Z2484 u110 110) u128 128),Z3710⟩,⟨(R Z701 u110 110),(R u64 Z1622 64),(R u37 Z2716 37),Z3907⟩,⟨(R u84 Z905 84),(R u101 Z1896 101),(R u123 (R u121 Z3039 121) 123),Z4008⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4013,(R u1 Z15 1),(R u1 Z15 1)⟩,Z917,(R u37 Z1910 37),(R u60 (R (R Z3076 u58 58) u59 59) 60)⟩,⟨⟨(R u71 Z320 71),Z4091,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1196,(R u60 Z2233 60),Z3417⟩,⟨Z491,Z1487,(R u57 Z2493 57),Z3718⟩,⟨(R u7 Z713 7),(R u37 (R u1 Z1677 1) 37),(R (R Z2748 u113 113) u125 125),Z3915⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4032,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R u84 Z1018 84) u92 92),Z2011,(R u64 Z3219 64)⟩,⟨⟨(R u71 Z364 71),Z4109,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u57 Z1250 57),Z2262,Z3505⟩,⟨Z545,Z1513,(R (R Z2589 u113 113) u122 122),Z3778⟩,⟨Z764,Z1752,Z2791,Z3938⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4052,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1080,(R u57 Z2074 57),(R u64 (R u60 Z3283 60) 64)⟩,⟨⟨Z443,Z4130,Z443,Z443⟩,Z1341,Z2342,Z3589⟩,⟨Z599,Z1545,(R Z2643 u113 113),Z3830⟩,⟨Z811,Z1819,Z2837,Z3956⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z4069 u96 96),(R u84 Z187 84),(R u84 Z187 84)⟩,Z1129,Z2188,Z3341⟩,⟨⟨Z469,Z4148,Z469,Z469⟩,(R u60 Z1404 60),Z2424,Z3663⟩,⟨Z670,Z1592,(R u84 Z2683 84),Z3875⟩,⟨Z884,(R u37 Z1873 37),(R Z2911 u128 128),Z3976⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4018,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z938 u20 20),(R u101 Z1934 101),(R u57 Z3124 57)⟩,⟨⟨(R u71 Z330 71),Z4095,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1212,Z2238,Z3437⟩,⟨Z500,(R (R Z1499 u89 89) u125 125),(R u57 Z2506 57),Z3724⟩,⟨(R u7 Z723 7),Z1712,Z2760,Z3923⟩⟩,⟨⟨⟨Z61,Z4038,Z61,Z61⟩,(R (R u84 Z1022 84) u92 92),Z2035,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R u71 Z369 71),Z4114,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1288,(R Z2273 u124 124),Z3563⟩,⟨Z554,Z1517,Z2594,Z3784⟩,⟨Z772,Z1756,Z2795,Z3943⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4056,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1097,Z2126,Z3321⟩,⟨⟨Z451,Z4134,Z451,Z451⟩,Z1355,Z2348,Z3613⟩,⟨(R Z621 u5 5),(R Z1552 u96 96),Z2650,Z3841⟩,⟨Z833,Z1839,Z2858,Z3962⟩⟩,⟨⟨⟨Z267,(R Z4073 u96 96),Z267,Z267⟩,(R u7 Z1149 7),(R Z2195 u59 59),Z3357⟩,⟨⟨Z476,Z4153,Z476,Z476⟩,(R u60 Z1413 60),(R u64 Z2445 64),Z3670⟩,⟨Z677,Z1598,(R u84 Z2692 84),Z3896⟩,⟨(R u84 Z892 84),(R u37 Z1885 37),(R u57 Z2926 57),Z4000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4023,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u84 Z947 84),(R u37 (R u7 Z1962 7) 37),Z3178⟩,⟨⟨Z334,Z4101,Z334,Z334⟩,Z1224,(R u60 Z2243 60),Z3452⟩,⟨Z515,Z1503,(R Z2562 u58 58),Z3753⟩,⟨(R u71 Z739 71),Z1727,Z2772,Z3927⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4042,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1032,Z2053,(R u64 (R u60 Z3270 60) 64)⟩,⟨⟨(R u1 Z389 1),Z4120,(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1313 u58 58),(R u37 Z2290 37),Z3569⟩,⟨Z572,Z1531,(R Z2615 u59 59),Z3805⟩,⟨Z788,Z1763,Z2800,Z3947⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4060,(R Z162 u20 20),(R Z162 u20 20)⟩,Z1102,(R Z2143 u58 58),Z3325⟩,⟨⟨Z455,Z4139,Z455,Z455⟩,(R Z1366 u59 59),Z2404,Z3620⟩,⟨Z635,Z1558,(R u60 Z2658 60),Z3860⟩,⟨(R (R Z859 u89 89) u113 113),Z1855,Z2888,Z3967⟩⟩,⟨⟨⟨Z290,(R Z4078 u96 96),Z290,Z290⟩,(R u71 Z1167 71),Z2225,Z3384⟩,⟨⟨Z480,Z4158,Z480,Z480⟩,Z1461,Z2479,Z3696⟩,⟨Z684,(R u64 Z1613 64),(R u37 Z2710 37),Z3904⟩,⟨(R u84 Z902 84),(R u101 Z1891 101),(R u123 (R u121 Z3036 121) 123),Z4004⟩⟩⟩,⟨⟨⟨⟨Z35,Z4027,Z35,Z35⟩,Z969,(R u101 (R u71 Z1988 71) 101),(R (R (R (R Z3207 u110 110) u122 122) u125 125) u128 128)⟩,⟨⟨(R u7 Z341 7),Z4105,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u57 Z1242 57),Z2254,Z3485⟩,⟨Z526,Z1507,(R Z2567 u58 58),Z3762⟩,⟨(R u71 Z746 71),Z1734,Z2783,Z3932⟩⟩,⟨⟨⟨Z87,Z4046,Z87,Z87⟩,Z1060,Z2057,(R u64 (R u60 Z3276 60) 64)⟩,⟨⟨(R u65 Z424 65),Z4124,(R u65 Z424 65),(R u65 Z424 65)⟩,(R (R (R Z1337 u89 89) u92 92) u122 122),Z2330,Z3577⟩,⟨Z594,Z1535,Z2630,Z3821⟩,⟨Z799,Z1813,Z2807,Z3952⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4065 u96 96),(R u84 Z181 84),(R u84 Z181 84)⟩,Z1121,(R (R (R Z2168 u105 105) u110 110) u122 122),Z3333⟩,⟨⟨Z460,Z4143,Z460,Z460⟩,Z1397,Z2411,Z3653⟩,⟨(R Z649 u69 69),Z1566,Z2676,Z3864⟩,⟨Z873,Z1867,(R Z2906 u128 128),Z3972⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4086,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u71 Z1174 71),(R u60 Z2229 60),Z3390⟩,⟨⟨Z484,Z4164,Z484,Z484⟩,Z1470,(R (R Z2485 u110 110) u128 128),Z3712⟩,⟨(R Z702 u110 110),(R u64 Z1624 64),Z2722,Z3908⟩,⟨(R u84 Z906 84),(R u101 Z1898 101),(R u123 (R u121 Z3040 121) 123),Z4009⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4015,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z930,(R u37 Z1911 37),(R u57 Z3112 57)⟩,⟨⟨(R u71 Z321 71),Z4092,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1197,Z2234,Z3424⟩,⟨Z493,(R (R Z1495 u89 89) u125 125),(R u57 Z2497 57),Z3719⟩,⟨(R u7 Z714 7),(R u37 (R u1 Z1678 1) 37),Z2753,Z3916⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4033,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u84 Z1019 84),Z2022,(R u64 Z3220 64)⟩,⟨⟨(R u71 Z365 71),Z4110,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u57 Z1251 57),Z2264,Z3506⟩,⟨Z546,Z1514,(R (R Z2591 u113 113) u122 122),Z3780⟩,⟨Z769,Z1753,Z2792,Z3939⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4053,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1089,(R u57 Z2076 57),Z3317⟩,⟨⟨Z444,Z4131,Z444,Z444⟩,Z1346,Z2344,Z3591⟩,⟨Z602,Z1546,Z2647,Z3833⟩,⟨(R u1 Z814 1),Z1822,Z2839,Z3958⟩⟩,⟨⟨⟨Z189,(R Z4070 u96 96),Z189,Z189⟩,(R u7 Z1135 7),(R Z2191 u59 59),Z3351⟩,⟨⟨Z470,Z4149,Z470,Z470⟩,Z1406,Z2434,Z3665⟩,⟨Z673,Z1594,Z2685,Z3876⟩,⟨(R Z885 u20 20),(R u37 Z1876 37),(R u57 Z2923 57),Z3978⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4019 u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z940 u20 20),(R u101 Z1937 101),Z3158⟩,⟨⟨(R u71 Z331 71),Z4096,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u84 Z1215 84),(R u60 Z2239 60),Z3439⟩,⟨Z503,Z1500,Z2541,Z3742⟩,⟨(R u7 Z725 7),Z1723,Z2766,Z3924⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4039,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1023,Z2048,(R u64 (R u60 Z3265 60) 64)⟩,⟨⟨(R u71 Z370 71),Z4115,(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z1310 u58 58),(R Z2274 u124 124),Z3564⟩,⟨Z569,Z1518,Z2597,Z3786⟩,⟨Z773,Z1758,Z2796,Z3944⟩⟩,⟨⟨⟨Z141,Z4057,Z141,Z141⟩,Z1098,(R Z2138 u58 58),Z3322⟩,⟨⟨Z452,Z4135,Z452,Z452⟩,(R Z1363 u59 59),Z2353,Z3614⟩,⟨Z628,Z1553,(R u60 Z2652 60),Z3854⟩,⟨(R u65 Z840 65),Z1842,Z2859,Z3963⟩⟩,⟨⟨⟨(R Z269 u5 5),(R Z4074 u96 96),(R Z269 u5 5),(R Z269 u5 5)⟩,(R u71 Z1158 71),(R Z2218 u105 105),Z3359⟩,⟨⟨Z477,Z4154,Z477,Z477⟩,(R Z1415 u20 20),Z2457,Z3674⟩,⟨Z678,(R Z1600 u96 96),(R Z2694 u124 124),Z3898⟩,⟨(R u84 Z894 84),(R u37 (R Z1888 u5 5) 37),(R u57 Z2927 57),Z4001⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4024,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u84 Z948 84),(R u37 (R u7 Z1971 7) 37),(R Z3183 u58 58)⟩,⟨⟨(R u7 Z335 7),Z4102,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u84 Z1227 84),Z2250,Z3458⟩,⟨Z520,Z1504,(R Z2563 u58 58),Z3754⟩,⟨(R u71 Z740 71),Z1728,Z2776,Z3928⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4043,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1051,Z2054,(R u64 (R u60 Z3271 60) 64)⟩,⟨⟨Z410,Z4121,Z410,Z410⟩,(R Z1314 u58 58),(R u37 Z2291 37),Z3570⟩,⟨Z573,Z1532,(R Z2616 u59 59),Z3816⟩,⟨Z791,Z1765,Z2802,Z3948⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4061,(R Z164 u20 20),(R Z164 u20 20)⟩,Z1109,(R (R (R Z2164 u105 105) u110 110) u122 122),Z3327⟩,⟨⟨Z456,Z4140,Z456,Z456⟩,(R Z1367 u59 59),Z2406,Z3632⟩,⟨Z641,Z1559,(R u60 Z2661 60),Z3861⟩,⟨Z864,Z1862,Z2889,Z3968⟩⟩,⟨⟨⟨Z293,Z4079,Z293,Z293⟩,(R u71 Z1169 71),(R u60 Z2226 60),Z3385⟩,⟨⟨Z481,Z4160,Z481,Z481⟩,Z1463,(R (R Z2482 u110 110) u128 128),Z3707⟩,⟨Z690,(R u64 Z1616 64),(R u37 Z2712 37),Z3905⟩,⟨(R u84 Z903 84),(R u101 Z1892 101),(R u123 (R u121 Z3037 121) 123),Z4005⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4028,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u84 Z997 84),(R u101 (R u71 Z1997 71) 101),(R (R (R Z3209 u110 110) u122 122) u125 125)⟩,⟨⟨(R u7 Z343 7),Z4106,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u57 Z1244 57),Z2256,Z3488⟩,⟨Z531,Z1508,Z2579,Z3763⟩,⟨Z758,Z1735,Z2784,Z3935⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4048,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1067,Z2060,(R u64 (R u60 Z3277 60) 64)⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z4125,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,(R (R (R Z1338 u89 89) u92 92) u122 122),Z2333,Z3578⟩,⟨(R Z596 u92 92),Z1536,(R u123 Z2637 123),Z3823⟩,⟨Z802,Z1814,Z2824,Z3953⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4066 u96 96),(R u84 Z183 84),(R u84 Z183 84)⟩,Z1123,(R (R Z2169 u110 110) u122 122),Z3337⟩,⟨⟨Z462,Z4145,Z462,Z462⟩,(R u60 Z1398 60),Z2412,Z3656⟩,⟨(R Z651 u69 69),Z1577,(R u84 Z2677 84),Z3866⟩,⟨Z881,Z1868,(R Z2907 u128 128),Z3973⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4088,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u71 Z1175 71),Z2230,Z3394⟩,⟨⟨Z485,Z4167,Z485,Z485⟩,Z1471,(R Z2486 u128 128),Z3713⟩,⟨(R Z703 u110 110),Z1627,(R u101 Z2729 101),(R Z3909 u96 96)⟩,⟨Z907,(R u101 Z1899 101),(R u123 (R u121 Z3041 121) 123),Z4010⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2483420 ok2483420)
